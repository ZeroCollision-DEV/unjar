/* Unjar — ZIP reader/writer.
 * Reads archives without trusting the central directory blindly: when the
 * central directory is damaged (a common anti-analysis trick) it falls back to
 * walking local file headers. Inflation uses the platform DecompressionStream. */
(function (root) {
  'use strict';

  const CRC_TABLE = (() => {
    const t = new Uint32Array(256);
    for (let n = 0; n < 256; n++) {
      let c = n;
      for (let k = 0; k < 8; k++) c = c & 1 ? 0xedb88320 ^ (c >>> 1) : c >>> 1;
      t[n] = c >>> 0;
    }
    return t;
  })();

  function crc32(bytes) {
    let c = 0xffffffff;
    for (let i = 0; i < bytes.length; i++) c = CRC_TABLE[(c ^ bytes[i]) & 0xff] ^ (c >>> 8);
    return (c ^ 0xffffffff) >>> 0;
  }

  const td = new TextDecoder('utf-8', { fatal: false });
  const tdLatin = new TextDecoder('latin1');

  function decodeName(bytes, utf8Flag) {
    try { return utf8Flag ? td.decode(bytes) : td.decode(bytes); } catch (e) { return tdLatin.decode(bytes); }
  }

  async function inflateRaw(data, expected) {
    if (typeof DecompressionStream === 'undefined') throw new Error('DecompressionStream not supported by this browser');
    const ds = new DecompressionStream('deflate-raw');
    const stream = new Blob([data]).stream().pipeThrough(ds);
    const reader = stream.getReader();
    const chunks = [];
    let total = 0;
    const cap = Math.max(expected || 0, 1) * 4 + (64 << 20); // zip-bomb guard
    for (;;) {
      let r;
      try { r = await reader.read(); } catch (e) {
        // Truncated/odd streams: return what we got so far if anything.
        if (total) break;
        throw e;
      }
      if (r.done) break;
      chunks.push(r.value);
      total += r.value.length;
      if (total > cap) { try { reader.cancel(); } catch (e) {} throw new Error('Entry inflates past safety limit'); }
    }
    const out = new Uint8Array(total);
    let o = 0;
    for (const c of chunks) { out.set(c, o); o += c.length; }
    return out;
  }

  function u16(b, o) { return b[o] | (b[o + 1] << 8); }
  function u32(b, o) { return (b[o] | (b[o + 1] << 8) | (b[o + 2] << 16) | (b[o + 3] << 24)) >>> 0; }
  function u64(b, o) { return u32(b, o) + u32(b, o + 4) * 4294967296; }

  function dosDate(time, date) {
    if (!date) return null;
    const y = ((date >> 9) & 0x7f) + 1980, m = ((date >> 5) & 0xf) - 1, d = date & 0x1f;
    const hh = (time >> 11) & 0x1f, mm = (time >> 5) & 0x3f, ss = (time & 0x1f) * 2;
    return Date.UTC(y, m, d, hh, mm, ss);
  }

  function findEOCD(b) {
    const min = Math.max(0, b.length - 65557);
    for (let i = b.length - 22; i >= min; i--) {
      if (b[i] === 0x50 && b[i + 1] === 0x4b && b[i + 2] === 0x05 && b[i + 3] === 0x06) return i;
    }
    return -1;
  }

  function readCentral(b, anomalies) {
    const eocd = findEOCD(b);
    if (eocd < 0) { anomalies.push('No end-of-central-directory record'); return null; }
    let count = u16(b, eocd + 10);
    let cdSize = u32(b, eocd + 12);
    let cdOff = u32(b, eocd + 16);
    const commentLen = u16(b, eocd + 20);
    const comment = commentLen ? tdLatin.decode(b.subarray(eocd + 22, eocd + 22 + commentLen)) : '';
    // ZIP64
    if (cdOff === 0xffffffff || count === 0xffff) {
      const loc = eocd - 20;
      if (loc >= 0 && u32(b, loc) === 0x07064b50) {
        const z64 = u64(b, loc + 8);
        if (u32(b, z64) === 0x06064b50) { count = u64(b, z64 + 32); cdSize = u64(b, z64 + 40); cdOff = u64(b, z64 + 48); }
      }
    }
    // Prepended data (e.g. a jar glued after another file) shifts offsets.
    let shift = 0;
    if (u32(b, cdOff) !== 0x02014b50) {
      const guess = eocd - cdSize;
      if (guess >= 0 && u32(b, guess) === 0x02014b50) { shift = guess - cdOff; anomalies.push('Archive has ' + shift + ' bytes of data prepended'); cdOff = guess; }
      else { anomalies.push('Central directory offset is invalid'); return null; }
    }
    const entries = [];
    let p = cdOff;
    for (let i = 0; i < count && p + 46 <= b.length; i++) {
      if (u32(b, p) !== 0x02014b50) { anomalies.push('Central directory ends early at entry ' + i); break; }
      const flags = u16(b, p + 8), method = u16(b, p + 10);
      const time = u16(b, p + 12), date = u16(b, p + 14);
      const crc = u32(b, p + 16);
      let csize = u32(b, p + 20), usize = u32(b, p + 24);
      const nlen = u16(b, p + 28), xlen = u16(b, p + 30), clen = u16(b, p + 32);
      let lho = u32(b, p + 42);
      const name = decodeName(b.subarray(p + 46, p + 46 + nlen), flags & 0x800);
      // zip64 extra
      let x = p + 46 + nlen; const xend = x + xlen;
      while (x + 4 <= xend) {
        const id = u16(b, x), sz = u16(b, x + 2);
        if (id === 1) {
          let q = x + 4;
          if (usize === 0xffffffff) { usize = u64(b, q); q += 8; }
          if (csize === 0xffffffff) { csize = u64(b, q); q += 8; }
          if (lho === 0xffffffff) { lho = u64(b, q); q += 8; }
        }
        x += 4 + sz;
      }
      entries.push({ name, flags, method, crc, csize, usize, lho: lho + shift, time: dosDate(time, date), encrypted: !!(flags & 1) });
      p += 46 + nlen + xlen + clen;
    }
    return { entries, comment };
  }

  function scanLocal(b) {
    const entries = [];
    for (let p = 0; p + 30 < b.length;) {
      if (b[p] === 0x50 && b[p + 1] === 0x4b && b[p + 2] === 0x03 && b[p + 3] === 0x04) {
        const flags = u16(b, p + 6), method = u16(b, p + 8);
        const time = u16(b, p + 10), date = u16(b, p + 12);
        const crc = u32(b, p + 14);
        let csize = u32(b, p + 18); const usize = u32(b, p + 22);
        const nlen = u16(b, p + 26), xlen = u16(b, p + 28);
        const name = decodeName(b.subarray(p + 30, p + 30 + nlen), flags & 0x800);
        const dataStart = p + 30 + nlen + xlen;
        if (flags & 8 || csize === 0) {
          // find next header to bound the data
          let q = dataStart;
          while (q + 4 < b.length && !(b[q] === 0x50 && b[q + 1] === 0x4b && (b[q + 2] === 0x03 || b[q + 2] === 0x01 || b[q + 2] === 0x07))) q++;
          csize = q - dataStart;
          if (b[q + 2] === 0x07) csize = q - dataStart;
        }
        entries.push({ name, flags, method, crc, csize, usize, lho: p, time: dosDate(time, date), encrypted: !!(flags & 1), recovered: true });
        p = dataStart + Math.max(csize, 0);
      } else p++;
    }
    return entries;
  }

  /** Parse a zip archive. Returns { entries, comment, anomalies }. Each entry has async read(). */
  function open(bytes) {
    const b = bytes instanceof Uint8Array ? bytes : new Uint8Array(bytes);
    const anomalies = [];
    let cd = readCentral(b, anomalies);
    let entries = cd ? cd.entries : null;
    if (!entries || !entries.length) {
      entries = scanLocal(b);
      if (entries.length) anomalies.push('Recovered ' + entries.length + ' entries by scanning local headers');
    }
    const seen = new Map();
    for (const e of entries) {
      // Local header data offset: names/extra in local header may differ from central one.
      const p = e.lho;
      if (u32(b, p) !== 0x04034b50) { e.bad = true; anomalies.push('Bad local header for ' + e.name); continue; }
      const nlen = u16(b, p + 26), xlen = u16(b, p + 28);
      const localName = decodeName(b.subarray(p + 30, p + 30 + nlen), u16(b, p + 6) & 0x800);
      if (localName !== e.name) { e.nameMismatch = localName; anomalies.push('Local/central name mismatch: ' + e.name + ' vs ' + localName); }
      e.dataStart = p + 30 + nlen + xlen;
      e.dir = e.name.endsWith('/') && !e.usize;
      if (!e.dir && e.name.endsWith('/')) { anomalies.push('File disguised as a directory: ' + e.name); e.name = e.name.replace(/\/+$/, ''); } // `Foo.class/` hides a class from most tools
      if (seen.has(e.name)) { e.duplicate = true; anomalies.push('Duplicate entry name: ' + e.name); }
      seen.set(e.name, e);
      if (e.name.includes('..') || e.name.startsWith('/')) anomalies.push('Path traversal style entry name: ' + e.name);
      e.read = async () => {
        if (e.bad) throw new Error('Unreadable entry');
        if (e.encrypted) throw new Error('Entry is encrypted');
        const raw = b.subarray(e.dataStart, e.dataStart + e.csize);
        if (e.method === 0) return raw.slice();
        if (e.method === 8) return inflateRaw(raw, e.usize);
        throw new Error('Unsupported compression method ' + e.method);
      };
    }
    return { entries: entries.filter(e => !e.bad), comment: cd ? cd.comment : '', anomalies };
  }

  function isZip(b) { return b.length > 4 && b[0] === 0x50 && b[1] === 0x4b && (b[2] === 3 || b[2] === 5) ; }

  /** Like write(), but compressed where the browser can do it. */
  async function pack(files) {
    if (typeof CompressionStream === 'undefined') return write(files);
    const te = new TextEncoder(); const out = [];
    for (const f of files) {
      const data = typeof f.data === 'string' ? te.encode(f.data) : f.data; let raw = null;
      if (data.length > 80 && !/\.(png|jpe?g|ogg|jar|zip|gif)$/i.test(f.name)) { try { raw = new Uint8Array(await new Response(new Blob([data]).stream().pipeThrough(new CompressionStream('deflate-raw'))).arrayBuffer()); } catch (e) { raw = null; } }
      out.push({ name: f.name, data, raw: raw && raw.length < data.length ? raw : null });
    }
    return write(out);
  }

  /** Write a zip from [{name, data(Uint8Array|string)}]. */
  function write(files) {
    const te = new TextEncoder();
    const parts = []; const central = []; let off = 0;
    const now = new Date();
    const dtime = (now.getHours() << 11) | (now.getMinutes() << 5) | (now.getSeconds() >> 1);
    const ddate = ((now.getFullYear() - 1980) << 9) | ((now.getMonth() + 1) << 5) | now.getDate();
    for (const f of files) {
      const name = te.encode(f.name);
      const data = typeof f.data === 'string' ? te.encode(f.data) : f.data, body = f.raw || data, method = f.raw ? 8 : 0;
      const crc = crc32(data);
      const lh = new Uint8Array(30 + name.length); const dv = new DataView(lh.buffer);
      dv.setUint32(0, 0x04034b50, true); dv.setUint16(4, 20, true); dv.setUint16(6, 0x800, true); dv.setUint16(8, method, true);
      dv.setUint16(10, dtime, true); dv.setUint16(12, ddate, true); dv.setUint32(14, crc, true);
      dv.setUint32(18, body.length, true); dv.setUint32(22, data.length, true); dv.setUint16(26, name.length, true);
      lh.set(name, 30);
      const ch = new Uint8Array(46 + name.length); const cv = new DataView(ch.buffer);
      cv.setUint32(0, 0x02014b50, true); cv.setUint16(4, 20, true); cv.setUint16(6, 20, true); cv.setUint16(8, 0x800, true); cv.setUint16(10, method, true);
      cv.setUint16(12, dtime, true); cv.setUint16(14, ddate, true); cv.setUint32(16, crc, true);
      cv.setUint32(20, body.length, true); cv.setUint32(24, data.length, true); cv.setUint16(28, name.length, true);
      cv.setUint32(42, off, true); ch.set(name, 46);
      parts.push(lh, body); central.push(ch); off += lh.length + body.length;
    }
    let cdSize = 0; for (const c of central) cdSize += c.length;
    const end = new Uint8Array(22); const ev = new DataView(end.buffer);
    ev.setUint32(0, 0x06054b50, true); ev.setUint16(8, files.length, true); ev.setUint16(10, files.length, true);
    ev.setUint32(12, cdSize, true); ev.setUint32(16, off, true);
    return new Blob([...parts, ...central, end], { type: 'application/zip' });
  }

  root.UZip = { open, write, pack, crc32, isZip, inflateRaw };
})(typeof self !== 'undefined' ? self : this);
