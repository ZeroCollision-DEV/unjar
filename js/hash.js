/* Unjar — hashing: SHA family via WebCrypto, MD5, CurseForge Murmur2 fingerprint, Shannon entropy. */
(function (root) {
  'use strict';
  const hex = buf => Array.from(new Uint8Array(buf), b => b.toString(16).padStart(2, '0')).join('');

  async function sha(alg, bytes) {
    if (root.crypto && root.crypto.subtle) return hex(await root.crypto.subtle.digest(alg, bytes));
    return null;
  }

  // Compact MD5 (RFC 1321)
  function md5(bytes) {
    const K = new Int32Array(64), S = [7, 12, 17, 22, 5, 9, 14, 20, 4, 11, 16, 23, 6, 10, 15, 21];
    for (let i = 0; i < 64; i++) K[i] = Math.floor(Math.abs(Math.sin(i + 1)) * 4294967296) | 0;
    const len = bytes.length, nblk = ((len + 8) >>> 6) + 1, words = new Int32Array(nblk * 16);
    for (let i = 0; i < len; i++) words[i >> 2] |= bytes[i] << ((i % 4) * 8);
    words[len >> 2] |= 0x80 << ((len % 4) * 8);
    words[nblk * 16 - 2] = (len * 8) | 0; words[nblk * 16 - 1] = Math.floor(len / 536870912) | 0;
    let a0 = 0x67452301, b0 = 0xefcdab89 | 0, c0 = 0x98badcfe | 0, d0 = 0x10325476;
    for (let o = 0; o < words.length; o += 16) {
      let A = a0, B = b0, C = c0, D = d0;
      for (let i = 0; i < 64; i++) {
        let F, g;
        if (i < 16) { F = (B & C) | (~B & D); g = i; }
        else if (i < 32) { F = (D & B) | (~D & C); g = (5 * i + 1) % 16; }
        else if (i < 48) { F = B ^ C ^ D; g = (3 * i + 5) % 16; }
        else { F = C ^ (B | ~D); g = (7 * i) % 16; }
        const tmp = D; D = C; C = B;
        const x = (A + F + K[i] + words[o + g]) | 0, s = S[(i >> 4) * 4 + (i % 4)];
        B = (B + ((x << s) | (x >>> (32 - s)))) | 0; A = tmp;
      }
      a0 = (a0 + A) | 0; b0 = (b0 + B) | 0; c0 = (c0 + C) | 0; d0 = (d0 + D) | 0;
    }
    return [a0, b0, c0, d0].map(v => { let s = ''; for (let i = 0; i < 4; i++) s += ((v >>> (i * 8)) & 255).toString(16).padStart(2, '0'); return s; }).join('');
  }

  // CurseForge file fingerprint: Murmur2 (seed 1) over bytes with whitespace (9,10,13,32) removed.
  function curseforgeFingerprint(bytes) {
    let n = 0; for (let i = 0; i < bytes.length; i++) { const c = bytes[i]; if (c !== 9 && c !== 10 && c !== 13 && c !== 32) n++; }
    const m = 0x5bd1e995; let h = (1 ^ n) >>> 0; let k = 0, shift = 0;
    for (let i = 0; i < bytes.length; i++) {
      const c = bytes[i]; if (c === 9 || c === 10 || c === 13 || c === 32) continue;
      k |= c << shift; shift += 8;
      if (shift === 32) {
        k = Math.imul(k, m); k ^= k >>> 24; k = Math.imul(k, m);
        h = Math.imul(h, m) ^ k; k = 0; shift = 0;
      }
    }
    if (shift > 0) { h ^= k; h = Math.imul(h, m); }
    h ^= h >>> 13; h = Math.imul(h, m); h ^= h >>> 15;
    return h >>> 0;
  }

  function entropy(bytes) {
    if (!bytes || !bytes.length) return 0;
    const f = new Uint32Array(256); for (let i = 0; i < bytes.length; i++) f[bytes[i]]++;
    let e = 0; const n = bytes.length;
    for (let i = 0; i < 256; i++) if (f[i]) { const p = f[i] / n; e -= p * Math.log2(p); }
    return e;
  }
  function stringEntropy(s) {
    if (!s) return 0; const f = new Map();
    for (const ch of s) f.set(ch, (f.get(ch) || 0) + 1);
    let e = 0; for (const v of f.values()) { const p = v / s.length; e -= p * Math.log2(p); }
    return e;
  }

  async function all(bytes) {
    const [s1, s256, s512] = await Promise.all([sha('SHA-1', bytes), sha('SHA-256', bytes), sha('SHA-512', bytes)]);
    return { md5: md5(bytes), sha1: s1, sha256: s256, sha512: s512, cfFingerprint: curseforgeFingerprint(bytes) };
  }

  root.UHash = { sha, md5, curseforgeFingerprint, entropy, stringEntropy, all, hex };
})(typeof self !== 'undefined' ? self : this);
