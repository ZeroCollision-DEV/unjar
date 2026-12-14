/* Unjar — synchronous crypto and inflate for the emulator.
 * String decryptors call java.security / javax.crypto in the middle of a method, so the
 * promise-based WebCrypto API is no use here. Everything works on Uint8Array. */
(function (root) {
  'use strict';
  const rotl = (x, n) => (x << n) | (x >>> (32 - n)), rotr = (x, n) => (x >>> n) | (x << (32 - n));
  const cat = (...a) => { let n = 0; for (const x of a) n += x.length; const o = new Uint8Array(n); n = 0; for (const x of a) { o.set(x, n); n += x.length; } return o; };

  /* ---------- digests ---------- */
  function pad(m, block, lenBytes, be) {
    const n = m.length, total = Math.ceil((n + 1 + lenBytes) / block) * block;
    const o = new Uint8Array(total); o.set(m); o[n] = 0x80;
    let bits = BigInt(n) * 8n;
    for (let i = 0; i < 8; i++) { o[be ? total - 1 - i : total - 8 + i] = Number(bits & 255n); bits >>= 8n; }
    return o;
  }
  function md5(m) {
    const S = [7, 12, 17, 22, 5, 9, 14, 20, 4, 11, 16, 23, 6, 10, 15, 21], p = pad(m, 64, 8, false), dv = new DataView(p.buffer);
    const h = [0x67452301, 0xefcdab89 | 0, 0x98badcfe | 0, 0x10325476];
    for (let o = 0; o < p.length; o += 64) {
      let [a, b, c, d] = h;
      for (let i = 0; i < 64; i++) {
        let f, g;
        if (i < 16) { f = (b & c) | (~b & d); g = i; } else if (i < 32) { f = (d & b) | (~d & c); g = (5 * i + 1) & 15; }
        else if (i < 48) { f = b ^ c ^ d; g = (3 * i + 5) & 15; } else { f = c ^ (b | ~d); g = (7 * i) & 15; }
        const k = Math.floor(Math.abs(Math.sin(i + 1)) * 4294967296) | 0;
        const t = d; d = c; c = b; b = (b + rotl((a + f + k + dv.getInt32(o + g * 4, true)) | 0, S[(i >> 4) * 4 + (i & 3)])) | 0; a = t;
      }
      h[0] = (h[0] + a) | 0; h[1] = (h[1] + b) | 0; h[2] = (h[2] + c) | 0; h[3] = (h[3] + d) | 0;
    }
    const out = new Uint8Array(16), ov = new DataView(out.buffer); h.forEach((v, i) => ov.setInt32(i * 4, v, true)); return out;
  }
  function sha1(m) {
    const p = pad(m, 64, 8, true), dv = new DataView(p.buffer), w = new Int32Array(80);
    const h = [0x67452301, 0xefcdab89 | 0, 0x98badcfe | 0, 0x10325476, 0xc3d2e1f0 | 0];
    for (let o = 0; o < p.length; o += 64) {
      for (let i = 0; i < 80; i++) w[i] = i < 16 ? dv.getInt32(o + i * 4) : rotl(w[i - 3] ^ w[i - 8] ^ w[i - 14] ^ w[i - 16], 1);
      let [a, b, c, d, e] = h;
      for (let i = 0; i < 80; i++) {
        const f = i < 20 ? ((b & c) | (~b & d)) + 0x5a827999 : i < 40 ? (b ^ c ^ d) + 0x6ed9eba1 : i < 60 ? ((b & c) | (b & d) | (c & d)) + 0x8f1bbcdc : (b ^ c ^ d) + 0xca62c1d6;
        const t = (rotl(a, 5) + f + e + w[i]) | 0; e = d; d = c; c = rotl(b, 30); b = a; a = t;
      }
      [a, b, c, d, e].forEach((v, i) => { h[i] = (h[i] + v) | 0; });
    }
    const out = new Uint8Array(20), ov = new DataView(out.buffer); h.forEach((v, i) => ov.setInt32(i * 4, v)); return out;
  }
  // SHA-2 constants are derived instead of typed out: fractional bits of prime square/cube roots.
  const primes = (() => { const l = []; for (let n = 2; l.length < 80; n++) if (l.every(p => n % p)) l.push(n); return l; })();
  function iroot(v, k) { let lo = 0n, hi = 1n << 70n; while (lo < hi) { const m = (lo + hi + 1n) >> 1n; if (m ** k <= v) lo = m; else hi = m - 1n; } return lo; }
  let K512, H512, H384, K256, H256;
  function initSha2() {
    if (K512) return; const M = (1n << 64n) - 1n;
    K512 = primes.map(p => iroot(BigInt(p) << 192n, 3n) & M);
    H512 = primes.slice(0, 8).map(p => iroot(BigInt(p) << 128n, 2n) & M); H384 = primes.slice(8, 16).map(p => iroot(BigInt(p) << 128n, 2n) & M);
    K256 = K512.slice(0, 64).map(v => Number(v >> 32n) | 0); H256 = H512.map(v => Number(v >> 32n) | 0);
  }
  function sha256(m) {
    initSha2(); const p = pad(m, 64, 8, true), dv = new DataView(p.buffer), w = new Int32Array(64), h = H256.slice();
    for (let o = 0; o < p.length; o += 64) {
      for (let i = 0; i < 64; i++) {
        if (i < 16) { w[i] = dv.getInt32(o + i * 4); continue; }
        const a = w[i - 15], b = w[i - 2];
        w[i] = (w[i - 16] + (rotr(a, 7) ^ rotr(a, 18) ^ (a >>> 3)) + w[i - 7] + (rotr(b, 17) ^ rotr(b, 19) ^ (b >>> 10))) | 0;
      }
      let [a, b, c, d, e, f, g, i2] = h;
      for (let i = 0; i < 64; i++) {
        const t1 = (i2 + (rotr(e, 6) ^ rotr(e, 11) ^ rotr(e, 25)) + ((e & f) ^ (~e & g)) + K256[i] + w[i]) | 0;
        const t2 = ((rotr(a, 2) ^ rotr(a, 13) ^ rotr(a, 22)) + ((a & b) ^ (a & c) ^ (b & c))) | 0;
        i2 = g; g = f; f = e; e = (d + t1) | 0; d = c; c = b; b = a; a = (t1 + t2) | 0;
      }
      [a, b, c, d, e, f, g, i2].forEach((v, i) => { h[i] = (h[i] + v) | 0; });
    }
    const out = new Uint8Array(32), ov = new DataView(out.buffer); h.forEach((v, i) => ov.setInt32(i * 4, v)); return out;
  }
  function sha512(m, is384) {
    initSha2(); const p = pad(m, 128, 16, true), dv = new DataView(p.buffer), w = new Array(80), h = (is384 ? H384 : H512).slice(), U = v => BigInt.asUintN(64, v);
    const R = (x, n) => U((x >> BigInt(n)) | (x << BigInt(64 - n)));
    for (let o = 0; o < p.length; o += 128) {
      for (let i = 0; i < 80; i++) {
        if (i < 16) { w[i] = dv.getBigUint64(o + i * 8); continue; }
        const a = w[i - 15], b = w[i - 2];
        w[i] = U(w[i - 16] + (R(a, 1) ^ R(a, 8) ^ (a >> 7n)) + w[i - 7] + (R(b, 19) ^ R(b, 61) ^ (b >> 6n)));
      }
      let [a, b, c, d, e, f, g, i2] = h;
      for (let i = 0; i < 80; i++) {
        const t1 = i2 + (R(e, 14) ^ R(e, 18) ^ R(e, 41)) + ((e & f) ^ (U(~e) & g)) + K512[i] + w[i];
        const t2 = (R(a, 28) ^ R(a, 34) ^ R(a, 39)) + ((a & b) ^ (a & c) ^ (b & c));
        i2 = g; g = f; f = e; e = U(d + t1); d = c; c = b; b = a; a = U(t1 + t2);
      }
      [a, b, c, d, e, f, g, i2].forEach((v, i) => { h[i] = U(h[i] + v); });
    }
    const out = new Uint8Array(64), ov = new DataView(out.buffer); h.forEach((v, i) => ov.setBigUint64(i * 8, v)); return is384 ? out.slice(0, 48) : out;
  }
  function digest(alg, m) {
    switch (String(alg).toUpperCase().replace('-', '')) {
      case 'MD5': return md5(m); case 'SHA': case 'SHA1': return sha1(m); case 'SHA256': return sha256(m);
      case 'SHA384': return sha512(m, true); case 'SHA512': return sha512(m);
    }
    return null;
  }
  function hmac(alg, key, m) {
    const bs = /512|384/.test(alg) ? 128 : 64; if (key.length > bs) key = digest(alg, key);
    const i = new Uint8Array(bs).fill(0x36), o = new Uint8Array(bs).fill(0x5c); key.forEach((b, k) => { i[k] ^= b; o[k] ^= b; });
    return digest(alg, cat(o, digest(alg, cat(i, m))));
  }
  function pbkdf2(alg, pass, salt, iter, len) {
    const out = new Uint8Array(len); let off = 0;
    for (let n = 1; off < len; n++) {
      let u = hmac(alg, pass, cat(salt, new Uint8Array([n >>> 24, n >>> 16, n >>> 8, n]))); const t = u.slice();
      for (let i = 1; i < iter; i++) { u = hmac(alg, pass, u); for (let k = 0; k < t.length; k++) t[k] ^= u[k]; }
      out.set(t.subarray(0, Math.min(t.length, len - off)), off); off += t.length;
    }
    return out;
  }
  let crcT; function crc32(m) {
    if (!crcT) { crcT = new Uint32Array(256); for (let i = 0; i < 256; i++) { let c = i; for (let k = 0; k < 8; k++) c = c & 1 ? 0xedb88320 ^ (c >>> 1) : c >>> 1; crcT[i] = c; } }
    let c = -1; for (const b of m) c = crcT[(c ^ b) & 255] ^ (c >>> 8); return (c ^ -1) >>> 0;
  }

  /* ---------- AES ---------- */
  let SB, SI; function initAes() {
    if (SB) return; SB = new Uint8Array(256); SI = new Uint8Array(256); let p = 1, q = 1;
    do { p = (p ^ (p << 1) ^ (p & 0x80 ? 0x11b : 0)) & 255; q ^= q << 1; q ^= q << 2; q ^= q << 4; q &= 255; if (q & 0x80) q ^= 9; const r = (q, n) => ((q << n) | (q >>> (8 - n))) & 255; SB[p] = q ^ r(q, 1) ^ r(q, 2) ^ r(q, 3) ^ r(q, 4) ^ 0x63; } while (p !== 1);
    SB[0] = 0x63; for (let i = 0; i < 256; i++) SI[SB[i]] = i;
  }
  const xt = a => ((a << 1) ^ (a & 0x80 ? 0x11b : 0)) & 255;
  const mul = (a, b) => { let r = 0; while (b) { if (b & 1) r ^= a; a = xt(a); b >>= 1; } return r; };
  function aes(key) {
    initAes(); const nk = key.length / 4; if (![4, 6, 8].includes(nk)) return null; const nr = nk + 6, w = [];
    for (let i = 0; i < nk; i++) w.push([key[4 * i], key[4 * i + 1], key[4 * i + 2], key[4 * i + 3]]);
    let rc = 1; for (let i = nk; i < 4 * (nr + 1); i++) { let t = w[i - 1].slice(); if (i % nk === 0) { t = [SB[t[1]] ^ rc, SB[t[2]], SB[t[3]], SB[t[0]]]; rc = xt(rc); } else if (nk > 6 && i % nk === 4) t = t.map(b => SB[b]); w.push(t.map((b, k) => b ^ w[i - nk][k])); }
    const rk = r => [].concat(w[4 * r], w[4 * r + 1], w[4 * r + 2], w[4 * r + 3]);
    const keys = Array.from({ length: nr + 1 }, (_, r) => rk(r)); const ark = (s, r) => { for (let i = 0; i < 16; i++) s[i] ^= keys[r][i]; };
    const M = {}; for (const c of [2, 3, 9, 11, 13, 14]) M[c] = Uint8Array.from({ length: 256 }, (_, a) => mul(a, c));
    return { bs: 16,
      enc(s) { s = Array.from(s); ark(s, 0); for (let r = 1; r <= nr; r++) { const t = []; for (let c = 0; c < 4; c++) for (let k = 0; k < 4; k++) t[c * 4 + k] = SB[s[((c + k) % 4) * 4 + k]]; if (r < nr) for (let c = 0; c < 16; c += 4) { const [a, b, d, e] = t.slice(c, c + 4); t[c] = M[2][a] ^ M[3][b] ^ d ^ e; t[c + 1] = a ^ M[2][b] ^ M[3][d] ^ e; t[c + 2] = a ^ b ^ M[2][d] ^ M[3][e]; t[c + 3] = M[3][a] ^ b ^ d ^ M[2][e]; } s = t; ark(s, r); } return s; },
      dec(s) { s = Array.from(s); ark(s, nr); for (let r = nr - 1; r >= 0; r--) { const t = []; for (let c = 0; c < 4; c++) for (let k = 0; k < 4; k++) t[((c + k) % 4) * 4 + k] = SI[s[c * 4 + k]]; s = t; ark(s, r); if (r) for (let c = 0; c < 16; c += 4) { const [a, b, d, e] = s.slice(c, c + 4); s[c] = M[14][a] ^ M[11][b] ^ M[13][d] ^ M[9][e]; s[c + 1] = M[9][a] ^ M[14][b] ^ M[11][d] ^ M[13][e]; s[c + 2] = M[13][a] ^ M[9][b] ^ M[14][d] ^ M[11][e]; s[c + 3] = M[11][a] ^ M[13][b] ^ M[9][d] ^ M[14][e]; } } return s; } };
  }

  /* ---------- DES ---------- */
  const PC1 = [57, 49, 41, 33, 25, 17, 9, 1, 58, 50, 42, 34, 26, 18, 10, 2, 59, 51, 43, 35, 27, 19, 11, 3, 60, 52, 44, 36, 63, 55, 47, 39, 31, 23, 15, 7, 62, 54, 46, 38, 30, 22, 14, 6, 61, 53, 45, 37, 29, 21, 13, 5, 28, 20, 12, 4];
  const PC2 = [14, 17, 11, 24, 1, 5, 3, 28, 15, 6, 21, 10, 23, 19, 12, 4, 26, 8, 16, 7, 27, 20, 13, 2, 41, 52, 31, 37, 47, 55, 30, 40, 51, 45, 33, 48, 44, 49, 39, 56, 34, 53, 46, 42, 50, 36, 29, 32];
  const IP = []; for (const s of [58, 60, 62, 64, 57, 59, 61, 63]) for (let i = 0; i < 8; i++) IP.push(s - 8 * i);
  const FP = []; IP.forEach((v, i) => { FP[v - 1] = i + 1; });
  const P32 = [16, 7, 20, 21, 29, 12, 28, 17, 1, 15, 23, 26, 5, 18, 31, 10, 2, 8, 24, 14, 32, 27, 3, 9, 19, 13, 30, 6, 22, 11, 4, 25];
  const SBX = [ 'e4d12fb83a6c5907' + '0f74e2d1a6cb9538' + '41e8d62bfc973a50' + 'fc8249175b3ea06d', 'f18e6b34972dc05a3d47f28ec01a69b50e7ba4d158c6932fd8a13f42b67c05e9',
    'a09e63f51dc7b428d709346a285ecbf1d6498f30b12c5ae71ad069874fe3b52c', '7de3069a1285bc4fd8b56f03472c1ae9a690cb7df13e52843f06a1d8945bc72e',
    '2c417ab6853fd0e9eb2c47d150fa3986421bad78f9c5630eb8c71e2d6f09a453', 'c1af92680d34e75baf427c9561de0b389ef528c3704a1db6432c95fabe17608d',
    '4b2ef08d3c975a61d0b7491ae35c2f8614bdc37eaf6805926bd814a7950fe23c', 'd2846fb1a93e50c71fd8a374c56b0e927b419ce206adf35821e74a8dfc90356b'];
  function des(key) {
    const bits = (b, n) => { const o = []; for (let i = 0; i < n; i++) o.push((b[i >> 3] >> (7 - (i & 7))) & 1); return o; };
    const kb = bits(key, 64); let cd = PC1.map(i => kb[i - 1]); const ks = [];
    for (let r = 0; r < 16; r++) { const s = [0, 1, 8, 15].includes(r) ? 1 : 2; const c = cd.slice(0, 28), d = cd.slice(28); cd = c.slice(s).concat(c.slice(0, s), d.slice(s), d.slice(0, s)); ks.push(PC2.map(i => cd[i - 1])); }
    const run = (blk, rev) => {
      const ib = bits(blk, 64), x = IP.map(i => ib[i - 1]); let L = x.slice(0, 32), R = x.slice(32);
      for (let r = 0; r < 16; r++) {
        const k = ks[rev ? 15 - r : r], s = [];
        for (let i = 0; i < 8; i++) {
          const e = j => R[(i * 4 - 1 + j + 32) % 32] ^ k[i * 6 + j];
          const v = parseInt(SBX[i][((e(0) << 1) | e(5)) * 16 + ((e(1) << 3) | (e(2) << 2) | (e(3) << 1) | e(4))], 16);
          s.push(v >> 3 & 1, v >> 2 & 1, v >> 1 & 1, v & 1);
        }
        const n = P32.map((p, i) => s[p - 1] ^ L[i]); L = R; R = n;
      }
      const y = R.concat(L), o = new Array(8).fill(0); FP.forEach((p, i) => { o[i >> 3] |= y[p - 1] << (7 - (i & 7)); }); return o;
    };
    return { bs: 8, enc: b => run(b, false), dec: b => run(b, true) };
  }
  function des3(k) { const a = des(k.subarray(0, 8)), b = des(k.subarray(8, 16)), c = des(k.length >= 24 ? k.subarray(16, 24) : k.subarray(0, 8)); return { bs: 8, enc: x => c.enc(b.dec(a.enc(x))), dec: x => a.dec(b.enc(c.dec(x))) }; }

  /* ---------- Blowfish (tables are the hex digits of pi, computed once) ---------- */
  let piW; function piWords() {
    if (piW) return piW; const n = 1042 * 32, G = 64n, one = 1n << (BigInt(n) + G);
    const atan = x => { let t = one / x, s = t, k = 3n, sg = -1n; const xx = x * x; while (t) { t /= xx; s += sg * (t / k); k += 2n; sg = -sg; } return s; };
    const pi = (4n * (4n * atan(5n) - atan(239n)) - 3n * one) >> G; piW = new Int32Array(1042);
    const hx = pi.toString(16).padStart(n / 4, '0'); for (let i = 0; i < 1042; i++) piW[i] = parseInt(hx.substr(i * 8, 8), 16) | 0; return piW;
  }
  function blowfish(key) {
    const w = piWords(), P = w.slice(0, 18), S = w.slice(18); let j = 0;
    for (let i = 0; i < 18; i++) { let d = 0; for (let k = 0; k < 4; k++) { d = (d << 8) | key[j]; j = (j + 1) % key.length; } P[i] ^= d; }
    const F = x => ((((S[x >>> 24] + S[256 + (x >>> 16 & 255)]) | 0) ^ S[512 + (x >>> 8 & 255)]) + S[768 + (x & 255)]) | 0;
    const E = (l, r, rev) => { for (let i = 0; i < 16; i++) { l ^= P[rev ? 17 - i : i]; r ^= F(l); const t = l; l = r; r = t; } const t = l; l = r; r = t; r ^= P[rev ? 1 : 16]; l ^= P[rev ? 0 : 17]; return [l, r]; };
    let l = 0, r = 0; for (let i = 0; i < 18; i += 2) { [l, r] = E(l, r); P[i] = l; P[i + 1] = r; } for (let i = 0; i < 1024; i += 2) { [l, r] = E(l, r); S[i] = l; S[i + 1] = r; }
    const run = (b, rev) => { const v = new DataView(Uint8Array.from(b).buffer); const [x, y] = E(v.getInt32(0), v.getInt32(4), rev); v.setInt32(0, x); v.setInt32(4, y); return Array.from(new Uint8Array(v.buffer)); };
    return { bs: 8, enc: b => run(b, false), dec: b => run(b, true) };
  }
  function rc4(key, data) {
    const s = Array.from({ length: 256 }, (_, i) => i); let j = 0; for (let i = 0; i < 256; i++) { j = (j + s[i] + key[i % key.length]) & 255;[s[i], s[j]] = [s[j], s[i]]; }
    let a = 0, b = 0; return data.map(c => { a = (a + 1) & 255; b = (b + s[a]) & 255;[s[a], s[b]] = [s[b], s[a]]; return c ^ s[(s[a] + s[b]) & 255]; });
  }

  /** transformation like "DES/CBC/PKCS5Padding". Returns Uint8Array, or null when unsupported or the padding is wrong. */
  function cipher(transformation, key, iv, data, decrypt) {
    const [alg, mode0, pad0] = transformation.toUpperCase().split('/'); const mode = mode0 || 'ECB', padding = pad0 || 'PKCS5PADDING';
    if (alg === 'RC4' || alg === 'ARCFOUR') return rc4(key, data);
    const c = alg === 'AES' ? aes(key) : alg === 'DES' ? des(key) : alg === 'DESEDE' || alg === 'TRIPLEDES' ? des3(key) : alg === 'BLOWFISH' ? blowfish(key) : null;
    if (!c) return null; const bs = c.bs;
    if (mode === 'CTR' || mode === 'GCM') {
      let ctr = mode === 'GCM' ? cat(iv, new Uint8Array([0, 0, 0, 2])) : cat(iv); const body = mode === 'GCM' && decrypt ? data.subarray(0, data.length - 16) : data, o = new Uint8Array(body.length);
      for (let i = 0; i < body.length; i += bs) { const ks = c.enc(ctr); for (let k = 0; k < bs && i + k < body.length; k++) o[i + k] = body[i + k] ^ ks[k]; for (let k = bs - 1; k >= 0 && !(ctr[k] = (ctr[k] + 1) & 255); k--); }
      return mode === 'GCM' && !decrypt ? null : o;
    }
    let d = data; if (!decrypt && padding !== 'NOPADDING') { const n = bs - d.length % bs; d = cat(d, new Uint8Array(n).fill(n)); }
    if (mode === 'CFB' || mode === 'OFB') { const o = new Uint8Array(d.length); let reg = iv; for (let i = 0; i < d.length; i += bs) { const ks = c.enc(reg), b = d.subarray(i, i + bs); const r = b.map((x, k) => x ^ ks[k]); o.set(r, i); reg = mode === 'OFB' ? ks : decrypt ? b : r; } d = o; if (!decrypt) return o; return unpad(d, padding, bs); }
    if (mode !== 'ECB' && mode !== 'CBC' || d.length % bs) return null;
    const o = new Uint8Array(d.length); let prev = iv || new Uint8Array(bs);
    for (let i = 0; i < d.length; i += bs) {
      const b = d.subarray(i, i + bs); let r;
      if (decrypt) { r = c.dec(b); if (mode === 'CBC') r = r.map((x, k) => x ^ prev[k]); prev = b; } else { r = c.enc(mode === 'CBC' ? b.map((x, k) => x ^ prev[k]) : b); prev = r; }
      o.set(r, i);
    }
    return decrypt ? unpad(o, padding, bs) : o;
  }
  function unpad(o, padding, bs) { if (padding === 'NOPADDING' || !o.length) return o; const n = o[o.length - 1]; if (!n || n > bs) return null; for (let i = o.length - n; i < o.length; i++) if (o[i] !== n) return null; return o.slice(0, o.length - n); }

  /* ---------- inflate (RFC 1951), with zlib and gzip framing ---------- */
  function inflate(src, max) {
    let p = 0; max = max || 1 << 26;
    if (src[0] === 0x1f && src[1] === 0x8b) { const f = src[3]; p = 10; if (f & 4) p += 2 + src[p] + (src[p + 1] << 8); if (f & 8) while (src[p++]); if (f & 16) while (src[p++]); if (f & 2) p += 2; }
    else if ((src[0] & 15) === 8 && ((src[0] << 8) | src[1]) % 31 === 0) p = 2;
    let out = new Uint8Array(Math.max(1024, src.length * 4)), n = 0, bb = 0, bc = 0;
    const need = k => { if (n + k > max) throw new Error('inflate: too large'); if (n + k > out.length) { const t = new Uint8Array(Math.max(out.length * 2, n + k)); t.set(out); out = t; } };
    const bits = k => { while (bc < k) { if (p >= src.length) throw new Error('inflate: truncated'); bb |= src[p++] << bc; bc += 8; } const v = bb & ((1 << k) - 1); bb >>>= k; bc -= k; return v; };
    const build = L => { const cnt = new Uint16Array(16), off = new Uint16Array(16), sym = []; for (const l of L) cnt[l]++; cnt[0] = 0; for (let i = 1; i < 16; i++) off[i] = off[i - 1] + cnt[i - 1]; L.forEach((l, i) => { if (l) sym[off[l]++] = i; }); return { cnt, sym }; };
    const dec = t => { let code = 0, first = 0, idx = 0; for (let l = 1; l < 16; l++) { code |= bits(1); const c = t.cnt[l]; if (code - c < first) return t.sym[idx + code - first]; idx += c; first = (first + c) << 1; code <<= 1; } throw new Error('inflate: bad code'); };
    const LB = [3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258], LE = [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0];
    const DB = [1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385, 513, 769, 1025, 1537, 2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577], DE = DB.map((_, i) => i < 4 ? 0 : (i >> 1) - 1);
    for (let last = 0; !last;) {
      last = bits(1); const t = bits(2);
      if (t === 0) { bb = 0; bc = 0; const l = src[p] | (src[p + 1] << 8); p += 4; need(l); out.set(src.subarray(p, p + l), n); n += l; p += l; continue; }
      let lt, dt; if (t === 3) throw new Error('inflate: bad block');
      if (t === 1) { lt = build(Array.from({ length: 288 }, (_, i) => i < 144 ? 8 : i < 256 ? 9 : i < 280 ? 7 : 8)); dt = build(new Array(30).fill(5)); }
      else { const hl = bits(5) + 257, hd = bits(5) + 1, hc = bits(4) + 4, o = [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15], cl = new Array(19).fill(0); for (let i = 0; i < hc; i++) cl[o[i]] = bits(3); const ct = build(cl), L = []; while (L.length < hl + hd) { const s = dec(ct); if (s < 16) L.push(s); else { const v = s === 16 ? L[L.length - 1] : 0; let r = s === 16 ? 3 + bits(2) : s === 17 ? 3 + bits(3) : 11 + bits(7); while (r--) L.push(v); } } lt = build(L.slice(0, hl)); dt = build(L.slice(hl)); }
      for (;;) { const s = dec(lt); if (s < 256) { need(1); out[n++] = s; } else if (s === 256) break; else { const l = LB[s - 257] + bits(LE[s - 257]), ds = dec(dt), d = DB[ds] + bits(DE[ds]); need(l); for (let i = 0; i < l; i++, n++) out[n] = out[n - d]; } }
    }
    return out.slice(0, n);
  }

  root.UCrypto = { digest, hmac, pbkdf2, crc32, cipher, inflate };
})(typeof self !== 'undefined' ? self : this);
