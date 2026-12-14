/* Unjar — the slice of the Java library that decryptors lean on, re-implemented as pure functions.
 *
 * Every handler has the shape (E, name, desc, self, args) and returns NOSUP when it does not model
 * the call; the emulator then substitutes an "unknown" value. Nothing here can reach a real file,
 * socket, process or class loader. */
(function (root) {
  'use strict';
  const { parseMethodDesc } = root.UClass;
  const UC = root.UCrypto;

  class Bail extends Error { constructor(m) { super(m); this.bail = true; } }
  const L = v => BigInt.asIntN(64, v);
  const te = new TextEncoder();
  const unk = d => ({ U: true, d: d || 'Ljava/lang/Object;' });
  const unkObj = d => ({ U: true, d: d || 'Ljava/lang/Object;', nn: true }); // unknown, but certainly not null
  const isU = v => v !== null && typeof v === 'object' && v.U === true;
  const NOSUP = { nosup: true };
  const b8 = v => (v << 24) >> 24;
  const arr = (t, d) => ({ A: true, t, d });
  const u8 = a => { const o = new Uint8Array(a.d.length); for (let i = 0; i < o.length; i++) { if (typeof a.d[i] !== 'number') throw new Bail('unknown byte'); o[i] = a.d[i]; } return o; };
  const bytes = u => arr('B', Array.from(u, b8));

  function chars(a, off, n) {
    off = off || 0; n = n == null ? a.length - off : n;
    if (off < 0 || n < 0 || off + n > a.length) throw new Bail('string range');
    const o = []; let s = '';
    for (let i = 0; i < n; i++) {
      const c = a[off + i]; if (typeof c !== 'number') throw new Bail('unknown char');
      o.push(c & 0xffff); if (o.length === 8192) { s += String.fromCharCode.apply(null, o); o.length = 0; }
    }
    return s + String.fromCharCode.apply(null, o);
  }
  const normCs = cs => (cs || 'UTF-8').toUpperCase().replace('_', '-');
  function enc(str, cs) {
    cs = normCs(cs);
    if (cs === 'UTF-8' || cs === 'UTF8') return Array.from(te.encode(str), b8);
    const o = cs === 'UTF-16' ? [-2, -1] : [];
    if (/^UTF-16/.test(cs)) { for (let i = 0; i < str.length; i++) { const u = str.charCodeAt(i), hi = b8(u >> 8), lo = b8(u); if (cs === 'UTF-16LE') o.push(lo, hi); else o.push(hi, lo); } return o; }
    const lim = cs.includes('ASCII') ? 127 : 255;
    for (let i = 0; i < str.length; i++) { const u = str.charCodeAt(i); o.push(u > lim ? 63 : b8(u)); }
    return o;
  }
  function dec(b, cs, off, len) {
    off = off || 0; len = len == null ? b.length - off : len;
    const u = new Uint8Array(len);
    for (let i = 0; i < len; i++) { if (typeof b[off + i] !== 'number') throw new Bail('unknown byte'); u[i] = b[off + i] & 255; }
    cs = normCs(cs);
    if (/^(ISO-?8859-1|LATIN1|US-ASCII|ASCII)$/.test(cs)) return chars(Array.from(u));
    let td; try { td = new TextDecoder(cs === 'UTF8' ? 'utf-8' : cs === 'UTF-16' ? 'utf-16be' : cs.toLowerCase(), { ignoreBOM: true }); } catch (e) { td = new TextDecoder(); }
    return td.decode(u);
  }
  function jhash(s) { let h = 0; for (let i = 0; i < s.length; i++) h = (Math.imul(31, h) + s.charCodeAt(i)) | 0; return h; }
  function b64decode(s) {
    s = String(s).replace(/\s/g, '').replace(/-/g, '+').replace(/_/g, '/').replace(/=+$/, '');
    let bin; try { bin = atob(s + '='.repeat((4 - s.length % 4) % 4)); } catch (e) { throw new Bail('bad base64'); }
    const o = new Array(bin.length); for (let i = 0; i < bin.length; i++) o[i] = b8(bin.charCodeAt(i)); return o;
  }
  function b64encode(a) { let s = ''; for (const b of a) s += String.fromCharCode(b & 255); return btoa(s); }

  const PRIM = { I: 'int', J: 'long', Z: 'boolean', B: 'byte', C: 'char', S: 'short', F: 'float', D: 'double', V: 'void' };
  const BOXD = { I: 'Integer', J: 'Long', Z: 'Boolean', B: 'Byte', C: 'Character', S: 'Short', F: 'Float', D: 'Double' };
  const BOXC = {}; for (const k in BOXD) BOXC['java/lang/' + BOXD[k]] = k;
  const clsName = n => PRIM[n] || n.replace(/\//g, '.');
  const zero = d => d === 'J' ? 0n : d.length === 1 ? 0 : null;
  const box = (v, d) => d.length === 1 && d !== 'V' && !isU(v) ? { BOX: true, t: d, v } : v;
  const unbox = v => v && v.BOX ? v.v : v;
  const d2c = d => d.length === 1 || d[0] === '[' ? d : d.slice(1, -1);
  const c2d = n => (n.length === 1 && PRIM[n]) || n[0] === '[' ? n : 'L' + n + ';';

  function fstr(v, isFloat) {
    if (Number.isNaN(v)) return 'NaN';
    if (!Number.isFinite(v)) return v > 0 ? 'Infinity' : '-Infinity';
    if (Object.is(v, -0)) return '-0.0';
    let n = v;
    if (isFloat) for (let p = 1; p <= 9; p++) { const c = Number(v.toPrecision(p)); if (Math.fround(c) === v) { n = c; break; } }
    const a = Math.abs(n);
    if (a !== 0 && (a < 1e-3 || a >= 1e7)) { const [m, e] = n.toExponential().split('e'); return (m.includes('.') ? m : m + '.0') + 'E' + e.replace('+', ''); }
    return Number.isInteger(n) ? n + '.0' : String(n);
  }
  function fmtPrim(v, d) {
    if (isU(v)) throw new Bail('unknown value');
    return d === 'C' ? String.fromCharCode(v) : d === 'Z' ? (v ? 'true' : 'false') : d === 'F' || d === 'D' ? fstr(v, d === 'F') : jstr(v);
  }
  function jstr(v) {
    if (v === null || v === undefined) return 'null';
    if (typeof v === 'string') return v;
    if (typeof v === 'bigint' || typeof v === 'number') return String(v);
    if (v.SB ? !v.unk : v.CB) return v.s;
    if (v.BOX) return fmtPrim(v.v, v.t);
    if (v.CLS) return (PRIM[v.CLS] ? '' : 'class ') + clsName(v.CLS);
    if (v.BIG !== undefined) return v.BIG.toString();
    if (v.MT) { const pd = parseMethodDesc(v.MT), n = d => { let k = 0; while (d[k] === '[') k++; const c = d2c(d.slice(k)); return (PRIM[c] || c.slice(Math.max(c.lastIndexOf('/'), c.lastIndexOf('$')) + 1)) + '[]'.repeat(k); }; return '(' + pd.args.map(n).join(',') + ')' + n(pd.ret); }
    throw new Bail('toString of an unsupported object');
  }

  const IAE = 'java/lang/IllegalArgumentException', RT = 'java/lang/RuntimeException', IOOBE = 'java/lang/StringIndexOutOfBoundsException';
  const SUPER = { // just enough of the exception tree for handler matching
    'java/lang/Exception': 'java/lang/Throwable', 'java/lang/Error': 'java/lang/Throwable', [RT]: 'java/lang/Exception', [IAE]: RT,
    'java/lang/IllegalStateException': RT, 'java/lang/NullPointerException': RT, 'java/lang/ArithmeticException': RT, 'java/lang/ClassCastException': RT,
    'java/lang/IndexOutOfBoundsException': RT, 'java/lang/ArrayIndexOutOfBoundsException': 'java/lang/IndexOutOfBoundsException', [IOOBE]: 'java/lang/IndexOutOfBoundsException',
    'java/lang/NegativeArraySizeException': RT, 'java/lang/ArrayStoreException': RT, 'java/lang/NumberFormatException': IAE, 'java/lang/UnsupportedOperationException': RT,
    'java/lang/SecurityException': RT, 'java/lang/IllegalMonitorStateException': RT, 'java/lang/ReflectiveOperationException': 'java/lang/Exception',
    'java/lang/ClassNotFoundException': 'java/lang/ReflectiveOperationException', 'java/lang/NoSuchMethodException': 'java/lang/ReflectiveOperationException',
    'java/lang/NoSuchFieldException': 'java/lang/ReflectiveOperationException', 'java/lang/IllegalAccessException': 'java/lang/ReflectiveOperationException',
    'java/io/IOException': 'java/lang/Exception', 'java/io/EOFException': 'java/io/IOException', 'java/security/GeneralSecurityException': 'java/lang/Exception',
    'javax/crypto/BadPaddingException': 'java/security/GeneralSecurityException', 'java/lang/LinkageError': 'java/lang/Error',
    'java/lang/IncompatibleClassChangeError': 'java/lang/LinkageError', 'java/lang/NoSuchMethodError': 'java/lang/IncompatibleClassChangeError',
    'java/lang/BootstrapMethodError': 'java/lang/LinkageError', 'java/lang/VirtualMachineError': 'java/lang/Error',
    'java/lang/StackOverflowError': 'java/lang/VirtualMachineError', 'java/lang/OutOfMemoryError': 'java/lang/VirtualMachineError', 'java/lang/AssertionError': 'java/lang/Error'
  };
  const THROWISH = /(Exception|Error|Throwable)$/;

  /* ---------------- handlers ---------------- */
  const LIB = Object.create(null);
  const on = (names, f) => names.split(' ').forEach(n => { LIB[n] = f; });
  const key = v => typeof v === 'string' ? 's' + v : v === null ? 'null' : v && v.BOX ? v.t + v.v : typeof v === 'number' || typeof v === 'bigint' ? 'n' + v : v;
  const eq = (a, b) => a === b || (typeof key(a) === 'string' && key(a) === key(b)) || !!(a && b && a.MT && a.MT === b.MT);
  const str = v => typeof v === 'string';
  const known = (...v) => { for (const x of v) if (isU(x)) throw new Bail('unknown argument'); };
  const bool = v => v ? 1 : 0;

  on('java/lang/Object', (E, name, desc, self, a) => {
    switch (name) {
      case '<init>': return undefined;
      case 'getClass': { const t = E.typeOf(self); return t ? E.clsObj(t) : unkObj('Ljava/lang/Class;'); }
      case 'equals': return isU(a[0]) ? unk('I') : bool(eq(self, a[0]));
      case 'hashCode':
        if (str(self)) return jhash(self);
        if (self && self.BOX) return self.t === 'J' ? Number(BigInt.asIntN(32, self.v ^ (BigInt.asUintN(64, self.v) >> 32n))) : self.t === 'Z' ? (self.v ? 1231 : 1237) : /[FD]/.test(self.t) ? unk('I') : self.v | 0;
        return unk('I');
      case 'toString': return jstr(self);
      case 'notify': case 'notifyAll': return undefined;
    }
    return NOSUP;
  });

  on('java/lang/String', (E, name, desc, self, a) => {
    const s0 = a[0];
    if (name === '<init>') {
      known(...a); let v;
      switch (desc) {
        case '()V': v = ''; break;
        case '([C)V': v = chars(s0.d); break;
        case '([CII)V': v = chars(s0.d, a[1], a[2]); break;
        case '([B)V': v = dec(s0.d); break;
        case '([BLjava/lang/String;)V': v = dec(s0.d, a[1]); break;
        case '([BLjava/nio/charset/Charset;)V': v = dec(s0.d, a[1].CHARSET); break;
        case '([BII)V': v = dec(s0.d, 'UTF-8', a[1], a[2]); break;
        case '([BI)V': v = dec(s0.d, 'ISO-8859-1'); break;
        case '([BIILjava/lang/String;)V': v = dec(s0.d, a[3], a[1], a[2]); break;
        case '([BIILjava/nio/charset/Charset;)V': v = dec(s0.d, a[3].CHARSET, a[1], a[2]); break;
        case '([III)V': v = String.fromCodePoint.apply(null, s0.d.slice(a[1], a[1] + a[2])); break;
        case '(Ljava/lang/String;)V': case '(Ljava/lang/StringBuilder;)V': case '(Ljava/lang/StringBuffer;)V': v = jstr(s0); break;
        default: throw new Bail('new String' + desc);
      }
      self.val = v; self.done = true; return undefined;
    }
    const s = self;
    if (s === null) { // static members
      known(s0);
      if (name === 'valueOf' || name === 'copyValueOf') return desc[1] === '[' ? chars(s0.d, a[1], a[2]) : desc[2] === ')' ? fmtPrim(s0, desc[1]) : jstr(s0);
      if (name === 'join' && a[1] && (a[1].A || a[1].list)) return (a[1].d || a[1].list).map(jstr).join(jstr(s0));
      if (name === 'format' && str(s0) && a[1] && a[1].A) {
        let i = 0, bad = false;
        const out = s0.replace(/%(0?)(\d*)([a-zA-Z%])/g, (m, z, w, t) => {
          if (t === '%') return '%'; if (t === 'n') return '\n'; if (!/[sdxXc]/.test(t)) { bad = true; return ''; }
          const v = a[1].d[i++]; known(v);
          let r = /x/i.test(t) ? (typeof v.v === 'bigint' ? BigInt.asUintN(64, v.v) : v.t === 'B' ? v.v & 255 : v.v >>> 0).toString(16) : jstr(v);
          if (t === 'X') r = r.toUpperCase(); return w ? r.padStart(+w, z ? '0' : ' ') : r;
        });
        return bad ? NOSUP : out;
      }
      return NOSUP;
    }
    known(...a);
    const range = ok => { if (!ok) throw E.jthrow(IOOBE); };
    const needle = v => typeof v === 'number' ? String.fromCodePoint(v) : v;
    switch (name) {
      case 'length': return s.length;
      case 'charAt': range(s0 >= 0 && s0 < s.length); return s.charCodeAt(s0);
      case 'codePointAt': range(s0 >= 0 && s0 < s.length); return s.codePointAt(s0);
      case 'toCharArray': return arr('C', Array.from({ length: s.length }, (_, i) => s.charCodeAt(i)));
      case 'getChars': for (let i = s0; i < a[1]; i++) a[2].d[a[3] + i - s0] = s.charCodeAt(i); return undefined;
      case 'getBytes': return a.length > 1 ? NOSUP : arr('B', enc(s, s0 == null ? 'UTF-8' : str(s0) ? s0 : s0.CHARSET));
      case 'intern': case 'toString': return s;
      case 'trim': case 'strip': return s.trim();
      case 'stripLeading': return s.trimStart(); case 'stripTrailing': return s.trimEnd();
      case 'hashCode': return jhash(s);
      case 'equals': case 'contentEquals': return bool(s === (s0 && s0.SB ? s0.s : s0));
      case 'equalsIgnoreCase': return bool(str(s0) && s.toLowerCase() === s0.toLowerCase());
      case 'compareTo': { const n = Math.min(s.length, s0.length); for (let i = 0; i < n; i++) if (s.charCodeAt(i) !== s0.charCodeAt(i)) return s.charCodeAt(i) - s0.charCodeAt(i); return s.length - s0.length; }
      case 'isEmpty': return bool(!s.length); case 'isBlank': return bool(!s.trim());
      case 'substring': case 'subSequence': { const e = a.length > 1 ? a[1] : s.length; range(s0 >= 0 && e <= s.length && s0 <= e); return s.substring(s0, e); }
      case 'indexOf': return s.indexOf(needle(s0), a[1] || 0);
      case 'lastIndexOf': return s.lastIndexOf(needle(s0), a[1] === undefined ? Infinity : a[1]);
      case 'concat': return s + s0;
      case 'replace': return typeof s0 === 'number' ? s.split(String.fromCharCode(s0)).join(String.fromCharCode(a[1])) : s.split(jstr(s0)).join(jstr(a[1]));
      case 'split': {
        const lit = s0.replace(/^\\(?=[^\w]$)/, ''), plain = lit !== s0 || !/[\\[\](){}*+?|^$.]/.test(s0);
        let o; if (plain) o = s.split(lit); else { if (a[1]) return NOSUP; try { o = s.split(new RegExp(s0)); } catch (e) { return NOSUP; } }
        if (a[1] > 0 && o.length > a[1]) o.splice(a[1] - 1, o.length, o.slice(a[1] - 1).join(lit));
        if (!a[1]) while (o.length > 1 && !o[o.length - 1]) o.pop();
        return arr('Ljava/lang/String;', o);
      }
      case 'toUpperCase': return s.toUpperCase(); case 'toLowerCase': return s.toLowerCase();
      case 'startsWith': return bool(s.startsWith(s0, a[1] || 0)); case 'endsWith': return bool(s.endsWith(s0));
      case 'contains': return bool(s.includes(jstr(s0))); case 'repeat': if (s.length * s0 > 1 << 22) throw new Bail('string too long'); return s.repeat(s0);
    }
    return NOSUP;
  });

  on('java/lang/StringBuilder java/lang/StringBuffer', (E, name, desc, sb, a) => {
    const s0 = a[0], set = v => { if (v.length > 1 << 22) throw new Bail('string too long'); sb.s = v; return sb; };
    if (name === 'toString') return sb.unk ? unkObj('Ljava/lang/String;') : sb.s;
    if (a.some(isU)) { sb.unk = true; return name === 'append' || name === 'insert' ? sb : NOSUP; }
    const dd = parseMethodDesc(desc).args, s = sb.s;
    switch (name) {
      case '<init>': if (desc !== '(I)V' && a.length) sb.s = jstr(s0); return undefined;
      case 'append': return set(s + (dd[0] === '[C' ? chars(s0.d, a[1], a[2]) : dd[0].length === 1 ? fmtPrim(s0, dd[0]) : a.length > 1 ? jstr(s0).slice(a[1], a[2]) : jstr(s0)));
      case 'appendCodePoint': return set(s + String.fromCodePoint(s0));
      case 'insert': return set(s.slice(0, s0) + (dd[1] === '[C' ? chars(a[1].d) : dd[1].length === 1 ? fmtPrim(a[1], dd[1]) : jstr(a[1])) + s.slice(s0));
      case 'ensureCapacity': case 'trimToSize': return undefined;
    }
    if (sb.unk) return NOSUP;
    switch (name) {
      case 'length': return s.length; case 'isEmpty': return bool(!s);
      case 'charAt': if (s0 < 0 || s0 >= s.length) throw E.jthrow(IOOBE); return s.charCodeAt(s0);
      case 'reverse': return set(Array.from(s).reverse().join(''));
      case 'setCharAt': set(s.slice(0, s0) + String.fromCharCode(a[1]) + s.slice(s0 + 1)); return undefined;
      case 'deleteCharAt': return set(s.slice(0, s0) + s.slice(s0 + 1));
      case 'delete': return set(s.slice(0, s0) + s.slice(Math.max(s0, a[1])));
      case 'replace': return set(s.slice(0, s0) + a[2] + s.slice(a[1]));
      case 'setLength': set(s.length > s0 ? s.slice(0, s0) : s + '\0'.repeat(s0 - s.length)); return undefined;
      case 'indexOf': return s.indexOf(s0, a[1] || 0); case 'substring': case 'subSequence': return s.substring(s0, a[1]);
    }
    return NOSUP;
  });

  const rev32 = v => { let r = 0; for (let k = 0; k < 32; k++) { r = (r << 1) | (v & 1); v >>>= 1; } return r | 0; };
  const swap32 = v => ((v & 255) << 24) | ((v & 0xff00) << 8) | ((v >>> 8) & 0xff00) | (v >>> 24);
  const viaDV = (w, g, n, v) => { const d = new DataView(new ArrayBuffer(n)); d[w](0, v); return d[g](0); };
  function parseJ(E, s, radix) {
    const nfe = () => E.jthrow('java/lang/NumberFormatException'); if (!str(s)) throw nfe();
    let v = 0n, i = 0, neg = false; if (s[0] === '-' || s[0] === '+') { neg = s[0] === '-'; i = 1; } if (i >= s.length) throw nfe();
    for (; i < s.length; i++) { const d = parseInt(s[i], 36); if (Number.isNaN(d) || d >= radix) throw nfe(); v = v * BigInt(radix) + BigInt(d); }
    return neg ? -v : v;
  }
  const toInt = v => typeof v === 'bigint' ? Number(BigInt.asIntN(32, v)) : Number.isNaN(v) ? 0 : v >= 2147483647 ? 2147483647 : v <= -2147483648 ? -2147483648 : Math.trunc(v);
  on(Object.keys(BOXC).join(' '), (E, name, desc, self, a, owner) => {
    if (self && self.BOX) {
      const v = self.v;
      switch (name) {
        case '<init>': known(a[0]); self.v = str(a[0]) ? (self.t === 'J' ? L(parseJ(E, a[0], 10)) : Number(a[0])) : a[0]; return undefined;
        case 'intValue': return toInt(v); case 'longValue': return typeof v === 'bigint' ? v : BigInt(Math.trunc(v));
        case 'byteValue': return b8(toInt(v)); case 'shortValue': return (toInt(v) << 16) >> 16;
        case 'charValue': case 'booleanValue': return v; case 'doubleValue': return Number(v); case 'floatValue': return Math.fround(Number(v));
      }
      return NOSUP;
    }
    if (a.some(isU)) return NOSUP;
    const t = BOXC[owner], J = t === 'J', [x, y] = a, U = J ? BigInt.asUintN(64, typeof x === 'bigint' ? x : 0n) : 0n, ch = typeof x === 'number' ? String.fromCharCode(x) : '';
    const rx = re => bool(re.test(ch));
    switch (name) {
      case 'valueOf':
        if (!str(x)) return box(x, t);
        return box(t === 'Z' ? bool(x.toLowerCase() === 'true') : J ? L(parseJ(E, x, y || 10)) : t === 'D' || t === 'F' ? Number(x) : Number(parseJ(E, x, y || 10)), t);
      case 'parseInt': case 'parseByte': case 'parseShort': { const v = parseJ(E, x, y || 10); if (v > 2147483647n || v < -2147483648n) throw E.jthrow('java/lang/NumberFormatException'); return Number(v); }
      case 'parseUnsignedInt': return Number(BigInt.asIntN(32, parseJ(E, x, y || 10)));
      case 'parseLong': case 'parseUnsignedLong': return L(parseJ(E, x, y || 10));
      case 'decode': { const m = /^([+-]?)(0x|#|0(?=.))?(.*)$/i.exec(x), v = parseJ(E, m[1] + m[3], !m[2] ? 10 : m[2] === '0' ? 8 : 16); return box(J ? L(v) : Number(v), t); }
      case 'parseBoolean': return bool(String(x).toLowerCase() === 'true'); case 'parseDouble': return Number(x); case 'parseFloat': return Math.fround(Number(x));
      case 'toString': return y ? x.toString(y) : fmtPrim(x, t);
      case 'toHexString': case 'toBinaryString': case 'toOctalString': return /[IJ]/.test(t) ? (J ? U : x >>> 0).toString(name === 'toHexString' ? 16 : name === 'toBinaryString' ? 2 : 8) : NOSUP;
      case 'reverse': if (J) { let r = 0n, v = U; for (let k = 0; k < 64; k++) { r = (r << 1n) | (v & 1n); v >>= 1n; } return L(r); } return rev32(x);
      case 'reverseBytes': if (J) { let r = 0n, v = U; for (let k = 0; k < 8; k++) { r = (r << 8n) | (v & 255n); v >>= 8n; } return L(r); } return t === 'C' ? ((x << 8) | (x >> 8)) & 0xffff : t === 'S' ? (((x << 8) | ((x >> 8) & 255)) << 16) >> 16 : swap32(x);
      case 'rotateLeft': case 'rotateRight': {
        if (J) { let n = BigInt(y & 63); if (name === 'rotateRight') n = (64n - n) % 64n; return L((U << n) | (U >> (64n - n))); }
        let n = y & 31; if (name === 'rotateRight') n = (32 - n) & 31; return n ? (x << n) | (x >>> (32 - n)) : x;
      }
      case 'bitCount': return (J ? U : x >>> 0).toString(2).replace(/0/g, '').length;
      case 'signum': return J ? (x > 0n ? 1 : x < 0n ? -1 : 0) : Math.sign(x);
      case 'numberOfLeadingZeros': return J ? (U ? 64 - U.toString(2).length : 64) : Math.clz32(x);
      case 'numberOfTrailingZeros': if (J) { if (!U) return 64; return U.toString(2).length - U.toString(2).replace(/0+$/, '').length; } return x ? 31 - Math.clz32(x & -x) : 32;
      case 'highestOneBit': return J ? (U ? L(1n << BigInt(U.toString(2).length - 1)) : 0n) : x ? (0x80000000 >>> Math.clz32(x)) | 0 : 0; case 'lowestOneBit': return x & -x;
      case 'compare': return /[BCS]/.test(t) ? x - y : x < y ? -1 : x > y ? 1 : 0; case 'sum': return J ? L(x + y) : t === 'I' ? (x + y) | 0 : t === 'F' ? Math.fround(x + y) : x + y; case 'max': return x > y ? x : y; case 'min': return x < y ? x : y;
      case 'hashCode': return J ? Number(BigInt.asIntN(32, x ^ (U >> 32n))) : t === 'Z' ? (x ? 1231 : 1237) : /[FD]/.test(t) ? NOSUP : x;
      case 'toUnsignedInt': return x & (t === 'B' ? 255 : 0xffff); case 'toUnsignedLong': return t === 'B' ? BigInt(x & 255) : t === 'S' ? BigInt(x & 0xffff) : BigInt(x >>> 0);
      case 'remainderUnsigned': if (!y) throw E.jthrow('java/lang/ArithmeticException'); return J ? L(U % BigInt.asUintN(64, y)) : ((x >>> 0) % (y >>> 0)) | 0; case 'divideUnsigned': if (!y) throw E.jthrow('java/lang/ArithmeticException'); return J ? L(U / BigInt.asUintN(64, y)) : ((x >>> 0) / (y >>> 0)) | 0;
      case 'floatToIntBits': case 'floatToRawIntBits': return viaDV('setFloat32', 'getInt32', 4, x); case 'intBitsToFloat': return viaDV('setInt32', 'getFloat32', 4, x);
      case 'doubleToLongBits': case 'doubleToRawLongBits': return viaDV('setFloat64', 'getBigInt64', 8, x); case 'longBitsToDouble': return viaDV('setBigInt64', 'getFloat64', 8, x);
      case 'isNaN': return bool(Number.isNaN(x)); case 'isInfinite': return bool(Math.abs(x) === Infinity);
      case 'isDigit': return rx(/\p{Nd}/u); case 'isLetter': case 'isAlphabetic': return rx(/\p{L}/u); case 'isLetterOrDigit': return rx(/[\p{L}\p{Nd}]/u); case 'isWhitespace': return rx(/\s/); case 'isUpperCase': return rx(/\p{Lu}/u); case 'isLowerCase': return rx(/\p{Ll}/u);
      case 'toUpperCase': return ch.toUpperCase().charCodeAt(0); case 'toLowerCase': return ch.toLowerCase().charCodeAt(0);
      case 'digit': { const v = parseInt(ch, 36); return Number.isNaN(v) || v >= y ? -1 : v; } case 'getNumericValue': { const v = parseInt(ch, 36); return Number.isNaN(v) ? -1 : v; }
      case 'forDigit': return x >= 0 && x < y ? x.toString(y).charCodeAt(0) : 0; case 'toChars': { const s = String.fromCodePoint(x); return arr('C', s.split('').map(c => c.charCodeAt(0))); }
    }
    return NOSUP;
  });

  on('java/lang/Math java/lang/StrictMath', (E, name, desc, self, a) => {
    if (a.some(isU)) return NOSUP;
    const t = desc[1], [x, y] = a, fit = v => t === 'I' ? v | 0 : t === 'J' ? L(v) : t === 'F' ? Math.fround(v) : v;
    const div0 = () => { if (!y) throw E.jthrow('java/lang/ArithmeticException'); };
    switch (name) {
      case 'abs': return t === 'J' ? L(x < 0n ? -x : x) : fit(Math.abs(x)); case 'max': return x > y ? x : y; case 'min': return x < y ? x : y;
      case 'floorMod': div0(); return ((x % y) + y) % y; case 'floorDiv': div0(); return t === 'J' ? (x - ((x % y) + y) % y) / y : Math.floor(x / y) | 0;
      case 'addExact': return fit(x + y); case 'subtractExact': return fit(x - y); case 'multiplyExact': return t === 'J' ? L(x * y) : Math.imul(x, y); case 'negateExact': return fit(-x); case 'toIntExact': return Number(BigInt.asIntN(32, x));
      case 'round': return t === 'F' ? toInt(Math.floor(x + 0.5)) : L(BigInt(Math.floor(x + 0.5))); case 'signum': return Math.sign(x);
      case 'toRadians': return x * (Math.PI / 180); case 'toDegrees': return x * (180 / Math.PI);
      case 'sqrt': case 'floor': case 'ceil': case 'pow': case 'sin': case 'cos': case 'tan': case 'atan': case 'atan2': case 'asin': case 'acos': case 'exp': case 'log': case 'log10': case 'cbrt': case 'hypot': return a.length > 1 ? Math[name](x, y) : Math[name](x);
    }
    return NOSUP;
  });

  on('java/lang/System', (E, name, desc, self, a) => {
    if (name === 'arraycopy') {
      const [src, sp, dst, dp, n] = a;
      if (!src || !dst || !src.A || !dst.A || a.some(isU)) { if (dst && dst.A) dst.taint = true; return undefined; }
      if (sp < 0 || dp < 0 || n < 0 || sp + n > src.d.length || dp + n > dst.d.length) throw E.jthrow('java/lang/ArrayIndexOutOfBoundsException');
      const tmp = src.d.slice(sp, sp + n); for (let k = 0; k < n; k++) dst.d[dp + k] = tmp[k]; return undefined;
    }
    return name === 'lineSeparator' ? '\n' : NOSUP;
  });
  on('java/util/Arrays', (E, name, desc, self, a) => {
    const s = a[0]; if (!s || !s.A || a.some(isU)) return NOSUP;
    const copy = (from, to) => { if (to < from || to - from > 1 << 22) throw new Bail('array size'); return arr(s.t, Array.from({ length: to - from }, (_, k) => from + k < s.d.length ? s.d[from + k] : zero(s.t))); };
    switch (name) {
      case 'copyOf': return copy(0, a[1]); case 'copyOfRange': return copy(a[1], a[2]);
      case 'fill': if (a.length === 2) s.d.fill(a[1]); else s.d.fill(a[3], a[1], a[2]); return undefined;
      case 'equals': return bool(a[1] && s.d.length === a[1].d.length && s.d.every((v, i) => eq(v, a[1].d[i])));
      case 'hashCode': return s.d.some(v => typeof v !== 'number' && !str(v)) ? NOSUP : s.d.reduce((h, v) => (Math.imul(31, h) + (str(v) ? jhash(v) : v)) | 0, 1);
      case 'asList': return { LIB: 'java/util/ArrayList', list: s.d };
      case 'sort': if (a.length === 1 && s.d.every(v => typeof v !== 'object')) { s.d.sort((p, q) => p < q ? -1 : p > q ? 1 : 0); return undefined; }
    }
    return NOSUP;
  });
  LIB.array = (E, name, desc, self) => name === 'clone' ? Object.assign(arr(self.t, self.d.slice()), self.taint ? { taint: true } : null) : NOSUP;

  on('java/util/Base64', (E, name) => name.endsWith('Decoder') ? { LIB: 'java/util/Base64$Decoder' } : name.endsWith('Encoder') ? { LIB: 'java/util/Base64$Encoder' } : NOSUP);
  on('java/util/Base64$Decoder', (E, name, desc, self, a) => { known(a[0]); return name === 'decode' && a.length === 1 ? arr('B', b64decode(str(a[0]) ? a[0] : dec(a[0].d, 'ISO-8859-1'))) : NOSUP; });
  on('java/util/Base64$Encoder', (E, name, desc, self, a) => { known(a[0]); return name === 'encodeToString' ? b64encode(u8(a[0])) : name === 'encode' && a.length === 1 ? arr('B', enc(b64encode(u8(a[0])), 'ISO-8859-1')) : NOSUP; });
  on('java/nio/charset/Charset', (E, name, desc, self, a) => {
    known(a[0]);
    switch (name) {
      case 'forName': return { CHARSET: a[0] }; case 'defaultCharset': return { CHARSET: 'UTF-8' }; case 'name': case 'toString': return self.CHARSET;
      case 'encode': return { LIB: 'java/nio/ByteBuffer', buf: enc(jstr(a[0]), self.CHARSET), pos: 0 };
      case 'decode': return { LIB: 'java/nio/CharBuffer', CB: true, s: dec(a[0].buf, self.CHARSET) };
    }
    return NOSUP;
  });

  /* ---- threads, stack traces, exceptions ---- */
  on('java/lang/Thread', (E, name) => name === 'currentThread' ? { LIB: 'java/lang/Thread' } : name === 'getStackTrace' ? arr('Ljava/lang/StackTraceElement;', [{ STE: true, c: 'java.lang.Thread', m: 'getStackTrace' }].concat(E.trace())) : NOSUP);
  LIB.throwable = (E, name, desc, self, a) => {
    switch (name) {
      case '<init>': {
        const tr = E.trace(), own = self.OBJ && self.OBJ.replace(/\//g, '.'); while (own && tr.length && tr[0].m === '<init>' && tr[0].c === own) tr.shift();
        self.trace = tr; self.msg = a.find(str) || null; self.cause = a.find(x => x && (x.THROW || x.OBJ)) || null; return undefined;
      }
      case 'getStackTrace': return arr('Ljava/lang/StackTraceElement;', (self.trace || []).slice());
      case 'getMessage': case 'getLocalizedMessage': return self.msg || null; case 'getCause': return self.cause || null;
      case 'fillInStackTrace': return self; case 'initCause': self.cause = a[0]; return self; case 'printStackTrace': case 'addSuppressed': case 'setStackTrace': return undefined;
    }
    return NOSUP;
  };
  on('java/lang/Throwable', LIB.throwable);
  on('java/lang/StackTraceElement', (E, name, desc, self) => name === 'getClassName' ? self.c : name === 'getMethodName' ? self.m : NOSUP);
  on('java/lang/StackWalker', (E, name) => name === 'getInstance' ? { LIB: 'java/lang/StackWalker' } : name === 'getCallerClass' && E.frames[1] ? E.clsObj(E.frames[1].cls) : NOSUP);

  /* ---- reflection, limited to classes inside the archive ---- */
  const ptypes = a => a && a.A ? a.d.map(c => c && c.CLS ? c2d(c.CLS) : null) : [];
  function findMember(E, c, kind, name, types) {
    for (let n = c, g = 0; n && g < 30; g++) {
      const cf = E.provider(n); if (!cf) return null;
      const m = cf[kind].find(m => m.name === name && (kind === 'fields' || parseMethodDesc(m.desc).args.join() === types.join()));
      if (m) return { owner: n, name: m.name, desc: m.desc, access: m.access }; n = cf.superName;
    }
    return null;
  }
  on('java/lang/Class', (E, name, desc, self, a) => {
    if (name === 'forName') { known(a[0]); return E.clsObj(a[0].replace(/\./g, '/')); }
    const c = self && self.CLS, cf = c && E.provider(c), classes = l => arr('Ljava/lang/Class;', l.map(i => E.clsObj(i)));
    switch (name) {
      case 'getName': case 'getTypeName': return clsName(c); case 'toString': return jstr(self);
      case 'getSimpleName': return PRIM[c] || c.slice(Math.max(c.lastIndexOf('/'), c.lastIndexOf('$')) + 1);
      case 'getPackageName': return c.includes('/') ? c.slice(0, c.lastIndexOf('/')).replace(/\//g, '.') : '';
      case 'getClassLoader': case 'getProtectionDomain': case 'getModule': return unkObj(parseMethodDesc(desc).ret);
      case 'isArray': return bool(c[0] === '['); case 'isPrimitive': return bool(PRIM[c]); case 'isInterface': return cf ? bool(cf.access & 0x200) : unk('I'); case 'desiredAssertionStatus': return 0;
      case 'getComponentType': case 'componentType': return c[0] === '[' ? E.clsObj(d2c(c.slice(1))) : null;
      case 'getSuperclass': { const s = E.superOf(c); return s ? E.clsObj(s) : unk('Ljava/lang/Class;'); }
      case 'getInterfaces': return cf ? classes(cf.interfaces) : NOSUP; case 'getModifiers': return cf ? cf.access : NOSUP;
      case 'getDeclaredMethods': return cf ? arr('Ljava/lang/reflect/Method;', cf.methods.filter(m => m.name[0] !== '<').map(m => ({ METH: { owner: c, name: m.name, desc: m.desc, access: m.access } }))) : NOSUP;
      case 'getDeclaredFields': return cf ? arr('Ljava/lang/reflect/Field;', cf.fields.map(f => ({ FLD: { owner: c, name: f.name, desc: f.desc, access: f.access } }))) : NOSUP;
      case 'getDeclaredMethod': case 'getMethod': {
        known(...a); const types = ptypes(a[1]); if (types.includes(null)) return NOSUP;
        const m = findMember(E, c, 'methods', a[0], types); if (m) return { METH: m };
        if (E.libBase(c) === 'java/lang/Object') throw E.jthrow('java/lang/NoSuchMethodException');
        return { METH: { owner: c, name: a[0], desc: '(' + types.join('') + ')?', access: 0, guess: true } };
      }
      case 'getDeclaredField': case 'getField': {
        known(...a); const m = findMember(E, c, 'fields', a[0]); if (m) return { FLD: m };
        if (E.libBase(c) === 'java/lang/Object') throw E.jthrow('java/lang/NoSuchFieldException');
        return { FLD: { owner: c, name: a[0], desc: '?', access: 0, guess: true } };
      }
      case 'getResourceAsStream': {
        if (!str(a[0]) || !E.opts.resource) return NOSUP;
        const r = E.opts.resource(a[0][0] === '/' ? a[0].slice(1) : (c.includes('/') ? c.slice(0, c.lastIndexOf('/') + 1) : '') + a[0]);
        return r ? { LIB: 'java/io/InputStream', IS: true, d: r, p: 0 } : unk('Ljava/io/InputStream;');
      }
      case 'cast': return a[0]; case 'isInstance': return E.instOf(a[0], c);
      case 'isAssignableFrom': return a[0] && a[0].CLS && (cf || E.provider(a[0].CLS) || c === a[0].CLS) ? bool(E.isSub(a[0].CLS, c)) : unk('I');
    }
    return NOSUP;
  });
  on('java/lang/reflect/Method java/lang/reflect/Field', (E, name, desc, self, a) => {
    const m = self.METH || self.FLD, st = m.access & 8;
    switch (name) {
      case 'getName': return m.name; case 'setAccessible': return undefined; case 'trySetAccessible': return 1; case 'getDeclaringClass': return E.clsObj(m.owner);
    }
    if (m.guess) return NOSUP;
    switch (name) {
      case 'getModifiers': return m.access; case 'isSynthetic': return bool(m.access & 0x1000); case 'getType': return E.clsObj(d2c(m.desc));
      case 'getReturnType': return E.clsObj(d2c(parseMethodDesc(m.desc).ret)); case 'getParameterCount': return parseMethodDesc(m.desc).args.length;
      case 'getParameterTypes': return arr('Ljava/lang/Class;', parseMethodDesc(m.desc).args.map(d => E.clsObj(d2c(d))));
      case 'invoke': { const pd = parseMethodDesc(m.desc), v = (a[1] ? a[1].d : []).map((x, i) => pd.args[i].length === 1 ? unbox(x) : x); return box(E.call(st ? 184 : 182, m.owner, m.name, m.desc, st ? null : a[0], v), pd.ret); }
      case 'get': return st ? box(E.getStatic(m.owner, m.name, m.desc), m.desc) : NOSUP; case 'getInt': case 'getLong': return st ? E.getStatic(m.owner, m.name, m.desc) : NOSUP;
      case 'set': if (!st) return NOSUP; E.putStatic(m.owner, m.name, m.desc, m.desc.length === 1 ? unbox(a[1]) : a[1], 'reflect'); return undefined;
    }
    return NOSUP;
  });

  /* ---- java.lang.invoke ---- */
  const mt = v => { if (!v || !v.MT) throw new Bail('unknown method type'); return v.MT; };
  const cd = v => { if (!v || !v.CLS) throw new Bail('unknown class'); return c2d(v.CLS); };
  const items = v => v.d || v.list;
  const build = (args, ret) => '(' + args.join('') + ')' + ret;
  on('java/lang/invoke/MethodHandles', (E, name, desc, self, a) => {
    if (name === 'lookup') return { LOOKUP: E.frames[0] ? E.frames[0].cls : '?' }; if (name === 'publicLookup') return { LOOKUP: 'java/lang/Object' };
    known(...a); const h = a[0]; if (name === 'privateLookupIn') return { LOOKUP: h.CLS };
    if (name === 'constant') return { MH: true, k: 'const', v: unbox(a[1]), type: '()' + cd(h) };
    if (name === 'invoker' || name === 'exactInvoker') { const t = parseMethodDesc(mt(h)); return { MH: true, k: 'invoke', type: build(['Ljava/lang/invoke/MethodHandle;'].concat(t.args), t.ret) }; }
    if (!h || !h.MH) return NOSUP; const pd = parseMethodDesc(h.type);
    switch (name) {
      case 'insertArguments': { const vals = a[2].d.map((v, i) => pd.args[a[1] + i].length === 1 ? unbox(v) : v); return { MH: true, k: 'insert', t: h, pos: a[1], vals, type: build(pd.args.slice(0, a[1]).concat(pd.args.slice(a[1] + vals.length)), pd.ret) }; }
      case 'dropArguments': { const t = items(a[2]).map(cd); return { MH: true, k: 'drop', t: h, pos: a[1], n: t.length, type: build(pd.args.slice(0, a[1]).concat(t, pd.args.slice(a[1])), pd.ret) }; }
      case 'explicitCastArguments': return { MH: true, k: 'astype', t: h, type: mt(a[1]) };
      case 'permuteArguments': return { MH: true, k: 'permute', t: h, order: a[2].d.slice(), type: mt(a[1]) };
    }
    return NOSUP;
  });
  on('java/lang/invoke/MethodHandles$Lookup', (E, name, desc, self, a) => {
    if (name === 'lookupClass') return E.clsObj(self.LOOKUP); known(...a); const c = a[0] && a[0].CLS; if (name === 'in') return { LOOKUP: c };
    const real = m => { if (m.guess) throw new Bail('reflective lookup of a library member'); return m; };
    const itf = c && E.provider(c) && E.provider(c).access & 0x200;
    switch (name) {
      case 'findStatic': return E.direct(6, c, a[1], mt(a[2])); case 'findVirtual': return E.direct(itf ? 9 : 5, c, a[1], mt(a[2])); case 'findSpecial': return E.direct(7, c, a[1], mt(a[2])); case 'findConstructor': return E.direct(8, c, '<init>', mt(a[1]));
      case 'findGetter': return E.direct(1, c, a[1], cd(a[2])); case 'findStaticGetter': return E.direct(2, c, a[1], cd(a[2])); case 'findSetter': return E.direct(3, c, a[1], cd(a[2])); case 'findStaticSetter': return E.direct(4, c, a[1], cd(a[2]));
      case 'unreflect': { const m = real(a[0].METH); return E.direct(m.access & 8 ? 6 : 5, m.owner, m.name, m.desc); }
      case 'unreflectGetter': { const m = real(a[0].FLD); return E.direct(m.access & 8 ? 2 : 1, m.owner, m.name, m.desc); } case 'unreflectSetter': { const m = real(a[0].FLD); return E.direct(m.access & 8 ? 4 : 3, m.owner, m.name, m.desc); }
    }
    return NOSUP;
  });
  on('java/lang/invoke/MethodType', (E, name, desc, self, a) => {
    if (name === 'fromMethodDescriptorString') { known(a[0]); return { MT: a[0] }; }
    if (name === 'methodType') { known(...a); let args = []; for (const x of a.slice(1)) args = args.concat(x.MT ? parseMethodDesc(x.MT).args : items(x) ? items(x).map(cd) : [cd(x)]); return { MT: build(args, cd(a[0])) }; }
    if (name === 'genericMethodType') return { MT: build(new Array(a[0]).fill('Ljava/lang/Object;'), 'Ljava/lang/Object;') };
    if (!self || !self.MT) return NOSUP; const pd = parseMethodDesc(self.MT), S = (p, r) => ({ MT: build(p, r || pd.ret) });
    switch (name) {
      case 'toMethodDescriptorString': case 'descriptorString': return self.MT; case 'parameterCount': return pd.args.length; case 'parameterType': return E.clsObj(d2c(pd.args[a[0]])); case 'returnType': return E.clsObj(d2c(pd.ret));
      case 'parameterArray': return arr('Ljava/lang/Class;', pd.args.map(d => E.clsObj(d2c(d)))); case 'parameterList': return { LIB: 'java/util/ArrayList', list: pd.args.map(d => E.clsObj(d2c(d))) };
      case 'dropParameterTypes': return S(pd.args.slice(0, a[0]).concat(pd.args.slice(a[1]))); case 'insertParameterTypes': return S(pd.args.slice(0, a[0]).concat(items(a[1]).map(cd), pd.args.slice(a[0])));
      case 'appendParameterTypes': return S(pd.args.concat(items(a[0]).map(cd))); case 'changeReturnType': return S(pd.args, cd(a[0])); case 'changeParameterType': return S(pd.args.map((d, i) => i === a[0] ? cd(a[1]) : d));
      case 'generic': return S(pd.args.map(() => 'Ljava/lang/Object;'), 'Ljava/lang/Object;');
    }
    return NOSUP;
  });
  on('java/lang/invoke/MethodHandle', (E, name, desc, h, a) => {
    const pd = parseMethodDesc(h.type), M = (k, type, x) => Object.assign({ MH: true, k, t: h, type }, x);
    switch (name) {
      case 'type': return { MT: h.type }; case 'asType': return M('astype', mt(a[0])); case 'asFixedArity': case 'asVarargsCollector': return h;
      case 'asCollector': case 'asSpreader': {
        const n = a[a.length - 1], at = cd(a[a.length - 2]); known(n);
        return name === 'asCollector' ? M('collect', build(pd.args.slice(0, -1).concat(new Array(n).fill(at.slice(1))), pd.ret), { at }) : M('spread', build(pd.args.slice(0, pd.args.length - n).concat([at]), pd.ret));
      }
      case 'bindTo': return M('insert', build(pd.args.slice(1), pd.ret), { pos: 0, vals: [a[0]] });
      case 'invokeWithArguments': { const l = a[0] && items(a[0]); if (!l) throw new Bail('unknown arguments'); return box(E.invokeMH(h, l.map((v, i) => pd.args[i] && pd.args[i].length === 1 ? unbox(v) : v)), pd.ret); }
      case 'invoke': case 'invokeExact': { const c = parseMethodDesc(desc); return E.conv(E.invokeMH(h, a.map((x, i) => E.conv(x, c.args[i], pd.args[i]))), pd.ret, c.ret); }
    }
    return NOSUP;
  });
  LIB.callsite = (E, name, desc, self, a) => {
    switch (name) {
      case '<init>': if (a[0] && a[0].MH) { self.target = a[0]; self.type = a[0].type; } else self.type = mt(a[0]); return undefined;
      case 'setTarget': self.target = a[0]; return undefined; case 'type': return { MT: self.type }; case 'getTarget': return self.target || unkObj();
      case 'dynamicInvoker': return { MH: true, k: 'invoker', cs: self, type: self.type };
    }
    return NOSUP;
  };

  /* ---- collections ---- */
  on('java/util/HashMap', (E, name, desc, self, a) => {
    const m = self && self.map; if (!m) return NOSUP; if (name === '<init>') return undefined;
    if (isU(a[0])) { self.unk = true; return NOSUP; }
    const k = a.length ? key(a[0]) : null, has = m.has(k), old = has ? m.get(k)[1] : self.unk ? unk() : null;
    switch (name) {
      case 'get': return old; case 'getOrDefault': return has ? old : a[1]; case 'containsKey': return !has && self.unk ? unk('I') : bool(has);
      case 'put': m.set(k, [a[0], a[1]]); return old; case 'putIfAbsent': if (!has) m.set(k, [a[0], a[1]]); return old; case 'remove': m.delete(k); return old;
      case 'clear': m.clear(); self.unk = false; return undefined;
      case 'computeIfAbsent': { if (has) return old; const v = E.callLambda(a[1], [a[0]], '(Ljava/lang/Object;)Ljava/lang/Object;'); m.set(k, [a[0], v]); return v; }
    }
    if (self.unk) return NOSUP;
    switch (name) {
      case 'size': return m.size; case 'isEmpty': return bool(!m.size);
      case 'values': return { LIB: 'java/util/ArrayList', list: Array.from(m.values(), e => e[1]) }; case 'keySet': return { LIB: 'java/util/ArrayList', list: Array.from(m.values(), e => e[0]) };
    }
    return NOSUP;
  });
  on('java/util/ArrayList java/util/List', (E, name, desc, self, a) => {
    const l = self && self.list; if (!l) return name === 'of' ? { LIB: 'java/util/ArrayList', list: desc[1] === '[' ? a[0].d : a.slice() } : NOSUP;
    const at = i => { known(i); if (i < 0 || i >= l.length) throw E.jthrow('java/lang/IndexOutOfBoundsException'); return i; };
    switch (name) {
      case '<init>': if (a[0] && a[0].list) self.list = a[0].list.slice(); return undefined;
      case 'add': case 'addLast': case 'offer': if (a.length > 1) { l.splice(a[0], 0, a[1]); return undefined; } l.push(a[0]); return desc.endsWith('V') ? undefined : 1;
      case 'addFirst': l.unshift(a[0]); return undefined;
      case 'push': if (/Stack$/.test(self.LIB)) l.push(a[0]); else l.unshift(a[0]); return desc.endsWith('V') ? undefined : a[0];
      case 'pop': if (!l.length) throw E.jthrow(RT); return /Stack$/.test(self.LIB) ? l.pop() : l.shift(); case 'peek': return l.length ? (/Stack$/.test(self.LIB) ? l[l.length - 1] : l[0]) : null; case 'poll': case 'removeFirst': return l.length ? l.shift() : null;
      case 'get': case 'elementAt': return l[at(a[0])]; case 'set': { const o = l[at(a[0])]; l[a[0]] = a[1]; return o; } case 'size': return l.length; case 'isEmpty': return bool(!l.length); case 'clear': l.length = 0; return undefined;
      case 'contains': return bool(l.some(v => eq(v, a[0]))); case 'indexOf': return l.findIndex(v => eq(v, a[0]));
      case 'remove': if (desc[1] === 'I') return l.splice(at(a[0]), 1)[0]; if (!a.length) return l.shift(); { const i = l.findIndex(v => eq(v, a[0])); if (i >= 0) l.splice(i, 1); return bool(i >= 0); }
      case 'toArray': return arr(a[0] && a[0].A ? a[0].t : 'Ljava/lang/Object;', l.slice()); case 'iterator': return { LIB: 'java/util/Iterator', l, p: 0 }; case 'addAll': if (!a[0].list) return NOSUP; l.push(...a[0].list); return 1;
    }
    return NOSUP;
  });
  on('java/util/Iterator', (E, name, d, self) => name === 'hasNext' ? bool(self.p < self.l.length) : name === 'next' ? self.l[self.p++] : NOSUP);
  on('java/util/Collections', (E, name, d, s, a) => /^(unmodifiable|synchronized)/.test(name) ? a[0] : name === 'reverse' && a[0].list ? (a[0].list.reverse(), undefined) : NOSUP);
  on('java/util/Objects', (E, name, d, s, a) => { if (name === 'requireNonNull') return a[0]; if (a.some(isU)) return NOSUP; return name === 'equals' ? bool(eq(a[0], a[1])) : name === 'isNull' ? bool(a[0] === null) : name === 'nonNull' ? bool(a[0] !== null) : name === 'hashCode' ? (a[0] === null ? 0 : LIB['java/lang/Object'](E, 'hashCode', '', a[0], [])) : NOSUP; });
  on('java/util/concurrent/atomic/AtomicInteger java/util/concurrent/atomic/AtomicLong', (E, name, d, s, a) => {
    const J = s.LIB.endsWith('Long'), o = s.v, add = v => isU(o) || isU(v) ? unk(J ? 'J' : 'I') : J ? L(o + BigInt(v)) : (o + v) | 0;
    switch (name) {
      case '<init>': s.v = a.length ? a[0] : J ? 0n : 0; return undefined; case 'get': case 'intValue': case 'longValue': return o; case 'set': s.v = a[0]; return undefined; case 'getAndSet': s.v = a[0]; return o;
      case 'getAndIncrement': s.v = add(1); return o; case 'getAndDecrement': s.v = add(-1); return o; case 'getAndAdd': s.v = add(a[0]); return o; case 'incrementAndGet': return (s.v = add(1)); case 'decrementAndGet': return (s.v = add(-1)); case 'addAndGet': return (s.v = add(a[0]));
    }
    return NOSUP;
  });
  on('java/lang/ThreadLocal', (E, name, d, s, a) => {
    switch (name) { case '<init>': case 'remove': s.v = null; return undefined; case 'set': s.v = a[0]; return undefined; case 'get': return s.v; case 'withInitial': return { LIB: 'java/lang/ThreadLocal', v: E.callLambda(a[0], [], '()Ljava/lang/Object;') }; }
    return NOSUP;
  });

  /* ---- java.util.Random: the exact 48-bit generator, since obfuscators seed it with constants ---- */
  const M48 = (1n << 48n) - 1n;
  on('java/util/Random', (E, name, d, r, a) => {
    if (name === '<init>' || name === 'setSeed') { r.bad = !a.length || isU(a[0]); if (!r.bad) r.seed = (a[0] ^ 0x5DEECE66Dn) & M48; return undefined; }
    if (r.bad || a.some(isU)) return NOSUP;
    const next = n => { r.seed = (r.seed * 0x5DEECE66Dn + 11n) & M48; return Number(r.seed >> BigInt(48 - n)); };
    switch (name) {
      case 'nextInt': {
        if (!a.length) return next(32) | 0;
        const two = a.length > 1, lo = two ? a[0] : 0, n = two ? a[1] - lo : a[0], m = n - 1; if (n <= 0) throw E.jthrow(IAE);
        const draw = () => two ? next(32) >>> 1 : next(31);
        if ((n & m) === 0) return two ? lo + (next(32) & m) : Number((BigInt(n) * BigInt(next(31))) >> 31n);
        let u = draw(), b = u % n; while (((u - b + m) | 0) < 0) { u = draw(); b = u % n; } return lo + b;
      }
      case 'nextLong': { const hi = BigInt(next(32) | 0); return L((hi << 32n) + BigInt(next(32) | 0)); } case 'nextBoolean': return next(1);
      case 'nextFloat': return Math.fround(next(24) / (1 << 24)); case 'nextDouble': { const hi = next(26); return (hi * 134217728 + next(27)) / 9007199254740992; }
      case 'nextBytes': for (let i = 0, o = a[0].d; i < o.length;) for (let v = next(32) | 0, n = Math.min(o.length - i, 4); n-- > 0; v >>= 8) o[i++] = b8(v); return undefined;
    }
    return NOSUP;
  });

  on('java/math/BigInteger', (E, name, d, s, a) => {
    if (a.some(isU)) return NOSUP; const B = v => ({ LIB: 'java/math/BigInteger', BIG: v }), o = a[0] && a[0].BIG;
    if (name === '<init>') {
      if (str(a[0])) s.BIG = parseJ(E, a[0], a[1] || 10);
      else { const by = a.length > 1 ? a[1] : a[0]; let v = 0n; for (const b of u8(by)) v = (v << 8n) | BigInt(b); s.BIG = a.length > 1 ? BigInt(a[0]) * v : BigInt.asIntN(by.d.length * 8, v); }
      return undefined;
    }
    const x = s && s.BIG;
    switch (name) {
      case 'valueOf': return B(a[0]); case 'add': return B(x + o); case 'subtract': return B(x - o); case 'multiply': return B(x * o); case 'divide': return B(x / o); case 'mod': return B(((x % o) + o) % o); case 'remainder': return B(x % o);
      case 'xor': return B(x ^ o); case 'and': return B(x & o); case 'or': return B(x | o); case 'negate': return B(-x); case 'shiftLeft': return B(x << BigInt(a[0])); case 'shiftRight': return B(x >> BigInt(a[0]));
      case 'modPow': { const m = a[1].BIG; let r = 1n, b = ((x % m) + m) % m, e = o; if (e < 0n) return NOSUP; while (e > 0n) { if (e & 1n) r = r * b % m; b = b * b % m; e >>= 1n; } return B(r); }
      case 'intValue': return Number(BigInt.asIntN(32, x)); case 'longValue': return L(x); case 'toString': return x.toString(a[0] || 10); case 'equals': return bool(o === x); case 'compareTo': return x < o ? -1 : x > o ? 1 : 0; case 'signum': return x < 0n ? -1 : x > 0n ? 1 : 0;
      case 'toByteArray': { const u = []; let v = x; do { u.unshift(Number(BigInt.asIntN(8, v))); v >>= 8n; } while (!((v === 0n && u[0] >= 0) || (v === -1n && u[0] < 0))); return arr('B', u); }
    }
    return NOSUP;
  });

  /* ---- digests and ciphers ---- */
  const feed = (s, a) => { known(...a); if (typeof a[0] === 'number') s.buf.push(a[0]); else for (const b of a.length === 3 ? a[0].d.slice(a[1], a[1] + a[2]) : a[0].d) s.buf.push(b); };
  const drain = s => { const u = u8(arr('B', s.buf)); s.buf = []; return u; };
  on('java/security/MessageDigest', (E, name, d, s, a) => {
    switch (name) {
      case 'getInstance': known(a[0]); return { LIB: 'java/security/MessageDigest', alg: a[0], buf: [] }; case 'isEqual': known(...a); return bool(a[0].d.join() === a[1].d.join());
      case 'update': feed(s, a); return undefined; case 'reset': s.buf = []; return undefined;
      case 'digest': { if (a.length) feed(s, a); const r = UC.digest(s.alg, drain(s)); return r ? bytes(r) : NOSUP; }
    }
    return NOSUP;
  });
  on('javax/crypto/spec/SecretKeySpec javax/crypto/spec/IvParameterSpec javax/crypto/spec/DESKeySpec javax/crypto/spec/DESedeKeySpec javax/crypto/spec/GCMParameterSpec javax/crypto/spec/PBEKeySpec', (E, name, d, s, a) => {
    if (name !== '<init>') return s.key && /^(getEncoded|getIV|getKey)$/.test(name) ? bytes(s.key) : NOSUP; known(...a);
    if (s.LIB.endsWith('PBEKeySpec')) { s.pass = enc(chars(a[0].d)); s.salt = a[1] && u8(a[1]); s.iter = a[2]; s.len = a[3]; return undefined; }
    const off = s.LIB.endsWith('GCMParameterSpec') ? 1 : 0, p = a[off + 1]; let k = u8(a[off]);
    if (typeof p === 'number') k = typeof a[off + 2] === 'number' ? k.slice(p, p + a[off + 2]) : k.slice(p); if (s.LIB.endsWith('DESKeySpec')) k = k.slice(0, 8);
    s.key = k; return undefined;
  });
  on('javax/crypto/SecretKeyFactory', (E, name, d, s, a) => {
    known(a[0]); if (name === 'getInstance') return { LIB: 'javax/crypto/SecretKeyFactory', alg: a[0] }; if (name !== 'generateSecret') return NOSUP;
    const K = k => ({ LIB: 'javax/crypto/spec/SecretKeySpec', key: k }), p = a[0]; if (!p.pass) return K(p.key);
    const h = /HmacSHA(\d+)/i.exec(s.alg); if (!h || !p.salt || !p.iter) return NOSUP; if (p.iter * (h[1] > 256 ? 8 : 1) > 70000) throw new Bail('key derivation too slow to emulate');
    return K(UC.pbkdf2('SHA' + h[1], u8(arr('B', p.pass)), p.salt, p.iter, (p.len || 160) / 8));
  });
  on('javax/crypto/Mac', (E, name, d, s, a) => {
    switch (name) { case 'getInstance': known(a[0]); return { LIB: 'javax/crypto/Mac', alg: a[0].replace(/^Hmac/i, ''), buf: [] }; case 'init': known(a[0]); s.key = a[0].key; return undefined; case 'update': feed(s, a); return undefined; case 'doFinal': { if (a.length) feed(s, a); if (!s.key) return NOSUP; const r = UC.hmac(s.alg, s.key, drain(s)); return r ? bytes(r) : NOSUP; } }
    return NOSUP;
  });
  on('javax/crypto/Cipher', (E, name, d, s, a) => {
    switch (name) {
      case 'getInstance': known(a[0]); return { LIB: 'javax/crypto/Cipher', tr: a[0], buf: [] };
      case 'init': known(a[0], a[1], a[2]); if (!a[1] || !a[1].key) throw new Bail('unknown key'); s.mode = a[0]; s.key = a[1].key; s.iv = (a[2] && a[2].key) || null; s.buf = []; return undefined;
      case 'update': if (a.length === 2) return NOSUP; feed(s, a); return arr('B', []);
      case 'doFinal': { if (a.length === 2) return NOSUP; if (a.length) feed(s, a); if (!s.key) return NOSUP; const r = UC.cipher(s.tr, s.key, s.iv, drain(s), s.mode === 2); if (!r) throw E.jthrow('javax/crypto/BadPaddingException'); return bytes(r); }
    }
    return NOSUP;
  });
  on('java/util/zip/CRC32', (E, name, d, s, a) => { if (name === '<init>' || name === 'reset') { s.buf = []; return undefined; } if (name === 'update') { feed(s, a); return undefined; } return name === 'getValue' ? BigInt(UC.crc32(u8(arr('B', s.buf)))) : NOSUP; });

  /* ---- buffers and streams ---- */
  on('java/nio/ByteBuffer', (E, name, d, s, a) => {
    known(...a); const N = buf => ({ LIB: 'java/nio/ByteBuffer', buf, pos: 0 }); if (name === 'wrap') return N(a[0].d); if (name === 'allocate' || name === 'allocateDirect') return N(new Array(a[0]).fill(0));
    const G = /^get(Int|Long|Short|Char|Float|Double)?$/.exec(name), P = /^put(Int|Long|Short|Char|Float|Double)?$/.exec(name);
    const T = { Int: ['Int32', 4], Long: ['BigInt64', 8], Short: ['Int16', 2], Char: ['Uint16', 2], Float: ['Float32', 4], Double: ['Float64', 8] }, [ty, n] = T[(G || P || [])[1]] || ['Int8', 1];
    const bulk = a[0] && a[0].A;
    if (G && bulk) { const c = a.length > 1 ? a[2] : a[0].d.length, o = a[1] || 0; for (let i = 0; i < c; i++) a[0].d[o + i] = b8(s.buf[s.pos++]); return s; }
    if (P && bulk) { for (const v of a.length > 1 ? a[0].d.slice(a[1], a[1] + a[2]) : a[0].d) s.buf[s.pos++] = v; return s; }
    if (G || P) {
      const abs = a.length > (P ? 1 : 0), p = abs ? a[0] : s.pos; if (p + n > s.buf.length) throw new Bail('buffer underflow'); if (!abs) s.pos += n;
      const v = new DataView(new ArrayBuffer(n)); if (G) { for (let i = 0; i < n; i++) v.setInt8(i, s.buf[p + i]); return v['get' + ty](0, !!s.le); }
      v['set' + ty](0, a[abs ? 1 : 0], !!s.le); for (let i = 0; i < n; i++) s.buf[p + i] = v.getInt8(i); return s;
    }
    switch (name) {
      case 'array': return arr('B', s.buf); case 'flip': case 'rewind': case 'clear': s.pos = 0; return s; case 'position': if (a.length) { s.pos = a[0]; return s; } return s.pos;
      case 'remaining': return s.buf.length - s.pos; case 'hasRemaining': return bool(s.pos < s.buf.length); case 'limit': case 'capacity': return a.length ? NOSUP : s.buf.length;
      case 'order': if (a.length && a[0].ORDER) { s.le = a[0].ORDER === 'L'; return s; } return NOSUP;
      case 'asCharBuffer': { const o = []; for (let i = s.pos; i + 1 < s.buf.length; i += 2) o.push(s.le ? ((s.buf[i + 1] & 255) << 8) | (s.buf[i] & 255) : ((s.buf[i] & 255) << 8) | (s.buf[i + 1] & 255)); return { LIB: 'java/nio/CharBuffer', CB: true, s: chars(o) }; }
    }
    return NOSUP;
  });
  on('java/nio/CharBuffer', (E, name, d, s, a) => { known(...a); return name === 'wrap' ? { LIB: 'java/nio/CharBuffer', CB: true, s: a[0].A ? chars(a[0].d) : jstr(a[0]) } : name === 'toString' ? s.s : name === 'length' || name === 'remaining' ? s.s.length : name === 'charAt' || (name === 'get' && a.length === 1 && typeof a[0] === 'number') ? s.s.charCodeAt(a[0]) : NOSUP; });
  on('java/io/ByteArrayOutputStream', (E, name, d, s, a) => {
    if (name === '<init>') { s.o = []; return undefined; } if (a.some(isU)) { s.bad = true; return undefined; } if (s.bad) return NOSUP;
    switch (name) {
      case 'write': case 'writeBytes': if (typeof a[0] === 'number') s.o.push(b8(a[0])); else for (const v of a.length === 3 ? a[0].d.slice(a[1], a[1] + a[2]) : a[0].d) s.o.push(v); return undefined;
      case 'toByteArray': return arr('B', s.o.slice()); case 'toString': return dec(s.o, a[0] && (a[0].CHARSET || a[0])); case 'size': return s.o.length; case 'close': case 'flush': return undefined; case 'reset': s.o = []; return undefined;
    }
    return NOSUP;
  });
  LIB.stream = (E, name, d, s, a) => {
    const inflate = u => { try { return UC.inflate(u); } catch (e) { throw new Bail(e.message); } };
    if (name === '<init>') {
      const x = a[0]; if (isU(x) || !x || (!x.A && !x.IS)) { s.U = true; s.nn = true; s.d = 'L' + s.LIB + ';'; return undefined; }
      if (x.A) { s.d = a.length === 3 ? u8(x).slice(a[1], a[1] + a[2]) : u8(x); s.p = 0; }
      else if (/GZIP|Inflater/.test(s.LIB)) { let q = x; while (q.src) q = q.src; s.d = inflate(q.d.subarray(q.p)); s.p = 0; } else s.src = x;
      s.cs = a[1] && a[1].CHARSET ? a[1].CHARSET : str(a[1]) ? a[1] : x.cs; s.IS = true; return undefined;
    }
    let q = s; while (q.src) q = q.src; const D = q.d; if (!D) return NOSUP; if (name === 'close') return undefined; known(...a);
    const take = n => { if (q.p + n > D.length) throw E.jthrow('java/io/EOFException'); const v = new DataView(D.buffer, D.byteOffset + q.p, n); q.p += n; return v; };
    switch (name) {
      case 'read': { if (s.LIB.endsWith('Reader')) return NOSUP; if (!a.length) return q.p < D.length ? D[q.p++] : -1; const o = a[1] || 0, want = a.length > 1 ? a[2] : a[0].d.length, n = Math.min(want, D.length - q.p); if (n <= 0) return want ? -1 : 0; for (let i = 0; i < n; i++) a[0].d[o + i] = b8(D[q.p++]); return n; }
      case 'readFully': { const o = a[1] || 0, n = a.length > 1 ? a[2] : a[0].d.length, v = take(n); for (let i = 0; i < n; i++) a[0].d[o + i] = v.getInt8(i); return undefined; }
      case 'readNBytes': { if (a.length > 1) return NOSUP; const r = D.slice(q.p, q.p + a[0]); q.p += r.length; return bytes(r); } case 'readAllBytes': { const r = D.slice(q.p); q.p = D.length; return bytes(r); }
      case 'available': return D.length - q.p; case 'skip': { const n = Math.min(Number(a[0]), D.length - q.p); q.p += n; return BigInt(n); } case 'skipBytes': { const n = Math.min(a[0], D.length - q.p); q.p += n; return n; }
      case 'readInt': return take(4).getInt32(0); case 'readLong': return take(8).getBigInt64(0); case 'readShort': return take(2).getInt16(0); case 'readUnsignedShort': case 'readChar': return take(2).getUint16(0); case 'readByte': return take(1).getInt8(0); case 'readUnsignedByte': return take(1).getUint8(0); case 'readBoolean': return bool(take(1).getUint8(0)); case 'readDouble': return take(8).getFloat64(0); case 'readFloat': return take(4).getFloat32(0);
      case 'readUTF': { const n = take(2).getUint16(0), o = q.p; take(n); return root.UClass.mutf8(D, o, n); }
      case 'readLine': { if (q.p >= D.length) return null; let e = q.p; while (e < D.length && D[e] !== 10) e++; const l = dec(D.subarray(q.p, e), s.cs); q.p = e + 1; return l.replace(/\r$/, ''); }
    }
    return NOSUP;
  };
  on('java/util/zip/Inflater', (E, name, d, s, a) => {
    known(...a);
    switch (name) { case '<init>': s.p = 0; return undefined; case 'setInput': try { s.o = UC.inflate(a.length === 3 ? u8(a[0]).slice(a[1], a[1] + a[2]) : u8(a[0])); } catch (e) { throw new Bail(e.message); } return undefined; case 'inflate': { if (!s.o || a.length > 1) return NOSUP; const n = Math.min(a[0].d.length, s.o.length - s.p); for (let i = 0; i < n; i++) a[0].d[i] = b8(s.o[s.p++]); return n; } case 'finished': return s.o ? bool(s.p >= s.o.length) : NOSUP; case 'end': return undefined; }
    return NOSUP;
  });

  /* ---- allocation ---- */
  const plain = new Set(('java/util/Random java/util/concurrent/atomic/AtomicInteger java/util/concurrent/atomic/AtomicLong java/math/BigInteger java/lang/ThreadLocal java/util/zip/CRC32 java/util/zip/Inflater java/io/ByteArrayOutputStream ' +
    'javax/crypto/spec/SecretKeySpec javax/crypto/spec/IvParameterSpec javax/crypto/spec/DESKeySpec javax/crypto/spec/DESedeKeySpec javax/crypto/spec/PBEKeySpec javax/crypto/spec/GCMParameterSpec').split(' '));
  const streams = new Set('java/io/InputStream java/io/ByteArrayInputStream java/io/DataInputStream java/io/BufferedInputStream java/util/zip/GZIPInputStream java/util/zip/InflaterInputStream java/io/InputStreamReader java/io/BufferedReader'.split(' '));
  const maps = new Set('java/util/HashMap java/util/LinkedHashMap java/util/concurrent/ConcurrentHashMap java/util/Hashtable java/util/WeakHashMap java/util/TreeMap java/util/IdentityHashMap'.split(' '));
  const lists = new Set('java/util/ArrayList java/util/LinkedList java/util/Vector java/util/ArrayDeque java/util/Stack java/util/concurrent/CopyOnWriteArrayList'.split(' '));
  function alloc(E, cls) {
    if (cls === 'java/lang/StringBuilder' || cls === 'java/lang/StringBuffer') return { SB: true, s: '' };
    if (cls === 'java/lang/String') return { NEWSTR: true };
    if (cls === 'java/lang/Object') return { OBJ: cls, f: {} };
    if (plain.has(cls) || streams.has(cls)) return { LIB: cls };
    if (maps.has(cls)) return { LIB: cls, map: new Map() };
    if (lists.has(cls)) return { LIB: cls, list: [] };
    if (/^java\/lang\/invoke\/(Mutable|Constant|Volatile)CallSite$/.test(cls)) return { CS: cls, target: null };
    if (BOXC[cls]) return { BOX: true, t: BOXC[cls], v: 0 };
    if (THROWISH.test(cls)) return { THROW: cls, trace: E.trace() };
    return unkObj('L' + cls + ';');
  }
  function staticField(E, owner, name, desc) {
    if (owner === 'java/nio/charset/StandardCharsets') return { CHARSET: { UTF_8: 'UTF-8', UTF_16: 'UTF-16', UTF_16BE: 'UTF-16BE', UTF_16LE: 'UTF-16LE', US_ASCII: 'US-ASCII', ISO_8859_1: 'ISO-8859-1' }[name] };
    if (owner === 'java/nio/ByteOrder') return { ORDER: name[0] }; // BIG_ENDIAN / LITTLE_ENDIAN
    if (name === 'TYPE' && (BOXC[owner] || owner === 'java/lang/Void')) return E.clsObj(BOXC[owner] || 'V');
    if (owner === 'java/lang/Boolean') return box(bool(name === 'TRUE'), 'Z');
    if (owner === 'java/math/BigInteger') { const v = { ZERO: 0n, ONE: 1n, TWO: 2n, TEN: 10n }[name]; if (v !== undefined) return { LIB: owner, BIG: v }; }
    return unkObj(desc);
  }
  /** Pick the handler for a call on `self` (typed `t`) or on a static owner. */
  function handler(self, t, owner) {
    if (!self) return LIB[owner];
    if (str(self)) return LIB['java/lang/String'];
    if (self.A) return LIB.array; if (self.map) return LIB['java/util/HashMap']; if (self.list) return LIB['java/util/ArrayList']; if (self.CS) return LIB.callsite;
    if (self.IS || streams.has(self.LIB)) return LIB.stream; if (self.CHARSET) return LIB['java/nio/charset/Charset'];
    if (self.NEWSTR) return LIB['java/lang/String'];
    if (self.THROW || (self.OBJ && THROWISH.test(owner))) return LIB.throwable;
    return LIB[t] || null;
  }

  root.UJlib = { Bail, L, unk, unkObj, isU, NOSUP, b8, arr, jstr, fmtPrim, zero, box, unbox, d2c, c2d, jhash, toInt, SUPER, THROWISH, BOXC, BOXD, alloc, staticField, handler, objectHandler: LIB['java/lang/Object'] };
})(typeof self !== 'undefined' ? self : this);
