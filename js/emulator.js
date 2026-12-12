/* Unjar — sandboxed bytecode emulator for string decryption.
 *
 * Obfuscators (Allatori, ZKM, Stringer-style, Skidfuscator-like XOR, custom
 * "char ^ key" decryptors) hide strings behind static methods or decrypt
 * them all inside <clinit> into a static String[] table. This emulator runs
 * those methods on a whitelist of pure operations (arithmetic, arrays,
 * String/StringBuilder/Base64/charset ops, stack-trace keys). It never touches
 * the network, the filesystem, reflection or threads: anything outside the
 * whitelist aborts the evaluation. The mod's code is never executed for real. */
(function (root) {
  'use strict';
  const { disassemble, parseMethodDesc } = root.UClass;

  class Bail extends Error { constructor(m) { super(m); this.bail = true; } }
  const TOP = { top: true };
  const isWideD = d => d === 'J' || d === 'D';
  const i32 = v => v | 0;
  const L = v => BigInt.asIntN(64, v);
  const te = new TextEncoder();

  function enc(str, cs) {
    cs = (cs || 'UTF-8').toUpperCase().replace('_', '-');
    if (cs === 'UTF-8' || cs === 'UTF8') return Array.from(te.encode(str), b => (b << 24) >> 24);
    if (cs === 'UTF-16BE' || cs === 'UTF-16') { const o = cs === 'UTF-16' ? [-2, -1] : []; for (const c of str) { const u = c.charCodeAt(0); o.push(((u >> 8) << 24) >> 24, ((u & 255) << 24) >> 24); } return o; }
    if (cs === 'UTF-16LE') { const o = []; for (let i = 0; i < str.length; i++) { const u = str.charCodeAt(i); o.push(((u & 255) << 24) >> 24, ((u >> 8) << 24) >> 24); } return o; }
    // ISO-8859-1 / US-ASCII / default
    const o = []; for (let i = 0; i < str.length; i++) { const u = str.charCodeAt(i); o.push(u > 255 ? 63 : ((u << 24) >> 24)); } return o;
  }
  function dec(bytes, cs, off, len) {
    off = off || 0; len = len == null ? bytes.length - off : len;
    const u = new Uint8Array(len); for (let i = 0; i < len; i++) u[i] = bytes[off + i] & 255;
    cs = (cs || 'UTF-8').toUpperCase().replace('_', '-');
    try {
      if (cs === 'ISO-8859-1' || cs === 'US-ASCII' || cs === 'LATIN1') return String.fromCharCode.apply(null, u);
      return new TextDecoder(cs === 'UTF8' ? 'utf-8' : cs.toLowerCase()).decode(u);
    } catch (e) { return new TextDecoder().decode(u); }
  }
  function jhash(s) { let h = 0; for (let i = 0; i < s.length; i++) h = (Math.imul(31, h) + s.charCodeAt(i)) | 0; return h; }
  function b64decode(s) {
    s = String(s).replace(/[\s]/g, '').replace(/-/g, '+').replace(/_/g, '/');
    while (s.length % 4) s += '=';
    let bin; try { bin = atob(s); } catch (e) { throw new Bail('bad base64'); }
    const o = new Array(bin.length); for (let i = 0; i < bin.length; i++) o[i] = (bin.charCodeAt(i) << 24) >> 24; return o;
  }
  function b64encode(arr) { let s = ''; for (const b of arr) s += String.fromCharCode(b & 255); return btoa(s); }
  function arr(t, d) { return { A: true, t, d }; }
  function jstr(v) {
    if (v === null || v === undefined) return 'null';
    if (typeof v === 'string') return v;
    if (typeof v === 'bigint') return v.toString();
    if (typeof v === 'number') return String(v);
    if (v.SB) return v.s;
    if (v.CHR) return String.fromCharCode(v.v);
    if (v.BOX) return v.t === 'C' ? String.fromCharCode(v.v) : v.t === 'Z' ? (v.v ? 'true' : 'false') : String(v.v);
    throw new Bail('toString of unsupported object');
  }

  class Emulator {
    constructor(provider, opts) {
      this.provider = provider; // name -> parsed classfile or null
      this.opts = Object.assign({ stepLimit: 250000, totalBudget: 40000000, maxDepth: 40 }, opts || {});
      this.statics = new Map(); // cls -> {state, fields}
      this.cache = new Map();
      this.code = new Map();
      this.spent = 0;
      this.frames = [];
      this.stats = { calls: 0, ok: 0, failed: 0, clinits: 0 };
    }

    methodOf(cls, name, desc) {
      let c = this.provider(cls); let guard = 0;
      while (c && guard++ < 20) {
        const m = c.methods.find(m => m.name === name && m.desc === desc);
        if (m) return { cf: c, m };
        c = c.superName ? this.provider(c.superName) : null;
      }
      return null;
    }
    prepared(cf, m) {
      const key = cf.name + '.' + m.name + m.desc;
      let p = this.code.get(key);
      if (!p) {
        if (!m.code) throw new Bail('no code');
        const ins = disassemble(m.code.code); const idx = new Map(); ins.forEach((x, i) => idx.set(x.pc, i));
        p = { ins, idx, exc: m.code.exc }; this.code.set(key, p);
      }
      return p;
    }

    /** Public: evaluate a static method with constant args. */
    evalStatic(owner, name, desc, args, caller) {
      const key = owner + '.' + name + desc + '|' + JSON.stringify(args, (k, v) => typeof v === 'bigint' ? v.toString() + 'n' : v) + '|' + (caller ? caller.cls + '.' + caller.method : '');
      if (this.cache.has(key)) return this.cache.get(key);
      this.stats.calls++;
      let res;
      if (this.spent > this.opts.totalBudget) res = { ok: false, reason: 'emulation budget exhausted' };
      else {
        try {
          const t = this.methodOf(owner, name, desc);
          if (!t) throw new Bail('method not found in archive');
          this.frames = caller ? [{ cls: caller.cls, m: caller.method }] : [];
          this.steps = 0;
          const v = this.invoke(t.cf, t.m, args.map(a => this.fromConst(a)), null);
          res = { ok: true, value: this.toConst(v) };
          this.stats.ok++;
        } catch (e) { res = { ok: false, reason: e.bail ? e.message : 'error: ' + e.message }; this.stats.failed++; }
      }
      this.cache.set(key, res);
      return res;
    }
    /** Public: run <clinit> and return the static field values that are constant-like. */
    staticsOf(cls) {
      try { this.steps = 0; this.frames = []; this.initClass(cls); } catch (e) { /* recorded in state */ }
      const s = this.statics.get(cls);
      if (!s || s.state !== 'done') return null;
      const out = {};
      for (const [k, v] of Object.entries(s.fields)) { const c = this.toConst(v, true); if (c !== undefined) out[k] = c; }
      return out;
    }

    fromConst(a) {
      if (a && typeof a === 'object' && a.arr) return arr(a.t, a.d.slice());
      return a;
    }
    toConst(v, lenient) {
      if (v === null || typeof v === 'string' || typeof v === 'number' || typeof v === 'bigint' || typeof v === 'boolean') return v;
      if (v === undefined) return undefined;
      if (v.A) {
        if (v.d.length > 100000) return undefined;
        const d = v.d.map(x => this.toConst(x, true));
        return { arr: true, t: v.t, d };
      }
      if (v.SB) return v.s;
      if (lenient) return undefined;
      throw new Bail('non-constant result');
    }

    initClass(cls) {
      let s = this.statics.get(cls);
      if (s) return s;
      const cf = this.provider(cls);
      if (!cf) throw new Bail('class ' + cls + ' not in archive');
      s = { state: 'running', fields: {} };
      this.statics.set(cls, s);
      for (const f of cf.fields) if (f.access & 8) {
        let v = f.desc === 'J' ? 0n : (f.desc.length === 1 ? 0 : null);
        if (f.attrs.ConstantValue) { const c = cf.cp[f.attrs.ConstantValue]; if (c) v = c.tag === 8 ? c.v : c.v; }
        s.fields[f.name] = v;
      }
      const clinit = cf.methods.find(m => m.name === '<clinit>');
      if (clinit && clinit.code) {
        this.stats.clinits++;
        try { this.invoke(cf, clinit, [], null); s.state = 'done'; }
        catch (e) { s.state = 'failed'; s.reason = e.message; }
      } else s.state = 'done';
      return s;
    }

    invoke(cf, m, args, self) {
      if (this.frames.length > this.opts.maxDepth) throw new Bail('recursion too deep');
      if (m.access & 0x100) throw new Bail('native method');
      const p = this.prepared(cf, m);
      const locals = new Array(m.code.maxLocals + 2).fill(undefined);
      let li = 0;
      if (!(m.access & 8)) locals[li++] = self;
      const pd = parseMethodDesc(m.desc);
      pd.args.forEach((d, i) => { locals[li] = args[i]; li += isWideD(d) ? 2 : 1; });
      this.frames.unshift({ cls: cf.name, m: m.name });
      try { return this.run(cf, p, locals); }
      finally { this.frames.shift(); }
    }

    run(cf, p, locals) {
      const { ins, idx } = p; const cp = cf.cp;
      const st = [];
      const push = v => st.push(v), pop = () => { if (!st.length) throw new Bail('stack underflow'); return st.pop(); };
      const pushW = v => { st.push(v); st.push(TOP); }, popW = () => { pop(); return pop(); };
      const limit = this.opts.stepLimit;
      let i = 0;
      const jump = t => { const k = idx.get(t); if (k === undefined) throw new Bail('bad jump'); i = k; };
      for (;;) {
        if (++this.steps > limit) throw new Bail('step limit');
        this.spent++;
        const x = ins[i]; if (!x) throw new Bail('fell off code');
        i++;
        const op = x.op;
        switch (op) {
          case 0: break;
          case 1: push(null); break;
          case 2: case 3: case 4: case 5: case 6: case 7: case 8: push(op - 3); break;
          case 9: case 10: pushW(BigInt(op - 9)); break;
          case 11: case 12: case 13: push(op - 11); break;
          case 14: case 15: pushW(op - 14); break;
          case 16: case 17: push(x.val); break;
          case 18: case 19: case 20: {
            const c = cp[x.cpi]; if (!c) throw new Bail('bad cp');
            if (c.tag === 8) push(c.v); else if (c.tag === 3 || c.tag === 4) push(c.v);
            else if (c.tag === 5 || c.tag === 6) pushW(c.v);
            else if (c.tag === 7) push({ CLS: c.name }); else throw new Bail('ldc of unsupported constant');
            break;
          }
          case 21: case 23: case 25: push(locals[x.idx]); break;
          case 22: case 24: pushW(locals[x.idx]); break;
          case 26: case 27: case 28: case 29: case 34: case 35: case 36: case 37: case 42: case 43: case 44: case 45: push(locals[x.idx]); break;
          case 30: case 31: case 32: case 33: case 38: case 39: case 40: case 41: pushW(locals[x.idx]); break;
          case 46: case 48: case 50: case 51: case 52: case 53: { const ix = pop(), a = pop(); push(this.aget(a, ix)); break; }
          case 47: case 49: { const ix = pop(), a = pop(); pushW(this.aget(a, ix)); break; }
          case 54: case 56: case 58: locals[x.idx] = pop(); break;
          case 55: case 57: locals[x.idx] = popW(); break;
          case 59: case 60: case 61: case 62: case 67: case 68: case 69: case 70: case 75: case 76: case 77: case 78: locals[x.idx] = pop(); break;
          case 63: case 64: case 65: case 66: case 71: case 72: case 73: case 74: locals[x.idx] = popW(); break;
          case 79: case 81: case 83: case 84: case 85: case 86: {
            const v = pop(), ix = pop(), a = pop();
            let w = v;
            if (op === 84) w = (v << 24) >> 24; else if (op === 85) w = v & 0xffff; else if (op === 86) w = (v << 16) >> 16; else if (op === 79) w = v | 0; else if (op === 81) w = Math.fround(v);
            this.aset(a, ix, w); break;
          }
          case 80: case 82: { const v = popW(), ix = pop(), a = pop(); this.aset(a, ix, v); break; }
          case 87: pop(); break;
          case 88: pop(); pop(); break;
          case 89: { const v = pop(); push(v); push(v); break; }
          case 90: { const a = pop(), b = pop(); push(a); push(b); push(a); break; }
          case 91: { const a = pop(), b = pop(), c = pop(); push(a); push(c); push(b); push(a); break; }
          case 92: { const a = pop(), b = pop(); push(b); push(a); push(b); push(a); break; }
          case 93: { const a = pop(), b = pop(), c = pop(); push(b); push(a); push(c); push(b); push(a); break; }
          case 94: { const a = pop(), b = pop(), c = pop(), d = pop(); push(b); push(a); push(d); push(c); push(b); push(a); break; }
          case 95: { const a = pop(), b = pop(); push(a); push(b); break; }
          // int arithmetic
          case 96: { const b = pop(), a = pop(); push((a + b) | 0); break; }
          case 100: { const b = pop(), a = pop(); push((a - b) | 0); break; }
          case 104: { const b = pop(), a = pop(); push(Math.imul(a, b)); break; }
          case 108: { const b = pop(), a = pop(); if (b === 0) throw new Bail('div by zero'); push((a / b) | 0); break; }
          case 112: { const b = pop(), a = pop(); if (b === 0) throw new Bail('div by zero'); push((a % b) | 0); break; }
          case 116: push((-pop()) | 0); break;
          case 120: { const b = pop(), a = pop(); push(a << (b & 31)); break; }
          case 122: { const b = pop(), a = pop(); push(a >> (b & 31)); break; }
          case 124: { const b = pop(), a = pop(); push((a >>> (b & 31)) | 0); break; }
          case 126: { const b = pop(), a = pop(); push(a & b); break; }
          case 128: { const b = pop(), a = pop(); push(a | b); break; }
          case 130: { const b = pop(), a = pop(); push(a ^ b); break; }
          // long arithmetic
          case 97: { const b = popW(), a = popW(); pushW(L(a + b)); break; }
          case 101: { const b = popW(), a = popW(); pushW(L(a - b)); break; }
          case 105: { const b = popW(), a = popW(); pushW(L(a * b)); break; }
          case 109: { const b = popW(), a = popW(); if (b === 0n) throw new Bail('div by zero'); pushW(L(a / b)); break; }
          case 113: { const b = popW(), a = popW(); if (b === 0n) throw new Bail('div by zero'); pushW(L(a % b)); break; }
          case 117: pushW(L(-popW())); break;
          case 121: { const b = pop(), a = popW(); pushW(L(a << BigInt(b & 63))); break; }
          case 123: { const b = pop(), a = popW(); pushW(L(a >> BigInt(b & 63))); break; }
          case 125: { const b = pop(), a = popW(); pushW(L(BigInt.asUintN(64, a) >> BigInt(b & 63))); break; }
          case 127: { const b = popW(), a = popW(); pushW(L(a & b)); break; }
          case 129: { const b = popW(), a = popW(); pushW(L(a | b)); break; }
          case 131: { const b = popW(), a = popW(); pushW(L(a ^ b)); break; }
          // float/double
          case 98: { const b = pop(), a = pop(); push(Math.fround(a + b)); break; }
          case 99: { const b = popW(), a = popW(); pushW(a + b); break; }
          case 102: { const b = pop(), a = pop(); push(Math.fround(a - b)); break; }
          case 103: { const b = popW(), a = popW(); pushW(a - b); break; }
          case 106: { const b = pop(), a = pop(); push(Math.fround(a * b)); break; }
          case 107: { const b = popW(), a = popW(); pushW(a * b); break; }
          case 110: { const b = pop(), a = pop(); push(Math.fround(a / b)); break; }
          case 111: { const b = popW(), a = popW(); pushW(a / b); break; }
          case 114: { const b = pop(), a = pop(); push(Math.fround(a % b)); break; }
          case 115: { const b = popW(), a = popW(); pushW(a % b); break; }
          case 118: push(-pop()); break;
          case 119: pushW(-popW()); break;
          case 132: locals[x.idx] = (locals[x.idx] + x.inc) | 0; break;
          case 133: pushW(BigInt(pop())); break;
          case 134: push(Math.fround(pop())); break;
          case 135: pushW(pop()); break;
          case 136: push(Number(BigInt.asIntN(32, popW()))); break;
          case 137: push(Math.fround(Number(popW()))); break;
          case 138: pushW(Number(popW())); break;
          case 139: case 142: { const v = op === 139 ? pop() : popW(); push(Number.isNaN(v) ? 0 : v >= 2147483647 ? 2147483647 : v <= -2147483648 ? -2147483648 : Math.trunc(v)); break; }
          case 140: case 143: { const v = op === 140 ? pop() : popW(); pushW(Number.isNaN(v) ? 0n : L(BigInt(Math.trunc(Math.max(Math.min(v, 9.2e18), -9.2e18))))); break; }
          case 141: pushW(pop()); break;
          case 144: push(Math.fround(popW())); break;
          case 145: push((pop() << 24) >> 24); break;
          case 146: push(pop() & 0xffff); break;
          case 147: push((pop() << 16) >> 16); break;
          case 148: { const b = popW(), a = popW(); push(a < b ? -1 : a > b ? 1 : 0); break; }
          case 149: case 150: { const b = pop(), a = pop(); push(Number.isNaN(a) || Number.isNaN(b) ? (op === 149 ? -1 : 1) : a < b ? -1 : a > b ? 1 : 0); break; }
          case 151: case 152: { const b = popW(), a = popW(); push(Number.isNaN(a) || Number.isNaN(b) ? (op === 151 ? -1 : 1) : a < b ? -1 : a > b ? 1 : 0); break; }
          case 153: if (pop() === 0) jump(x.target); break;
          case 154: if (pop() !== 0) jump(x.target); break;
          case 155: if (pop() < 0) jump(x.target); break;
          case 156: if (pop() >= 0) jump(x.target); break;
          case 157: if (pop() > 0) jump(x.target); break;
          case 158: if (pop() <= 0) jump(x.target); break;
          case 159: { const b = pop(), a = pop(); if (a === b) jump(x.target); break; }
          case 160: { const b = pop(), a = pop(); if (a !== b) jump(x.target); break; }
          case 161: { const b = pop(), a = pop(); if (a < b) jump(x.target); break; }
          case 162: { const b = pop(), a = pop(); if (a >= b) jump(x.target); break; }
          case 163: { const b = pop(), a = pop(); if (a > b) jump(x.target); break; }
          case 164: { const b = pop(), a = pop(); if (a <= b) jump(x.target); break; }
          case 165: { const b = pop(), a = pop(); if (a === b) jump(x.target); break; }
          case 166: { const b = pop(), a = pop(); if (a !== b) jump(x.target); break; }
          case 167: case 200: jump(x.target); break;
          case 170: case 171: { const k = pop(); const c = x.cases.find(c => c.key === k); jump(c ? c.target : x.def); break; }
          case 172: case 174: case 176: return pop();
          case 173: case 175: return popW();
          case 177: return undefined;
          case 178: { const r = cp[x.cpi]; const v = this.getStatic(r.owner, r.name, r.desc); if (isWideD(r.desc)) pushW(v); else push(v); break; }
          case 179: { const r = cp[x.cpi]; const v = isWideD(r.desc) ? popW() : pop(); this.putStatic(r.owner, r.name, v); break; }
          case 180: { const r = cp[x.cpi]; const o = pop(); if (!o || !o.OBJ) throw new Bail('getfield on unsupported object'); const v = r.name in o.f ? o.f[r.name] : (r.desc === 'J' ? 0n : r.desc.length === 1 ? 0 : null); if (isWideD(r.desc)) pushW(v); else push(v); break; }
          case 181: { const r = cp[x.cpi]; const v = isWideD(r.desc) ? popW() : pop(); const o = pop(); if (!o || !o.OBJ) throw new Bail('putfield on unsupported object'); o.f[r.name] = v; break; }
          case 182: case 183: case 184: case 185: {
            const r = cp[x.cpi]; const pd = parseMethodDesc(r.desc);
            const args = new Array(pd.args.length);
            for (let k = pd.args.length - 1; k >= 0; k--) args[k] = isWideD(pd.args[k]) ? popW() : pop();
            const self = op === 184 ? null : pop();
            const v = this.call(op, r.owner, r.name, r.desc, self, args);
            if (self && self.NEWSTR && self.done) {
              for (let k = 0; k < st.length; k++) if (st[k] === self) st[k] = self.val;
              for (let k = 0; k < locals.length; k++) if (locals[k] === self) locals[k] = self.val;
            }
            if (pd.ret !== 'V') { if (isWideD(pd.ret)) pushW(v); else push(v); }
            break;
          }
          case 186: {
            const r = cp[x.cpi]; const bsms = cf.attrs.BootstrapMethods; const bsm = bsms && bsms[r.bsm];
            const h = bsm && cp[bsm.ref]; const href = h && h.ref;
            if (!href || href.owner !== 'java/lang/invoke/StringConcatFactory') throw new Bail('invokedynamic');
            const pd = parseMethodDesc(r.desc); const args = new Array(pd.args.length);
            for (let k = pd.args.length - 1; k >= 0; k--) args[k] = isWideD(pd.args[k]) ? popW() : pop();
            const recipeC = cp[bsm.args[0]]; const recipe = recipeC ? recipeC.v : null;
            let out = '', ai = 0, ci = 1;
            if (href.name === 'makeConcatWithConstants' && recipe != null) {
              for (const ch of recipe) {
                if (ch === '\u0001') { const d = pd.args[ai]; const v = args[ai++]; out += d === 'C' ? String.fromCharCode(v) : d === 'Z' ? (v ? 'true' : 'false') : jstr(v); }
                else if (ch === '\u0002') { const c = cp[bsm.args[ci++]]; out += c ? String(c.v) : ''; }
                else out += ch;
              }
            } else { args.forEach((v, k) => { const d = pd.args[k]; out += d === 'C' ? String.fromCharCode(v) : jstr(v); }); }
            push(out); break;
          }
          case 187: { const r = cp[x.cpi]; push(this.newObj(r.name)); break; }
          case 188: { const n = pop(); if (n < 0 || n > 1 << 22) throw new Bail('array size'); push(arr(x.atype, new Array(n).fill(x.atype === 'J' ? 0n : 0))); break; }
          case 189: { const n = pop(); if (n < 0 || n > 1 << 22) throw new Bail('array size'); const r = cp[x.cpi]; push(arr('L' + r.name + ';', new Array(n).fill(null))); break; }
          case 190: { const a = pop(); if (!a || !a.A) throw new Bail('arraylength on non-array'); push(a.d.length); break; }
          case 191: throw new Bail('athrow');
          case 192: { const v = pop(); push(v); break; }
          case 193: { const v = pop(); const r = cp[x.cpi]; push(v == null ? 0 : (r.name === 'java/lang/String' ? (typeof v === 'string' ? 1 : 0) : (v.OBJ === r.name ? 1 : 0))); break; }
          case 194: case 195: pop(); break;
          case 197: {
            const dims = []; for (let k = 0; k < x.dims; k++) dims.unshift(pop());
            const desc = cp[x.cpi].name;
            const mk = (lvl, d) => { const n = dims[lvl]; const et = d.slice(1); return arr(et, Array.from({ length: n }, () => lvl + 1 < dims.length ? mk(lvl + 1, et) : (et === 'J' ? 0n : et.length === 1 ? 0 : null))); };
            push(mk(0, desc)); break;
          }
          case 198: if (pop() == null) jump(x.target); break;
          case 199: if (pop() != null) jump(x.target); break;
          default: throw new Bail('unsupported opcode ' + x.name);
        }
      }
    }

    aget(a, ix) {
      if (!a || !a.A) throw new Bail('array load on non-array');
      if (ix < 0 || ix >= a.d.length) throw new Bail('array index out of bounds');
      return a.d[ix];
    }
    aset(a, ix, v) {
      if (!a || !a.A) throw new Bail('array store on non-array');
      if (ix < 0 || ix >= a.d.length) throw new Bail('array index out of bounds');
      a.d[ix] = v;
    }

    getStatic(owner, name, desc) {
      if (owner === 'java/nio/charset/StandardCharsets') return { CHARSET: name.replace('_', '-') };
      if (owner === 'java/lang/Boolean' && (name === 'TRUE' || name === 'FALSE')) return { BOX: 'Z', v: name === 'TRUE' ? 1 : 0 };
      const s = this.initClass(owner);
      if (s.state === 'failed') throw new Bail('static init of ' + owner + ' failed');
      if (!(name in s.fields)) {
        // inherited static
        const cf = this.provider(owner);
        if (cf && cf.superName && this.provider(cf.superName)) return this.getStatic(cf.superName, name, desc);
        throw new Bail('unknown static ' + owner + '.' + name);
      }
      return s.fields[name];
    }
    putStatic(owner, name, v) {
      const s = this.initClass(owner);
      s.fields[name] = v;
    }
    newObj(cls) {
      switch (cls) {
        case 'java/lang/StringBuilder': case 'java/lang/StringBuffer': return { SB: true, s: '', uninit: true };
        case 'java/lang/String': return { NEWSTR: true };
        case 'java/lang/Exception': case 'java/lang/Throwable': case 'java/lang/RuntimeException': case 'java/lang/Error':
          return { THROW: cls, trace: this.frames.map(f => ({ STE: true, c: f.cls, m: f.m })) };
        case 'java/lang/Object': return { OBJ: 'java/lang/Object', f: {} };
        case 'java/lang/Integer': case 'java/lang/Character': case 'java/lang/Byte': case 'java/lang/Short': case 'java/lang/Long': return { BOX: cls[10], v: 0 };
      }
      if (this.provider(cls)) { this.initClass(cls); return { OBJ: cls, f: {} }; }
      throw new Bail('new ' + cls);
    }

    call(op, owner, name, desc, self, a) {
      // Jar-local code first
      if (this.provider(owner) && !owner.startsWith('java/')) {
        if (op === 184) { this.initClass(owner); const t = this.methodOf(owner, name, desc); if (!t) throw new Bail('missing ' + owner + '.' + name); return this.invoke(t.cf, t.m, a, null); }
        if (self && self.OBJ) {
          const t = this.methodOf(op === 183 ? owner : self.OBJ, name, desc) || this.methodOf(owner, name, desc);
          if (!t) { if (name === '<init>') return undefined; throw new Bail('missing method ' + name); }
          return this.invoke(t.cf, t.m, a, self);
        }
      }
      const s0 = a[0];
      switch (owner) {
        case 'java/lang/Object':
          if (name === '<init>') return undefined;
          if (name === 'getClass' && self && self.OBJ) return { CLS: self.OBJ };
          if (name === 'hashCode' && typeof self === 'string') return jhash(self);
          break;
        case 'java/lang/String': {
          if (name === '<init>') {
            let v;
            if (desc === '()V') v = '';
            else if (desc === '([C)V') v = String.fromCharCode.apply(null, s0.d.map(c => c & 0xffff));
            else if (desc === '([CII)V') v = String.fromCharCode.apply(null, s0.d.slice(a[1], a[1] + a[2]));
            else if (desc === '([B)V') v = dec(s0.d);
            else if (desc === '([BLjava/lang/String;)V') v = dec(s0.d, a[1]);
            else if (desc === '([BLjava/nio/charset/Charset;)V') v = dec(s0.d, a[1].CHARSET);
            else if (desc === '([BII)V') v = dec(s0.d, 'UTF-8', a[1], a[2]);
            else if (desc === '([BIILjava/lang/String;)V') v = dec(s0.d, a[3], a[1], a[2]);
            else if (desc === '([BIILjava/nio/charset/Charset;)V') v = dec(s0.d, a[3].CHARSET, a[1], a[2]);
            else if (desc === '(Ljava/lang/String;)V') v = s0;
            else if (desc === '(Ljava/lang/StringBuilder;)V' || desc === '(Ljava/lang/StringBuffer;)V') v = s0.s;
            else if (desc === '([III)V') v = String.fromCodePoint.apply(null, s0.d.slice(a[1], a[1] + a[2]));
            else break;
            this.replaceUninit(self, v); return undefined;
          }
          if (self === null && op !== 184) throw new Bail('NPE');
          const s = self;
          switch (name) {
            case 'length': return s.length;
            case 'charAt': if (s0 < 0 || s0 >= s.length) throw new Bail('index'); return s.charCodeAt(s0);
            case 'codePointAt': return s.codePointAt(s0);
            case 'toCharArray': return arr('C', Array.from({ length: s.length }, (_, i) => s.charCodeAt(i)));
            case 'getBytes': return arr('B', enc(s, s0 == null ? 'UTF-8' : (typeof s0 === 'string' ? s0 : s0.CHARSET)));
            case 'intern': case 'toString': case 'strip': return name === 'strip' ? s.trim() : s;
            case 'trim': return s.trim();
            case 'hashCode': return jhash(s);
            case 'equals': return s === s0 ? 1 : 0;
            case 'equalsIgnoreCase': return typeof s0 === 'string' && s.toLowerCase() === s0.toLowerCase() ? 1 : 0;
            case 'isEmpty': return s.length ? 0 : 1;
            case 'substring': return desc === '(I)Ljava/lang/String;' ? s.substring(s0) : s.substring(s0, a[1]);
            case 'indexOf': return typeof s0 === 'number' ? s.indexOf(String.fromCharCode(s0), a[1] || 0) : s.indexOf(s0, a[1] || 0);
            case 'lastIndexOf': return typeof s0 === 'number' ? s.lastIndexOf(String.fromCharCode(s0)) : s.lastIndexOf(s0);
            case 'concat': return s + s0;
            case 'replace': return typeof s0 === 'number' ? s.split(String.fromCharCode(s0)).join(String.fromCharCode(a[1])) : s.split(jstr(s0)).join(jstr(a[1]));
            case 'toUpperCase': return s.toUpperCase();
            case 'toLowerCase': return s.toLowerCase();
            case 'startsWith': return s.startsWith(s0) ? 1 : 0;
            case 'endsWith': return s.endsWith(s0) ? 1 : 0;
            case 'contains': return s.includes(jstr(s0)) ? 1 : 0;
            case 'repeat': return s.repeat(s0);
            case 'valueOf': case 'copyValueOf':
              if (desc.startsWith('([C')) return String.fromCharCode.apply(null, desc === '([C)Ljava/lang/String;' ? s0.d : s0.d.slice(a[1], a[1] + a[2]));
              if (desc === '(C)Ljava/lang/String;') return String.fromCharCode(s0);
              if (desc === '(Z)Ljava/lang/String;') return s0 ? 'true' : 'false';
              return jstr(s0);
          }
          break;
        }
        case 'java/lang/StringBuilder': case 'java/lang/StringBuffer': {
          const sb = self;
          if (name === '<init>') { sb.uninit = false; if (desc === '(Ljava/lang/String;)V' || desc === '(Ljava/lang/CharSequence;)V') sb.s = jstr(s0); return undefined; }
          switch (name) {
            case 'append': {
              const d = parseMethodDesc(desc).args[0];
              if (d === 'C') sb.s += String.fromCharCode(s0);
              else if (d === 'Z') sb.s += s0 ? 'true' : 'false';
              else if (d === '[C') sb.s += String.fromCharCode.apply(null, s0.d);
              else if (d === 'F' || d === 'D') sb.s += Number.isInteger(s0) ? s0.toFixed(1) : String(s0);
              else sb.s += jstr(s0);
              return sb;
            }
            case 'toString': return sb.s;
            case 'length': return sb.s.length;
            case 'charAt': return sb.s.charCodeAt(s0);
            case 'reverse': sb.s = Array.from(sb.s).reverse().join(''); return sb;
            case 'setCharAt': sb.s = sb.s.slice(0, s0) + String.fromCharCode(a[1]) + sb.s.slice(s0 + 1); return undefined;
            case 'deleteCharAt': sb.s = sb.s.slice(0, s0) + sb.s.slice(s0 + 1); return sb;
            case 'insert': sb.s = sb.s.slice(0, s0) + (parseMethodDesc(desc).args[1] === 'C' ? String.fromCharCode(a[1]) : jstr(a[1])) + sb.s.slice(s0); return sb;
            case 'setLength': sb.s = sb.s.length > s0 ? sb.s.slice(0, s0) : sb.s + '\0'.repeat(s0 - sb.s.length); return undefined;
            case 'indexOf': return sb.s.indexOf(s0);
          }
          break;
        }
        case 'java/lang/Integer': case 'java/lang/Long': case 'java/lang/Character': case 'java/lang/Byte': case 'java/lang/Short': case 'java/lang/Boolean': {
          switch (name) {
            case 'parseInt': { const v = parseInt(s0, a[1] || 10); if (Number.isNaN(v)) throw new Bail('NumberFormat'); return v | 0; }
            case 'parseLong': { try { return L(BigInt(s0)); } catch (e) { throw new Bail('NumberFormat'); } }
            case 'valueOf': if (typeof s0 === 'string') { const v = parseInt(s0, a[1] || 10); return { BOX: owner[10], v }; } return { BOX: owner[10], v: s0 };
            case 'intValue': case 'charValue': case 'byteValue': case 'longValue': case 'shortValue': case 'booleanValue': return self.v;
            case 'toString': return op === 184 ? (owner === 'java/lang/Character' ? String.fromCharCode(s0) : (a.length > 1 ? s0.toString(a[1]) : String(s0))) : jstr(self);
            case 'toHexString': return (s0 >>> 0).toString(16);
            case 'toBinaryString': return (s0 >>> 0).toString(2);
            case 'reverse': { let v = s0 >>> 0, r = 0; for (let k = 0; k < 32; k++) { r = (r << 1) | (v & 1); v >>>= 1; } return r | 0; }
            case 'rotateLeft': return (s0 << a[1]) | (s0 >>> (32 - a[1]));
            case 'rotateRight': return (s0 >>> a[1]) | (s0 << (32 - a[1]));
            case 'bitCount': { let v = s0 >>> 0, c = 0; while (v) { c += v & 1; v >>>= 1; } return c; }
            case 'isDigit': return /\d/.test(String.fromCharCode(s0)) ? 1 : 0;
            case 'isLetter': return /\p{L}/u.test(String.fromCharCode(s0)) ? 1 : 0;
            case 'toUpperCase': return String.fromCharCode(s0).toUpperCase().charCodeAt(0);
            case 'toLowerCase': return String.fromCharCode(s0).toLowerCase().charCodeAt(0);
            case 'hashCode': return self && self.BOX ? self.v : s0;
          }
          break;
        }
        case 'java/lang/Math': case 'java/lang/StrictMath':
          switch (name) {
            case 'abs': return desc[1] === 'J' ? (s0 < 0n ? -s0 : s0) : Math.abs(s0) | (desc[1] === 'I' ? 0 : 0);
            case 'max': return s0 > a[1] ? s0 : a[1];
            case 'min': return s0 < a[1] ? s0 : a[1];
            case 'floorMod': return ((s0 % a[1]) + a[1]) % a[1];
          }
          break;
        case 'java/lang/System':
          if (name === 'arraycopy') { const [src, sp, dst, dp, n] = a; if (!src || !dst || !src.A || !dst.A) throw new Bail('arraycopy'); const tmp = src.d.slice(sp, sp + n); for (let k = 0; k < n; k++) dst.d[dp + k] = tmp[k]; return undefined; }
          if (name === 'identityHashCode') return 0;
          break;
        case 'java/util/Arrays':
          if (name === 'copyOf') return arr(s0.t, Array.from({ length: a[1] }, (_, k) => k < s0.d.length ? s0.d[k] : 0));
          if (name === 'copyOfRange') return arr(s0.t, s0.d.slice(a[1], a[2]));
          if (name === 'fill' && desc.endsWith('V') && a.length === 2) { s0.d.fill(a[1]); return undefined; }
          break;
        case 'java/util/Base64':
          if (name === 'getDecoder' || name === 'getMimeDecoder' || name === 'getUrlDecoder') return { B64D: true };
          if (name === 'getEncoder' || name === 'getUrlEncoder') return { B64E: true };
          break;
        case 'java/util/Base64$Decoder':
          if (name === 'decode') return arr('B', b64decode(typeof s0 === 'string' ? s0 : dec(s0.d, 'ISO-8859-1')));
          break;
        case 'java/util/Base64$Encoder':
          if (name === 'encodeToString') return b64encode(s0.d);
          if (name === 'encode') return arr('B', enc(b64encode(s0.d), 'ISO-8859-1'));
          break;
        case 'java/nio/charset/Charset':
          if (name === 'forName') return { CHARSET: s0 };
          if (name === 'defaultCharset') return { CHARSET: 'UTF-8' };
          break;
        case 'java/lang/Thread':
          if (name === 'currentThread') return { THREAD: true };
          if (name === 'getStackTrace') return arr('Ljava/lang/StackTraceElement;', [{ STE: true, c: 'java.lang.Thread', m: 'getStackTrace' }].concat(this.frames.map(f => ({ STE: true, c: f.cls.replace(/\//g, '.'), m: f.m }))));
          break;
        case 'java/lang/Throwable': case 'java/lang/Exception': case 'java/lang/RuntimeException': case 'java/lang/Error':
          if (name === '<init>') { self.trace = this.frames.map(f => ({ STE: true, c: f.cls.replace(/\//g, '.'), m: f.m })); return undefined; }
          if (name === 'getStackTrace') return arr('Ljava/lang/StackTraceElement;', self.trace.slice());
          break;
        case 'java/lang/StackTraceElement':
          if (name === 'getClassName') return self.c;
          if (name === 'getMethodName') return self.m;
          if (name === 'getLineNumber') return -1;
          break;
        case 'java/lang/Class':
          if (name === 'getName' || name === 'getTypeName') return self.CLS.replace(/\//g, '.');
          if (name === 'getSimpleName') return self.CLS.slice(self.CLS.lastIndexOf('/') + 1);
          break;
      }
      throw new Bail('unsupported call ' + owner.replace(/\//g, '.') + '.' + name);
    }
    replaceUninit(obj, v) { obj.val = v; obj.done = true; }
  }

  root.UEmu = { Emulator, Bail };
})(typeof self !== 'undefined' ? self : this);
