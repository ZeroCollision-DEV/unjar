/* Unjar — sandboxed bytecode emulator.
 *
 * Obfuscators hide strings, numbers and method calls behind code that runs when the mod loads:
 * decryptor methods, <clinit> tables, invokedynamic bootstraps. This interpreter runs that code
 * on modelled values. There is no real file, network, thread or reflection access: library calls
 * are re-implemented as pure functions (jlib.js) or return an "unknown" marker, and a result that
 * depends on an unknown is thrown away. The mod itself is never executed. */
(function (root) {
  'use strict';
  const { disassemble, parseMethodDesc } = root.UClass;
  const J = root.UJlib;
  const { Bail, L, unk, unkObj, isU, NOSUP, b8, arr, jstr, fmtPrim, zero, box, unbox, d2c, c2d, jhash, toInt, SUPER, THROWISH, BOXD } = J;
  const TOP = { top: true };
  const isWideD = d => d === 'J' || d === 'D';
  const NPE = 'java/lang/NullPointerException', AE = 'java/lang/ArithmeticException', AIOOBE = 'java/lang/ArrayIndexOutOfBoundsException';
  const isRuntimeSlip = e => e instanceof RangeError || e instanceof TypeError || e instanceof SyntaxError; // a modelled call fed something odd

  class Emulator {
    constructor(provider, opts) {
      this.provider = provider; // name -> parsed classfile or null
      this.opts = Object.assign({ stepLimit: 400000, clinitLimit: 5000000, totalBudget: 60000000, maxDepth: 60, resource: null }, opts || {});
      this.statics = new Map(); // cls -> {state, fields, done}
      this.cache = new Map(); this.code = new Map(); this.classObjs = new Map(); this.mres = new Map(); this.sites = new Map(); this.condys = new Map();
      this.spent = 0; this.steps = 0; this.limit = this.opts.stepLimit; this.frames = []; this.capture = false;
      this.stats = { calls: 0, ok: 0, failed: 0, clinits: 0 };
      this.reasons = new Map();
    }

    /* ---------------- entry points ---------------- */

    /** Evaluate a static method with constant arguments. Result: {ok, value, pure} or {ok:false, reason}. */
    evalStatic(owner, name, desc, args, caller) {
      const k = owner + '.' + name + desc + '|' + JSON.stringify(args, (_, v) => typeof v === 'bigint' ? v + 'n' : Object.is(v, -0) ? '-0' : v) + '|' + (caller ? caller.cls + '.' + caller.method : '');
      if (this.cache.has(k)) return this.cache.get(k);
      this.stats.calls++;
      let res;
      if (this.spent > this.opts.totalBudget) res = { ok: false, reason: 'emulation budget exhausted' };
      else {
        try {
          const t = this.methodOf(owner, name, desc);
          if (!t) throw new Bail('method not found in archive');
          this.frames = caller ? [{ cls: caller.cls.replace(/\./g, '/'), m: caller.method }] : [];
          this.initClass(t.cf.name);
          this.steps = 0; this.limit = this.opts.stepLimit; this.impure = false;
          res = { ok: true, value: this.toConst(this.invoke(t.cf, t.m, args.map(a => this.fromConst(a)), null)), pure: !this.impure };
          this.stats.ok++;
        } catch (e) {
          res = { ok: false, reason: this.why(e) }; this.stats.failed++;
          this.reasons.set(res.reason, (this.reasons.get(res.reason) || 0) + 1);
        }
      }
      this.cache.set(k, res);
      return res;
    }
    why(e) { return e && e.JT ? 'threw ' + (this.typeOf(e.JT) || 'an exception').replace(/\//g, '.') : e && e.bail ? e.message : 'error: ' + (e && e.message); }

    /** Run <clinit> and return its constant statics, keyed "name:desc", and "name" when that is unambiguous. */
    staticsOf(cls) {
      if (!this.provider(cls)) return null;
      const s = this.settle(cls);
      if (s.pub) return s.pub;
      const cf = this.provider(cls), out = Object.create(null), names = {};
      const fs = cf.fields.filter(f => f.access & 8); for (const f of fs) names[f.name] = (names[f.name] || 0) + 1;
      for (const f of fs) {
        const k = f.name + ':' + f.desc;
        if (s.state !== 'done' && !this.settled(cf, s, k)) continue;
        const c = this.toConst(s.fields[k], true); if (c === undefined) continue;
        out[k] = c; if (names[f.name] === 1) out[f.name] = c;
      }
      return (s.pub = out);
    }
    settle(cls) {
      if (!this.statics.has(cls)) { this.steps = 0; this.limit = this.opts.clinitLimit; this.frames = []; this.initClass(cls); }
      return this.statics.get(cls);
    }
    // When a <clinit> stopped half way, a field's value counts only if every store to it already ran.
    settled(cf, s, k) { const need = this.storeCount(cf, s, k); return !need || !!(s.done[k] && s.done[k].size >= need); }
    storeCount(cf, s, k) {
      if (!s.total) {
        s.total = {}; const cl = cf.methods.find(m => m.name === '<clinit>');
        if (cl && cl.code) for (const x of this.prepared(cl).ins) if (x.op === 179) { const r = cf.cp[x.cpi]; if (r && r.owner === cf.name) { const q = r.name + ':' + r.desc; s.total[q] = (s.total[q] || 0) + 1; } }
      }
      return s.total[k] || 0;
    }

    fromConst(a) { return a && typeof a === 'object' && a.arr ? arr(a.t, a.d.map(x => this.fromConst(x))) : a; }
    toConst(v, lenient) {
      if (v === null || typeof v !== 'object') return v;
      if (v.A) {
        if (v.d.length > 400000 || (v.taint && !lenient)) { if (lenient) return undefined; throw new Bail('array too large or only partly known'); }
        return { arr: true, t: v.t, d: v.d.map(x => v.taint && x === zero(v.t) ? undefined : this.toConst(x, true)) };
      }
      if (lenient) return undefined;
      if (v.SB && !v.unk) return v.s;
      throw new Bail(v.U ? 'depends on an unknown value' : 'non-constant result');
    }

    /* ---------------- classes ---------------- */

    clsObj(n) { let c = this.classObjs.get(n); if (!c) this.classObjs.set(n, c = { CLS: n }); return c; }
    superOf(n) {
      const cf = this.provider(n); if (cf) return cf.superName;
      return SUPER[n] || (n === 'java/lang/Throwable' ? 'java/lang/Object' : n.endsWith('Error') ? 'java/lang/Error' : n.endsWith('Exception') ? 'java/lang/Exception' : null);
    }
    isSub(n, t) {
      if (t === 'java/lang/Object') return true;
      for (let g = 0; n && g < 40; g++) { if (n === t) return true; const cf = this.provider(n); if (cf && cf.interfaces.some(i => i !== n && this.isSub(i, t))) return true; n = this.superOf(n); }
      return false;
    }
    /** First ancestor that is not in the archive. */
    libBase(n) { for (let g = 0; n && g < 30; g++) { const c = this.provider(n); if (!c) return n; n = c.superName; } return null; }
    typeOf(v) {
      if (typeof v === 'string') return 'java/lang/String'; if (!v || typeof v !== 'object') return null;
      if (v.OBJ || v.THROW || v.LIB || v.CS) return v.OBJ || v.THROW || v.LIB || v.CS;
      if (v.BOX) return 'java/lang/' + BOXD[v.t]; if (v.SB) return 'java/lang/StringBuilder'; if (v.CLS) return 'java/lang/Class'; if (v.A) return '[' + v.t; if (v.STE) return 'java/lang/StackTraceElement';
      if (v.MH) return 'java/lang/invoke/MethodHandle'; if (v.MT) return 'java/lang/invoke/MethodType'; if (v.LOOKUP) return 'java/lang/invoke/MethodHandles$Lookup'; if (v.METH) return 'java/lang/reflect/Method'; if (v.FLD) return 'java/lang/reflect/Field';
      return null;
    }
    instOf(v, n) {
      if (v === null || v === undefined) return 0; if (isU(v)) return unk('I'); const t = this.typeOf(v); if (!t) return unk('I');
      if (n === t || n === 'java/lang/Object') return 1; if (v.A) return n[0] === '[' && v.t.length > 1 && n.length > 2 ? unk('I') : 0;
      if (n === 'java/lang/Number') return v.BOX && !/[CZ]/.test(v.t) ? 1 : 0;
      if (n === 'java/lang/CharSequence' || n === 'java/lang/Comparable') return typeof v === 'string' || v.SB || v.BOX ? 1 : unk('I');
      return this.isSub(t, n) ? 1 : v.LIB || v.CS ? unk('I') : 0;
    }
    methodOf(cls, name, desc) {
      const k = cls + '.' + name + desc; if (this.mres.has(k)) return this.mres.get(k);
      let r = null, c = this.provider(cls), g = 0; const ifs = [];
      const pick = cf => { const m = cf.methods.find(m => m.name === name && m.desc === desc); return m ? { cf, m } : null; };
      for (; c && !r && g++ < 30; c = c.superName && this.provider(c.superName)) { r = pick(c); ifs.push(...c.interfaces); }
      while (!r && ifs.length && g++ < 200) { const ic = this.provider(ifs.shift()); if (!ic) continue; r = pick(ic); if (r && !r.m.code && ifs.length) r = null; ifs.push(...ic.interfaces); }
      this.mres.set(k, r); return r;
    }
    fieldOwner(owner, k, depth) {
      for (let c = this.provider(owner), g = depth || 0; c && g < 30; g++) {
        if (c.fields.some(f => (f.access & 8) && f.name + ':' + f.desc === k)) return c.name;
        for (const i of c.interfaces) { const r = this.fieldOwner(i, k, g + 1); if (r) return r; }
        c = c.superName && this.provider(c.superName);
      }
      return null;
    }
    initClass(cls) {
      let s = this.statics.get(cls);
      if (s) return s;
      const cf = this.provider(cls);
      if (!cf) throw new Bail('class ' + cls + ' not in archive');
      s = { state: 'running', fields: Object.create(null), done: Object.create(null) };
      this.statics.set(cls, s);
      for (const f of cf.fields) if (f.access & 8) { const c = f.attrs.ConstantValue && cf.cp[f.attrs.ConstantValue]; s.fields[f.name + ':' + f.desc] = c ? c.v : zero(f.desc); }
      if (cf.superName && this.provider(cf.superName)) this.initClass(cf.superName);
      const cl = cf.methods.find(m => m.name === '<clinit>');
      if (!cl || !cl.code) { s.state = 'done'; return s; }
      this.stats.clinits++;
      const fr = this.frames, lim = this.limit, cap = this.capture; this.limit = Math.max(lim, this.steps + this.opts.clinitLimit); this.capture = false;
      try { this.invoke(cf, cl, [], null); s.state = 'done'; }
      catch (e) { if (!e.bail && !e.JT && !isRuntimeSlip(e)) throw e; s.state = 'partial'; s.reason = this.why(e); }
      this.frames = fr; this.limit = lim; this.capture = cap;
      return s;
    }
    getStatic(owner, name, desc) {
      if (!this.provider(owner)) return desc.length === 1 ? unk(desc) : J.staticField(this, owner, name, desc);
      const k = name + ':' + desc, o = this.fieldOwner(owner, k); if (!o) return unk(desc);
      const s = this.initClass(o);
      if (s.state === 'partial' && !s.done[k] && this.storeCount(this.provider(o), s, k)) return unk(desc);
      return s.fields[k];
    }
    putStatic(owner, name, desc, v, site) {
      const k = name + ':' + desc, o = this.fieldOwner(owner, k); if (!o) return;
      const s = this.initClass(o); s.fields[k] = v; (s.done[k] || (s.done[k] = new Set())).add(site);
      if (s.state !== 'running') { this.impure = true; s.pub = null; }
    }

    /* ---------------- execution ---------------- */

    trace() { return this.frames.map(f => ({ STE: true, c: f.cls.replace(/\//g, '.'), m: f.m })); }
    jthrow(cls, msg) { return { JT: { THROW: cls, msg: msg || null, trace: this.trace() } }; }
    prepared(m) {
      let p = this.code.get(m);
      if (!p) {
        if (!m.code) throw new Bail(m.access & 0x100 ? 'native method' : 'abstract method');
        const ins = disassemble(m.code.code), idx = new Map(); ins.forEach((x, i) => idx.set(x.pc, i));
        for (const x of ins) if (x.cases) x.map = new Map(x.cases.map(c => [c.key, c.target]));
        p = { ins, idx, exc: m.code.exc, pd: parseMethodDesc(m.desc) }; this.code.set(m, p);
      }
      return p;
    }
    invoke(cf, m, args, self) {
      if (this.frames.length > this.opts.maxDepth) throw new Bail('recursion too deep');
      const p = this.prepared(m), locals = new Array(m.code.maxLocals + 2).fill(undefined);
      let li = 0; if (!(m.access & 8)) locals[li++] = self;
      const da = p.pd.args; for (let i = 0; i < da.length; i++) { locals[li] = args[i]; li += isWideD(da[i]) ? 2 : 1; }
      const saved = this.frames, mine = [{ cls: cf.name, m: m.name }].concat(saved); this.frames = mine;
      const fr = { st: [], locals, i: 0, cur: 0 };
      try {
        for (;;) {
          try { return this.run(cf, p, fr); }
          catch (e) {
            if (!e || !e.JT) throw e;
            const pc = p.ins[fr.cur].pc, t = this.typeOf(e.JT) || 'java/lang/Throwable';
            const h = p.exc.find(x => pc >= x.start && pc < x.end && (!x.type || this.isSub(t, x.type)));
            if (!h) throw e;
            this.frames = mine; fr.st = [e.JT]; fr.i = p.idx.get(h.handler); if (fr.i === undefined) throw new Bail('bad handler');
          }
        }
      } finally { this.frames = saved; }
    }

    run(cf, p, fr) {
      const { ins, idx } = p, cp = cf.cp, locals = fr.locals, st = fr.st;
      const push = v => { st.push(v); }, pop = () => { if (!st.length) throw new Bail('stack underflow'); return st.pop(); };
      const pushW = v => { st.push(v, TOP); }, popW = () => { pop(); return pop(); };
      const pushD = (v, d) => { if (isWideD(d)) pushW(v); else if (d !== 'V') push(v); }, popD = d => isWideD(d) ? popW() : pop();
      const popArgs = ds => { const a = new Array(ds.length); for (let k = ds.length - 1; k >= 0; k--) a[k] = popD(ds[k]); return a; };
      let i = fr.i;
      const jump = t => { const k = idx.get(t); if (k === undefined) throw new Bail('bad jump'); i = k; };
      // in sandbox mode (this.guess) an unknown condition picks a path instead of giving up
      const num = (v, x) => { if (typeof v !== 'number') { if (this.guess && x) return this.guess(x, v); throw new Bail('branch on an unknown value'); } return v; };
      for (;;) {
        if (++this.steps > this.limit) throw new Bail('step limit');
        this.spent++;
        const x = ins[i]; if (!x) throw new Bail('fell off the end of the code');
        fr.cur = i++;
        const op = x.op;

        if (op >= 96 && op <= 115) { // add sub mul div rem, by type
          const k = (op - 96) >> 2, ty = op & 3;
          if (ty & 1) {
            const b = popW(), a = popW(); if (isU(a) || isU(b)) { pushW(unk(ty === 1 ? 'J' : 'D')); continue; }
            if (ty === 1) { if (k > 2 && !b) throw this.jthrow(AE); pushW(L(k === 0 ? a + b : k === 1 ? a - b : k === 2 ? a * b : k === 3 ? a / b : a % b)); }
            else pushW(k === 0 ? a + b : k === 1 ? a - b : k === 2 ? a * b : k === 3 ? a / b : a % b);
          } else {
            const b = pop(), a = pop(); if (isU(a) || isU(b)) { push(unk(ty ? 'F' : 'I')); continue; }
            if (!ty) { if (k > 2 && !b) throw this.jthrow(AE); push(k === 0 ? (a + b) | 0 : k === 1 ? (a - b) | 0 : k === 2 ? Math.imul(a, b) : k === 3 ? (a / b) | 0 : (a % b) | 0); }
            else push(Math.fround(k === 0 ? a + b : k === 1 ? a - b : k === 2 ? a * b : k === 3 ? a / b : a % b));
          }
          continue;
        }
        if (op >= 120 && op <= 131) { // shifts and bit logic
          const wide = op & 1, b = op <= 125 || !wide ? pop() : popW(), a = wide ? popW() : pop();
          if (isU(a) || isU(b)) { pushD(unk(wide ? 'J' : 'I'), wide ? 'J' : 'I'); continue; }
          if (wide) { const n = op <= 125 ? BigInt(b & 63) : 0n; pushW(op === 121 ? L(a << n) : op === 123 ? a >> n : op === 125 ? L(BigInt.asUintN(64, a) >> n) : op === 127 ? a & b : op === 129 ? a | b : a ^ b); }
          else push(op === 120 ? a << b : op === 122 ? a >> b : op === 124 ? (a >>> b) | 0 : op === 126 ? a & b : op === 128 ? a | b : a ^ b);
          continue;
        }
        if (op >= 133 && op <= 147) { // conversions
          const from = op >= 145 ? 'I' : 'IIIJJJFFFDDD'[op - 133], to = 'JFDIFDIJDIJFBCS'[op - 133]; let v = popD(from);
          if (isU(v)) v = unk(to);
          else switch (to) {
            case 'J': v = from === 'I' ? BigInt(v) : Number.isNaN(v) ? 0n : v >= 9223372036854775807 ? 9223372036854775807n : v <= -9223372036854775808 ? -9223372036854775808n : BigInt(Math.trunc(v)); break;
            case 'I': v = toInt(v); break; case 'F': v = Math.fround(Number(v)); break; case 'D': v = Number(v); break;
            case 'B': v = b8(v); break; case 'C': v &= 0xffff; break; case 'S': v = (v << 16) >> 16; break;
          }
          pushD(v, to); continue;
        }
        if (op >= 148 && op <= 152) { // compares
          const d = op === 148 ? 'J' : op <= 150 ? 'F' : 'D', b = popD(d), a = popD(d);
          push(isU(a) || isU(b) ? unk('I') : a < b ? -1 : a > b ? 1 : a == b ? 0 : op === 149 || op === 151 ? -1 : 1); continue; // eslint-disable-line eqeqeq
        }
        switch (op) {
          case 0: break;
          case 1: push(null); break;
          case 2: case 3: case 4: case 5: case 6: case 7: case 8: push(op - 3); break;
          case 9: case 10: pushW(BigInt(op - 9)); break;
          case 11: case 12: case 13: push(op - 11); break;
          case 14: case 15: pushW(op - 14); break;
          case 16: case 17: push(x.val); break;
          case 18: case 19: case 20: {
            const c = cp[x.cpi]; if (!c) throw new Bail('bad constant');
            switch (c.tag) {
              case 3: case 4: case 8: push(c.v); break; case 5: case 6: pushW(c.v); break;
              case 7: push(this.clsObj(c.name)); break; case 16: push({ MT: c.desc }); break; case 15: push(this.handleOf(c)); break; case 17: pushD(this.condy(cf, c), c.desc); break;
              default: throw new Bail('unsupported constant');
            }
            break;
          }
          case 21: case 23: case 25: case 26: case 27: case 28: case 29: case 34: case 35: case 36: case 37: case 42: case 43: case 44: case 45: push(locals[x.idx]); break;
          case 22: case 24: case 30: case 31: case 32: case 33: case 38: case 39: case 40: case 41: pushW(locals[x.idx]); break;
          case 46: case 48: case 50: case 51: case 52: case 53: { const ix = pop(), a = pop(); push(this.aget(a, ix, op)); break; }
          case 47: case 49: { const ix = pop(), a = pop(); pushW(this.aget(a, ix, op)); break; }
          case 54: case 56: case 58: case 59: case 60: case 61: case 62: case 67: case 68: case 69: case 70: case 75: case 76: case 77: case 78: locals[x.idx] = pop(); break;
          case 55: case 57: case 63: case 64: case 65: case 66: case 71: case 72: case 73: case 74: locals[x.idx] = popW(); break;
          case 79: case 81: case 83: case 84: case 85: case 86: {
            let v = pop(); const ix = pop(), a = pop();
            if (typeof v === 'number') { if (op === 84) v = b8(v); else if (op === 85) v &= 0xffff; else if (op === 86) v = (v << 16) >> 16; }
            this.aset(a, ix, v); break;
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
          case 116: { const a = pop(); push(isU(a) ? a : (-a) | 0); break; }
          case 118: { const a = pop(); push(isU(a) ? a : -a); break; }
          case 117: { const a = popW(); pushW(isU(a) ? a : L(-a)); break; }
          case 119: { const a = popW(); pushW(isU(a) ? a : -a); break; }
          case 132: { const v = locals[x.idx]; locals[x.idx] = typeof v === 'number' ? (v + x.inc) | 0 : unk('I'); break; }
          case 153: if (num(pop(), x) === 0) jump(x.target); break;
          case 154: if (num(pop(), x) !== 0) jump(x.target); break;
          case 155: if (num(pop(), x) < 0) jump(x.target); break;
          case 156: if (num(pop(), x) >= 0) jump(x.target); break;
          case 157: if (num(pop(), x) > 0) jump(x.target); break;
          case 158: if (num(pop(), x) <= 0) jump(x.target); break;
          case 159: case 160: case 161: case 162: case 163: case 164: {
            const b = num(pop(), x), a = num(pop(), x);
            if (op === 159 ? a === b : op === 160 ? a !== b : op === 161 ? a < b : op === 162 ? a >= b : op === 163 ? a > b : a <= b) jump(x.target); break;
          }
          case 165: case 166: {
            const b = pop(), a = pop(); let same = a === b;
            if (!same && (isU(a) || isU(b))) { const o = isU(a) ? b : a, u = isU(a) ? a : b; if (!(o === null && u.nn)) { if (!this.guess) throw new Bail('branch on an unknown value'); same = !!this.guess(x, u); } }
            if (same === (op === 165)) jump(x.target); break;
          }
          case 167: case 200: jump(x.target); break;
          case 168: case 201: push({ RET: i }); jump(x.target); break;
          case 169: { const r = locals[x.idx]; if (!r || r.RET === undefined) throw new Bail('bad ret'); i = r.RET; break; }
          case 170: case 171: { const t = x.map.get(num(pop(), x)); jump(t !== undefined ? t : x.def); break; }
          case 172: case 174: case 176: return pop();
          case 173: case 175: return popW();
          case 177: return undefined;
          case 178: { const r = cp[x.cpi]; pushD(this.getStatic(r.owner, r.name, r.desc), r.desc); break; }
          case 179: { const r = cp[x.cpi]; this.putStatic(r.owner, r.name, r.desc, popD(r.desc), cf.name + ':' + x.pc); break; }
          case 180: {
            const r = cp[x.cpi], o = pop(), k = r.name + ':' + r.desc; if (o === null) throw this.jthrow(NPE);
            pushD(o && o.f && !(o.unkf && !(k in o.f)) ? (k in o.f ? o.f[k] : zero(r.desc)) : unk(r.desc), r.desc); break;
          }
          case 181: { const r = cp[x.cpi], v = popD(r.desc), o = pop(); if (o === null) throw this.jthrow(NPE); if (o && o.f) o.f[r.name + ':' + r.desc] = v; break; }
          case 182: case 183: case 184: case 185: {
            const r = cp[x.cpi], pd = x.pd || (x.pd = parseMethodDesc(r.desc)), args = popArgs(pd.args), self = op === 184 ? null : pop();
            fr.i = i; const v = this.call(op, r.owner, r.name, r.desc, self, args);
            if (self && self.NEWSTR && self.done) { // `new String(...)`: swap the placeholder for the finished value
              for (let k = 0; k < st.length; k++) if (st[k] === self) st[k] = self.val;
              for (let k = 0; k < locals.length; k++) if (locals[k] === self) locals[k] = self.val;
            }
            pushD(v, pd.ret); break;
          }
          case 186: { const r = cp[x.cpi], pd = x.pd || (x.pd = parseMethodDesc(r.desc)); pushD(this.indy(cf, r, pd, popArgs(pd.args)), pd.ret); break; }
          case 187: { const n = cp[x.cpi].name; if (this.provider(n)) { this.initClass(n); push({ OBJ: n, f: Object.create(null) }); } else push(this.alloc(n)); break; }
          case 188: case 189: {
            const n = pop(), t = op === 188 ? x.atype : c2d(cp[x.cpi].name); if (isU(n)) { push(unkObj('[' + t)); break; }
            if (n < 0) throw this.jthrow('java/lang/NegativeArraySizeException'); if (n > 1 << 22) throw new Bail('array size');
            push(arr(t, new Array(n).fill(zero(t)))); break;
          }
          case 190: { const a = pop(); if (a === null) throw this.jthrow(NPE); push(a && a.A ? a.d.length : unk('I')); break; }
          case 191: { const e = pop(); if (e === null) throw this.jthrow(NPE); if (isU(e)) throw new Bail('threw an unknown exception'); throw { JT: e }; }
          case 192: break;
          case 193: { const v = pop(); push(this.instOf(v, cp[x.cpi].name)); break; }
          case 194: case 195: pop(); break;
          case 197: {
            const dims = []; for (let k = 0; k < x.dims; k++) dims.unshift(num(pop())); if (dims.reduce((a, b) => a * b, 1) > 1 << 22) throw new Bail('array size');
            const mk = (l, d) => { const et = d.slice(1); return arr(et, Array.from({ length: dims[l] }, () => l + 1 < dims.length ? mk(l + 1, et) : zero(et))); };
            push(mk(0, cp[x.cpi].name)); break;
          }
          case 198: case 199: { let v = pop(); if (isU(v) && !v.nn) { if (!this.guess) throw new Bail('branch on an unknown value'); v = this.guess(x, v, true) ? v : null; } if ((v === null || v === undefined) === (op === 198)) jump(x.target); break; }
          default: throw new Bail('unsupported opcode ' + x.name);
        }
      }
    }

    aget(a, ix, op) {
      if (a === null) throw this.jthrow(NPE);
      const t = a && a.A ? a.t : a && a.d && a.d[0] === '[' ? a.d.slice(1) : 'IJFDLBCS'[op - 46].replace('L', 'Ljava/lang/Object;');
      if (!a || !a.A || isU(ix)) return unk(t);
      if (ix < 0 || ix >= a.d.length) throw this.jthrow(AIOOBE);
      const v = a.d[ix]; return v === undefined || (a.taint && v === zero(t)) ? unk(t) : v;
    }
    aset(a, ix, v) {
      if (a === null) throw this.jthrow(NPE);
      if (!a || !a.A) return;
      if (isU(ix)) { a.taint = true; return; }
      if (ix < 0 || ix >= a.d.length) throw this.jthrow(AIOOBE);
      a.d[ix] = v;
    }

    call(op, owner, name, desc, self, a) {
      if (op !== 184 && (self === null || self === undefined)) throw this.jthrow(NPE);
      if (op === 184) { const t = this.methodOf(owner, name, desc); if (t) { this.initClass(t.cf.name); return this.invoke(t.cf, t.m, a, null); } }
      else if (self.LAM) return this.callLambda(self, a, desc);
      else if (self.OBJ) {
        const t = this.methodOf(op === 183 ? owner : self.OBJ, name, desc);
        if (t && t.m.code) return this.invoke(t.cf, t.m, a, self);
        owner = this.libBase(op === 183 ? owner : self.OBJ) || owner;
      }
      if (this.onCall) { const r = this.onCall(op, owner, name, desc, self, a); if (r !== NOSUP) return r; }
      if (isU(self)) { this.escape(a); return this.unkRet(desc); }
      const h = J.handler(self, self && this.typeOf(self), owner);
      let v = h ? h(this, name, desc, self, a, owner) : NOSUP;
      if (v === NOSUP && self && !isU(self)) v = J.objectHandler(this, name, desc, self, a);
      if (v !== NOSUP) return v;
      this.escape(a); if (name === '<init>') { if (self.OBJ) self.unkf = true; return undefined; }
      return this.unkRet(desc);
    }
    alloc(n) { return J.alloc(this, n); }
    escape(a) { for (const v of a) if (v && v.A && v.t.length === 1) v.taint = true; } // an unknown callee may have written to it
    unkRet(desc) { const r = desc.slice(desc.indexOf(')') + 1); return r === 'V' ? undefined : unk(r); }
    callLambda(l, a, desc) {
      if (!l || !l.LAM) return this.unkRet(desc);
      const ref = l.LAM.ref, pd = parseMethodDesc(ref.desc), want = /^[678]$/.test(l.LAM.kind) && l.LAM.kind !== 7 ? pd.args : ['L;'].concat(pd.args);
      const v = this.invokeRef(l.LAM, l.cap.concat(a).map((x, i) => want[i] && want[i].length === 1 ? unbox(x) : x));
      return this.conv(v, pd.ret, desc.slice(desc.indexOf(')') + 1));
    }

    /* ---------------- method handles ---------------- */

    handleOf(c) { const r = c.ref; return this.direct(c.kind, r.owner, r.name, r.desc); }
    direct(kind, owner, name, desc) { // kind follows JVMS REF_getField=1 ... REF_invokeInterface=9
      const rcv = 'L' + owner + ';';
      const type = kind === 1 ? '(' + rcv + ')' + desc : kind === 2 ? '()' + desc : kind === 3 ? '(' + rcv + desc + ')V' : kind === 4 ? '(' + desc + ')V' : kind === 8 ? desc.replace(/V$/, rcv) : kind === 6 ? desc : '(' + rcv + desc.slice(1);
      return { MH: true, k: 'direct', kind, ref: { owner, name, desc }, type };
    }
    invokeRef(h, args) {
      const { owner, name, desc } = h.ref;
      switch (h.kind) {
        case 1: { const o = args[0], k = name + ':' + desc; return o && o.f && k in o.f ? o.f[k] : unk(desc); }
        case 2: return this.getStatic(owner, name, desc);
        case 3: if (args[0] && args[0].f) args[0].f[name + ':' + desc] = args[1]; return undefined;
        case 4: this.putStatic(owner, name, desc, args[0], 'handle'); return undefined;
        case 6: return this.call(184, owner, name, desc, null, args);
        case 8: { const o = this.provider(owner) ? (this.initClass(owner), { OBJ: owner, f: Object.create(null) }) : this.alloc(owner); this.call(183, owner, name, desc, o, args); return o.NEWSTR ? o.val : o; }
        default: return this.call(h.kind === 7 ? 183 : 182, owner, name, desc, args[0], args.slice(1));
      }
    }
    conv(v, from, to) { return !to || !from || from === to ? v : from.length === 1 && to.length > 1 ? box(v, from) : to.length === 1 && to !== 'V' && from.length > 1 ? unbox(v) : v; }
    invokeMH(h, args) {
      if (!h || !h.MH) throw new Bail('unknown method handle');
      const pd = parseMethodDesc(h.type);
      switch (h.k) {
        case 'direct':
          if (this.capture && !this.isDispatcher(h)) throw { CAPTURE: h, args };
          return this.invokeRef(h, args.map((v, i) => pd.args[i] && pd.args[i].length === 1 ? unbox(v) : v));
        case 'astype': { const ip = parseMethodDesc(h.t.type); return this.conv(this.invokeMH(h.t, args.map((v, i) => this.conv(v, pd.args[i], ip.args[i]))), ip.ret, pd.ret); }
        case 'insert': return this.invokeMH(h.t, args.slice(0, h.pos).concat(h.vals, args.slice(h.pos)));
        case 'drop': return this.invokeMH(h.t, args.slice(0, h.pos).concat(args.slice(h.pos + h.n)));
        case 'collect': { const fix = parseMethodDesc(h.t.type).args.length - 1, et = h.at.slice(1); return this.invokeMH(h.t, args.slice(0, fix).concat([arr(et, args.slice(fix).map((v, i) => this.conv(v, pd.args[fix + i], et)))])); }
        case 'spread': { const a = args[args.length - 1]; return this.invokeMH(h.t, args.slice(0, -1).concat(a && a.A ? a.d : [])); }
        case 'permute': return this.invokeMH(h.t, h.order.map(i => args[i]));
        case 'const': return h.v;
        case 'invoker': return this.invokeMH(h.cs.target, args);
        case 'invoke': return this.invokeMH(args[0], args.slice(1));
      }
      throw new Bail('method handle adapter');
    }
    /** A handle that resolves other handles (lazy call-site linking) rather than being the final target. */
    isDispatcher(h) {
      const r = h.ref; if (!this.provider(r.owner) || h.kind !== 6) return false;
      return parseMethodDesc(r.desc).args.some(d => d.startsWith('Ljava/lang/invoke/'));
    }

    bootstrap(cf, r) {
      const bsm = (cf.attrs.BootstrapMethods || [])[r.bsm], h = bsm && cf.cp[bsm.ref]; if (!h || !h.ref) throw new Bail('bad bootstrap');
      const arg = i => {
        const c = cf.cp[i]; if (!c) return null;
        switch (c.tag) { case 7: return this.clsObj(c.name); case 16: return { MT: c.desc }; case 15: return this.handleOf(c); case 17: return box(this.condy(cf, c), c.desc); case 3: case 4: case 5: case 6: return box(c.v, 'IFJD'[c.tag - 3]); }
        return c.v;
      };
      return { h, args: bsm.args.map(arg) };
    }
    runBootstrap(cf, r, b, type) {
      const bd = parseMethodDesc(b.h.ref.desc).args, n = bd.length; let a = [{ LOOKUP: cf.name }, r.name, type].concat(b.args);
      if (n && bd[n - 1][0] === '[' && !(a.length === n && a[n - 1] && a[n - 1].A)) a = a.slice(0, n - 1).concat([arr(bd[n - 1].slice(1), a.slice(n - 1))]); // varargs bootstrap
      return this.invokeRef({ kind: b.h.kind, ref: b.h.ref }, a.map((v, i) => bd[i] && bd[i].length === 1 ? unbox(v) : v));
    }
    condy(cf, c) {
      if (this.condys.has(c)) return this.condys.get(c);
      const b = this.bootstrap(cf, c), n = b.h.ref.name; let v = unk(c.desc);
      if (this.provider(b.h.ref.owner)) v = this.conv(this.runBootstrap(cf, c, b, this.clsObj(d2c(c.desc))), parseMethodDesc(b.h.ref.desc).ret, c.desc);
      else if (b.h.ref.owner === 'java/lang/invoke/ConstantBootstraps') v = n === 'nullConstant' ? null : n === 'primitiveClass' ? this.clsObj(c.name) : n === 'invoke' ? this.conv(this.invokeMH(b.args[0], b.args.slice(1)), parseMethodDesc(b.args[0].type).ret, c.desc) : v;
      this.condys.set(c, v); return v;
    }
    indy(cf, r, pd, args) {
      const b = this.bootstrap(cf, r), o = b.h.ref.owner;
      if (o === 'java/lang/invoke/StringConcatFactory') {
        if (args.some(isU)) return unkObj(pd.ret);
        const one = k => pd.args[k].length === 1 ? fmtPrim(args[k], pd.args[k]) : jstr(args[k]); let out = '', ai = 0, ci = 1;
        if (b.h.ref.name === 'makeConcatWithConstants') for (const ch of String(b.args[0])) out += ch === '\u0001' ? one(ai++) : ch === '\u0002' ? jstr(b.args[ci++]) : ch;
        else args.forEach((_, k) => { out += one(k); });
        return out;
      }
      if (o === 'java/lang/invoke/LambdaMetafactory') return { LAM: b.args[1], cap: args };
      if (!this.provider(o)) return unk(pd.ret);
      let cs = this.sites.get(r);
      if (!cs) { cs = this.runBootstrap(cf, r, b, { MT: r.desc }); if (!cs || !cs.CS || !cs.target) throw new Bail('call site not resolved'); this.sites.set(r, cs); }
      return this.conv(this.invokeMH(cs.target, args), parseMethodDesc(cs.target.type).ret, pd.ret);
    }

    /** Peel adapters off a handle, tracking which incoming argument feeds which parameter. */
    peel(h, map) {
      for (let g = 0; h && g < 60; g++) switch (h.k) {
        case 'astype': h = h.t; break;
        case 'drop': map = map.slice(0, h.pos).concat(map.slice(h.pos + h.n)); h = h.t; break;
        case 'insert': map = map.slice(0, h.pos).concat(h.vals.map(v => ({ v })), map.slice(h.pos)); h = h.t; break;
        case 'permute': map = h.order.map(i => map[i]); h = h.t; break;
        case 'invoker': h = h.cs.target; break;
        default: return { h, map };
      }
      throw new Bail('method handle chain');
    }
    /** Work out which member an invokedynamic call really reaches, without calling it.
     *  constArgs holds a constant (or undefined) per argument. Result: {ok, kind, ref, map} or {ok, constant}. */
    resolveIndy(cf, r, constArgs) {
      this.steps = 0; this.limit = this.opts.clinitLimit; this.frames = [{ cls: cf.name, m: '<clinit>' }];
      try {
        if (this.spent > this.opts.totalBudget) return { ok: false, reason: 'emulation budget exhausted' };
        const pd = parseMethodDesc(r.desc), b = this.bootstrap(cf, r);
        if (!this.provider(b.h.ref.owner)) return { ok: false, reason: 'library bootstrap' };
        let cs = this.runBootstrap(cf, r, b, { MT: r.desc }); if (cs && cs.MH) cs = { target: cs };
        if (!cs || !cs.target) return { ok: false, reason: 'no call site' };
        let f = this.peel(cs.target, pd.args.map((_, i) => i));
        if (f.h.k === 'const') return { ok: true, constant: this.toConst(f.h.v) };
        if (f.h.k !== 'direct' || this.isDispatcher(f.h)) {
          const tags = pd.args.map((d, i) => constArgs && constArgs[i] !== undefined ? this.fromConst(constArgs[i]) : Object.assign(unkObj(d), { arg: i }));
          this.capture = true; let got = null;
          try { this.invokeMH(cs.target, tags); } catch (e) { if (!e.CAPTURE) throw e; got = e; } finally { this.capture = false; }
          if (!got) return { ok: false, reason: 'no target' };
          // match what reached the target back to the call's own arguments
          const used = new Set(); f = { h: got.CAPTURE, map: got.args.map((v, p) => {
            if (isU(v) && v.arg !== undefined) { used.add(v.arg); return v.arg; }
            for (let i = p; i < pd.args.length; i++) if (!used.has(i) && (tags[i] === v || (v && v.BOX && v.v === tags[i]))) { used.add(i); return i; }
            return { v };
          }) };
        }
        const map = f.map.map(m => typeof m === 'number' ? m : { c: this.toConst(unbox(m.v)) });
        return { ok: true, kind: f.h.kind, ref: f.h.ref, map };
      } catch (e) { return { ok: false, reason: this.why(e) }; } finally { this.capture = false; }
    }
  }

  root.UEmu = { Emulator, Bail, jhash };
})(typeof self !== 'undefined' ? self : this);
