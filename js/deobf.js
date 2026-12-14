/* Unjar — bytecode deobfuscator.
 *
 * Works on a control-flow graph, before decompilation. For each suspicious method it runs a
 * conditional constant propagation over locals and stack, and uses what it learns to:
 *   - replace decryptor calls, string tables and hidden call sites with their real values
 *   - remove opaque branches, unreachable code, junk exception handlers and dead stores
 *   - put strings back together that the code spells out one character at a time
 *   - undo control-flow flattening by threading each jump through the dispatcher
 *   - inline call proxies and constant getters
 * The result is ordinary bytecode again, laid out the way javac would, so the decompiler (or any
 * other tool, via the cleaned .jar export) can read it. Methods without signs of obfuscation are
 * returned exactly as they were. */
(function (root) {
  'use strict';
  const { disassemble, parseMethodDesc, parse } = root.UClass;
  const J = root.UJlib;
  const isW = d => d === 'J' || d === 'D';
  const INTS = 'IZBCS';
  const STR = 'Ljava/lang/String;';
  const INV = { 153: 154, 154: 153, 155: 156, 156: 155, 157: 158, 158: 157, 159: 160, 160: 159, 161: 162, 162: 161, 163: 164, 164: 163, 165: 166, 166: 165, 198: 199, 199: 198 };

  /* ---------- abstract values ---------- */
  const K = (t, c) => ({ k: true, t, c, w: t === 'J' || t === 'D' });          // known: I J F D S(tring) N(ull) A(rray)
  const U = d => ({ k: false, d: d || null, w: d === 'J' || d === 'D' });      // unknown, with a type descriptor when available
  const same = (a, b) => a === b || (a.k && b.k ? a.t === b.t && Object.is(a.c, b.c) : !a.k && !b.k && a.w === b.w && a.d === b.d);
  const join = (a, b) => same(a, b) ? a : a.w !== b.w ? null : U(a.w ? (a.d || a.t) : !a.k && !b.k && a.d === b.d ? a.d : a.k && b.k && a.t === b.t && 'IF'.includes(a.t) ? a.t : null);
  const wrap = (v, d) => { // plain JS constant -> abstract value
    if (v === null) return K('N', null); if (v === undefined) return U(d);
    if (typeof v === 'string') return K('S', v); if (typeof v === 'bigint') return K('J', v);
    if (typeof v === 'number') return K(d === 'D' || d === 'F' ? d : 'I', v);
    return v.arr ? K('A', v) : U(d);
  };

  function foldArith(op, a, b) {
    const L = J.L;
    if (op >= 96 && op <= 115) {
      const k = (op - 96) >> 2, t = 'IJFD'[op & 3], x = a.c, y = b.c;
      if (k > 2 && t !== 'F' && t !== 'D' && !y) return null;
      if (t === 'I') return K('I', k === 0 ? (x + y) | 0 : k === 1 ? (x - y) | 0 : k === 2 ? Math.imul(x, y) : k === 3 ? (x / y) | 0 : (x % y) | 0);
      const r = k === 0 ? x + y : k === 1 ? x - y : k === 2 ? x * y : k === 3 ? x / y : x % y; return K(t, t === 'J' ? L(r) : t === 'F' ? Math.fround(r) : r);
    }
    if (op >= 116 && op <= 119) { const t = 'IJFD'[op & 3]; return K(t, t === 'I' ? -a.c | 0 : t === 'J' ? L(-a.c) : -a.c); }
    if (op >= 120 && op <= 131) {
      if (op & 1) { const n = op <= 125 ? BigInt(b.c & 63) : 0n; return K('J', op === 121 ? L(a.c << n) : op === 123 ? a.c >> n : op === 125 ? L(BigInt.asUintN(64, a.c) >> n) : op === 127 ? a.c & b.c : op === 129 ? a.c | b.c : a.c ^ b.c); }
      const x = a.c, y = b.c; return K('I', op === 120 ? x << y : op === 122 ? x >> y : op === 124 ? (x >>> y) | 0 : op === 126 ? x & y : op === 128 ? x | y : x ^ y);
    }
    if (op >= 133 && op <= 147) {
      const from = op >= 145 ? 'I' : 'IIIJJJFFFDDD'[op - 133], to = 'JFDIFDIJDIJFBCS'[op - 133]; const v = a.c;
      switch (to) {
        case 'J': return from === 'I' ? K('J', BigInt(v)) : null; case 'I': return K('I', J.toInt(v)); case 'F': return K('F', Math.fround(Number(v))); case 'D': return K('D', Number(v));
        case 'B': return K('I', J.b8(v)); case 'C': return K('I', v & 0xffff); case 'S': return K('I', (v << 16) >> 16);
      }
    }
    if (op >= 148 && op <= 152) return K('I', a.c < b.c ? -1 : a.c > b.c ? 1 : a.c === b.c || a.c == b.c ? 0 : op === 149 || op === 151 ? -1 : 1); // eslint-disable-line eqeqeq
    return null;
  }
  const condHolds = (op, a, b) => {
    switch (op) {
      case 153: return a === 0; case 154: return a !== 0; case 155: return a < 0; case 156: return a >= 0; case 157: return a > 0; case 158: return a <= 0;
      case 159: return a === b; case 160: return a !== b; case 161: return a < b; case 162: return a >= b; case 163: return a > b; case 164: return a <= b;
    }
    return undefined;
  };
  const PURE_LIB = /^java\/lang\/(String\.(length|charAt|hashCode|indexOf|isEmpty|equals|substring|toLowerCase|toUpperCase|trim|concat|replace|valueOf|intern|toString|lastIndexOf|startsWith|endsWith|contains)|(Integer|Long|Short|Byte|Character|Float|Double|Math|StrictMath)\.\w+)$/;
  const IMPURE_LIB = /\.(getInteger|getLong|random|<init>|valueOf)$/;

  /* ---------- constant pool builder ---------- */
  class Pool {
    constructor(cp) { this.cp = cp.slice(); this.base = cp.length; this.map = new Map(); }
    add(key, mk, wide) {
      let i = this.map.get(key); if (i) return i;
      const e = mk(); i = this.cp.length; if (i > 65000) throw new Error('constant pool full'); this.cp.push(e); if (wide) this.cp.push(undefined); this.map.set(key, i); return i;
    }
    utf(v) { return this.add('u' + v, () => ({ tag: 1, v })); }
    str(v, note) { return this.add('s' + v, () => ({ tag: 8, a: this.utf(v), v, note })); }
    cls(n) { return this.add('c' + n, () => ({ tag: 7, a: this.utf(n), name: n })); }
    int(v) { return this.add('i' + v, () => ({ tag: 3, v })); }
    flt(v) { return this.add('f' + (Object.is(v, -0) ? '-0' : v), () => ({ tag: 4, v })); }
    lng(v) { return this.add('l' + v, () => ({ tag: 5, v }), true); }
    dbl(v) { return this.add('d' + (Object.is(v, -0) ? '-0' : v), () => ({ tag: 6, v }), true); }
    ref(tag, owner, name, desc, note) {
      return this.add(tag + owner + '.' + name + ':' + desc, () => { const a = this.cls(owner), b = this.add('n' + name + ':' + desc, () => ({ tag: 12, a: this.utf(name), b: this.utf(desc) })); return { tag, a, b, owner, name, desc, note }; });
    }
  }

  /* ---------- control-flow graph ---------- */
  let nextId = 0;
  const block = (src, h) => ({ id: nextId++, pc: src ? src.pc : -1, ins: [], t: null, h: h || (src ? src.h : []) });
  const cloneIns = x => Object.assign({}, x);
  const cloneTerm = t => Object.assign({}, t, t.cases ? { cases: t.cases.map(c => ({ key: c.key, to: c.to })) } : null);
  const cloneBlock = b => { const c = block(b); c.ins = b.ins.map(cloneIns); c.t = cloneTerm(b.t); return c; };
  function succs(b) {
    const t = b.t; if (t.k === 'goto') return [t.next]; if (t.k === 'if') return [t.next, t.to]; if (t.k === 'switch') return [...new Set(t.cases.map(c => c.to).concat([t.def]))]; return [];
  }
  function retarget(b, from, to) { const t = b.t; if (t.next === from) t.next = to; if (t.to === from) t.to = to; if (t.def === from) t.def = to; if (t.cases) for (const c of t.cases) if (c.to === from) c.to = to; }
  function reach(g) {
    const seen = new Set([g.entry]), q = [g.entry];
    while (q.length) { const b = q.pop(); for (const s of succs(b).concat(b.h.map(h => h.to))) if (!seen.has(s)) { seen.add(s); q.push(s); } }
    return seen;
  }
  function preds(blocks) { const p = new Map(); for (const b of blocks) p.set(b, []); for (const b of blocks) for (const s of succs(b)) if (p.has(s)) p.get(s).push(b); return p; }

  function buildGraph(cf, m) {
    const code = m.code.code, ins = disassemble(code); if (!ins.length) return null;
    const at = new Map(); ins.forEach((x, i) => at.set(x.pc, i));
    const lead = new Set([0]);
    for (let i = 0; i < ins.length; i++) {
      const x = ins[i]; if (x.invalid || x.op === 168 || x.op === 169 || x.op === 201) return null;
      const nx = i + 1 < ins.length ? ins[i + 1].pc : null;
      if (x.target !== undefined && x.target !== null && (INV[x.op] || x.op === 167 || x.op === 200)) { lead.add(x.target); if (nx !== null) lead.add(nx); }
      else if (x.cases) { x.cases.forEach(c => lead.add(c.target)); lead.add(x.def); if (nx !== null) lead.add(nx); }
      else if ((x.op >= 172 && x.op <= 177) || x.op === 191) { if (nx !== null) lead.add(nx); }
    }
    const exc = m.code.exc; for (const e of exc) { lead.add(e.start); if (at.has(e.end)) lead.add(e.end); lead.add(e.handler); }
    for (const p of lead) if (!at.has(p)) return null;
    const pcs = [...lead].sort((a, b) => a - b), bl = new Map(); for (const p of pcs) { const b = block(); b.pc = p; bl.set(p, b); }
    pcs.forEach((p, n) => {
      const b = bl.get(p), endPc = n + 1 < pcs.length ? pcs[n + 1] : Infinity;
      b.h = exc.map((e, i) => p >= e.start && p < e.end ? { type: e.type, to: bl.get(e.handler), r: i } : null).filter(Boolean);
      let i = at.get(p);
      for (; i < ins.length && ins[i].pc < endPc; i++) {
        const x = ins[i], end = i + 1 < ins.length ? ins[i + 1].pc : code.length;
        if (INV[x.op]) b.t = { k: 'if', op: x.op, to: bl.get(x.target), next: bl.get(end), pc: x.pc };
        else if (x.op === 167 || x.op === 200) b.t = { k: 'goto', next: bl.get(x.target), pc: x.pc };
        else if (x.cases) b.t = { k: 'switch', cases: x.cases.map(c => ({ key: c.key, to: bl.get(c.target) })), def: bl.get(x.def), pc: x.pc };
        else if ((x.op >= 172 && x.op <= 177) || x.op === 191) b.t = { k: x.op === 191 ? 'throw' : 'ret', op: x.op, pc: x.pc };
        else if (x.op !== 0) b.ins.push({ op: x.op, idx: x.idx, val: x.val, inc: x.inc, cpi: x.cpi, atype: x.atype, dims: x.dims, pc: x.pc, raw: code.subarray(x.pc, end) });
      }
      if (!b.t) { const nx = bl.get(endPc); b.t = nx ? { k: 'goto', next: nx } : null; }
    });
    for (const b of bl.values()) if (!b.t || (b.t.k === 'if' && !b.t.next)) return null;
    return { entry: bl.get(0), cf, m, order: [...bl.values()] };
  }

  /** Text that no person would type: control or exotic characters, Base64 or hex blobs, or symbol soup. */
  function scrambled(v) {
    if (!v) return false; if (/[^\x20-\x7e\r\n\t\u00a0-\u024f\u0400-\u04ff\u2010-\u2026\u3040-\u30ff\u4e00-\u9fff\uac00-\ud7a3\u00a7]/.test(v)) return true;
    if (v.length >= 8 && v.length % 4 === 0 && /^[A-Za-z0-9+/]+={0,2}$/.test(v) && (/[=+/]$/.test(v) || (/[A-Z]/.test(v) && /[a-z]/.test(v) && /\d/.test(v)))) return true;
    if (v.length >= 8 && v.length % 2 === 0 && /^[0-9a-fA-F]+$/.test(v)) return true;
    if (v.length < 4) return false; const sym = (v.match(/[^A-Za-z0-9 _.:\/,'-]/g) || []).length; return sym / v.length > 0.3;
  }

  /* ---------- engine ---------- */
  class Deobfuscator {
    /** classes: Map name -> classfile. opts: {emulator, budgetMs, nameScore(name), measure(cf, method) -> goto count} */
    constructor(classes, emu, opts) {
      this.classes = classes; this.emu = emu; this.opts = Object.assign({ nameScore: () => 0, maxBlocks: 6000 }, opts || {});
      this.writers = new Map();       // "owner.name:desc" -> true when written outside its own <clinit>
      this.signals = new Map();       // class -> {kind: count}
      this.suspect = new Map();       // method object -> true
      this.cache = new Map(); this.facts = new Map(); this.statics = new Map(); this.shape = new Map(); this.indy = new Map(); this.hiddenIn = new Map();
      this.totals = {}; this.program = {}; this.owners = new Map(); this.helpers = new Set(); this.sites = []; this.maybe = new Map(); this.act = new Map();
      this.dirty = false;
    }

    /* -- pre-scan, fed by the analyzer while it walks the bytecode anyway -- */
    scanMethod(cf, m, ins) {
      const cp = cf.cp, sig = k => { let s = this.signals.get(cf.name); if (!s) this.signals.set(cf.name, s = {}); s[k] = (s[k] || 0) + 1; this.program[k] = (this.program[k] || 0) + 1; this.suspect.set(m, true); };
      const isK = x => x && ((x.op >= 2 && x.op <= 17) || (x.op >= 18 && x.op <= 20 && cp[x.cpi] && cp[x.cpi].tag <= 6));
      const stores = new Map(); let sw = false, run = 0;
      for (let i = 0; i < ins.length; i++) {
        const x = ins[i], op = x.op;
        if (op === 179) { const r = cp[x.cpi]; if (r && !(m.name === '<clinit>' && r.owner === cf.name)) this.writers.set(r.owner + '.' + r.name + ':' + r.desc, true); }
        else if (op >= 96 && op <= 131 && isK(ins[i - 1]) && (isK(ins[i - 2]) || (op >= 116 && op <= 119 && false))) sig('arith');
        else if (op >= 133 && op <= 147 && isK(ins[i - 1]) && ins[i - 1].op >= 18 && !(op === 133 || op === 134 || op === 135)) sig('arith');
        else if (op === 184) {
          const r = cp[x.cpi]; if (!r || !this.classes.has(r.owner)) continue; if (this.opts.nameScore(r.name) >= 0.8) this.sites.push([cf.name, m, r.owner, r.name, r.desc, 'proxy']); const rt = r.desc.slice(r.desc.indexOf(')') + 1);
          if (rt === 'I' && this.opts.nameScore(r.name) >= 0.5) this.helpers.add(r.owner + '.' + r.name + r.desc);
          if ((rt === STR || rt === 'Ljava/lang/Object;') && r.desc[1] !== ')' && ins[i - 1] && (isK(ins[i - 1]) || (ins[i - 1].op >= 18 && ins[i - 1].op <= 19) || (op === 184 && ins[i - 1].op >= 96 && ins[i - 1].op <= 147))) this.sites.push([cf.name, m, r.owner, r.name, r.desc, 'decrypt']);
          else if ((rt === '[B' || rt === '[C') && r.desc[1] === ')') this.sites.push([cf.name, m, r.owner, r.name, r.desc, 'bytes']);
        } else if (op === 186) {
          const r = cp[x.cpi], b = r && (cf.attrs.BootstrapMethods || [])[r.bsm], h = b && cp[b.ref]; if (h && h.ref && this.classes.has(h.ref.owner)) { sig('indy'); this.helpers.add(h.ref.owner + '.' + h.ref.name + h.ref.desc); }
        } else if (op === 178) { // own static used straight in a branch or in arithmetic
          const r = cp[x.cpi], n = ins[i + 1]; if (r && n && this.classes.has(r.owner) && r.desc.length === 1 && ((n.op >= 153 && n.op <= 158) || (isK(n) && ins[i + 2] && ((ins[i + 2].op >= 120 && ins[i + 2].op <= 131) || (ins[i + 2].op >= 159 && ins[i + 2].op <= 164)))) && this.opts.nameScore(r.name) >= 0.5) sig('field');
          else if (r && (r.desc === '[Ljava/lang/String;' || r.desc === STR) && this.classes.has(r.owner) && (r.desc === STR || isK(n)) && this.opts.nameScore(r.name) >= 0.5) sig('table');
        } else if ((op === 54 || (op >= 59 && op <= 62)) && isK(ins[i - 1])) { const c = ins[i - 1].op >= 18 ? cp[ins[i - 1].cpi] : null, e = stores.get(x.idx) || [0, 0, 0]; e[0]++; if (c && c.tag === 3 && Math.abs(c.v) > 65535 && Math.abs(c.v) < 0x7fffffff) e[1]++; stores.set(x.idx, e); }
        else if (op === 170 || op === 171) { // a switch on the local itself, or on local ^ key
          sw = true; let k = i - 1; if (ins[k] && ins[k].op === 130) k -= 2; if (ins[k] && (ins[k].op === 21 || (ins[k].op >= 26 && ins[k].op <= 29))) { const e = stores.get(ins[k].idx) || [0, 0, 0]; if (x.cases.some(q => Math.abs(q.key) > 65535)) e[2] += 3; stores.set(ins[k].idx, e); }
        } else if ((op === 159 || op === 160) && isK(ins[i - 1]) && ins[i - 1].op >= 18 && Math.abs((cp[ins[i - 1].cpi] || {}).v) < 0x7fffffff && ins[i - 2] && (ins[i - 2].op === 21 || (ins[i - 2].op >= 26 && ins[i - 2].op <= 29))) { const e = stores.get(ins[i - 2].idx) || [0, 0, 0]; e[2]++; stores.set(ins[i - 2].idx, e); }
        else if (op === 191 && i && ins[i - 1].op === 1) sig('throw');
        // text spelled out: sb.append('h'); sb.append('t'); ... or new String(new char[]{'h', 't', ...})
        if (op === 182) { const r = cp[x.cpi]; if (r && r.name === 'append' && /^java\/lang\/StringBu/.test(r.owner) && r.desc[1] === 'C' && (isK(ins[i - 1]) || (ins[i - 1] && ins[i - 1].op === 146 && (isK(ins[i - 2]) || (ins[i - 2] && ins[i - 2].op >= 96 && ins[i - 2].op <= 131 && isK(ins[i - 3])))))) { if (++run === 5) sig('spell'); } else run = 0; }
        else if (op === 85) run++; else if ((op === 183 || op === 184) && run >= 4) { const r = cp[x.cpi]; if (r && r.owner === 'java/lang/String' && r.desc.startsWith('([C)')) { sig('spell'); run = 0; } }
        else if (op >= 153 && op <= 177) run = 0;
      }
      for (const [, n] of stores) if (n[1] >= 3 && n[2] >= 3) { sig('state'); break; } else if (n[0] >= 4 && sw) this.maybe.set(m, cf.name); // small state numbers count only next to other evidence
      for (const e of m.code.exc) {
        const i = ins.findIndex(x => x.pc === e.handler), x = ins[i], y = ins[i + 1]; if (!x) continue;
        if (x.op === 191) sig('handler'); else if (y && y.op === 191 && x.op === 184) sig('handler'); else if (x.op === 87) this.suspect.set(m, true);
      }
    }
    /** Weigh the evidence. Ordinary code must come out untouched, so each signal is checked before it counts. */
    finishScan() {
      const bump = (c, m, k) => { let q = this.signals.get(c); if (!q) this.signals.set(c, q = {}); q[k] = (q[k] || 0) + 1; this.program[k] = (this.program[k] || 0) + 1; this.suspect.set(m, true); }, ok = new Map();
      for (const [c, m, o, n, d, k] of this.sites) {
        const key = k + o + '.' + n + d; if (!ok.has(key)) ok.set(key, k === 'decrypt' ? this.decryptorLike(o, n, d) && this.encryptedInput(o, n, d) : k === 'proxy' ? this.forwards(o, n, d) : this.opts.nameScore(n) >= 0.5 && this.generator(o, n, d));
        if (ok.get(key)) { bump(c, m, k); if (k !== 'proxy') this.helpers.add(o + '.' + n + d); }
      }
      // one short-named forwarding helper is a habit, a whole set of them is a protector
      const hosts = new Map(); for (const [k, v] of ok) if (v && k.startsWith('proxy')) { const h = k.slice(5, k.indexOf('.')); hosts.set(h, (hosts.get(h) || 0) + 1); }
      if (![...hosts.values()].some(n => n >= 4)) { for (const q of this.signals.values()) delete q.proxy; delete this.program.proxy; }
      let sum = 0, hot = 0; for (const c of this.signals.keys()) { const w = this.evidence(c); sum += w; if (w >= 2) hot++; }
      this.dirty = hot > 0; this.wide = hot > 1 && hot >= this.classes.size * 0.25 || this.classes.size < 4 && hot > 0;
      if (this.dirty) for (const [m, c] of this.maybe) if (this.active(c)) bump(c, m, 'state');
      return [...this.signals.keys()].filter(c => this.active(c));
    }
    evidence(c) { const q = this.signals.get(c) || {}; return 2 * ((q.decrypt || 0) + (q.indy || 0) + (q.bytes || 0) + (q.state || 0) + (q.spell || 0)) + (q.handler || 0) + (q.throw || 0) + (q.field || 0) + (q.table || 0) + 0.34 * (q.arith || 0) + 0.5 * (q.proxy || 0); }
    forwards(o, n, d) { const was = this.dirty; this.dirty = true; const s = this.shapeOf(o, n, d); this.dirty = was; if (!was) this.shape.delete(o + '.' + n + d); return !!s && s.k === 'proxy'; }
    /** Is this class obfuscated (or part of an archive that mostly is)? Nothing is rewritten in classes that are not. */
    active(c) { let v = this.act.get(c); if (v === undefined) { v = this.evidence(c) >= 2 || (!!this.wide && this.evidence(c) > 0); this.act.set(c, v); } return v; }
    /** Are the literals handed to this helper scrambled? A parser or formatter takes readable text, a decryptor does not. */
    encryptedInput(o, n, d) {
      if (!/Ljava\/lang\/String;.*\)/.test(d)) return this.opts.nameScore(n) >= 0.5; let bad = 0, all = 0;
      for (const [c, m, o2, n2, d2] of this.sites) {
        if (o2 !== o || n2 !== n || d2 !== d || all >= 40) continue; const cf = this.cfOf(c), ins = disassemble(m.code.code);
        for (let i = 1; i < ins.length; i++) { const r = cf.cp[ins[i].cpi]; if (ins[i].op !== 184 || !r || r.owner !== o || r.name !== n || r.desc !== d) continue; let lit = null; for (let k = i - 1; k >= 0 && k > i - 8; k--) { const q = cf.cp[ins[k].cpi]; if ((ins[k].op === 18 || ins[k].op === 19) && q && q.tag === 8) lit = q.v; else if (ins[k].op >= 153 || (ins[k].op >= 54 && ins[k].op <= 86)) break; } if (lit === null) continue; all++; if (scrambled(lit)) bad++; }
      }
      return all > 0 && bad / all > 0.5;
    }
    /** A method that only builds and returns a constant array. */
    generator(o, n, d) { const t = this.emu.methodOf(o, n, d); if (!t || !t.m.code) return false; return disassemble(t.m.code.code).every(x => x.op <= 20 || x.op === 188 || x.op === 89 || x.op === 84 || x.op === 85 || x.op === 176 || x.op === 178 || (x.op >= 96 && x.op <= 147) || x.op === 182); }

    /* -- knowledge about the program -- */
    cfOf(n) { return this.classes.get(n) || null; }
    staticsOf(n) { if (!this.statics.has(n)) this.statics.set(n, this.emu.staticsOf(n)); return this.statics.get(n); }
    plainStrings(cf) { let s = this.hiddenIn.get(cf); if (!s) { s = new Set(); for (const c of cf.cp) if (c && c.tag === 8) s.add(c.v); this.hiddenIn.set(cf, s); } return s; }
    /** Value of a static field that only its own <clinit> writes. */
    frozen(r) {
      const owner = this.emu.fieldOwner(r.owner, r.name + ':' + r.desc); if (!owner) return undefined; const cf = this.cfOf(owner), f = cf && cf.fields.find(f => f.name === r.name && f.desc === r.desc);
      if (!f || f.attrs.ConstantValue || this.writers.has(owner + '.' + r.name + ':' + r.desc)) return undefined;
      const obf = this.opts.nameScore(r.name) >= 0.5 || (f.access & 0x1000);
      if (r.desc.length === 1 && !(obf && this.dirty)) return undefined; if (r.desc.length > 1 && !/^(\[*Ljava\/lang\/String;|\[+[BCIJ])$/.test(r.desc)) return undefined;
      const s = this.staticsOf(owner), v = s ? s[r.name + ':' + r.desc] : undefined; if (v === undefined || v === null) return undefined;
      return { v, cf };
    }
    /** Tiny static helpers: identity, constant, proxy. Null when the body does anything else. */
    shapeOf(owner, name, desc) {
      const key = owner + '.' + name + desc; if (this.shape.has(key)) return this.shape.get(key); this.shape.set(key, null);
      const cf = this.cfOf(owner), m = cf && cf.methods.find(x => x.name === name && x.desc === desc); let s = null;
      if (m && m.code && (m.access & 8) && m.code.code.length < 80 && !m.code.exc.length) {
        const ins = disassemble(m.code.code).filter(x => x.op), pd = parseMethodDesc(desc); let i = 0, slot = 0, ok = true;
        const isLoad = (x, d, n) => x && x.idx === n && (INTS.includes(d) ? x.op === 21 || (x.op >= 26 && x.op <= 29) : d === 'J' ? x.op === 22 || (x.op >= 30 && x.op <= 33) : d === 'F' ? x.op === 23 || (x.op >= 34 && x.op <= 37) : d === 'D' ? x.op === 24 || (x.op >= 38 && x.op <= 41) : x.op === 25 || (x.op >= 42 && x.op <= 45));
        const last = ins[ins.length - 1], nw = ins[0] && ins[0].op === 187 && ins[1] && ins[1].op === 89; if (nw) i = 2;
        for (const d of pd.args) { if (!isLoad(ins[i], d, slot)) { ok = false; break; } i++; if (ins[i] && ins[i].op === 192) i++; slot += isW(d) ? 2 : 1; }
        const rest = ins.slice(i), syn = !!(m.access & 0x1000), obf = this.opts.nameScore(name) >= 0.8;
        if (ok && last && last.op >= 172 && last.op <= 177) {
          if (pd.args.length === 1 && rest.length === 1 && pd.ret === pd.args[0]) s = { k: 'identity' };
          else if ((rest.length === 2 || (rest.length === 3 && rest[1].op === 192)) && (syn || (obf && this.dirty))) {
            const x = rest[0], r = cf.cp[x.cpi];
            if (x.op >= 178 && x.op <= 185 && r && r.name && !(r.owner === owner && r.name === name && r.desc === desc) && (nw ? x.op === 183 && r.name === '<init>' : x.op !== 183)) {
              const need = (x.op === 178 || x.op === 184 || nw ? [] : ['L' + r.owner + ';']).concat(x.op >= 182 ? parseMethodDesc(r.desc).args : x.op === 179 || x.op === 181 ? [r.desc] : []);
              if (need.length === pd.args.length && need.every((d, j) => d.length === 1 ? d === pd.args[j] || (INTS.includes(d) && INTS.includes(pd.args[j])) : pd.args[j].length > 1)) s = { k: 'proxy', op: x.op, r, nw, cast: rest.length === 3 ? cf.cp[rest[1].cpi].name : null };
            }
          }
        }
        if (!s && !pd.args.length && obf && this.dirty && pd.ret !== 'V' && ins.length < 24 && ins.slice(0, -1).every(x => (x.op >= 2 && x.op <= 20) || (x.op >= 96 && x.op <= 147))) s = { k: 'const' };
      }
      this.shape.set(key, s); return s;
    }
    arithOnly(owner, name, desc) { // hash-style helper: numbers in, number out, nothing else touched
      const key = '#' + owner + '.' + name + desc; if (this.shape.has(key)) return this.shape.get(key);
      const t = this.emu.methodOf(owner, name, desc); let ok = false;
      if (t && t.m.code && t.m.code.code.length < 600 && /^\([IJBCSZ]+\)[IJBCSZ]$/.test(desc)) {
        const ins = disassemble(t.m.code.code), self = t.cf.name; let ops = 0;
        ok = ins.every(x => { if (x.op >= 96 && x.op <= 152) ops++; return x.op < 178 || (x.op === 178 && t.cf.cp[x.cpi].owner === self) || x.op === 200 || (x.op === 184 && (t.cf.cp[x.cpi].owner === self || /^java\/lang\/(Integer|Long|Math)$/.test(t.cf.cp[x.cpi].owner))); }) && ops > 1 && this.opts.nameScore(name) >= 0.5;
      }
      this.shape.set(key, ok); return ok;
    }
    /** Does this method (or a helper it calls) work on characters, bytes, tables or ciphers the way a string decryptor does? */
    decryptorLike(owner, name, desc, depth) {
      const key = '@' + owner + '.' + name + desc; if (this.shape.has(key)) return this.shape.get(key); this.shape.set(key, false);
      const t = this.emu.methodOf(owner, name, desc); let ok = false;
      const ins = t && t.m.code ? disassemble(t.m.code.code) : [];
      // a helper counts only when this method hands its own argument on, not when it merely uses an encrypted literal itself
      const passes = k => { let load = false; for (let q = k - 1; q >= 0 && q > k - 8; q--) { const y = ins[q], c = t.cf.cp[y.cpi]; if ((y.op === 18 || y.op === 19) && c && c.tag === 8) return false; if (y.op === 184 && c && /^\(\)\[[BC]$/.test(c.desc)) return false; if (y.op >= 21 && y.op <= 45) load = true; if (y.op >= 153) break; } return load; };
      for (let k = 0; k < ins.length; k++) {
        const x = ins[k], op = x.op, r = t.cf.cp[x.cpi];
        if (op === 51 || op === 52 || op === 84 || op === 85) ok = true;
        else if (op === 178 && /^\[(Ljava\/lang\/String;|[BCIJ])$/.test(r.desc)) ok = true;
        else if (op >= 182 && op <= 185 && r) ok = /^javax\/crypto\/|^java\/util\/Base64/.test(r.owner) || (r.owner === 'java/lang/String' && (/^(charAt|toCharArray|getBytes|chars)$/.test(r.name) || (r.name === '<init>' && r.desc[1] === '['))) || (r.name === 'reverse' && r.owner.startsWith('java/lang/StringBu')) || ((depth || 0) < 3 && this.classes.has(r.owner) && passes(k) && this.decryptorLike(r.owner, r.name, r.desc, (depth || 0) + 1));
        else if (op === 186) { const b = (t.cf.attrs.BootstrapMethods || [])[r.bsm], h = b && t.cf.cp[b.ref]; ok = !!(h && h.ref && this.classes.has(h.ref.owner)) && passes(k); }
        if (ok) break;
      }
      this.shape.set(key, ok); return ok;
    }
    /** Constant result of a static in-archive call, or undefined. */
    evalCall(r, args, env) {
      const pd = parseMethodDesc(r.desc); if (pd.ret === 'V' || args.some(a => !a.k)) return undefined;
      const prim = pd.ret.length === 1, bytesy = /^\[([BCIJ]|Ljava\/lang\/String;)$/.test(pd.ret);
      if (!prim && pd.ret !== STR && pd.ret !== 'Ljava/lang/Object;' && !bytesy) return undefined;
      if (!args.length && !bytesy && !(this.shapeOf(r.owner, r.name, r.desc) || {}).k) return undefined;
      if (prim && args.length && !(env.dirty && this.arithOnly(r.owner, r.name, r.desc))) return undefined;
      if (bytesy && !this.dirty) return undefined;
      if (!prim && !bytesy && args.length && !this.decryptorLike(r.owner, r.name, r.desc)) return undefined;
      const res = this.emu.evalStatic(r.owner, r.name, r.desc, args.map(a => a.c), { cls: env.cf.name.replace(/\//g, '.'), method: env.m.name });
      if (!res.ok || res.value === null || res.value === undefined) return undefined;
      if (typeof res.value === 'string' && args.some(a => a.t === 'S' && a.c === res.value)) return undefined; // not a decryptor, just a pass-through
      return wrap(res.value, pd.ret);
    }

    /* -- constant propagation -- */
    analyze(g, env) {
      const ins = new Map(), q = [], inQ = new Set();
      const push = b => { if (!inQ.has(b)) { inQ.add(b); q.push(b); } };
      const flow = (to, l, s) => {
        const o = ins.get(to);
        if (!o) { ins.set(to, { l: l.slice(), s: s.slice(), n: 1 }); push(to); return; }
        if (o.s.length !== s.length) { env.bad = true; return; }
        let ch = false;
        for (let i = 0; i < s.length; i++) if (!same(o.s[i], s[i])) { const j = join(o.s[i], s[i]); if (!j) { env.bad = true; return; } if (!same(j, o.s[i])) { o.s[i] = j; ch = true; } }
        for (let i = 0; i < o.l.length; i++) { const a = o.l[i], b = l[i]; if (a === undefined || a === b) continue; if (b === undefined) { o.l[i] = undefined; ch = true; continue; } if (!same(a, b)) { const j = join(a, b); if (!j || !same(j, a)) { o.l[i] = j || undefined; ch = true; } } }
        if (ch) push(to);
      };
      const l0 = new Array(env.maxLocals + 2).fill(undefined); let n = 0; if (!(env.m.access & 8)) l0[n++] = U('L' + env.cf.name + ';');
      parseMethodDesc(env.m.desc).args.forEach((d, i) => { l0[n] = env.params && env.params[i] !== undefined ? wrap(env.params[i], d) : U(d); n += isW(d) ? 2 : 1; });
      flow(g.entry, l0, []); let steps = 0;
      while (q.length && !env.bad) {
        const b = q.shift(); inQ.delete(b); if (++steps > 60000) { env.bad = true; break; }
        const st = ins.get(b), l = st.l.slice(), s = st.s.slice();
        this.exec(b, l, s, env, b.h.length ? ll => { for (const h of b.h) flow(h.to, ll, [U(h.type ? 'L' + h.type + ';' : 'Ljava/lang/Throwable;')]); } : null, null);
        if (env.bad) break;
        for (const e of this.edges(b, l, s)) flow(e.to, e.l, e.s);
      }
      return env.bad ? null : ins;
    }
    /** Outgoing edges actually taken, given the state at the end of the block. */
    edges(b, l, s0) {
      const t = b.t, s = s0.slice();
      if (t.k === 'goto') return [{ to: t.next, l, s }];
      if (t.k === 'ret' || t.k === 'throw') return [];
      const refine = (v, c) => { if (v.k || v.w) return l; const i = l.indexOf(v); if (i < 0) return l; const n = l.slice(); for (let q = i; q < n.length; q++) if (n[q] === v) n[q] = K('I', c); return n; };
      if (t.k === 'if') {
        const d = this.decide(b, s); const two = t.op >= 159 && t.op <= 166, y = two ? s.pop() : null, x = s.pop();
        if (d !== undefined) return [{ to: d, l, s }];
        let lt = l, ln = l; // equality tells us the value on one side
        if (t.op === 153) lt = refine(x, 0); else if (t.op === 154) ln = refine(x, 0);
        else if (t.op === 159 && y.k) lt = refine(x, y.c); else if (t.op === 160 && y.k) ln = refine(x, y.c);
        return [{ to: t.to, l: lt, s }, { to: t.next, l: ln, s }];
      }
      const d = this.decide(b, s), x = s.pop(); if (d !== undefined) return [{ to: d, l, s }];
      const cnt = new Map(); for (const c of t.cases) cnt.set(c.to, (cnt.get(c.to) || 0) + 1);
      return t.cases.map(c => ({ to: c.to, l: cnt.get(c.to) === 1 && c.to !== t.def ? refine(x, c.key) : l, s })).concat([{ to: t.def, l, s }]);
    }
    /** Where a conditional goes when its operands are known; undefined otherwise. */
    decide(b, s) {
      const t = b.t, x = s[s.length - 1];
      if (t.k === 'switch') { if (!x.k) return undefined; const c = t.cases.find(c => c.key === x.c); return c ? c.to : t.def; }
      if (t.k !== 'if') return undefined;
      if (t.op === 198 || t.op === 199) { const nul = x.k ? x.t === 'N' : x.nn ? false : undefined; return nul === undefined ? undefined : nul === (t.op === 198) ? t.to : t.next; }
      if (t.op === 165 || t.op === 166) { const y = s[s.length - 2]; const eq = x.k && y.k && x.t === 'N' && y.t === 'N' ? true : undefined; return eq === undefined ? undefined : eq === (t.op === 165) ? t.to : t.next; }
      if (t.op >= 159) { const a = s[s.length - 2]; return x.k && a.k ? (condHolds(t.op, a.c, x.c) ? t.to : t.next) : undefined; }
      return x.k ? (condHolds(t.op, x.c) ? t.to : t.next) : undefined;
    }

    /** Symbolically run one block. thrown(locals) fires before anything that can raise; rec(i, x, inputs, outputs) reports each step. */
    exec(b, l, s, env, thrown, rec) {
      const cp = env.pool.cp; let fresh = true;
      const bad = () => { env.bad = true; };
      for (let i = 0; i < b.ins.length; i++) {
        const x = b.ins[i], op = x.op; let inp = [], out = [], may = false;
        const pop = () => { const v = s.pop(); if (!v) { bad(); return U(null); } inp.unshift(v); return v; };
        if (op === 'K') out = [x.v];
        else if (op === 'POP') pop();
        else if (op === 'DUP') { const v = pop(); out = [v, v]; }
        else if (op === 'SWAP') { const a = pop(), c = pop(); out = [a, c]; }
        else if (op === 1) out = [K('N', null)];
        else if (op <= 17 && op >= 2) out = [op <= 8 ? K('I', op - 3) : op <= 10 ? K('J', BigInt(op - 9)) : op <= 13 ? K('F', op - 11) : op <= 15 ? K('D', op - 14) : K('I', x.val)];
        else if (op <= 20) { const c = cp[x.cpi]; out = [!c ? U(null) : c.tag === 3 ? K('I', c.v) : c.tag === 4 ? K('F', c.v) : c.tag === 5 ? K('J', c.v) : c.tag === 6 ? K('D', c.v) : c.tag === 8 ? K('S', c.v) : U(c.tag === 7 ? 'Ljava/lang/Class;' : c.desc && c.tag === 17 ? c.desc : null)]; may = !!c && c.tag > 8; }
        else if (op <= 45) { const v = l[x.idx]; const w = op === 22 || op === 24 || (op >= 30 && op <= 33) || (op >= 38 && op <= 41); out = [v || (w ? U(op === 22 || op <= 33 ? 'J' : 'D') : U(null))]; }
        else if (op <= 53) { const ix = pop(), a = pop(); may = true; const t = 'IJFDLBCS'[op - 46]; let r; if (a.k && a.t === 'A' && ix.k && ix.c >= 0 && ix.c < a.c.d.length) r = wrap(a.c.d[ix.c], t === 'L' ? a.c.t : t === 'F' || t === 'D' || t === 'J' ? t : 'I'); else r = U(t === 'L' ? (a.d && a.d[0] === '[' ? a.d.slice(1) : null) : t); if (r.k && r.t === 'N') r = U(null); x.tbl = r.k; out = [r]; }
        else if (op <= 78) { const v = pop(); if (l[x.idx] !== v) { l[x.idx] = v; if (v.w) l[x.idx + 1] = undefined; if (x.idx && l[x.idx - 1] && l[x.idx - 1].w) l[x.idx - 1] = undefined; fresh = true; } }
        else if (op <= 86) { pop(); pop(); pop(); may = true; }
        else if (op === 87) { pop(); x.op = 'POP'; }
        else if (op === 88) { const v = pop(); if (!v.w) { pop(); if (rec) bad(); else { b.ins.splice(i, 1, { op: 'POP', pc: x.pc }, { op: 'POP', pc: x.pc }); s.push(...inp); i--; continue; } } else x.op = 'POP'; }
        else if (op === 89) { const v = pop(); out = [v, v]; x.op = 'DUP'; }
        else if (op === 92 && s.length && s[s.length - 1].w) { const v = pop(); out = [v, v]; x.op = 'DUP'; }
        else if (op <= 94) { // the remaining dup forms, kept as they are
          const a = pop(), c = pop(); if (op === 90) out = [a, c, a];
          else if (op === 91) { if (c.w) out = [a, c, a]; else { const d = pop(); out = [a, d, c, a]; } }
          else if (op === 92) out = [c, a, c, a];
          else if (op === 93) { if (a.w) out = [a, c, a]; else { const d = pop(); out = [c, a, d, c, a]; } }
          else if (a.w && c.w) out = [a, c, a]; else if (a.w) { const d = pop(); out = [a, d, c, a]; } else { const d = pop(); if (d.w) out = [c, a, d, c, a]; else { const e = pop(); out = [c, a, e, d, c, a]; } }
        } else if (op === 95) { const a = pop(), c = pop(); out = [a, c]; }
        else if (op <= 131 && op !== 132) {
          const un = op >= 116 && op <= 119, y = un ? null : pop(), a = pop(), t = op >= 120 ? (op & 1 ? 'J' : 'I') : 'IJFD'[op & 3]; let r = null;
          if (a.k && (un || y.k)) r = foldArith(op, a, y);
          else if (!un && (op === 126 || op === 104) && ((y.k && y.c === 0) || (a.k && a.c === 0))) r = K('I', 0); // x & 0, x * 0
          else if (op === 130 && a === y && !a.k) r = K('I', 0); else if (op === 100 && a === y && !a.k) r = K('I', 0);
          else if (!un && op === 112 && y.k && Math.abs(y.c) === 1) r = K('I', 0); // x % 1
          if (!r && (op === 108 || op === 109 || op === 112 || op === 113) && !(y.k && y.c)) may = true; out = [r || U(t)];
        } else if (op === 132) { const v = l[x.idx]; inp = []; l[x.idx] = v && v.k ? K('I', (v.c + x.inc) | 0) : U('I'); fresh = true; }
        else if (op <= 147) { const a = pop(); out = [(a.k && foldArith(op, a)) || U('JFDIFDIJDIJF'[op - 133] || 'I')]; }
        else if (op <= 152) { const y = pop(), a = pop(); out = [a.k && y.k ? foldArith(op, a, y) : U('I')]; }
        else if (op === 178) { const r = cp[x.cpi]; const f = x.fz !== undefined ? x.fz : (x.fz = this.frozen(r) || null); out = [f ? wrap(f.v, r.desc) : U(r.desc)]; may = !f; }
        else if (op === 179) { pop(); may = true; }
        else if (op === 180) { pop(); out = [U(cp[x.cpi].desc)]; may = true; }
        else if (op === 181) { pop(); pop(); may = true; }
        else if (op >= 182 && op <= 185) {
          const r = cp[x.cpi], pd = x.pd || (x.pd = parseMethodDesc(r.desc)); for (let k = 0; k < pd.args.length; k++) pop(); const args = inp.slice(); const self = op === 184 ? null : pop();
          may = true; let v; x.ev = false;
          if (op === 184 && this.classes.has(r.owner)) { v = this.evalCall(r, args, env); if (!v && args.length === 1 && (this.shapeOf(r.owner, r.name, r.desc) || {}).k === 'identity') { v = args[0]; x.idn = true; } }
          else if (env.dirty && args.every(a => a.k && a.t !== 'A') && (!self || (self.k && self.t === 'S')) && PURE_LIB.test(r.owner + '.' + r.name) && !IMPURE_LIB.test(r.name === 'valueOf' && pd.ret === STR ? '' : '.' + r.name)) v = this.libCall(op, r, self, args, pd);
          if (v && v.k) { x.ev = true; may = false; }
          if (op === 183 && r.name === '<init>' && self && self.nu) { // finished object takes the place of every copy on the stack
            const done = this.construct(r, self, args) || Object.assign(U(self.d), { nn: true });
            x.ctor = done.k && s.length && s[s.length - 1] === self && s.filter(q => q === self).length === 1 ? done : null;
            for (let q = 0; q < s.length; q++) if (s[q] === self) s[q] = done; for (let q = 0; q < l.length; q++) if (l[q] === self) l[q] = done;
          }
          if (op === 182 && self && self.rnd) { v = this.randomCall(self, r, args, x); }
          if (pd.ret !== 'V') out = [v || U(pd.ret)];
        } else if (op === 186) {
          const r = cp[x.cpi], pd = x.pd || (x.pd = parseMethodDesc(r.desc)); for (let k = 0; k < pd.args.length; k++) pop(); may = true;
          const v = this.indyConst(env, x, r, inp); if (pd.ret !== 'V') out = [v || U(pd.ret)];
        } else if (op === 187) { const n = cp[x.cpi].name; out = [Object.assign(U('L' + n + ';'), { nu: n, nn: true })]; may = !/^java\/(lang\/String|util\/Random)/.test(n); }
        else if (op === 188 || op === 189) { pop(); out = [Object.assign(U(op === 188 ? '[' + x.atype : '[' + J.c2d(cp[x.cpi].name)), { nn: true })]; may = true; }
        else if (op === 190) { const a = pop(); may = !a.k; out = [a.k && a.t === 'A' ? K('I', a.c.d.length) : U('I')]; }
        else if (op === 192) { const a = pop(), n = cp[x.cpi].name; may = !(a.k && (a.t !== 'S' || n === 'java/lang/String')); out = [a.k ? a : Object.assign(U(J.c2d(n)), a.nn ? { nn: true } : null)]; }
        else if (op === 193) { pop(); out = [U('I')]; }
        else if (op === 194 || op === 195) { pop(); may = true; }
        else if (op === 197) { for (let k = 0; k < x.dims; k++) pop(); out = [Object.assign(U(cp[x.cpi].name), { nn: true })]; may = true; }
        else { bad(); return; }
        if (env.bad) return;
        if (may && thrown && fresh) { thrown(l); fresh = false; }
        x.may = may;
        if (rec) rec(i, x, inp, out);
        for (const v of out) s.push(v);
      }
      const t = b.t, need = t.k === 'if' ? (t.op >= 159 && t.op <= 166 ? 2 : 1) : t.k === 'switch' || t.k === 'throw' || (t.k === 'ret' && t.op !== 177) ? 1 : 0; if (s.length < need) { bad(); return; }
      if (thrown && fresh && (t.k === 'throw')) thrown(l);
      if (thrown && t.k !== 'throw' && b.h.length && fresh && b.ins.some(x => x.may)) thrown(l);
    }
    libCall(op, r, self, args, pd) {
      const a = args.map((v, i) => v.c); try {
        const v = this.emu.call(op, r.owner, r.name, r.desc, self ? self.c : null, a); if (v === null || v === undefined || typeof v === 'object') return undefined; return wrap(v, pd.ret);
      } catch (e) { return undefined; }
    }
    construct(r, self, args) {
      if (self.nu === 'java/util/Random' && r.desc === '(J)V' && args[0].k) return Object.assign(U(self.d), { rnd: { seed: args[0].c, calls: 0 }, nn: true });
      if (self.nu !== 'java/lang/String' || !args.length || args.some(a => !a.k) || !args.some(a => a.t === 'A')) return null;
      const cs = args.map(a => a.c && a.c.arr ? this.emu.fromConst(a.c) : a.c); const o = { NEWSTR: true };
      try { this.emu.call(183, r.owner, r.name, r.desc, o, cs); return o.done ? K('S', o.val) : null; } catch (e) { return null; }
    }
    randomCall(self, r, args, x) { // new Random(constant).nextX() used in place as a number
      x.rndv = null; if (args.some(a => !a.k) || !/^next(Int|Long|Float|Double|Boolean)$/.test(r.name)) return undefined;
      try { const E = this.emu, o = J.alloc(E, 'java/util/Random'); E.call(183, 'java/util/Random', '<init>', '(J)V', o, [self.rnd.seed]); const v = E.call(182, r.owner, r.name, r.desc, o, args.map(a => a.c)); x.rndv = wrap(v, r.desc.slice(r.desc.indexOf(')') + 1)); } catch (e) { x.rndv = null; }
      return self.rnd.calls++ ? undefined : x.rndv || undefined; // only the first draw is known; rewrite() also drops the generator
    }
    resolve(env, x, r, args) {
      const key = args.map(a => a.k ? a.t + String(a.t === 'A' ? '?' : a.c) : '?').join('\u0000'); let per = this.indy.get(r); if (!per) this.indy.set(r, per = new Map());
      if (!per.has(key)) per.set(key, this.emu.resolveIndy(env.cf, r, args.map(a => a.k ? a.c : undefined)));
      return per.get(key);
    }
    indyConst(env, x, r, args) {
      const b = (env.cf.attrs.BootstrapMethods || [])[r.bsm], h = b && env.cf.cp[b.ref]; if (!h || !h.ref || !this.classes.has(h.ref.owner)) return undefined;
      const res = x.res = this.resolve(env, x, r, args), rt = parseMethodDesc(r.desc).ret; if (!res.ok) return undefined;
      if ('constant' in res) return res.constant === null ? undefined : wrap(res.constant, rt);
      x.late = false; const a = res.map.map(m => typeof m === 'number' ? args[m] : wrap(m.c)); if (!a.every(Boolean)) return undefined; const f = res.ref, st = res.kind === 6;
      if (st && this.classes.has(f.owner)) { const v = this.evalCall(f, a, env); if (v && v.k) return v; }
      else if (res.kind === 5 && a[0].rnd && f.owner === 'java/util/Random') { x.late = true; return this.randomCall(a[0], f, a.slice(1), x); } // becomes a plain call first, a number in the next round
      else if ((st || res.kind === 5) && a.every(v => v.k && v.t !== 'A' && v.t !== 'N') && PURE_LIB.test(f.owner + '.' + f.name) && !/^(getInteger|getLong|random)$/.test(f.name) && (st || f.owner === 'java/lang/String')) return this.libCall(st ? 184 : 182, f, st ? null : a[0], st ? a : a.slice(1), parseMethodDesc(f.desc));
      return undefined;
    }

    /* -- parameters that always receive the same constant (salts) -- */
    callIndex() {
      if (this.calls) return this.calls; this.calls = new Map(); this.overridden = new Map(); const veiled = [];
      for (const cf of this.classes.values()) for (const m of cf.methods) {
        this.owners.set(m, cf); const nd = m.name + m.desc; this.overridden.set(nd, (this.overridden.get(nd) || 0) + 1); if (!m.code) continue;
        let ins; try { ins = disassemble(m.code.code); } catch (e) { continue; }
        let hidden = false; const seen = new Set(); for (const x of ins) if (x.op >= 182 && x.op <= 186) {
          let r = cf.cp[x.cpi]; if (!r) continue; if (x.op === 186) { const b = (cf.attrs.BootstrapMethods || [])[r.bsm]; if (b && cf.cp[b.ref] && cf.cp[b.ref].ref && this.classes.has(cf.cp[b.ref].ref.owner)) hidden = true; for (const a of b ? b.args : []) { const c = cf.cp[a]; if (c && c.tag === 15 && c.ref) this.calls.set(c.ref.owner + '.' + c.ref.name + c.ref.desc, 'handle'); } continue; }
          if (!this.classes.has(r.owner) || !/[IJ]/.test(r.desc.slice(1, r.desc.indexOf(')')).replace(/L[^;]*;/g, ''))) continue; const k = r.owner + '.' + r.name + r.desc; if (seen.has(k)) continue; seen.add(k);
          const c = this.calls.get(k); if (c === 'handle') continue; if (c) c.push([cf, m]); else this.calls.set(k, [[cf, m]]);
        }
        if (hidden) veiled.push([cf, m, seen]);
      }
      // callers that go through a custom invokedynamic: resolve the target first
      for (const [cf, m, seen] of veiled) {
        if (this.late()) { this.cutShort = true; break; } let g = null; try { g = buildGraph(cf, m); } catch (e) { /* unreadable */ } if (!g) continue;
        const env = { cf, m, pool: { cp: cf.cp }, dirty: true, maxLocals: m.code.maxLocals }; this.analyze(g, env);
        for (const b of g.order) for (const x of b.ins) if (x.op === 186 && x.res && x.res.ok && x.res.ref) { const f = x.res.ref, k = f.owner + '.' + f.name + f.desc; if (!this.classes.has(f.owner) || seen.has(k)) continue; seen.add(k); const c = this.calls.get(k); if (c === 'handle') continue; if (c) c.push([cf, m]); else this.calls.set(k, [[cf, m]]); }
      }
      return this.calls;
    }
    paramConsts(cf, m, depth) {
      if (!this.dirty || depth > 12) return null; const pd = parseMethodDesc(m.desc); if (!pd.args.some(d => d === 'I' || d === 'J')) return null; if (m.name === 'main' || m.name === '<clinit>') return null;
      const ck = 'p' + cf.name + '.' + m.name + m.desc; if (this.facts.has(ck)) return this.facts.get(ck); this.facts.set(ck, null);
      const sites = this.callIndex().get(cf.name + '.' + m.name + m.desc); if (!sites || sites === 'handle' || sites.length > 400) return null;
      if (!(m.access & 0xa) && m.name !== '<init>' && this.overridden.get(m.name + m.desc) > 1) return null;
      let vals = null;
      for (const [c2, m2] of sites) {
        if (m2 === m) continue; const f = this.siteArgs(c2, m2, cf.name + '.' + m.name + m.desc, depth + 1); if (!f) return null;
        for (const a of f) { if (!vals) vals = a.map(v => v.k && (v.t === 'I' || v.t === 'J') ? v.c : undefined); else vals = vals.map((v, i) => a[i].k && a[i].c === v ? v : undefined); }
        if (vals && vals.every(v => v === undefined)) return null;
      }
      if (vals) vals = vals.map((v, i) => v !== undefined && this.keyLike(m, pd, i) ? v : undefined); if (vals && vals.every(v => v === undefined)) vals = null;
      this.facts.set(ck, vals); return vals;
    }
    /** True when a parameter is only ever mixed into bit arithmetic (or handed on), never used as an ordinary value. */
    cpOf(m, x) { return this.owners.get(m).cp[x.cpi]; }
    keyLike(m, pd, i) {
      let slot = m.access & 8 ? 0 : 1; for (let k = 0; k < i; k++) slot += isW(pd.args[k]) ? 2 : 1; const wide = pd.args[i] === 'J', ins = disassemble(m.code.code); let uses = 0;
      for (let k = 0; k < ins.length; k++) {
        const x = ins[k]; if (x.idx !== slot) continue; if (x.op === 132 || (x.op >= 54 && x.op <= 78)) { if (wide ? x.op !== 55 && !(x.op >= 63 && x.op <= 66) : true) return false; continue; }
        if (!(wide ? x.op === 22 || (x.op >= 30 && x.op <= 33) : x.op === 21 || (x.op >= 26 && x.op <= 29))) return false;
        // the next thing that consumes the value must be bit arithmetic; literals (however computed) may come in between
        let d = wide && ins[k + 1] && ins[k + 1].op === 136 ? -1 : 0, ok = d < 0, q = k + 1; if (ok) { uses++; continue; }
        for (d = 1; q < ins.length && q < k + 24; q++) {
          const y = ins[q], op = y.op; if (op >= 2 && op <= 20) d++; else if (op === 187 || op === 89) d++; else if (op >= 120 && op <= 131) { d--; if (d === 1) { ok = true; break; } }
          else if (op >= 96 && op <= 115) { d--; if (d < 2) break; } else if (op === 183) { const r = m.code && this.cpOf(m, y); if (!r || r.owner !== 'java/util/Random') break; d -= 2; } else if (op === 182 || op === 184 || op === 186) { if (d < 2) break; } // a (possibly hidden) helper that turns one literal into another
          else if (!(op >= 116 && op <= 147)) break;
        }
        if (!ok) return false; uses++;
      }
      return uses > 0;
    }
    siteArgs(cf, m, target, depth) {
      let f = this.facts.get(m);
      if (!f) {
        if (this.late()) return null; f = new Map(); this.facts.set(m, f); const g = buildGraph(cf, m); if (!g) { f.bad = true; return null; }
        const env = { cf, m, pool: { cp: cf.cp }, dirty: true, maxLocals: m.code.maxLocals, params: this.paramConsts(cf, m, depth) }; const st = this.analyze(g, env); if (!st) { f.bad = true; return null; }
        for (const [b, s0] of st) this.exec(b, s0.l.slice(), s0.s.slice(), env, null, (i, x, inp) => { if (x.op >= 182 && x.op <= 185) { const r = cf.cp[x.cpi]; if (this.classes.has(r.owner)) { const k = r.owner + '.' + r.name + r.desc; if (!f.has(k)) f.set(k, []); f.get(k).push(x.op === 184 ? inp : inp.slice(1)); } }
          else if (x.op === 186 && x.res && x.res.ok && x.res.ref) { const q = x.res.ref, k = q.owner + '.' + q.name + q.desc, a = x.res.map.map(v => typeof v === 'number' ? inp[v] : wrap(v.c)); if (!f.has(k)) f.set(k, []); f.get(k).push(x.res.kind === 6 ? a : a.slice(1)); } });
      }
      return f.bad ? null : f.get(target) || null;
    }
    /** What was found and undone, for the report. */
    summary() {
      let classes = 0, methods = 0, partial = 0; for (const r of this.cache.values()) { if (r.changed) { classes++; methods += r.methods; } if (r.partial) partial++; }
      return { classes, methods, partial, counts: Object.assign({}, this.totals), seen: Object.assign({}, this.program), fingerprints: this.fingerprints(), failed: (this.errors || []).length };
    }
    /** Traits of specific protectors. `sure` means the trait is distinctive, not merely compatible. */
    fingerprints() {
      const hit = new Map(), add = (name, why, sure) => { const h = hit.get(name) || { name, why, sure: false, count: 0 }; h.count++; h.sure = h.sure || sure; hit.set(name, h); };
      if (!this.dirty) return [];
      // look at the obfuscated classes themselves and at every helper they reach
      const work = [], seen = new Set(); for (const n of this.signals.keys()) { const cf = this.cfOf(n); if (cf && this.active(n)) for (const m of cf.methods) if (m.code && !seen.has(m)) { seen.add(m); work.push([cf, m, 0]); } }
      const reachOut = (k, d) => { const i = k.indexOf('('), j = k.lastIndexOf('.', i), t = this.emu.methodOf(k.slice(0, j), k.slice(j + 1, i), k.slice(i)); if (t && t.m.code && !seen.has(t.m)) { seen.add(t.m); work.push([t.cf, t.m, d]); } };
      for (const k of this.helpers) reachOut(k, 1);
      {
        for (let w = 0; w < work.length && w < 20000; w++) {
          const [cf, m, depth] = work[w]; if (m.code.code.length > 30000) continue; let ins; try { ins = disassemble(m.code.code); } catch (e) { continue; }
          if (depth && depth < 4) for (const x of ins) { const c = cf.cp[x.cpi]; if (x.op === 184 && c && c.owner && this.classes.has(c.owner)) reachOut(c.owner + '.' + c.name + c.desc, depth + 1); else if (x.op === 18 || x.op === 19) { if (c && c.tag === 8) for (const q of cf.methods) if (q.name === c.v && q.access & 8) reachOut(cf.name + '.' + q.name + q.desc, depth + 1); } } const cp = cf.cp, int = k => { const x = ins[k]; if (!x) return; if (x.op >= 2 && x.op <= 8) return x.op - 3; if (x.op === 16 || x.op === 17) return x.val; if (x.op === 18 || x.op === 19) { const c = cp[x.cpi]; if (c && c.tag === 3) return c.v; } };
          let trace = false, names = 0, xor = false, chars = false, skid = false, cipher = false, digest = false;
          for (let i = 0; i < ins.length; i++) {
            const x = ins[i], r = cp[x.cpi];
            if (x.op === 112 && int(i - 1) === 7 && ins[i + 1] && ins[i + 1].op === 170 && ins[i + 1].cases.length >= 5 && ins[i + 1].cases.length <= 7) add('Zelix KlassMaster-style strings', 'string tables decoded with a seven-step rotating key', true);
            if (x.op === 126 && int(i - 1) === -536870912) skid = true; if (skid && x.op === 120 && int(i - 1) === 3) { add('Skidfuscator-style flow', 'opaque predicates checked with its integer hash', true); skid = false; }
            if (x.op === 130) xor = true; if (x.op >= 182 && x.op <= 185 && r) { if (r.name === 'getStackTrace') trace = true; if (trace && (r.name === 'getClassName' || r.name === 'getMethodName')) names++; if (r.name === 'charAt' || r.name === 'toCharArray') chars = true; if (r.owner === 'javax/crypto/Cipher' && r.name === 'getInstance') cipher = true; if (r.owner === 'java/security/MessageDigest') digest = true; }
          }
          if (trace && names >= 2 && xor && chars && m.access & 8) add('Allatori-style strings', 'decryption key taken from the calling class and method', true);
          if (cipher && digest && m.access & 8 && /^\(Ljava\/lang\/String;Ljava\/lang\/String;\)Ljava\/lang\/String;$/.test(m.desc)) add('Cipher-based strings (DES, AES or Blowfish)', 'each string ships with its own key', false);
          if (m.access & 8 && m.desc === '(Ljava/lang/Object;Ljava/lang/Object;Ljava/lang/Object;)Ljava/lang/Object;' && this.program.indy) add('qProtect-style call hiding', 'untyped invokedynamic bootstrap', false);
          if (m.access & 8 && /^\(Ljava\/lang\/invoke\/MethodHandles\$Lookup;Ljava\/lang\/invoke\/MutableCallSite;Ljava\/lang\/String;/.test(m.desc)) add('Zelix KlassMaster-style call hiding', 'call sites linked on first use', true);
        }
      }
      return [...hit.values()].sort((a, b) => b.sure - a.sure || b.count - a.count);
    }
    /** After the timed scan: drop everything the deadline cut short so a class opened later is cleaned in full. */
    resume() { const cut = this.late() || this.cutShort; this.deadline = 0; this.cutShort = false; for (const [k, r] of this.cache) if (r.partial) this.cache.delete(k); if (cut) { this.calls = null; this.facts.clear(); } }
    late() { return this.deadline && Date.now() > this.deadline; }

    /* ---------------- per class / method ---------------- */

    /** Cleaned version of a class. Returns {cf, changed, counts, decrypted, calls, methods} and caches it. */
    get(name) {
      if (this.cache.has(name)) return this.cache.get(name);
      const cf = this.cfOf(name), res = { cf, changed: false, counts: {}, decrypted: [], calls: [], methods: 0 }; if (!cf) return res; this.cache.set(name, res);
      if (!this.active(name)) return res; const todo = cf.methods.filter(m => m.code);
      const pool = new Pool(cf.cp), repl = new Map();
      for (const m of todo) {
        if (this.late() && !this.opts.onDemand) { res.partial = true; break; }
        const keep = pool.cp.length; let r = null;
        try { r = this.method(cf, m, pool); } catch (e) { r = null; (this.errors || (this.errors = [])).push(name + '.' + m.name + m.desc + ': ' + e.message); }
        if (!r) { if (pool.cp.length !== keep && !repl.size) { pool.cp.length = keep; pool.map.clear(); } continue; }
        repl.set(m, r.m); res.methods++; for (const k in r.counts) { res.counts[k] = (res.counts[k] || 0) + r.counts[k]; this.totals[k] = (this.totals[k] || 0) + r.counts[k]; }
        res.decrypted.push(...r.decrypted); res.calls.push(...r.calls);
      }
      if (repl.size) { res.cf = Object.assign({}, cf, { cp: pool.cp, methods: cf.methods.map(m => repl.get(m) || m), cpBase: pool.base, cleaned: repl }); res.changed = true; }
      return res;
    }

    method(cf, m, pool) {
      const g = buildGraph(cf, m); if (!g || g.order.length > this.opts.maxBlocks) return null;
      const C = {}, env = { cf, m, pool, g, dirty: true, maxLocals: m.code.maxLocals, C, decrypted: [], calls: [], strong: 0, flow: 0, weak: 0, size0: g.order.length, loc: m.name + m.desc };
      env.count = (k, n) => { C[k] = (C[k] || 0) + (n || 1); };
      env.params = this.paramConsts(cf, m, 0); if (env.params) env.count('salts', env.params.filter(v => v !== undefined).length);
      const dead = g.order.length - reach(g).size; if (dead > 0) { env.strong++; env.flow++; env.count('deadBlocks', dead); }
      let clones = 0;
      for (let round = 0; round < 60; round++) {
        let ch = this.handlers(g, env);
        const st = this.analyze(g, env); if (!st) return null;
        ch = this.rewrite(g, env, st) || ch;
        this.tidy(g, env);
        if (ch) continue;
        const t = clones < 4000 ? this.unflatten(g, env) : 0; clones += t; if (t) { this.tidy(g, env); continue; }
        break;
      }
      this.deadStores(g, env); this.tidy(g, env);
      if (this.spelled(g, env)) { this.deadStores(g, env); this.tidy(g, env); }
      if (env.flow) { if (this.shareUpdates(g)) this.tidy(g, env); }
      if (!env.strong) return null;
      return this.finish(g, env);
    }

    /** Join text that is assembled from constants only: a StringBuilder fed constants, or a char[] turned into a String.
     *  Works inside one block and from the inside out, so builders nested in builders collapse too. */
    spelled(g, env) {
      const cp = env.pool.cp, blocks = reach(g), BUF = /^java\/lang\/StringBu(ilder|ffer)$/; let any = false;
      const num = x => { if (!x) return undefined; if (x.op === 'K') return x.v.t === 'I' ? x.v.c : undefined; if (x.op >= 2 && x.op <= 8) return x.op - 3; if (x.op === 16 || x.op === 17) return x.val; if (x.op === 18 || x.op === 19) { const c = cp[x.cpi]; return c && c.tag === 3 ? c.v : undefined; } return undefined; };
      const txt = x => { if (!x) return undefined; if (x.op === 'K') return x.v.t === 'S' ? x.v.c : undefined; if (x.op === 18 || x.op === 19) { const c = cp[x.cpi]; return c && c.tag === 8 ? c.v : undefined; } return undefined; };
      const isDup = x => x && (x.op === 'DUP' || x.op === 89), isPop = x => x && (x.op === 'POP' || x.op === 87), slotOf = (x, short, long) => x && (x.op === short || (x.op >= long && x.op <= long + 3)) ? x.idx : -1;
      const load = x => slotOf(x, 25, 42), store = x => slotOf(x, 58, 75), call = (x, op) => x && x.op === op ? cp[x.cpi] : null;
      // is the slot read again before it is overwritten?
      const reads = x => typeof x.op === 'number' && ((x.op >= 21 && x.op <= 45) || x.op === 132), writes = x => typeof x.op === 'number' && x.op >= 54 && x.op <= 78;
      const wanted = (b, from, n) => {
        const seen = new Set(), look = (q, i) => { for (; i < q.ins.length; i++) { const x = q.ins[i]; if (x.idx !== n) continue; if (reads(x)) return true; if (writes(x)) return false; } return succs(q).some(s => { if (seen.has(s)) return false; seen.add(s); return look(s, 0); }); };
        return look(b, from) || b.h.some(h => look(h.to, 0));
      };
      const K = (v, pc) => ({ op: 'K', v: wrap(v, STR), note: 'spelled out in code', pc, spell: true });
      const append = (ins, i) => { // a constant followed by append(...)
        const r = call(ins[i + 1], 182); if (!r || r.name !== 'append' || !BUF.test(r.owner)) return undefined; const d = r.desc.slice(1, r.desc.indexOf(')')), c = num(ins[i]), t = txt(ins[i]);
        if (t !== undefined) return d === STR || d === 'Ljava/lang/Object;' || d === 'Ljava/lang/CharSequence;' ? t : undefined;
        if (c === undefined) return undefined; return d === 'C' ? String.fromCharCode(c & 65535) : d === 'I' ? String(c) : undefined;
      };
      const builder = (b, i) => {
        const ins = b.ins, n0 = ins[i], c = n0.op === 187 && cp[n0.cpi]; if (!c || !BUF.test(c.name) || !isDup(ins[i + 1])) return false;
        let j = i + 2, text = ''; const seed = txt(ins[j]); if (seed !== undefined) j++; const r = call(ins[j], 183); if (!r || r.name !== '<init>' || !BUF.test(r.owner) || r.desc !== (seed !== undefined ? '(' + STR + ')V' : '()V')) return false; text = seed || ''; j++;
        const chain = () => { let t; while ((t = append(ins, j)) !== undefined) { text += t; j += 2; } }, done = () => { const q = call(ins[j], 182); return q && q.name === 'toString' && BUF.test(q.owner); };
        chain(); if (done()) { ins.splice(i, j - i + 1, K(text, n0.pc)); return true; }
        const n = store(ins[j]); if (n < 0) return false; j++;
        const parts = [[i, j]]; // nobody else can see the builder yet, so code in between that leaves its slot alone does not matter
        for (;;) {
          while (j < ins.length && ins[j].idx !== n) j++;
          const at = j; if (load(ins[j]) !== n) return false; j++; chain();
          if (done()) { const keep = wanted(b, j + 1, n); ins.splice(at, j - at + 1, K(text, ins[at].pc)); if (!keep) for (const [p, q] of parts.reverse()) ins.splice(p, q - p); return true; }
          if (j === at + 1 || !isPop(ins[j])) return false; j++; parts.push([at, j]);
        }
      };
      const array = (b, i) => {
        const ins = b.ins, size = num(ins[i]), na = ins[i + 1]; if (size === undefined || size < 1 || size > 20000 || !na || na.op !== 188 || na.atype !== 'C') return false;
        let j = i + 2; const n = store(ins[j]), out = new Array(size).fill(0); if (n >= 0) j++; let got = 0;
        while ((n >= 0 ? load(ins[j]) === n : isDup(ins[j])) && ins[j + 3] && ins[j + 3].op === 85) { const k = num(ins[j + 1]), c = num(ins[j + 2]); if (k === undefined || c === undefined || k < 0 || k >= size) return false; out[k] = c & 65535; got++; j += 4; }
        if (!got) return false; let t = ''; for (const c of out) t += String.fromCharCode(c); const isNew = k => k >= 0 && ins[k] && ins[k].op === 187 && cp[ins[k].cpi].name === 'java/lang/String' && isDup(ins[k + 1]), ctor = k => { const r = call(ins[k], 183); return r && r.owner === 'java/lang/String' && r.name === '<init>' && r.desc === '([C)V'; }, val = k => { const r = call(ins[k], 184); return r && r.owner === 'java/lang/String' && /^(valueOf|copyValueOf)$/.test(r.name) && r.desc.startsWith('([C)'); };
        let s = i, e = -1; // where the whole expression starts and ends
        if (n < 0) { if (ctor(j) && isNew(i - 2)) { s = i - 2; e = j; } else if (val(j)) e = j; }
        else if (isNew(j) && load(ins[j + 2]) === n && ctor(j + 3)) e = j + 3; else if (load(ins[j]) === n && ctor(j + 1) && isNew(i - 2)) { s = i - 2; e = j + 1; } else if (load(ins[j]) === n && val(j + 1)) e = j + 1;
        if (e < 0 || (n >= 0 && wanted(b, e + 1, n))) return false; ins.splice(s, e - s + 1, K(t, ins[s].pc)); return true;
      };
      for (const b of blocks) { for (let ch = true, k = 0; ch && k < 60; k++) { ch = false; for (let i = b.ins.length - 1; i >= 0; i--) if (builder(b, i) || array(b, i)) { ch = any = true; i = Math.min(i, b.ins.length); } } for (const x of b.ins) if (x.spell) { x.spell = false; env.strong++; if (x.v.c.length > 1) this.found(env, x.v.c, 'spelled out in code'); } }
      return any;
    }

    /** Turn what the analysis proved into code changes. */
    rewrite(g, env, st) {
      let ch = false; const { pool } = env;
      for (const b of reach(g)) {
        const s0 = st.get(b); if (!s0) continue; const l = s0.l.slice(), s = s0.s.slice(), out = [];
        this.exec(b, l, s, env, null, (i, x, inp, outp) => {
          const v = outp.length === 1 ? outp[0] : null, op = x.op, pops = () => { for (let q = inp.length - 1; q >= 0; q--) out.push({ op: 'POP', pc: x.pc }); };
          const put = (val, note) => { pops(); out.push({ op: 'K', v: val, note, pc: x.pc }); ch = true; };
          if (op === 183 && x.ctor && x.ctor.t === 'S') { pops(); out.push({ op: 'POP', pc: x.pc }, { op: 'K', v: x.ctor, note: 'byte[] string', pc: x.pc }); this.found(env, x.ctor.c, 'byte[] string'); ch = true; return; }
          if (op === 182 && x.rndv && inp[0].rnd) { const n = out.length; const seq = out.slice(-4); // new, dup, K, <init>
            if (seq.length === 4 && seq[0].op === 187 && seq[1].op === 'DUP' && seq[3].op === 183 && inp.length === 1) { out.length = n - 4; out.push({ op: 'K', v: x.rndv, pc: x.pc }); env.strong++; env.count('numbers'); ch = true; return; } }
          if (v && v.k && v.t !== 'A' && v.t !== 'N') {
            if (op >= 96 && op <= 152 && op !== 132) { if (inp.every(q => q.k)) env.weak++; env.count('numbers'); put(v); env.strong += inp.every(q => q.k) ? 0.34 : 1; return; }
            if ((op === 184 || op === 182) && x.ev) {
              if (v.t === 'S' && op === 184 && this.classes.has(pool.cp[x.cpi].owner)) { const r = pool.cp[x.cpi], how = 'emulated ' + r.owner.slice(r.owner.lastIndexOf('/') + 1) + '.' + r.name; env.strong++; this.found(env, v.c, how); put(v, how); return; }
              env.count('numbers'); env.strong++; put(v); return;
            }
            if (op === 186 && !x.late) { env.strong++; if (v.t === 'S') this.found(env, v.c, 'emulated invokedynamic'); else env.count('numbers'); put(v, v.t === 'S' ? 'emulated invokedynamic' : undefined); return; }
            if (op === 50 && x.tbl && v.t === 'S' && x.hid === undefined) { x.hid = !this.plainStrings(env.cf).has(v.c); if (x.hid) { env.strong++; this.found(env, v.c, 'emulated string table'); put(v, 'emulated string table'); return; } }
            if (op === 178 && x.fz) {
              if (v.t === 'S') { if (!this.plainStrings(x.fz.cf).has(v.c) && v.c.length) { env.strong++; this.found(env, v.c, 'emulated static field'); put(v, 'emulated static field'); return; } }
              else if (x.used === undefined) { x.used = true; } // primitive statics are folded through their uses
            }
            if (op === 190) { put(v); env.count('numbers'); return; }
          }
          if (op === 192 && v && v.k && v.t === 'S' && pool.cp[x.cpi].name === 'java/lang/String') { ch = true; return; }
          if (op === 184 && this.classes.has(pool.cp[x.cpi].owner)) {
            const r = pool.cp[x.cpi], sh = this.shapeOf(r.owner, r.name, r.desc);
            if (sh && sh.k === 'proxy' && r.name !== env.m.name) {
              env.count('proxies'); env.strong++; env.calls.push({ from: env.m.name, owner: sh.r.owner, name: sh.r.name, desc: sh.r.desc, op: sh.op });
              if (sh.nw) { const n = inp.length; if (n) { out.push(Object.assign({}, x)); env.C.proxies--; env.calls.pop(); env.strong--; return; } out.push(this.op(187, pool.cls(sh.r.owner), x.pc), { op: 'DUP', pc: x.pc }); }
              out.push(this.op(sh.op, pool.ref(sh.op <= 181 ? 9 : sh.op === 185 || sh.r.tag === 11 ? 11 : 10, sh.r.owner, sh.r.name, sh.r.desc), x.pc, sh.op === 185 ? sh.r.desc : null)); if (sh.cast) out.push(this.op(192, pool.cls(sh.cast), x.pc)); ch = true; return;
            }
          }
          if (op === 186 && x.res && x.res.ok && x.res.ref && this.link(env, x, inp, out)) { ch = true; return; }
          out.push(x);
        });
        if (env.bad) return false;
        b.ins = out;
        if (b.t.k === 'if' || b.t.k === 'switch') {
          const d = this.decide(b, s); let to = d; const two = b.t.k === 'if' && b.t.op >= 159 && b.t.op <= 166;
          if (d === undefined && new Set(succs(b)).size === 1) to = succs(b)[0];
          if (to !== undefined) { const real = succs(b).length > 1; b.ins.push({ op: 'POP', pc: b.t.pc }); if (two) b.ins.push({ op: 'POP', pc: b.t.pc }); b.t = { k: 'goto', next: to, pc: b.t.pc }; if (real) { env.count('branches'); env.flow++; env.strong += b.synthetic ? 0 : 1; } ch = true; }
        }
      }
      return ch;
    }
    found(env, value, how) { env.count('strings'); env.decrypted.push({ value, how, method: env.loc }); }
    op(op, cpi, pc, itfDesc) {
      const raw = [op, cpi >> 8, cpi & 255]; if (op === 185) { const n = parseMethodDesc(itfDesc).args.reduce((a, d) => a + (isW(d) ? 2 : 1), 1); raw.push(n, 0); }
      return { op, cpi, pc, raw: Uint8Array.from(raw) };
    }
    /** Replace a resolved invokedynamic with the instruction it stands for. */
    link(env, x, inp, out) {
      const { pool } = env, { kind, ref, map } = x.res, pd = x.pd, real = parseMethodDesc(ref.desc);
      const want = kind <= 4 ? (kind === 1 ? ['L' + ref.owner + ';'] : kind === 3 ? ['L' + ref.owner + ';', ref.desc] : kind === 4 ? [ref.desc] : []) : (kind === 6 || kind === 8 ? [] : ['L' + ref.owner + ';']).concat(real.args);
      if (map.length !== want.length || kind === 8) return false;
      const n = inp.length, prefix = map.every((m, i) => m === i), pc = x.pc, cast = i => { const a = map[i], v = typeof a === 'number' ? inp[a] : null, d = want[i]; if (v && !v.k && d.length > 1 && d !== 'Ljava/lang/Object;' && (!v.d || v.d === 'Ljava/lang/Object;')) return this.op(192, pool.cls(J.d2c(d)), pc); return null; };
      if (prefix) { for (let i = n; i > map.length; i--) out.push({ op: 'POP', pc }); if (map.length) { const c = cast(map.length - 1); if (c) out.push(c); } }
      else {
        let base = env.maxLocals; const slot = inp.map(v => { const s = base; base += v.w ? 2 : 1; return s; }); if (base > 60000) return false; env.maxLocals = base; const kindOf = d => INTS.includes(d) ? 0 : d === 'J' ? 1 : d === 'F' ? 2 : d === 'D' ? 3 : 4;
        for (let i = n - 1; i >= 0; i--) out.push({ op: 54 + kindOf(pd.args[i]), idx: slot[i], pc });
        map.forEach((m, i) => { if (typeof m === 'number') { out.push({ op: 21 + kindOf(pd.args[m]), idx: slot[m], pc }); const c = cast(i); if (c) out.push(c); } else out.push({ op: 'K', v: wrap(m.c), pc }); });
      }
      const itf = this.cfOf(ref.owner) ? this.cfOf(ref.owner).access & 0x200 : kind === 9 || /^java\/util\/(List|Map|Set|Collection|Iterator|function\/\w+)$|^java\/lang\/(CharSequence|Runnable|Iterable|AutoCloseable)$/.test(ref.owner);
      const op = kind === 1 ? 180 : kind === 2 ? 178 : kind === 3 ? 181 : kind === 4 ? 179 : kind === 6 ? 184 : kind === 7 ? 183 : itf ? 185 : 182;
      out.push(this.op(op, pool.ref(kind <= 4 ? 9 : itf ? 11 : 10, ref.owner, ref.name, ref.desc, 'invokedynamic'), pc, ref.desc));
      const got = kind === 1 || kind === 2 ? ref.desc : kind <= 4 ? 'V' : real.ret; if (pd.ret === 'V' && got !== 'V') out.push({ op: 'POP', pc, w: isW(got) }); else if (pd.ret !== got && pd.ret.length > 1 && got.length > 1 && pd.ret !== 'Ljava/lang/Object;' && got === 'Ljava/lang/Object;') out.push(this.op(192, pool.cls(J.d2c(pd.ret)), pc));
      env.strong++; env.count('indy'); env.calls.push({ from: env.m.name, owner: ref.owner, name: ref.name, desc: ref.desc, op, kind }); return true;
    }

    /* -- exception handlers -- */
    handlers(g, env) {
      let ch = false; const blocks = reach(g), junk = new Map();
      const isJunk = h => {
        if (junk.has(h)) return junk.get(h); let b = h, v = null, r = false, guard = 0; const seq = [];
        while (b && guard++ < 8) { seq.push(...b.ins); if (b.t.k !== 'goto') break; b = b.t.next; }
        if (b && b.t.k === 'throw' && seq.length <= 4) {
          r = seq.every((x, i) => {
            if (x.op === 58 || (x.op >= 75 && x.op <= 78)) { v = x.idx; const n = seq[i + 1]; return i === 0 && n && (n.op === 25 || (n.op >= 42 && n.op <= 45)) && n.idx === v && env.strong + this.weight(env) > 0; }
            if (x.op === 25 || (x.op >= 42 && x.op <= 45)) return x.idx === v;
            if (x.op === 184) { const q = env.pool.cp[x.cpi], s = this.shapeOf(q.owner, q.name, q.desc); return !!s && s.k === 'identity'; }
            return (x.op === 'POP' || x.op === 87) ? seq[i + 1] && seq[i + 1].op === 1 && seq.length === 2 : x.op === 1 && i === 1;
          });
        }
        junk.set(h, r); return r;
      };
      const gone = new Set();
      for (const b of blocks) {
        const keep = b.h.filter(h => !isJunk(h.to)); if (keep.length !== b.h.length) { b.h.forEach(h => { if (!keep.includes(h)) gone.add(h.r); }); b.h = keep; ch = true; }
        if (b.h.length && b.t.k === 'throw') { // `throw new X()` straight into a handler that discards it is a goto
          const n = b.ins.length, i3 = b.ins.slice(-3), nul = n && b.ins[n - 1].op === 1; let type = null, cut = 0;
          if (nul) { type = 'java/lang/NullPointerException'; cut = 1; }
          else if (i3.length === 3 && i3[0].op === 187 && (i3[1].op === 'DUP' || i3[1].op === 89) && i3[2].op === 183 && env.pool.cp[i3[2].cpi].desc === '()V') { type = env.pool.cp[i3[0].cpi].name; cut = 3; }
          const h = type && b.h.find(h => !h.type || this.emu.isSub(type, h.type)), f = h && h.to.ins[0];
          if (f && (f.op === 'POP' || f.op === 87)) {
            const rest = block(h.to); rest.ins = h.to.ins.slice(1).map(cloneIns); rest.t = cloneTerm(h.to.t); b.ins.length = n - cut; b.t = { k: 'goto', next: rest, pc: b.t.pc }; env.count('throws'); env.strong++; env.flow++; ch = true;
          }
        }
      }
      if (gone.size) { env.count('handlers', gone.size); env.strong += gone.size; }
      return ch;
    }
    weight(env) { const s = this.signals.get(env.cf.name); return this.dirty && s ? 1 : 0; }

    /* -- control-flow flattening -- */
    unflatten(g, env) {
      const st = this.analyze(g, env); if (!st) return 0; const blocks = reach(g), pr = preds(blocks);
      // out-state of every block, per edge
      const outs = new Map(); const outOf = b => { let o = outs.get(b); if (!o) { const s0 = st.get(b); if (!s0) return []; const l = s0.l.slice(), s = s0.s.slice(); this.exec(b, l, s, env, null, null); outs.set(b, o = this.edges(b, l, s)); } return o; };
      const small = b => b.ins.length <= 60 && b.ins.every(x => typeof x.op !== 'number' || x.op < 178 || x.ev || x.op === 178 || (x.op === 184 && x.ev));
      const decideFrom = (d, e) => { const l = e.l.slice(), s = e.s.slice(); this.exec(d, l, s, env, null, null); return this.decide(d, s); };
      let made = 0;
      for (const d of blocks) {
        if (d.t.k !== 'switch' && d.t.k !== 'if') continue; const ps = pr.get(d); if (!ps || ps.length < 2 || !small(d)) continue;
        const v = this.stateVar(g, d, env, blocks); if (v === null) continue;
        if (!this.inCycle(d) && !env.flat) continue;
        const hit = []; let all = 0;
        for (const p of new Set(ps)) for (const e of outOf(p)) if (e.to === d) { all++; const to = decideFrom(d, e); if (to !== undefined) hit.push({ p, to }); else hit.push({ p, to: null }); }
        const good = hit.filter(h => h.to).length;
        if (good && (good >= 3 || env.flat || good === all) && good >= all * 0.5) {
          env.flat = true;
          for (const h of hit) if (h.to) { const c = cloneBlock(d); c.synthetic = true; c.ins.push({ op: 'POP' }); if (d.t.k === 'if' && d.t.op >= 159 && d.t.op <= 166) c.ins.push({ op: 'POP' }); c.t = { k: 'goto', next: h.to, pc: d.t.pc }; this.splitEdge(h.p, d, c, h); made++; }
        }
        if (!made) for (const p of new Set(ps)) { // shared tail in front of the dispatcher: give every path its own copy
          const pp = pr.get(p); if (p.t.k !== 'goto' || p === g.entry || pp.length < 2 || p.ins.length > 12 || !small(p) || pp.includes(p)) continue;
          if (outOf(p).some(e => e.to === d && decideFrom(d, e) !== undefined)) continue;
          for (const q of pp.slice(1)) { const c = cloneBlock(p); retarget(q, p, c); made++; } env.flat = true;
        }
        if (made) { env.count('flattened', 0); env.flow++; env.strong++; if (!env.C.flattened) env.C.flattened = 1; return made; }
      }
      return made;
    }
    splitEdge(p, d, c, h) { // for a switch only the matching arm may move; `to` was computed for the merged edge of p
      retarget(p, d, c);
    }
    inCycle(d) { const seen = new Set(), q = succs(d); while (q.length) { const b = q.pop(); if (b === d) return true; if (seen.has(b)) continue; seen.add(b); q.push(...succs(b)); } return false; }
    /** The local a dispatcher switches on, provided the method treats it purely as a state number. */
    stateVar(g, d, env, blocks) {
      const last = d.ins.filter(x => x.op === 21 || (x.op >= 26 && x.op <= 29)).map(x => x.idx); if (!last.length) return null;
      for (const v of new Set(last)) {
        const vals = new Set(); let stores = 0, konst = 0, strsw = false;
        for (const b of blocks) for (let i = 0; i < b.ins.length; i++) {
          const x = b.ins[i]; if (x.op === 182 && /^(hashCode|equals)$/.test(env.pool.cp[x.cpi].name) && env.pool.cp[x.cpi].owner === 'java/lang/String') strsw = true;
          if ((x.op === 54 || (x.op >= 59 && x.op <= 62)) && x.idx === v) { stores++; const p = b.ins[i - 1]; const c = p && (p.op === 'K' ? p.v.c : p.op >= 2 && p.op <= 8 ? p.op - 3 : p.op === 16 || p.op === 17 ? p.val : p.op === 18 || p.op === 19 ? env.pool.cp[p.cpi].v : undefined); if (c !== undefined) { konst++; vals.add(c); } else if (!p || (p.op >= 96 && p.op <= 131)) konst++; }
        }
        if (strsw && vals.size && [...vals].every(c => typeof c === 'number' && c >= -1 && c < 200) && vals.has(-1)) continue; // javac's switch-on-string
        if (stores >= 3 && konst >= stores * 0.7 && (vals.size >= 3 || env.flat || stores - konst < konst)) return v;
        if (env.flat && konst) return v;
      }
      return null;
    }

    /* -- cleanup -- */
    tidy(g, env) {
      for (let again = true, n = 0; again && n < 50; n++) {
        again = false; const blocks = reach(g), pr = preds(blocks), hs = new Set(); for (const b of blocks) for (const h of b.h) hs.add(h.to);
        for (const b of blocks) if (this.dropPops(b, env)) again = true;
        // a handler only matters while something under it can throw
        for (const b of blocks) if (b.h.length && b.t.k !== 'throw' && !b.ins.some(x => x.may !== false && typeof x.op === 'number' && x.op >= 46 && !(x.op >= 54 && x.op <= 78) && !(x.op >= 87 && x.op <= 95) && !(x.op >= 96 && x.op <= 152 && ![108, 109, 112, 113].includes(x.op)))) { b.h = []; again = true; }
        for (const b of blocks) { // skip empty blocks
          for (const s of succs(b)) { let t = s, k = 0; while (t.t.k === 'goto' && !t.ins.length && t.t.next !== t && k++ < 50) t = t.t.next; if (t !== s) { retarget(b, s, t); again = true; } }
          if (b.t.k === 'if' && b.t.to === b.t.next) { b.ins.push({ op: 'POP' }); if (b.t.op >= 159 && b.t.op <= 166) b.ins.push({ op: 'POP' }); b.t = { k: 'goto', next: b.t.to }; again = true; }
        }
        while (g.entry.t.k === 'goto' && !g.entry.ins.length && g.entry.t.next !== g.entry) { g.entry = g.entry.t.next; again = true; }
        if (again) continue;
        const merged = new Set();
        for (const b of blocks) {
          if (merged.has(b)) continue;
          while (b.t.k === 'goto') { const n2 = b.t.next; if (n2 === b || n2 === g.entry || merged.has(n2) || pr.get(n2).length !== 1 || hs.has(n2) || !this.sameHandlers(b, n2)) break; if (!b.ins.length) b.pc = n2.pc; b.h = b.h.length >= n2.h.length ? b.h : n2.h; b.ins.push(...n2.ins); b.t = n2.t; merged.add(n2); again = true; }
        }
      }
    }
    sameHandlers(a, b) {
      const eq = a.h.length === b.h.length && a.h.every((h, i) => h.r === b.h[i].r); if (eq) return true;
      const quiet = q => !q.ins.length || q.ins.every(x => x.op === 'K' || x.op === 'POP' || x.op === 'DUP' || (typeof x.op === 'number' && (x.op < 46 || (x.op >= 54 && x.op <= 78)))); return (a.h.length < b.h.length ? quiet(a) && a.t.k === 'goto' : quiet(b) && b.t.k !== 'throw');
    }
    /** Remove values that are computed only to be popped again. */
    dropPops(b, env) {
      let ch = false; const ins = b.ins, cp = env.pool.cp;
      const io = x => { // [consumed, produced] in values
        const op = x.op; if (op === 'K') return [0, 1]; if (op === 'POP') return [1, 0]; if (op === 'DUP') return [1, 2]; if (op <= 45) return [0, 1]; if (op <= 53) return [2, 1]; if (op <= 78) return [1, 0]; if (op <= 86) return [3, 0]; if (op <= 95) return null;
        if (op >= 116 && op <= 119) return [1, 1]; if (op === 132) return [0, 0]; if (op <= 131) return [2, 1]; if (op <= 147) return [1, 1]; if (op <= 152) return [2, 1]; if (op === 178) return [0, 1]; if (op === 179) return [1, 0]; if (op === 180) return [1, 1]; if (op === 181) return [2, 0];
        if (op <= 186) { const pd = x.pd || (x.pd = parseMethodDesc(cp[x.cpi].desc)); return [pd.args.length + (op === 184 || op === 186 ? 0 : 1), pd.ret === 'V' ? 0 : 1]; } if (op === 187) return [0, 1]; if (op <= 190) return [1, 1]; if (op === 192 || op === 193) return [1, 1]; if (op === 194 || op === 195) return [1, 0]; return null;
      };
      const pure = x => x.op === 'K' || (x.op <= 45) || (x.op >= 96 && x.op <= 152 && x.op !== 132 && (![108, 109, 112, 113].includes(x.op) || x.may === false)) || (x.op === 178 && x.fz) || (x.op === 184 && x.ev) || (x.op === 187 && x.may === false) || x.op === 193 || (x.op === 192 && x.may === false) || ((x.op === 50 || (x.op >= 46 && x.op <= 53)) && x.tbl);
      for (let i = 0; i < ins.length; i++) {
        if (ins[i].op !== 'POP') continue; let k = 0;
        for (let j = i - 1; j >= 0; j--) {
          const x = ins[j], e = io(x); if (!e) break; const [nin, nout] = e;
          if (nout > k) {
            if (x.op === 'DUP') { ins.splice(i, 1); ins.splice(j, 1); i = Math.max(-1, j - 2); ch = true; }
            else if (pure(x)) { ins.splice(i, 1); ins.splice(j, 1, ...Array.from({ length: nin }, () => ({ op: 'POP', pc: x.pc }))); i = Math.max(-1, j - 1); ch = true; }
            break;
          }
          k = k - nout + nin;
        }
      }
      // `new String / Random` whose constructor was folded away leaves NEW, DUP behind: handled by the DUP and NEW rules above
      return ch;
    }
    deadStores(g, env) {
      for (let pass = 0; pass < 12; pass++) {
        const blocks = [...reach(g)], live = new Map(blocks.map(b => [b, new Set()])); let again = true;
        const rd = x => x.op === 132 || (typeof x.op === 'number' && x.op >= 21 && x.op <= 45), wr = x => typeof x.op === 'number' && x.op >= 54 && x.op <= 78;
        const outOf = b => { const o = new Set(); for (const s of succs(b)) for (const v of live.get(s)) o.add(v); return o; };
        while (again) { again = false; for (let q = blocks.length - 1; q >= 0; q--) { const b = blocks[q], L = outOf(b), H = new Set(); for (const h of b.h) for (const v of live.get(h.to)) H.add(v); H.forEach(v => L.add(v)); for (let i = b.ins.length - 1; i >= 0; i--) { const x = b.ins[i]; if (wr(x) && !H.has(x.idx)) L.delete(x.idx); if (rd(x) && x.op !== 132) L.add(x.idx); } const c = live.get(b); if (L.size !== c.size) { live.set(b, L); again = true; } } }
        let n = 0; const hset = new Set(); for (const b of blocks) for (const h of b.h) hset.add(h.to);
        for (const b of blocks) {
          const L = outOf(b), H = new Set(); for (const h of b.h) for (const v of live.get(h.to)) H.add(v); H.forEach(v => L.add(v));
          for (let i = b.ins.length - 1; i >= 0; i--) { const x = b.ins[i]; if (wr(x)) { if (!L.has(x.idx) && !(i === 0 && hset.has(b))) { b.ins[i] = { op: 'POP', pc: x.pc }; n++; } else if (!H.has(x.idx)) L.delete(x.idx); } else if (x.op === 132) { if (!L.has(x.idx)) { b.ins.splice(i, 1); n++; } } else if (rd(x)) L.add(x.idx); }
          this.dropPops(b, env);
        }
        if (!n) break; env.count('deadStores', n);
      }
    }

    /** Back edges of one loop that all end in the same instructions: give them a shared tail again (the update part of a `for`). */
    shareUpdates(g) {
      const blocks = reach(g), pr = preds(blocks); let did = false; const txt = x => x.op === 'K' ? 'K' + x.v.t + x.v.c : x.op + ':' + (x.idx === undefined ? '' : x.idx) + ':' + (x.inc === undefined ? '' : x.inc) + ':' + (x.cpi === undefined ? '' : x.cpi) + ':' + (x.val === undefined ? '' : x.val);
      for (const h of blocks) {
        const back = [...new Set(pr.get(h))].filter(p => p.t.k === 'goto' && this.reaches(h, p)); if (back.length < 2 || !back.every(b => this.sameHandlers(b, back[0]) && b.h.length === back[0].h.length)) continue;
        let n = 0; while (back.every(b => b.ins.length > n && txt(b.ins[b.ins.length - 1 - n]) === txt(back[0].ins[back[0].ins.length - 1 - n]))) n++; // longest common suffix
        let depth = 0, best = 0; const tail = back[0].ins.slice(back[0].ins.length - n); // cut only where the stack is empty
        for (let k = tail.length - 1; k >= 0; k--) { const x = tail[k], op = x.op, d = op === 'K' || (op >= 1 && op <= 45) ? 1 : op === 132 || op === 'DUP' ? (op === 132 ? 0 : 1) : op === 'POP' || (op >= 54 && op <= 78) || (op >= 96 && op <= 115) || (op >= 120 && op <= 131) ? -1 : (op >= 116 && op <= 119) || (op >= 133 && op <= 147) ? 0 : null; if (d === null) break; depth -= d; if (!depth) best = tail.length - k; }
        if (!best) continue; const c = block(back[0]); c.ins = back[0].ins.slice(-best); c.t = { k: 'goto', next: h }; c.pc = Math.max(...back.map(b => b.pc)) + 0.5; for (const b of back) { b.ins.length -= best; b.t = { k: 'goto', next: c }; } did = true;
      }
      return did;
    }
    reaches(a, b) { const seen = new Set([a]), q = [a]; while (q.length) { const n = q.pop(); if (n === b) return true; for (const s of succs(n)) if (!seen.has(s)) { seen.add(s); q.push(s); } } return false; }

    /* ---------------- back to bytecode ---------------- */

    layout(g, byPc) {
      const blocks = reach(g); if (byPc) return [g.entry].concat([...blocks].filter(b => b !== g.entry).sort((a, b) => a.pc - b.pc || a.id - b.id));
      // natural loops, so that a loop body stays in one piece
      const state = new Map(), back = [], pr = preds(blocks); for (const b of blocks) for (const h of b.h) pr.get(h.to).push(b);
      const all = b => succs(b).concat(b.h.map(h => h.to)); const stack = [[g.entry, 0]]; state.set(g.entry, 1);
      while (stack.length) { const f = stack[stack.length - 1], s = all(f[0]); if (f[1] < s.length) { const n = s[f[1]++]; if (!state.has(n)) { state.set(n, 1); stack.push([n, 0]); } else if (state.get(n) === 1) back.push([f[0], n]); } else { state.set(f[0], 2); stack.pop(); } }
      const loops = new Map(); for (const [u, h] of back) { let L = loops.get(h); if (!L) loops.set(h, L = new Set([h])); const q = [u]; while (q.length) { const b = q.pop(); if (L.has(b)) continue; L.add(b); q.push(...pr.get(b)); } }
      const sets = [...loops.values()], exits = (u, v) => { let n = 0; for (const L of sets) if (L.has(u) && !L.has(v)) n++; return n; };
      const order = b => { const t = b.t; const l = b.h.map(h => h.to).reverse(); if (t.k === 'goto') l.push(t.next); else if (t.k === 'if') { const end = q => q.t.k === 'ret' || q.t.k === 'throw'; if (!loops.has(b) && end(t.to) !== end(t.next)) return (end(t.to) ? [t.next, t.to] : [t.to, t.next]).reduce((a, v) => a.concat(v), l.slice()); l.push(t.to, t.next); } else if (t.k === 'switch') l.push(t.def, ...t.cases.map(c => c.to).reverse()); return l.map((v, i) => [v, exits(b, v), i]).sort((a, c) => c[1] - a[1] || a[2] - c[2]).map(a => a[0]); };
      const post = [], seen = new Set([g.entry]), st = [[g.entry, order(g.entry), 0]];
      while (st.length) { const f = st[st.length - 1]; if (f[2] < f[1].length) { const n = f[1][f[2]++]; if (!seen.has(n)) { seen.add(n); st.push([n, order(n), 0]); } } else { post.push(f[0]); st.pop(); } }
      return post.reverse();
    }
    emit(g, env, seq) {
      const { pool } = env, bytes = [], at = new Map(), fix = [], pcs = []; const u2 = v => bytes.push((v >> 8) & 255, v & 255), jump = (from, to, wide) => { fix.push({ from, pos: bytes.length, to, wide }); bytes.push(0, 0); if (wide) bytes.push(0, 0); };
      const ldc = (i, w) => { if (w) { bytes.push(20); u2(i); } else if (i < 256) bytes.push(18, i); else { bytes.push(19); u2(i); } };
      const widths = this.widths(g, env); if (!widths) return null;
      for (let q = 0; q < seq.length; q++) {
        const b = seq[q], nx = seq[q + 1]; at.set(b, bytes.length);
        b.ins.forEach((x, i) => {
          pcs.push([bytes.length, x.pc]); const op = x.op;
          if (op === 'K') {
            const { t, c } = x.v;
            if (t === 'I') { if (c >= -1 && c <= 5) bytes.push(c + 3); else if (c >= -128 && c < 128) bytes.push(16, c & 255); else if (c >= -32768 && c < 32768) { bytes.push(17); u2(c); } else ldc(pool.int(c)); }
            else if (t === 'J') { if (c === 0n || c === 1n) bytes.push(9 + Number(c)); else ldc(pool.lng(c), true); } else if (t === 'F') { if (Object.is(c, 0) || c === 1 || c === 2) bytes.push(11 + c); else ldc(pool.flt(c)); } else if (t === 'D') { if (Object.is(c, 0) || c === 1) bytes.push(14 + c); else ldc(pool.dbl(c), true); }
            else if (t === 'S') ldc(pool.str(c, x.note)); else bytes.push(1);
          } else if (op === 'POP') bytes.push(widths.get(x) ? 88 : 87); else if (op === 'DUP') bytes.push(widths.get(x) ? 92 : 89);
          else if (x.raw) for (const v of x.raw) bytes.push(v);
          else if (x.idx !== undefined) { if (x.idx > 255) { bytes.push(196, op); u2(x.idx); } else bytes.push(op, x.idx); }
          else throw new Error('cannot encode ' + op);
        });
        const t = b.t, p = bytes.length; pcs.push([p, t.pc]);
        if (t.k === 'goto') { if (t.next !== nx) { bytes.push(167); jump(p, t.next); } }
        else if (t.k === 'if') { if (t.next === nx) { bytes.push(t.op); jump(p, t.to); } else if (t.to === nx) { bytes.push(INV[t.op]); jump(p, t.next); } else { bytes.push(t.op); jump(p, t.to); const p2 = bytes.length; bytes.push(167); jump(p2, t.next); } }
        else if (t.k === 'switch') {
          const cs = t.cases.slice().sort((a, c) => a.key - c.key), lo = cs.length ? cs[0].key : 0, hi = cs.length ? cs[cs.length - 1].key : -1, table = cs.length && hi - lo < cs.length * 3 + 4; const u4 = v => bytes.push((v >> 24) & 255, (v >> 16) & 255, (v >> 8) & 255, v & 255);
          bytes.push(table ? 170 : 171); while (bytes.length % 4) bytes.push(0); jump(p, t.def, true);
          if (table) { u4(lo); u4(hi); const m = new Map(cs.map(c => [c.key, c.to])); for (let k = lo; k <= hi; k++) jump(p, m.get(k) || t.def, true); } else { u4(cs.length); for (const c of cs) { u4(c.key); jump(p, c.to, true); } }
        } else bytes.push(t.op);
      }
      if (bytes.length > 32000) return null;
      for (const f of fix) { const d = at.get(f.to) - f.from; if (f.wide) { bytes[f.pos] = (d >> 24) & 255; bytes[f.pos + 1] = (d >> 16) & 255; bytes[f.pos + 2] = (d >> 8) & 255; bytes[f.pos + 3] = d & 255; } else { bytes[f.pos] = (d >> 8) & 255; bytes[f.pos + 1] = d & 255; } }
      const end = b => { const i = seq.indexOf(b); return i + 1 < seq.length ? at.get(seq[i + 1]) : bytes.length; }, regions = new Map(); // region -> ranges
      for (const b of seq) for (const h of b.h) { const s = at.get(b), e = end(b); if (s === e) continue; let r = regions.get(h.r); if (!r) regions.set(h.r, r = []); const last = r[r.length - 1]; if (last && last.end === s && last.handler === at.get(h.to)) last.end = e; else r.push({ start: s, end: e, handler: at.get(h.to), type: h.type }); }
      const exc = [...regions.keys()].sort((a, b) => a - b).flatMap(k => regions.get(k));
      // carry debug tables over where the original instruction survived
      const A = env.m.code.attrs || {}, attrs = {}, remap = (s, e) => { let lo = Infinity, hi = -1; for (let i = 0; i < pcs.length; i++) { const o = pcs[i][1]; if (o === undefined || o < s || o >= e) continue; lo = Math.min(lo, pcs[i][0]); hi = Math.max(hi, i + 1 < pcs.length ? pcs[i + 1][0] : bytes.length); } return hi < 0 ? null : [lo, hi]; };
      for (const k of ['LocalVariableTable', 'LocalVariableTypeTable']) if (Array.isArray(A[k])) attrs[k] = A[k].map(v => { const r = remap(v.start, v.start + v.len); return r && Object.assign({}, v, { start: r[0], len: r[1] - r[0] }); }).filter(Boolean);
      return { maxStack: env.m.code.maxStack + 8, maxLocals: env.maxLocals, code: Uint8Array.from(bytes), exc, attrs };
    }
    widths(g, env) { // pop vs pop2, dup vs dup2
      const st = this.analyze(g, env); if (!st) return null; const w = new Map();
      for (const b of reach(g)) { const s0 = st.get(b); if (s0) this.exec(b, s0.l.slice(), s0.s.slice(), env, null, (i, x, inp) => { if (x.op === 'POP' || x.op === 'DUP') w.set(x, inp[0].w); }); else return null; if (env.bad) return null; }
      return w;
    }
    finish(g, env) {
      const { cf, m } = env, make = byPc => { const c = this.emit(g, env, this.layout(g, byPc)); return c && Object.assign({}, m, { code: c, origCode: m.code }); };
      let best = make(true); if (!best) return null;
      if (this.opts.measure && g.entry) {
        const score = q => { try { return this.opts.measure(Object.assign({}, cf, { cp: env.pool.cp, methods: [q] })); } catch (e) { return Infinity; } };
        const s1 = score(best); if (s1 > 0 || env.flow) { const alt = make(false); if (alt && score(alt) <= s1 - (env.flow ? 0 : 1)) best = alt; }
      }
      const after = reach(g).size; if (after < env.size0) env.count('blocksRemoved', env.size0 - after);
      return { m: best, counts: env.C, decrypted: env.decrypted, calls: env.calls };
    }
  }

  /* ---------- class writer ---------- */
  /** Serialise a cleaned class: the original bytes with a longer constant pool and new Code attributes. */
  function writeClass(orig, cf) {
    if (!cf.cleaned) return orig; const dv = new DataView(orig.buffer, orig.byteOffset, orig.byteLength); const out = []; let size = 0; const put = u => { out.push(u); size += u.length; };
    const b2 = (...v) => Uint8Array.from(v.flatMap(x => [(x >> 8) & 255, x & 255])), b4 = v => Uint8Array.of(v >>> 24, v >>> 16, v >>> 8, v);
    let p = 10; for (let i = 1, n = dv.getUint16(8); i < n; i++) { const t = orig[p]; if (t === 1) p += 3 + dv.getUint16(p + 1); else if (t === 5 || t === 6) { p += 9; i++; } else p += { 3: 5, 4: 5, 7: 3, 8: 3, 16: 3, 19: 3, 20: 3, 15: 4 }[t] || 5; }
    const mutf = s => { const o = []; for (let i = 0; i < s.length; i++) { const c = s.charCodeAt(i); if (c && c < 0x80) o.push(c); else if (c < 0x800) o.push(0xc0 | (c >> 6), 0x80 | (c & 63)); else o.push(0xe0 | (c >> 12), 0x80 | ((c >> 6) & 63), 0x80 | (c & 63)); } return o; };
    put(orig.subarray(0, 8)); put(b2(cf.cp.length)); put(orig.subarray(10, p));
    for (let i = cf.cpBase; i < cf.cp.length; i++) {
      const e = cf.cp[i]; if (!e) continue;
      switch (e.tag) {
        case 1: { const u = mutf(e.v); if (u.length > 65535) { const cut = Uint8Array.from(mutf(e.v.slice(0, 20000))); put(Uint8Array.of(1)); put(b2(cut.length)); put(cut); } else { put(Uint8Array.of(1)); put(b2(u.length)); put(Uint8Array.from(u)); } break; }
        case 3: put(Uint8Array.of(3)); put(b4(e.v)); break;
        case 4: { const v = new DataView(new ArrayBuffer(5)); v.setUint8(0, 4); v.setFloat32(1, e.v); put(new Uint8Array(v.buffer)); break; }
        case 5: { const v = new DataView(new ArrayBuffer(9)); v.setUint8(0, 5); v.setBigInt64(1, e.v); put(new Uint8Array(v.buffer)); break; }
        case 6: { const v = new DataView(new ArrayBuffer(9)); v.setUint8(0, 6); v.setFloat64(1, e.v); put(new Uint8Array(v.buffer)); break; }
        case 7: case 8: put(Uint8Array.of(e.tag)); put(b2(e.a)); break;
        default: put(Uint8Array.of(e.tag)); put(b2(e.a, e.b));
      }
    }
    const s0 = p; p += 6; p += 2 + 2 * dv.getUint16(p); const attrs = () => { let n = dv.getUint16(p); p += 2; while (n--) p += 6 + dv.getUint32(p + 2); };
    let n = dv.getUint16(p); p += 2; while (n--) { p += 6; attrs(); } const nm = dv.getUint16(p); p += 2; put(orig.subarray(s0, p));
    for (let i = 0; i < nm; i++) {
      const m = cf.methods[i], ms = p; p += 6; const an = dv.getUint16(p); p += 2; if (!m || !m.origCode) { p -= 2; attrs(); put(orig.subarray(ms, p)); continue; }
      put(orig.subarray(ms, p));
      for (let k = 0; k < an; k++) {
        const as = p, ni = dv.getUint16(p); p += 6 + dv.getUint32(p + 2); if (cf.cp[ni].v !== 'Code') { put(orig.subarray(as, p)); continue; }
        const c = m.code, len = 12 + c.code.length + 8 * c.exc.length; put(b2(ni)); put(b4(len)); put(b2(Math.min(65535, c.maxStack), Math.min(65535, c.maxLocals))); put(b4(c.code.length)); put(c.code); put(b2(c.exc.length));
        for (const e of c.exc) { let t = 0; if (e.type) { t = cf.cp.findIndex(q => q && q.tag === 7 && q.name === e.type); if (t < 0) t = 0; } put(b2(e.start, e.end, e.handler, t)); } put(b2(0));
      }
    }
    put(orig.subarray(p)); const r = new Uint8Array(size); let o = 0; for (const u of out) { r.set(u, o); o += u.length; } return r;
  }

  root.UDeobf = { Deobfuscator, writeClass, buildGraph, parse };
})(typeof self !== 'undefined' ? self : this);
