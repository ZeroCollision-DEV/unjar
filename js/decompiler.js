/* Unjar — Java bytecode decompiler.
 *
 * Pipeline per method:
 *   1. disassemble, split into basic blocks (jumps, switches, exception ranges)
 *   2. symbolic stack execution per block -> expression trees + statements,
 *      with values that cross block edges carried in synthetic variables
 *      (unified across merge points with union-find)
 *   3. structuring: loops (while / do-while / for), if / else / else-if,
 *      switch, try / catch, labeled break / continue, goto fallback
 *   4. clean-up: ternaries, boolean materialisation, synthetic-variable
 *      inlining, string-builder chains, for-loop recovery
 *   5. deobfuscation folds: byte/char-array strings, Base64, emulated
 *      decryptor calls and emulated static string tables
 */
(function (root) {
  'use strict';
  const { disassemble, parseMethodDesc, typeName, ACC } = root.UClass;

  /* ---------------- Generic signatures ---------------- */
  function sigParser(sig, simple) {
    let i = 0;
    const peek = () => sig[i];
    function typeArgs() {
      if (peek() !== '<') return '';
      i++; const out = [];
      while (peek() !== '>' && i < sig.length) {
        const c = peek();
        if (c === '*') { i++; out.push('?'); }
        else if (c === '+') { i++; out.push('? extends ' + type()); }
        else if (c === '-') { i++; out.push('? super ' + type()); }
        else out.push(type());
      }
      i++; return '<' + out.join(', ') + '>';
    }
    function classType() {
      i++; let name = ''; let args = '';
      let out = '';
      while (i < sig.length) {
        const c = peek();
        if (c === '<') { args = typeArgs(); continue; }
        if (c === '.' || c === ';') {
          out = out ? out + '.' + name.slice(name.lastIndexOf('$') + 1) + args : simple(name) + args;
          name = ''; args = ''; i++;
          if (c === ';') break; continue;
        }
        name += c; i++;
      }
      return out;
    }
    function type() {
      const c = peek();
      if (c === 'L') return classType();
      if (c === 'T') { i++; const e = sig.indexOf(';', i); const n = sig.slice(i, e); i = e + 1; return n; }
      if (c === '[') { i++; return type() + '[]'; }
      i++; return typeName(c);
    }
    function typeParams() {
      if (peek() !== '<') return '';
      i++; const out = [];
      while (peek() !== '>' && i < sig.length) {
        const c = sig.indexOf(':', i); const n = sig.slice(i, c); i = c;
        const bounds = [];
        while (peek() === ':') { i++; if (peek() === ':') continue; if (peek() === '>' ) break; const t = type(); if (t !== 'Object') bounds.push(t); }
        out.push(n + (bounds.length ? ' extends ' + bounds.join(' & ') : ''));
      }
      i++; return '<' + out.join(', ') + '>';
    }
    return {
      method() {
        const tp = typeParams(); const params = [];
        if (peek() === '(') { i++; while (peek() !== ')' && i < sig.length) params.push(type()); i++; }
        const ret = type(); const thr = [];
        while (peek() === '^') { i++; thr.push(type()); }
        return { tp, params, ret, thr };
      },
      field() { return type(); },
      cls() {
        const tp = typeParams(); const sup = type(); const ifs = [];
        while (i < sig.length) ifs.push(type());
        return { tp, sup, ifs };
      }
    };
  }

  /* ---------------- Expression helpers ---------------- */
  const OBJ = 'Ljava/lang/Object;', STR = 'Ljava/lang/String;';
  const printable = s => typeof s === 'string' && !/[\u0000-\u0008\u000e-\u001f]/.test(s);
  const lit = (v, jt) => ({ k: 'lit', v, jt });
  const cat = jt => (jt === 'J' || jt === 'D') ? 2 : 1;
  const FLIP = { '==': '!=', '!=': '==', '<': '>=', '>=': '<', '>': '<=', '<=': '>' };
  const PREC = { assign: 1, tern: 2, or: 3, and: 4, '|': 5, '^': 6, '&': 7, '==': 8, '!=': 8, '<': 9, '>': 9, '<=': 9, '>=': 9, inst: 9, '<<': 10, '>>': 10, '>>>': 10, '+': 11, '-': 11, '*': 12, '/': 12, '%': 12, unary: 13, cast: 13, post: 14 };

  function neg(c) {
    if (!c) return c;
    switch (c.k) {
      case 'cond': if (c.a && (c.a.jt === 'F' || c.a.jt === 'D') && c.op !== '==' && c.op !== '!=') return { k: 'not', a: c }; return { k: 'cond', op: FLIP[c.op], a: c.a, b: c.b, jt: 'Z' };
      case 'not': return c.a;
      case 'tern': if (c.jt === 'Z') return { k: 'tern', c: c.c, a: neg(c.a), b: neg(c.b), jt: 'Z' }; break;
      case 'and': return { k: 'or', a: neg(c.a), b: neg(c.b), jt: 'Z' };
      case 'or': return { k: 'and', a: neg(c.a), b: neg(c.b), jt: 'Z' };
      case 'lit': if (typeof c.v === 'boolean') return lit(!c.v, 'Z'); if (typeof c.v === 'number') return lit(!c.v, 'Z'); break;
    }
    return { k: 'not', a: c, jt: 'Z' };
  }
  function asBool(e) {
    if (e.k === 'lit' && typeof e.v === 'number' && (e.v === 0 || e.v === 1)) return lit(!!e.v, 'Z');
    return e;
  }
  function coerce(e, jt) {
    if (!e || !jt) return e;
    if (e.k === 'lit' && typeof e.v === 'number') {
      if (jt === 'Z' && (e.v === 0 || e.v === 1)) return lit(!!e.v, 'Z');
      if (jt === 'C' && e.v >= 0 && e.v < 65536 && e.jt !== 'C') return lit(e.v, 'C');
      if ((jt === 'J') && e.jt !== 'J') return lit(BigInt(e.v), 'J');
      if ((jt === 'F' || jt === 'D') && e.jt === 'I') return lit(e.v, jt);
    }
    if (e.k === 'tern' && jt === 'Z') { e.a = coerce(e.a, jt); e.b = coerce(e.b, jt); }
    return e;
  }
  function isPure(e) {
    if (!e) return true;
    switch (e.k) {
      case 'lit': case 'this': case 'cls': case 'local': case 'stk': case 'caught': return true;
      case 'bin': case 'cond': case 'and': case 'or': return isPure(e.a) && isPure(e.b);
      case 'not': case 'neg': case 'cast': case 'inst': return isPure(e.a);
      case 'field': return e.obj ? isPure(e.obj) : true;
      default: return false;
    }
  }
  function refsLocal(e, idx) {
    let f = false;
    walkExpr(e, x => { if (x.k === 'local' && x.i === idx) f = true; });
    return f;
  }
  /** The type a variable must have to hold both. */
  const FAMILY = [['java/util/List', /^java\/util\/(\w*List|Vector|Stack)$/], ['java/util/Set', /^java\/util\/\w*Set$/], ['java/util/Map', /^java\/util\/(concurrent\/)?\w*(Map|Hashtable)$/], ['java/util/Collection', /^java\/util\/(\w*(List|Set|Deque|Queue)|Collection|Vector)$/], ['java/io/InputStream', /InputStream$/], ['java/io/OutputStream', /(OutputStream|PrintStream)$/], ['java/io/Reader', /Reader$/], ['java/io/Writer', /Writer$/], ['java/lang/Number', /^java\/(lang\/(Integer|Long|Short|Byte|Double|Float|Number)|math\/Big\w+)$/], ['java/lang/Exception', /Exception$/], ['java/lang/Throwable', /(Exception|Error|Throwable)$/], ['java/lang/CharSequence', /^java\/lang\/(String|StringBuilder|StringBuffer|CharSequence)$/]];
  function commonType(a, b, supersOf) {
    if (a === b) return a; if (a === 'null' || !a) return b; if (b === 'null' || !b) return a; const O = 'Ljava/lang/Object;'; if (a === O || b === O || a[0] !== 'L' || b[0] !== 'L') return O;
    const x = a.slice(1, -1), y = b.slice(1, -1); if (supersOf) { const up = n => [n, ...supersOf(n)], ux = up(x), uy = up(y); const hit = ux.find(n => n !== 'java/lang/Object' && uy.includes(n)); if (hit) return 'L' + hit + ';'; }
    for (const [n, re] of FAMILY) if (re.test(x) && re.test(y)) return 'L' + n + ';'; return O;
  }
  function walkExpr(e, fn) {
    if (!e || typeof e !== 'object') return;
    fn(e);
    for (const key of ['a', 'b', 'c', 'obj', 'v', 'target', 'i2', 'size', 'e']) if (e[key] && typeof e[key] === 'object' && e[key].k) walkExpr(e[key], fn);
    if (e.args) e.args.forEach(x => walkExpr(x, fn));
    if (e.init) e.init.forEach(x => walkExpr(x, fn));
    if (e.dims) e.dims.forEach(x => walkExpr(x, fn));
    if (e.parts) e.parts.forEach(x => walkExpr(x, fn));
  }
  function mapExpr(e, fn) {
    if (!e || typeof e !== 'object' || !e.k) return e;
    for (const key of ['a', 'b', 'c', 'obj', 'v', 'target', 'i2', 'size', 'e']) if (e[key] && typeof e[key] === 'object' && e[key].k) e[key] = mapExpr(e[key], fn);
    for (const key of ['args', 'init', 'dims', 'parts']) if (e[key]) e[key] = e[key].map(x => mapExpr(x, fn));
    return fn(e) || e;
  }

  /** Outer$Inner -> Outer.Inner; numbers (anonymous classes) and leading or trailing $ stay. */
  const dotted = s => s.replace(/(?<=[^$.])\$(?=[A-Za-z_$][^]*)(?!\$*$)/g, '.').split('.').map(safeId).join('.');
  function safeId(n) { if (n === '<init>' || n === '<clinit>') return n; if (/^[A-Za-z_$][\w$]*$/.test(n)) return RESERVED.has(n) ? n + '_' : n; const t = n.replace(/[^\p{ID_Continue}$]/gu, '_'); return /^[\p{ID_Start}$_]/u.test(t) ? t : '_' + t; }
  /** The class that the class n (short name) is written inside, or null. */
  function nestParent(n) {
    const cut = n.lastIndexOf('/') + 1, s = n.slice(cut), d = s.replace(/(?<=[^$.])\$(?=[A-Za-z_$][^]*)(?!\$*$)/g, '.'), k = d.lastIndexOf('.');
    if (k > 0) return n.slice(0, cut + k); const m = s.match(/^(.*?[^$])\$\d/); return m ? n.slice(0, cut) + m[1] : null;
  }

  /* ---------------- Main ---------------- */
  function decompileClass(cf, opts) {
    opts = opts || {};
    const names = opts.names || {};
    const mapCls = n => (names.cls ? names.cls(n) : n) || n;
    const mapField = (o, n, d) => safeId((names.field ? names.field(o, n, d) : n) || n);
    const mapMethod = (o, n, d) => safeId((names.method ? names.method(o, n, d) : n) || n);
    const part = opts.part || null; // set when this class is printed inside another one
    const imports = part ? part.imports : new Set(), taken = part ? part.taken : new Map(['Object', 'String', 'Integer', 'Long', 'Boolean', 'Class', 'Override', 'Throwable', 'Exception', 'System', 'Math', 'Thread'].map(n => [n, 'java/lang/' + n])), inlined = part ? part.inlined : new Set(), kept = part ? part.kept : new Set();
    const thisName = mapCls(cf.name);
    const thisPkg = part ? part.pkg : thisName.includes('/') ? thisName.slice(0, thisName.lastIndexOf('/')) : '';
    const decrypted = [];
    const simple = internal => {
      const n = mapCls(internal), cut = n.lastIndexOf('/'), pkg = cut > 0 ? n.slice(0, cut) : '', s = dotted(n.slice(cut + 1)), head = s.split('.')[0], full = (pkg ? pkg + '/' : '') + head;
      if (!taken.has(head)) taken.set(head, full); else if (taken.get(head) !== full && pkg) return pkg.split('/').map(safeId).join('.') + '.' + s; // two classes of the same name: spell this one out
      if (pkg && pkg !== thisPkg && pkg !== 'java/lang') imports.add(pkg.split('/').map(safeId).join('.') + '.' + head);
      return s;
    };
    const tn = d => typeName(d, simple);

    const out = [];
    const lines = [];
    const memberLines = [];
    const emitLine = (s, ind) => { out.push('    '.repeat(ind || 0) + s); };

    // ---- header ----
    const pkg = thisPkg;
    const isIface = cf.access & ACC.INTERFACE, isEnum = cf.access & ACC.ENUM, isAnno = cf.access & ACC.ANNOTATION;
    const rec = cf.attrs.Record;
    const annLines = annotationLines(cf.attrs, simple);
    const self = (cf.attrs.InnerClasses || []).find(e => e.inner === cf.name), constBody = isEnum && cf.superName !== 'java/lang/Enum'; // the body of one enum constant
    let kind = isAnno ? '@interface' : isIface ? 'interface' : constBody ? 'class' : isEnum ? 'enum' : rec ? 'record' : 'class';
    let mods = root.UClass.accessString((self && part ? self.access & ~ACC.STATIC : cf.access) & ~(ACC.SYNCHRONIZED) & ~(isIface ? ACC.ABSTRACT : 0) & ~(isEnum ? ACC.ABSTRACT : 0) & ~(isEnum || rec ? ACC.FINAL : 0), 'class');
    const header0 = head => part && kind === 'class' && !outerOf(cf.name) ? 'static ' + head : head;
    if (cf.access & ACC.SYNTHETIC) mods = (mods + ' /* synthetic */').trim();
    const shortName = dotted(thisName.slice(thisName.lastIndexOf('/') + 1)).split('.').pop();
    let head = (mods ? mods + ' ' : '') + kind + ' ' + shortName;
    let sup = cf.superName && cf.superName !== 'java/lang/Object' && cf.superName !== 'java/lang/Enum' && cf.superName !== 'java/lang/Record' ? simple(cf.superName) : null;
    let ifs = cf.interfaces.filter(x => !(isAnno && x === 'java/lang/annotation/Annotation')).map(simple);
    if (cf.attrs.Signature && typeof cf.attrs.Signature === 'string') {
      try {
        const s = sigParser(cf.attrs.Signature, simple).cls();
        head += s.tp;
        if (s.sup && s.sup !== 'Object' && !s.sup.startsWith('Enum<') && s.sup !== 'Record') sup = s.sup;
        if (s.ifs.length) ifs = s.ifs;
      } catch (e) { /* ignore */ }
    }
    if (rec) head += '(' + rec.map(c => { let t = null; try { if (c.attrs && c.attrs.Signature) t = sigParser(c.attrs.Signature, simple).field(); } catch (e) {} return (t || tn(c.desc)) + ' ' + mapField(cf.name, c.name, c.desc); }).join(', ') + ')';
    if (sup && !isIface) head += ' extends ' + sup;
    if (ifs.length) head += (isIface ? ' extends ' : ' implements ') + ifs.join(', ');

    const body = [];
    let ind = 1;
    const B = (s, i) => body.push('    '.repeat(i == null ? ind : i) + s);

    const fieldDescs = {}; for (const f of cf.fields) fieldDescs[f.name] = f.desc;
    const initOf = new Map(); // static field -> initialiser text taken from <clinit>
    const enumArgs = new Map(); let enumDone = false;
    const hoist = (stmts, print, note, P) => {
      let last = -1, valuesInit = null; const own = e => e.k === 'field' && !e.obj && e.owner === cf.name; const free = e => { let ok = true; walkExpr(e, x => { if (x.k === 'local' || x.k === 'stk' || x.k === 'raw' || x.k === 'uninit' || x.k === 'caught') ok = false; }); return ok; };
      const take = () => {
        const s = stmts[0]; if (!s || s.k !== 'assign' || !own(s.target) || !free(s.v)) return false;
        if (isEnum && s.target.name === '$VALUES' && enumArgs.size === cf.fields.filter(f => f.access & ACC.ENUM).length) { valuesInit = s; stmts.shift(); return true; }
        const ix = cf.fields.findIndex(f => f.name === s.target.name && f.desc === s.target.desc), f = cf.fields[ix]; if (!f || ix <= last || !(f.access & ACC.STATIC) || f.attrs.ConstantValue) return false;
        if (isEnum && (f.access & ACC.ENUM)) { const v = s.v; if (v.k !== 'new' || v.args.length < 2 || v.args[0].k !== 'lit' || v.args[1].k !== 'lit') return false; const a = v.args.slice(2); enumArgs.set(f, (a.length ? '(' + a.map(print).join(', ') + ')' : '')); if (v.cls !== cf.name) { const b = P.anonBody && P.anonBody(v, P, 2); enumArgs.set(f, b ? (b.args.length ? '(' + b.args.join(', ') + ')' : '') + ' {\n' + b.lines.join('\n') + '\n}' : enumArgs.get(f) + ' /* body: ' + simple(v.cls) + ' */'); } }
        else initOf.set(f, [print(s.v), note(s.v)]);
        last = ix; stmts.shift(); return true;
      };
      while (take()); enumDone = isEnum && cf.fields.filter(f => f.access & ACC.ENUM).every(f => enumArgs.has(f));
      if (isEnum && !enumDone) { enumArgs.clear(); if (valuesInit) stmts.unshift(valuesInit); } return true;
    };

    /** The body of an anonymous class, for printing at the `new` that creates it. Null when it has to stay a class of its own. */
    const anonCache = new Map(), chain = part && part.chain || [cf.name];
    const anonBody = (e, P, skip) => {
      const key = e.cls + '|' + e.args.map(a => a.k === 'local' ? a.name : a.k).join(); if (anonCache.has(key)) return anonCache.get(key);
      let out = null; try { out = makeAnon(e, P, skip || 0); } catch (err) { out = null; } if (out) inlined.add(e.cls); else kept.add(e.cls); anonCache.set(key, out); return out;
    };
    function makeAnon(e, P, skip) {
      const a = opts.classOf && opts.classOf(e.cls); if (!a || chain.includes(a.name) || chain.length > 5 || a.interfaces.length > 1) return null;
      const me = (a.attrs.InnerClasses || []).find(q => q.inner === a.name); if (!skip && (me ? me.name !== null : !/\$\d+$/.test(a.name))) return null; if (a.access & ACC.INTERFACE || (!skip && a.access & ACC.ENUM)) return null;
      const inits = a.methods.filter(m => m.name === '<init>'); if (inits.length !== 1 || !inits[0].code || inits[0].desc !== e.desc || a.methods.some(m => m.name === '<clinit>')) return null;
      const ctor = inits[0], ins = disassemble(ctor.code.code), pos = new Map(), ds = parseMethodDesc(ctor.desc).args; let sl = 1; ds.forEach((d, i) => { pos.set(sl, i); sl += cat(d); });
      const load = x => x && x.op >= 21 && x.op <= 45 && pos.has(x.idx) ? pos.get(x.idx) : -1, given = i => { const q = e.args[i]; return q.k === 'this' ? (part && part.anon ? '\u0002' : simple(cf.name) + '.this') : q.k === 'local' ? q.name : isPure(q) ? printExpr(q, P, 14) : '\u0002'; };
      const subst = new Map(); let k = 0; const grab = () => { while (ins[k] && ins[k].op === 42 && load(ins[k + 1]) >= 0 && ins[k + 2] && ins[k + 2].op === 181 && a.cp[ins[k + 2].cpi].owner === a.name && (a.fields.find(f => f.name === a.cp[ins[k + 2].cpi].name) || { access: 0 }).access & ACC.SYNTHETIC) { subst.set(a.cp[ins[k + 2].cpi].name, given(load(ins[k + 1]))); k += 3; } };
      grab(); if (!ins[k] || ins[k].op !== 42) return null; k++; const sup = []; while (load(ins[k]) >= 0) { sup.push(load(ins[k])); k++; }
      let nulls = 0; while (ins[k] && ins[k].op === 1) { nulls++; k++; } // older javac passes null for a synthetic "access" parameter
      if (!ins[k] || ins[k].op !== 183 || a.cp[ins[k].cpi].owner !== a.superName) return null;
      { const sd = parseMethodDesc(a.cp[ins[k].cpi].desc).args; if (sd.length !== sup.length + nulls || sd.slice(sup.length).some(d => !/\$\d+;$/.test(d))) return null; } k++; grab();
      const own = { imports, taken, inlined, kept, pkg: thisPkg, chain: chain.concat(a.name), anon: true, subst, up: part && part.subst, outer: P.outer, rest: ins[k] && ins[k].op !== 177 }; const r = decompileClass(a, Object.assign({}, opts, { part: own })); if (r.stats.failed) return null;
      const text = r.body.join('\n'), nm = simple(a.name).replace(/[$.]/g, '\\$&'); if (/[\u0001\u0002]/.test(text) || new RegExp('(^|[^\\w$])' + nm + '(?![\\w$])').test(text)) return null;
      stats.gotos += r.stats.gotos; let sig = null; if (typeof a.attrs.Signature === 'string') { try { const q = sigParser(a.attrs.Signature, simple).cls(); sig = q.ifs.length ? q.ifs[0] : q.sup; } catch (err) {} }
      return { type: sig || simple(a.interfaces[0] || a.superName), args: sup.filter((q, i) => i >= skip).map(i => printExpr(e.args[i], P, 1)), lines: r.body };
    }

    /** For a non-static member class: the class whose instance its constructors take first. */
    function outerOf(n) {
      const t = opts.outers || (opts.outers = new Map()); if (t.has(n)) return t.get(n); let out = null; const c = n === cf.name ? cf : opts.classOf && /\$/.test(n) ? opts.classOf(n) : null, e = c && (c.attrs.InnerClasses || []).find(q => q.inner === n);
      if (e && e.outer && e.name && !(e.access & (ACC.STATIC | ACC.INTERFACE | ACC.ENUM)) && !c.attrs.Record && opts.classOf && opts.classOf(e.outer)) { const ks = c.methods.filter(m => m.name === '<init>'); if (ks.length && ks.every(m => m.desc.startsWith('(L' + e.outer + ';'))) out = e.outer; }
      t.set(n, out); return out;
    }
    const mine = outerOf(cf.name); let subst = part && part.subst || null;
    if (mine) { subst = new Map(subst || []); for (const f of cf.fields) if (f.access & ACC.SYNTHETIC && f.desc === 'L' + mine + ';') subst.set(f.name, simple(mine) + '.this'); }
    // lambda bodies (inlined at their use sites)
    const lambdaCache = new Map(); const inlinedLambdas = new Set();
    const lambdaBody = (name, desc, caps, outer) => {
      const key = name + desc; caps = caps || [];
      if (lambdaCache.has(key)) { const v = lambdaCache.get(key); if (v) inlinedLambdas.add(key); return v; }
      lambdaCache.set(key, null);
      const lm = cf.methods.find(x => x.name === name && x.desc === desc);
      if (!lm || !lm.code || !(lm.access & ACC.SYNTHETIC)) return null;
      const lpd = parseMethodDesc(lm.desc); const lvt = lm.code.attrs.LocalVariableTable || [];
      let sl = lm.access & ACC.STATIC ? 0 : 1; const used = new Set(outer ? outer.names : []), slotBase = outer && !lvt.length ? outer.base : 0; const params = [];
      lpd.args.forEach(d => { const e = lvt.find(v => v.index === sl && v.start === 0); if (params.length < caps.length) { params.push(caps[params.length]); sl += cat(d); return; } let n = e && validIdent(e.name) ? e.name : guessName(d, sl + slotBase, simple); while (used.has(n)) n += '_'; used.add(n); params.push(n); sl += cat(d); });
      try {
        const r = decompileMethod(cf, lm, params, { simple, mapCls, mapField, mapMethod, opts, fieldDescs, decrypted, thisName: cf.name, lambdaBody, slotBase, avoid: outer ? outer.names : null, anonBody: opts.inlineLambdas !== false ? anonBody : null, subst, up: part && part.up, outerOf });
        const v = { params: params.slice(caps.length), lines: r.lines };
        lambdaCache.set(key, v); inlinedLambdas.add(key); return v;
      } catch (e) { return null; }
    };
    if (opts.inlineLambdas !== false) {
      // decompile users first so we know which lambdas got inlined
      for (const m of cf.methods) if (!m.name.startsWith('lambda$') && m.code) { try { decompileMethod(cf, m, parseMethodDesc(m.desc).args.map((d, i) => 'p' + i), { simple: () => '', mapCls, mapField, mapMethod, opts: Object.assign({}, opts, { resolveCall: null, resolveStatic: null }), fieldDescs, decrypted: [], thisName: cf.name, lambdaBody }); } catch (e) {} }
      lambdaCache.clear(); decrypted.length = 0; // that pass used placeholder names
    }
    /** Enum and record members the compiler generates; printing them would not compile. */
    const implied = m => {
      if (isEnum && (m.access & ACC.STATIC) && ((m.name === 'values' && m.desc === '()[L' + cf.name + ';') || (m.name === 'valueOf' && m.desc === '(Ljava/lang/String;)L' + cf.name + ';') || (m.name === '$values' && m.access & ACC.SYNTHETIC))) return true;
      // older javac: a synthetic constructor taking an extra anonymous-class parameter, used only by nested bodies
      if (m.name === '<init>' && m.access & ACC.SYNTHETIC && /L[^;]*\$\d+;\)V$/.test(m.desc)) return true;
      if (m.access & ACC.BRIDGE && m.access & ACC.SYNTHETIC && m.code && !(m.access & ACC.STATIC)) { // only forwards to the method with the precise types
        let ins; try { ins = disassemble(m.code.code); } catch (e) { return false; } const calls = ins.filter(x => x.op >= 182 && x.op <= 186), c = calls.length === 1 && cf.cp[calls[0].cpi]; if (c && c.name === m.name && (c.owner === cf.name || c.owner === cf.superName) && ins.every(x => x.op <= 45 || x.op === 192 || x === calls[0] || (x.op >= 172 && x.op <= 177))) return true;
      }
      if (!rec || !m.code) return false; let ins; try { ins = disassemble(m.code.code); } catch (e) { return false; }
      if (/^(toString|hashCode|equals)$/.test(m.name) && ins.length < 7) return ins.some(x => { const c = x.op === 186 && cf.cp[x.cpi], b = c && (cf.attrs.BootstrapMethods || [])[c.bsm], h = b && cf.cp[b.ref]; return h && h.ref && h.ref.owner === 'java/lang/runtime/ObjectMethods'; });
      if (ins.length === 3 && m.desc.startsWith('()') && rec.some(c => c.name === m.name && m.desc === '()' + c.desc) && ins[0].op === 42 && ins[1].op === 180 && cf.cp[ins[1].cpi].name === m.name) return true;
      if (m.name !== '<init>' || m.desc !== '(' + rec.map(c => c.desc).join('') + ')V' || ins.length !== 3 + 3 * rec.length) return false;
      return rec.every((c, i) => { const [a, b, p] = ins.slice(2 + 3 * i); return a.op === 42 && b.op >= 21 && b.op <= 45 && p.op === 181 && cf.cp[p.cpi].name === c.name; });
    };
    // methods
    const stats = { methods: 0, failed: 0, gotos: 0, lambdas: 0 };
    for (const m of cf.methods) {
      if (inlinedLambdas.has(m.name + m.desc) && opts.inlineLambdas !== false) { stats.lambdas++; continue; }
      if (isEnum && (m.name === 'values' || m.name === 'valueOf' || m.name === '$values') && (m.access & ACC.STATIC) && !opts.showSynthetic) { /* keep: still useful for analysis */ }
      stats.methods++;
      if (!opts.showSynthetic && implied(m)) continue;
      if (part && part.anon && m.name === '<init>' && !part.rest) continue;
      const ml = body.length, l0 = memberLines.length;
      memberLines.push({ line: ml, kind: 'method', name: m.name, desc: m.desc });
      annotationLines(m.attrs, simple).forEach(a => B(a));
      let header;
      const pd = parseMethodDesc(m.desc);
      const isCtor = m.name === '<init>', isStatic = !!(m.access & ACC.STATIC), enumCtor = isEnum && m.name === '<init>' && m.desc.startsWith('(Ljava/lang/String;I');
      let gsig = null;
      if (m.attrs.Signature && typeof m.attrs.Signature === 'string') { try { gsig = sigParser(m.attrs.Signature, simple).method(); if (enumCtor && gsig.params.length === pd.args.length - 2) gsig.params.unshift('String', 'int'); if (isCtor && mine && gsig.params.length === pd.args.length - 1) gsig.params.unshift(simple(mine)); if (gsig.params.length !== pd.args.length) gsig = null; } catch (e) { gsig = null; } }
      const lvt = (m.code && m.code.attrs.LocalVariableTable) || [];
      const paramNames = [], canon = rec && m.name === '<init>' && m.desc === '(' + rec.map(c => c.desc).join('') + ')V';
      let slot = isStatic ? 0 : 1;
      const used = new Set(), slotBase = part && part.outer && !lvt.length ? part.outer.base : 0; if (slotBase) part.outer.names.forEach(n => used.add(n));
      pd.args.forEach((d, i) => {
        const e = lvt.find(v => v.index === slot && v.start === 0);
        let n = canon ? mapField(cf.name, rec[i].name, rec[i].desc) : e && validIdent(e.name) ? e.name : guessName(d, slot + slotBase, simple);
        if (part && part.anon && m.name === '<init>') n = '\u0001' + i;
        while (used.has(n)) n += '_';
        if (isCtor && mine && i === 0 && !(part && part.anon)) n = simple(mine) + '.this';
        used.add(n); paramNames.push(n); slot += cat(d);
      });
      let mmods = root.UClass.accessString(m.access & ~(isIface && !(m.access & ACC.STATIC) && !(m.access & ACC.PRIVATE) ? ACC.ABSTRACT | ACC.PUBLIC : 0), 'method');
      if (isIface && m.code && !(m.access & (ACC.STATIC | ACC.PRIVATE))) mmods = (mmods ? mmods + ' ' : '') + 'default';
      if (m.access & ACC.SYNTHETIC) mmods = (mmods + ' /* synthetic */').trim();
      if (m.access & ACC.BRIDGE) mmods = (mmods + ' /* bridge */').trim();
      const params = pd.args.map((d, i) => {
        let t = gsig ? gsig.params[i] : tn(d);
        if ((m.access & ACC.VARARGS) && i === pd.args.length - 1 && t.endsWith('[]')) t = t.slice(0, -2) + '...';
        const pa = m.attrs.RuntimeVisibleParameterAnnotations || m.attrs.RuntimeInvisibleParameterAnnotations;
        const an = pa && pa[i] ? pa[i].map(a => fmtAnnotation(a, simple) + ' ').join('') : '';
        return an + t + ' ' + paramNames[i];
      }).slice(enumCtor ? 2 : isCtor && mine ? 1 : 0).join(', ');
      const thr = m.attrs.Exceptions && m.attrs.Exceptions.length ? ' throws ' + m.attrs.Exceptions.map(simple).join(', ') : '';
      if (m.name === '<clinit>') header = 'static';
      else if (m.name === '<init>') header = (mmods ? mmods + ' ' : '') + (gsig && gsig.tp ? gsig.tp + ' ' : '') + shortName + '(' + params + ')' + thr;
      else header = (mmods ? mmods + ' ' : '') + (gsig && gsig.tp ? gsig.tp + ' ' : '') + (gsig ? gsig.ret : tn(pd.ret)) + ' ' + mapMethod(cf.name, m.name, m.desc) + '(' + params + ')' + thr;
      if (!m.code) {
        let tail = ';';
        if (m.attrs.AnnotationDefault) tail = ' default ' + fmtElement(m.attrs.AnnotationDefault, simple) + ';';
        B(header + tail); B(''); continue;
      }
      const hl = body.length; B('');
      let lines2;
      try {
        const r = decompileMethod(cf, m, paramNames, { simple, mapCls, mapField, mapMethod, opts, fieldDescs, decrypted, thisName: cf.name, enumCtor, hoist, slotBase, avoid: !lvt.length && part && part.outer ? part.outer.names : null, anonBody: opts.inlineLambdas !== false ? anonBody : null, subst, up: part && part.up, outerOf, ownParams: isCtor && (!!mine || !!(part && part.anon)), lambdaBody: opts.inlineLambdas !== false ? lambdaBody : null });
        lines2 = r.lines; if (r.gotos) stats.gotos += r.gotos;
        if (part && part.anon && m.name === '<init>') { lines2 = lines2.filter(l => !/^(super\(.*\);|[^="(]* = \u0001\d+;)$/.test(l)); header = ''; }
        if (m.name === '<clinit>' && !lines2.length) { body.length = ml; memberLines.length = l0; continue; }
        if (m.name === '<init>') { // javac also assigns a constant-initialised final field in each constructor; the field line already says it
          const fixed = new Set(cf.fields.filter(f => !(f.access & ACC.STATIC) && (f.access & ACC.FINAL) && f.attrs.ConstantValue).map(f => mapField(cf.name, f.name, f.desc)));
          if (fixed.size) lines2 = lines2.filter(l => { const q = /^this\.([\w$]+) = [^;]*;$/.exec(l); return !(q && fixed.has(q[1])); });
        }
      } catch (e) {
        stats.failed++;
        lines2 = ['// Decompilation failed: ' + e.message, '// Bytecode:'].concat(bytecodeLines(cf, m).map(l => '//   ' + l));
      }
      body[hl] = '    ' + (header ? header + ' {' : '{'); for (const l of lines2) B('    ' + l);
      B('}'); B('');
    }
    const methodBody = body.splice(0), methodLines = memberLines.splice(0);
    // enum constants
    if (isEnum) {
      const consts = cf.fields.filter(f => f.access & ACC.ENUM).map(f => mapField(cf.name, f.name, f.desc) + (enumArgs.get(f) || ''));
      if (!consts.length && !constBody) { B(';'); B(''); }
      if (consts.length) { consts.forEach((c, i) => (c + (i < consts.length - 1 ? ',' : ';')).split('\n').forEach(l => B(l))); B(''); }
    }

    // fields
    for (const f of cf.fields) {
      if (isEnum && (f.access & ACC.ENUM)) continue;
      if (rec && !(f.access & ACC.STATIC)) continue;
      if (enumDone && f.name === '$VALUES' && (f.access & ACC.SYNTHETIC)) continue;
      if (subst && subst.has(f.name)) continue;
      const fm = annotationLines(f.attrs, simple);
      fm.forEach(a => B(a));
      let t = tn(f.desc);
      if (f.attrs.Signature && typeof f.attrs.Signature === 'string') { try { t = sigParser(f.attrs.Signature, simple).field(); } catch (e) {} }
      const m = root.UClass.accessString(f.access, 'field');
      let line = (m ? m + ' ' : '') + t + ' ' + mapField(cf.name, f.name, f.desc);
      if (f.attrs.ConstantValue) { const c = cf.cp[f.attrs.ConstantValue]; if (c) line += ' = ' + printExpr(coerce(lit(c.tag === 8 ? c.v : c.v, c.tag === 8 ? STR : c.tag === 5 ? 'J' : c.tag === 4 ? 'F' : c.tag === 6 ? 'D' : 'I'), f.desc), { simple, mapField, mapMethod, thisName: cf.name }); }
      if (f.access & ACC.SYNTHETIC) line += ' /* synthetic */';
      memberLines.push({ line: body.length, kind: 'field', name: f.name, desc: f.desc });
      const ini = initOf.get(f); (line + (ini ? ' = ' + ini[0] : '') + ';' + (ini ? ini[1] : '')).split('\n').forEach(l => B(l));
    }
    if (body.length && body[body.length - 1] !== '') B('');
    const shift = body.length; for (const q of methodLines) { q.line += shift; memberLines.push(q); } for (const l of methodBody) body.push(l);

    while (body.length && body[body.length - 1] === '') body.pop();

    if (opts.innerOf) {
      const put = c => { const q = decompileClass(c, Object.assign({}, opts, { part: { imports, taken, inlined, kept, pkg: thisPkg } })); stats.methods += q.stats.methods; stats.failed += q.stats.failed; stats.gotos += q.stats.gotos; if (body.length && body[body.length - 1] !== '') B(''); for (const l of q.full) body.push('    ' + l); };
      const inner = opts.innerOf(cf.name), later = inner.filter(c => /\$\d+$/.test(c.name) || ((c.attrs.InnerClasses || []).find(q => q.inner === c.name) || {}).name === null); for (const c of inner) if (!later.includes(c)) put(c);
      for (let more = true; more;) { more = false; for (const c of later.splice(0)) { if (inlined.has(c.name) && !kept.has(c.name)) { later.push(c); continue; } put(c); more = true; } }
    }
    if (part) return { body, full: [...annLines, header0(head) + ' {', ...body, '}'], stats, decrypted };

    const res = [];
    if (pkg) res.push('package ' + pkg.replace(/\//g, '.') + ';', '');
    const imps = Array.from(imports).filter(i => i.replace(/\.[^.]*$/, '') !== pkg.replace(/\//g, '.')).sort();
    if (imps.length) { imps.forEach(i => res.push('import ' + i + ';')); res.push(''); }
    if (opts.origin && thisName !== cf.name) res.push('// Compiled name: ' + cf.name.replace(/\//g, '.').replace(/[^\x20-\x7e]/g, c => '\\u' + c.charCodeAt(0).toString(16).padStart(4, '0')));
    annLines.forEach(a => res.push(a));
    const headerLine = res.length;
    res.push(head + ' {');
    const offset = res.length;
    for (const l of body) res.push(l);
    res.push('}');
    return { text: res.join('\n'), members: memberLines.map(x => Object.assign(x, { line: x.line + offset })), headerLine, decrypted, stats, mappedName: thisName, inlined: [...inlined].filter(n => !kept.has(n)) };
  }

  const RESERVED = new Set('abstract assert boolean break byte case catch char class const continue default do double else enum extends final finally float for goto if implements import instanceof int interface long native new package private protected public return short static strictfp super switch synchronized this throw throws transient try void volatile while true false null var record yield'.split(' '));
  function validIdent(n) { return n && /^[A-Za-z_$][\w$]*$/.test(n) && !RESERVED.has(n); }
  function guessName(d, slot, simple) {
    const P = { I: 'i', J: 'l', Z: 'flag', D: 'd', F: 'f', C: 'c', B: 'b', S: 's' };
    let base;
    if (P[d]) base = P[d];
    else {
      let arr = 0; while (d[arr] === '[') arr++;
      const t = d.slice(arr);
      if (P[t]) base = P[t] + 'Arr';
      else {
        let n = t.slice(1, -1); n = (simple && simple(n)) || n; n = n.slice(Math.max(n.lastIndexOf('/'), n.lastIndexOf('.'), n.lastIndexOf('$')) + 1);
        if (!/^[A-Za-z]/.test(n) || n.length > 24) n = 'obj';
        base = n === 'String' ? 'str' : n.charAt(0).toLowerCase() + n.slice(1);
        if (arr) base += 's';
      }
    }
    if (!validIdent(base)) base = base + '_';
    return base + slot;
  }

  function fmtElement(v, simple) {
    if (!v) return 'null';
    switch (v.tag) {
      case 's': return JSON.stringify(v.v);
      case 'Z': return v.v ? 'true' : 'false';
      case 'C': return "'" + String.fromCharCode(v.v) + "'";
      case 'J': return String(v.v) + 'L';
      case 'F': return String(v.v) + 'F';
      case 'e': return simple(v.type.slice(1, -1)) + '.' + v.v;
      case 'c': return typeName(v.v, simple) + '.class';
      case '@': return fmtAnnotation(v.v, simple);
      case '[': return v.v.length === 1 ? fmtElement(v.v[0], simple) : '{' + v.v.map(x => fmtElement(x, simple)).join(', ') + '}';
      default: return String(v.v);
    }
  }
  function fmtAnnotation(a, simple) {
    const n = '@' + typeName(a.type, simple);
    const keys = Object.keys(a.values);
    if (!keys.length) return n;
    if (keys.length === 1 && keys[0] === 'value') return n + '(' + fmtElement(a.values.value, simple) + ')';
    return n + '(' + keys.map(k => k + ' = ' + fmtElement(a.values[k], simple)).join(', ') + ')';
  }
  function annotationLines(attrs, simple) {
    const l = [];
    for (const k of ['RuntimeVisibleAnnotations', 'RuntimeInvisibleAnnotations']) if (attrs && attrs[k]) for (const a of attrs[k]) l.push(fmtAnnotation(a, simple));
    return l;
  }

  /* ---------------- Method decompilation ---------------- */
  function decompileMethod(cf, m, paramNames, env) {
    const code = m.code; const cp = cf.cp;
    const insns = disassemble(code.code);
    if (!insns.length) return { lines: [] };
    const pd = parseMethodDesc(m.desc);
    const isStatic = !!(m.access & ACC.STATIC);
    const lvt = code.attrs.LocalVariableTable || [];
    const lvtt = code.attrs.LocalVariableTypeTable || [];
    const idxOf = new Map(); insns.forEach((x, i) => idxOf.set(x.pc, i));
    const codeLen = code.code.length;

    // ---- exception table cleanup ----
    let exc = code.exc.map(e => e.handler > e.start && e.handler < e.end ? Object.assign({}, e, { end: e.handler }) : e).filter(e => idxOf.has(e.start) && idxOf.has(e.handler) && (e.end === codeLen || idxOf.has(e.end)) && !(e.handler >= e.start && e.handler < e.end) && e.start < e.end);
    // merge split ranges of the same handler/type
    exc.sort((a, b) => a.start - b.start || b.end - a.end);
    const merged = [];
    for (const e of exc) {
      const prev = merged.find(p => p.handler === e.handler && p.type === e.type && e.start >= p.start && !(p.handler >= p.end && p.handler <= e.start));
      if (prev) prev.end = Math.max(prev.end, e.end); else merged.push(Object.assign({}, e));
    }
    exc = merged;

    // ---- basic blocks ----
    const leaders = new Set([0]);
    for (const x of insns) {
      if (x.target !== undefined) { leaders.add(x.target); if (x.len) leaders.add(x.pc + x.len); }
      if (x.cases) { leaders.add(x.def); x.cases.forEach(c => leaders.add(c.target)); leaders.add(x.pc + x.len); }
      if ((x.op >= 172 && x.op <= 177) || x.op === 191 || x.op === 169) leaders.add(x.pc + x.len);
    }
    for (const e of exc) { leaders.add(e.start); leaders.add(e.end); leaders.add(e.handler); }
    const starts = Array.from(leaders).filter(p => idxOf.has(p)).sort((a, b) => a - b);
    const blocks = []; const blockAt = new Map();
    for (let k = 0; k < starts.length; k++) {
      const s = starts[k]; const e = k + 1 < starts.length ? starts[k + 1] : codeLen;
      const b = { start: s, end: e, i0: idxOf.get(s), i1: k + 1 < starts.length ? idxOf.get(starts[k + 1]) : insns.length, preds: [], succ: [], stmts: [], term: null };
      blocks.push(b); blockAt.set(s, b);
    }
    const nextBlock = b => blockAt.get(b.end);
    for (const b of blocks) {
      const last = insns[b.i1 - 1]; const op = last.op;
      if (last.cases) { b.succ = Array.from(new Set([last.def, ...last.cases.map(c => c.target)])); }
      else if (op === 167 || op === 200) b.succ = [last.target];
      else if (last.target !== undefined && op !== 168 && op !== 201) b.succ = [b.end, last.target];
      else if ((op >= 172 && op <= 177) || op === 191 || op === 169) b.succ = [];
      else b.succ = b.end < codeLen ? [b.end] : [];
      b.succ = b.succ.filter(s => blockAt.has(s));
      for (const s of b.succ) blockAt.get(s).preds.push(b.start);
    }
    const handlerTypes = new Map();
    for (const e of exc) { if (!handlerTypes.has(e.handler)) handlerTypes.set(e.handler, new Set()); handlerTypes.get(e.handler).add(e.type || 'java/lang/Throwable'); }

    // ---- locals naming ----
    const declared = new Set(); const tmpUsed = new Map();
    const localNames = new Map(); // key slot|kind -> name
    const usedNames = new Set(paramNames), slotBase = env.slotBase || 0; if (env.avoid) env.avoid.forEach(n => usedNames.add(n));
    if (!isStatic) usedNames.add('this');
    const paramSlots = new Map();
    { let s = isStatic ? 0 : 1; pd.args.forEach((d, i) => { paramSlots.set(s, { name: paramNames[i], desc: d }); declared.add(paramNames[i]); s += cat(d); }); }
    // One variable assigned on several branches has several debug entries. Obfuscators rename each entry on its own; undo that.
    const sameVar = new Map();
    { const top = v => { while (sameVar.has(v)) v = sameVar.get(v); return v; }, bySlot = new Map(); for (const v of lvt) { if (!bySlot.has(v.index)) bySlot.set(v.index, []); bySlot.get(v.index).push(v); }
      for (const vs of bySlot.values()) if (new Set(vs.map(v => v.name)).size > 1) for (const B of vs) for (const A of vs) {
        if (A === B || A.desc !== B.desc || A.name === B.name || A.start >= B.start) continue;
        const flows = insns.some((x, i) => { if (x.pc < A.start || x.pc >= A.start + Math.max(A.len, 1)) return false; if (x.op >= 54 && x.op <= 78 && x.idx === A.index) return false; const nx = insns[i + 1]; return x.target === B.start || (nx && nx.pc === B.start && x.op !== 167 && x.op !== 200 && !(x.op >= 172 && x.op <= 177) && x.op !== 191); });
        if (flows) { const a = top(A), b = top(B); if (a !== b) sameVar.set(a, b); }
      }
      for (const v of lvt.slice()) { const t = top(v); if (t !== v) v.shown = t.name; } }
    function lvtEntry(slot, pc) {
      for (const v of lvt) if (v.index === slot && pc >= v.start && pc <= v.start + v.len) return v;
      return null;
    }
    function localRef(slot, pc, jtHint) {
      if (!isStatic && slot === 0) return { k: 'this', jt: 'L' + env.thisName + ';' };
      const ps = paramSlots.get(slot);
      if (ps && env.ownParams && (ps.desc[0] === 'L' || /^\u0001/.test(ps.name)) && (ps.name.endsWith('.this') || /^\u0001/.test(ps.name))) return { k: 'local', i: slot, name: ps.name, jt: ps.desc };
      const v = lvtEntry(slot, pc);
      if (v && validIdent(v.name)) {
        const gt = lvtt.find(t => t.index === slot && t.start === v.start);
        return { k: 'local', i: slot, name: v.shown || v.name, jt: v.desc, gdesc: gt ? gt.desc : null, ldesc: v.desc };
      }
      if (ps && (!jtHint || kindOf(ps.desc) === kindOf(jtHint)) && !(kindOf(ps.desc) === 'a' && (webs || (webs = buildWebs()))(slot, pc, jtHint))) return { k: 'local', i: slot, name: ps.name, jt: ps.desc };
      const kind = kindOf(jtHint || OBJ);
      if (kind === 'a') { // one variable per group of connected stores and loads, whatever types flow through it
        const w = (webs || (webs = buildWebs()))(slot, pc, jtHint);
        if (w) { if (jtHint && jtHint !== 'null') w.types.add(jtHint); return { k: 'local', i: slot, web: w, jt: jtHint || webType(w), get name() { return webName(w); } }; }
      }
      if (kind === 'i') { const w = (webs || (webs = buildWebs()))(slot, pc, jtHint); if (w) { w.int = true; return { k: 'local', i: slot, web: w, jt: jtHint || 'I', get name() { return webName(w); } }; } }
      if (kind === 'a' && !jtHint && lastRef.has(slot)) { const lr = lastRef.get(slot); return { k: 'local', i: slot, name: lr.name, jt: lr.jt }; }
      const key = slot + '|' + (kind === 'a' ? (jtHint || OBJ) : kind);
      let n = localNames.get(key);
      if (!n) {
        n = guessName(jtHint && jtHint !== OBJ ? jtHint : (kind === 'a' ? OBJ : kind.toUpperCase()), slot + slotBase, env.simple);
        if (kind === 'a' && (!jtHint || jtHint === OBJ)) n = 'var' + (slot + slotBase);
        while (usedNames.has(n)) n += '_';
        usedNames.add(n); localNames.set(key, n);
      }
      if (kind === 'a' && jtHint) lastRef.set(slot, { name: n, jt: jtHint });
      return { k: 'local', i: slot, name: n, jt: jtHint || OBJ };
    }
    const lastRef = new Map();
    let webs = null;
    function webType(w) { if (w.int) return w.kind || 'I'; let t = null; for (const x of w.types) t = t === null ? plainType(x) : commonType(t, plainType(x), env.opts.supersOf); return t || OBJ; }
    /** A variable cannot be declared with the type of an anonymous class. */
    function plainType(t) { if (!/\$\d+;$/.test(t) || !env.anonBody || !env.opts.classOf) return t; const a = env.opts.classOf(t.slice(1, -1)); return a ? 'L' + (a.interfaces[0] || a.superName) + ';' : t; }
    function webName(w) {
      if (w.name) return w.name; const t = webType(w), key = w.slot + '|' + t; let n = localNames.get(key);
      if (!n) { n = t === OBJ ? 'var' + (w.slot + slotBase) : guessName(t, w.slot + slotBase, env.simple); while (usedNames.has(n)) n += '_'; usedNames.add(n); localNames.set(key, n); }
      return w.name = n;
    }
    /** Def-use webs for reference locals. Returns (slot, pc, isStore) -> web, or null for a parameter's own value. */
    function buildWebs() {
      const isL = op => op === 25 || (op >= 42 && op <= 45) || op === 21 || (op >= 26 && op <= 29) || op === 132, isS = op => op === 58 || (op >= 75 && op <= 78) || op === 54 || (op >= 59 && op <= 62), slots = new Set(); for (const x of insns) if (isS(x.op)) slots.add(x.idx);
      const par = new Map(), top = k => { let q = k; while (par.has(q)) q = par.get(q); while (par.has(k)) { const n = par.get(k); if (n !== q) par.set(k, q); k = n; } return q; }, join = (a, b) => { a = top(a); b = top(b); if (a !== b) par.set(b, a); }, at = new Map(), cover = blocks.map(b => exc.filter(e => e.start < b.end && e.end > b.start));
      for (const sl of slots) {
        const use = new Uint8Array(blocks.length), def = new Uint8Array(blocks.length), live = new Uint8Array(blocks.length), ix = new Map(blocks.map((b, i) => [b.start, i]));
        blocks.forEach((b, i) => { for (let k = b.i0; k < b.i1; k++) { const x = insns[k]; if (x.idx !== sl) continue; if (isL(x.op)) { if (!def[i]) use[i] = 1; } else if (x.op !== 169) def[i] = 1; } });
        for (let ch = true; ch;) { ch = false; for (let i = blocks.length - 1; i >= 0; i--) { if (live[i]) continue; if (use[i] || (!def[i] && blocks[i].succ.some(s => live[ix.get(s)])) || cover[i].some(e => live[ix.get(e.handler)])) { live[i] = 1; ch = true; } } }
        blocks.forEach((b, i) => {
          const inn = 'i' + sl + '.' + i; let cur = inn; const defs = [];
          for (let k = b.i0; k < b.i1; k++) { const x = insns[k]; if (x.idx !== sl) continue; if (isS(x.op)) { cur = 'd' + sl + '.' + x.pc; defs.push(cur); at.set(sl + '.' + x.pc, cur); } else if (isL(x.op)) at.set(sl + '.' + x.pc, cur); }
          for (const s of b.succ) if (live[ix.get(s)]) join('i' + sl + '.' + ix.get(s), cur); for (const e of cover[i]) { const h = ix.get(e.handler); if (live[h]) { if (live[i]) join('i' + sl + '.' + h, inn); for (const d of defs) join('i' + sl + '.' + h, d); } }
        });
      }
      const made = new Map(), entry = new Map(); for (const sl of slots) if (paramSlots.has(sl) || (!isStatic && sl === 0)) entry.set(top('i' + sl + '.0'), sl);
      return (sl, pc, store) => { let k = at.get(sl + '.' + pc); if (!k && store) { const i = insns.findIndex(x => x.pc === pc); const q = i > 0 && insns[i - 1]; if (q && isS(q.op) && q.idx === sl) k = at.get(sl + '.' + q.pc); } if (!k) return null; const t = top(k); if (entry.has(t)) return null; let w = made.get(t); if (!w) made.set(t, w = { slot: sl, types: new Set(), name: null, vals: [] }); return w; };
    }
    function kindOf(d) { if (!d) return 'a'; const c = d[0]; return c === 'L' || c === '[' ? 'a' : (c === 'Z' || c === 'B' || c === 'C' || c === 'S' || c === 'I') ? 'i' : c.toLowerCase(); }

    // ---- synthetic stack variables (union-find over merge points) ----
    const uf = new Map();
    const find = x => { while (uf.has(x) && uf.get(x) !== x) x = uf.get(x); return x; };
    const union = (a, b) => { a = find(a); b = find(b); if (a !== b) uf.set(b, a); };
    const stkTypes = new Map();
    const stk = (blk, i, jt) => ({ k: 'stk', blk, i, jt: jt || OBJ, get name() { return 'stk' + find(this.blk) + '_' + this.i; } });

    // ---- symbolic execution ----
    const entryDepth = new Map(); entryDepth.set(0, 0);
    const queue = [0]; const visited = new Set();
    for (const e of exc) { if (!entryDepth.has(e.handler)) { entryDepth.set(e.handler, -1); queue.push(e.handler); } }
    let gotoCount = 0;
    while (queue.length) {
      let mi = 0; for (let k = 1; k < queue.length; k++) if (queue[k] < queue[mi]) mi = k;
      const s = queue.splice(mi, 1)[0]; if (visited.has(s)) continue; visited.add(s);
      const b = blockAt.get(s); if (!b) continue;
      const d = entryDepth.get(s);
      let stack;
      if (d === -1) { const ts = Array.from(handlerTypes.get(s) || []); stack = [{ k: 'caught', jt: 'L' + (ts.length === 1 ? ts[0] : 'java/lang/Throwable') + ';', types: ts }]; b.handler = true; b.catchTypes = ts; }
      else {
        stack = []; const from = b.preds.map(p => blockAt.get(p)), all = from.every(p => p && visited.has(p.start) && p.exitStack), done = from.filter(p => p && p !== b && visited.has(p.start) && p.exitStack), twin = new Map();
        for (let i = 0; i < d; i++) {
          const vs = done.map(p => p.exitStack[i]), v0 = vs[0];
          if (v0 && halfBuilt(v0) && all && vs.every(v => v && v.k === v0.k && v.origin === v0.origin && (v.k === 'lit' ? v.v === v0.v && v.jt === v0.jt : v.k === 'uninit' || v.k === 'this' || (v.init.length === v0.init.length && v.init.every((q, k) => q === v0.init[k]))))) {
            if (!twin.has(v0)) twin.set(v0, v0.k !== 'newarr' ? Object.assign({}, v0) : Object.assign({}, v0, { init: v0.init.slice() })); stack.push(twin.get(v0)); continue;
          }
          done.forEach((p, k) => { if (vs[k] && halfBuilt(vs[k]) && !(p.sent || (p.sent = new Set())).has(i)) { p.sent.add(i); p.stmts.push({ k: 'assign', target: stk(s, i, vs[k].jt), v: vs[k], synth: true }); } });
          stack.push(stk(s, i, stkTypes.get(s + ':' + i)));
        }
        for (const p of done) if (p.sent) { let k = p.stmts.length; while (k && p.stmts[k - 1].synth && p.stmts[k - 1].target.k === 'stk') k--; const tail = p.stmts.splice(k).sort((x, y) => x.target.i - y.target.i); for (const q of tail) p.stmts.push(q); } // in the order they were pushed
      }
      execBlock(b, stack);
      const exitDepth = b.exitStack.length;
      if (exitDepth && b.succ.length) {
        for (let k = 1; k < b.succ.length; k++) union(b.succ[0], b.succ[k]);
        const g = b.succ[0];
        b.exitStack.forEach((e, i) => {
          stkTypes.set(g + ':' + i, e.jt || OBJ);
          for (const sc of b.succ) stkTypes.set(sc + ':' + i, e.jt || OBJ);
          if (e.k === 'stk' && find(e.blk) === find(g) && e.i === i) return;
          if (halfBuilt(e) && b.succ.every(q => !visited.has(q) && !handlerTypes.has(q))) return; // the successor decides
          b.stmts.push({ k: 'assign', target: stk(g, i, e.jt), v: e, synth: true });
        });
      }
      for (const sc of b.succ) {
        if (!entryDepth.has(sc) || entryDepth.get(sc) === undefined) entryDepth.set(sc, exitDepth);
        if (!visited.has(sc)) queue.push(sc);
      }
      // move assignments for if/switch terminators before the condition evaluation is fine because
      // conditions are evaluated from expressions captured before the spill.
    }

    function halfBuilt(e) { return e.k === 'uninit' || e.k === 'lit' || e.k === 'this' || (e.k === 'newarr' && e.building && !!e.init); }
    function tmpName(n) { const k = tmpUsed.get(n) || 0; tmpUsed.set(n, k + 1); return k ? n + '_' + k : n; } // a new value gets a new name: its type may differ
    function execBlock(b, stack) {
      const S = b.stmts;
      const pop = () => { if (!stack.length) return { k: 'raw', s: '/* stack underflow */', jt: OBJ }; return stack.pop(); };
      const push = e => stack.push(e);
      const emit = st => {
        // spill impure/affected stack values so evaluation order is preserved
        if (stack.length) {
          for (let i = 0; i < stack.length; i++) {
            const e = stack[i];
            if (e.k === 'uninit' || e.k === 'newarr' && e.building) continue;
            let affected = !isPure(e);
            if (!affected && st.k === 'assign' && st.target.k === 'local') affected = refsLocal(e, st.target.i);
            if (!affected && st.k === 'assign' && (st.target.k === 'field' || st.target.k === 'aget')) affected = (function () { let f = false; walkExpr(e, x => { if (x.k === 'field' && st.target.k === 'field' && x.name === st.target.name || x.k === 'aget' && st.target.k === 'aget') f = true; }); return f; })();
            if (!affected && st.k === 'iinc') affected = refsLocal(e, st.i);
            if (affected && st.k !== 'iinc' && !(st.k === 'assign' && st.v === e)) {
              const t = { k: 'local', i: -1, name: tmpName('tmp' + b.start + '_' + i), jt: e.jt || OBJ, synthTmp: true };
              S.push({ k: 'assign', target: t, v: e, decl: true });
              stack[i] = Object.assign({}, t);
            }
          }
        }
        if (st.k === 'iinc') { S.push({ k: 'expr', e: st.i === -2 ? st.e : incExpr(st.ref, st.inc) }); return; }
        S.push(st);
      };
      for (let ii = b.i0; ii < b.i1; ii++) {
        const x = insns[ii]; const op = x.op;
        const pcNext = x.pc + (x.len || 1);
        if (op === 0) continue;
        if (op === 1) { push(lit(null, 'null')); continue; }
        if (op >= 2 && op <= 8) { push(lit(op - 3, 'I')); continue; }
        if (op === 9 || op === 10) { push(lit(BigInt(op - 9), 'J')); continue; }
        if (op >= 11 && op <= 13) { push(lit(op - 11, 'F')); continue; }
        if (op === 14 || op === 15) { push(lit(op - 14, 'D')); continue; }
        if (op === 16 || op === 17) { push(lit(x.val, 'I')); continue; }
        if (op >= 18 && op <= 20) {
          const c = cp[x.cpi];
          if (!c) push({ k: 'raw', s: '/* bad ldc */' });
          else if (c.tag === 8) push(c.note ? markDecrypted(c.v, c.note) : lit(c.v, STR));
          else if (c.tag === 3) push(lit(c.v, 'I'));
          else if (c.tag === 4) push(lit(c.v, 'F'));
          else if (c.tag === 5) push(lit(c.v, 'J'));
          else if (c.tag === 6) push(lit(c.v, 'D'));
          else if (c.tag === 7) push({ k: 'cls', name: c.name, jt: 'Ljava/lang/Class;' });
          else if (c.tag === 16) push({ k: 'raw', s: '/* MethodType ' + c.desc + ' */', jt: 'Ljava/lang/invoke/MethodType;' });
          else if (c.tag === 15) push({ k: 'raw', s: '/* MethodHandle ' + (c.ref ? c.ref.owner + '.' + c.ref.name : '') + ' */', jt: 'Ljava/lang/invoke/MethodHandle;' });
          else if (c.tag === 17) push({ k: 'raw', s: '/* condy ' + c.name + ' */', jt: c.desc });
          else push({ k: 'raw', s: '/* ldc ? */' });
          continue;
        }
        if (op >= 21 && op <= 45) {
          const base = op <= 25 ? op - 21 : Math.floor((op - 26) / 4);
          const jt = ['I', 'J', 'F', 'D', null][base];
          push(localRef(x.idx, x.pc, jt)); continue;
        }
        if (op >= 46 && op <= 53) {
          const i = pop(), a = pop();
          const et = a.jt && a.jt[0] === '[' ? a.jt.slice(1) : ['I', 'J', 'F', 'D', OBJ, 'B', 'C', 'S'][op - 46];
          push(foldAget({ k: 'aget', a, i2: i, jt: et })); continue;
        }
        if (op >= 54 && op <= 78) {
          const base = op <= 58 ? op - 54 : Math.floor((op - 59) / 4);
          const v = pop();
          let jt = ['I', 'J', 'F', 'D', null][base];
          if (base === 4) jt = v.jt && v.jt !== 'null' ? v.jt : OBJ;
          if (v.k === 'caught') jt = v.jt;
          const target = localRef(x.idx, pcNext, jt);
          if (base === 0 && target.web) target.web.vals.push(v); else if (base === 0 && v.jt === 'Z' && !(target.jt && target.jt !== 'I')) target.jt = 'Z';
          const value = coerce(v, target.jt);
          if (v.k === 'caught') { emit({ k: 'assign', target, v: value, caught: true }); continue; }
          const st = { k: 'assign', target, v: value };
          emit(st);
          // a dup'd value still on the stack now equals the local
          for (let k = 0; k < stack.length; k++) if (stack[k] === v) stack[k] = Object.create(Object.prototype, Object.getOwnPropertyDescriptors(target)); // a copy that keeps the lazy name
          continue;
        }
        if (op >= 79 && op <= 86) {
          const v = pop(), i = pop(), a = pop();
          const et = a.jt && a.jt[0] === '[' ? a.jt.slice(1) : null;
          const val = coerce(v, et || (op === 85 ? 'C' : null));
          if (a.k === 'newarr' && a.building && a.init && i.k === 'lit' && i.v === a.init.length && stack.includes(a)) { a.init.push(val); continue; }
          emit({ k: 'assign', target: { k: 'aget', a, i2: i, jt: et || OBJ }, v: val });
          continue;
        }
        switch (op) {
          case 87: { const v = pop(); if (v.k === 'call' && stack.length) { const top = stack[stack.length - 1]; if ((v.owner === 'java/util/Objects' && v.name === 'requireNonNull' && v.args.length === 1 && v.args[0] === top) || (v.name === 'getClass' && v.obj === top && !v.args.length)) continue; } // null check the compiler adds
            if (!isPure(v) || v.k === 'call') emit({ k: 'expr', e: v }); else if (v.k === 'caught') emit({ k: 'expr', e: v, caughtPop: true }); continue; }
          case 88: { const v = pop(); if (cat(v.jt) === 1) { const w = pop(); if (!isPure(w)) emit({ k: 'expr', e: w }); } if (!isPure(v)) emit({ k: 'expr', e: v }); continue; }
          case 89: { const v = pop(); push(v); push(v); continue; }
          case 90: { const a = pop(), b2 = pop(); push(a); push(b2); push(a); continue; }
          case 91: { const a = pop(), b2 = pop(); if (cat(b2.jt) === 2) { push(a); push(b2); push(a); } else { const c = pop(); push(a); push(c); push(b2); push(a); } continue; }
          case 92: { const a = pop(); if (cat(a.jt) === 2) { push(a); push(a); } else { const b2 = pop(); push(b2); push(a); push(b2); push(a); } continue; }
          case 93: { const a = pop(); if (cat(a.jt) === 2) { const b2 = pop(); push(a); push(b2); push(a); } else { const b2 = pop(), c = pop(); push(b2); push(a); push(c); push(b2); push(a); } continue; }
          case 94: { const a = pop(); if (cat(a.jt) === 2) { const b2 = pop(); if (cat(b2.jt) === 2) { push(a); push(b2); push(a); } else { const c = pop(); push(a); push(c); push(b2); push(a); } } else { const b2 = pop(), c = pop(); if (cat(c.jt) === 2) { push(b2); push(a); push(c); push(b2); push(a); } else { const d = pop(); push(b2); push(a); push(d); push(c); push(b2); push(a); } } continue; }
          case 95: { const a = pop(), b2 = pop(); push(a); push(b2); continue; }
        }
        if (op >= 96 && op <= 131) {
          const ops = ['+', '-', '*', '/', '%'];
          const ty = ['I', 'J', 'F', 'D'];
          if (op <= 115) { const b2 = pop(), a = pop(); push(foldBin(ops[Math.floor((op - 96) / 4)], a, b2, ty[(op - 96) % 4])); continue; }
          if (op <= 119) { const a = pop(); push(a.k === 'lit' && typeof a.v !== 'string' ? lit(-a.v, a.jt) : { k: 'neg', a, jt: ty[op - 116] }); continue; }
          const sh = ['<<', '<<', '>>', '>>', '>>>', '>>>', '&', '&', '|', '|', '^', '^'][op - 120];
          const b2 = pop(), a = pop();
          const jt = (op - 120) % 2 ? 'J' : 'I';
          push(foldBin(sh, a, b2, a.jt === 'Z' && b2.jt === 'Z' ? 'Z' : jt)); continue;
        }
        if (op === 132) {
          const ref = localRef(x.idx, x.pc, 'I'); if (ref.web) ref.web.arith = true;
          // i++ used as a value: load immediately followed by iinc
          const top = stack[stack.length - 1];
          if (top && top.k === 'local' && top.i === x.idx) { stack[stack.length - 1] = { k: 'postinc', target: ref, delta: x.inc, jt: 'I' }; continue; }
          emit({ k: 'iinc', i: x.idx, ref, inc: x.inc }); continue;
        }
        if (op >= 133 && op <= 147) {
          const to = ['J', 'F', 'D', 'I', 'F', 'D', 'I', 'J', 'D', 'I', 'J', 'F', 'B', 'C', 'S'][op - 133];
          const a = pop();
          if (a.k === 'lit' && typeof a.v !== 'string') {
            let v = a.v;
            if (to === 'J') v = BigInt(Math.trunc(Number(v))); else if (to === 'I') v = Number(BigInt.asIntN(32, BigInt(Math.trunc(Number(v))))); else if (to === 'F' || to === 'D') v = Number(v); else if (to === 'B') v = (Number(v) << 24) >> 24; else if (to === 'C') v = Number(v) & 0xffff; else if (to === 'S') v = (Number(v) << 16) >> 16;
            push(lit(v, to === 'B' || to === 'S' ? 'I' : to)); continue;
          }
          push({ k: 'cast', t: to, a, jt: to }); continue;
        }
        if (op >= 148 && op <= 152) { const b2 = pop(), a = pop(); push({ k: 'cmp', a, b: b2, jt: 'I' }); continue; }
        if (op >= 153 && op <= 166 || op === 198 || op === 199) {
          let c;
          const O = ['==', '!=', '<', '>=', '>', '<='];
          if (op <= 158) {
            const a = pop(); const o = O[op - 153];
            if (a.k === 'cmp') c = { k: 'cond', op: o, a: a.a, b: a.b, jt: 'Z' };
            else if (a.jt === 'Z' && (o === '==' || o === '!=')) c = o === '==' ? neg(a) : a;
            else if (isBoolish(a) && (o === '==' || o === '!=')) c = o === '==' ? neg(a) : a;
            else c = { k: 'cond', op: o, a, b: lit(0, a.jt === 'C' ? 'C' : 'I'), jt: 'Z' };
          } else if (op <= 164) { const b2 = pop(), a = pop(); c = { k: 'cond', op: O[op - 159], a, b: coerce(b2, a.jt), jt: 'Z' }; if (b2.jt === 'Z' && a.k === 'lit') c.a = coerce(a, 'Z'); }
          else if (op <= 166) { const b2 = pop(), a = pop(); c = { k: 'cond', op: op === 165 ? '==' : '!=', a, b: b2, jt: 'Z' }; }
          else { const a = pop(); c = { k: 'cond', op: op === 198 ? '==' : '!=', a, b: lit(null, 'null'), jt: 'Z' }; }
          b.term = { t: 'if', cond: c, target: x.target };
          break;
        }
        if (op === 167 || op === 200) { b.term = { t: 'goto', target: x.target }; gotoCount++; break; }
        if (op === 170 || op === 171) { b.term = { t: 'switch', e: pop(), cases: x.cases, def: x.def }; break; }
        if (op >= 172 && op <= 176) { const v = pop(); emit({ k: 'ret', e: coerce(v, pd.ret) }); b.term = { t: 'ret' }; break; }
        if (op === 177) { emit({ k: 'ret', e: null }); b.term = { t: 'ret' }; break; }
        if (op === 178 || op === 180) {
          const r = cp[x.cpi]; const obj = op === 180 ? pop() : null;
          push(foldGetstatic({ k: 'field', obj, owner: r.owner, name: r.name, desc: r.desc, jt: r.desc })); continue;
        }
        if (op === 179 || op === 181) {
          const r = cp[x.cpi]; const v = pop(); const obj = op === 181 ? pop() : null;
          emit({ k: 'assign', target: { k: 'field', obj, owner: r.owner, name: r.name, desc: r.desc, jt: r.desc }, v: coerce(v, r.desc) });
          for (let k = 0; k < stack.length; k++) if (stack[k] === v) stack[k] = { k: 'field', obj, owner: r.owner, name: r.name, desc: r.desc, jt: r.desc };
          continue;
        }
        if (op >= 182 && op <= 185) {
          const r = cp[x.cpi]; const md = parseMethodDesc(r.desc);
          const args = new Array(md.args.length);
          for (let k = md.args.length - 1; k >= 0; k--) args[k] = coerce(pop(), md.args[k]);
          const obj = op === 184 ? null : pop();
          if (r.name === '<init>' && obj) {
            if (obj.k === 'uninit') {
              const inStack = stack.includes(obj);
              const made = { k: 'new', cls: obj.cls, args, desc: r.desc, owner: r.owner, jt: 'L' + obj.cls + ';' };
              const folded = foldNew(made);
              if (folded !== obj) { for (let k = 0; k < stack.length; k++) if (stack[k] === obj) stack[k] = folded; }
              if (!inStack) emit({ k: 'expr', e: folded });
              continue;
            }
            // super(...) / this(...)
            const kind = r.owner === env.thisName ? 'this' : 'super';
            if (!(kind === 'super' && args.length === 0) && m.name === '<init>' && obj.k === 'this') emit({ k: 'expr', e: { k: 'ctorcall', kind, args, owner: r.owner, desc: r.desc } });
            else if (obj.k !== 'this') emit({ k: 'expr', e: { k: 'call', obj, owner: r.owner, name: r.name, desc: r.desc, args, jt: 'V' } });
            continue;
          }
          let call = { k: 'call', obj, owner: r.owner, name: r.name, desc: r.desc, args, jt: md.ret, special: op === 183 && obj && obj.k === 'this' && r.owner !== env.thisName ? 'super' : null, static: op === 184, iface: op === 185 };
          call = foldCall(call, m);
          if (md.ret === 'V') emit({ k: 'expr', e: call }); else push(call);
          continue;
        }
        if (op === 186) {
          const r = cp[x.cpi]; const md = parseMethodDesc(r.desc);
          const args = new Array(md.args.length);
          for (let k = md.args.length - 1; k >= 0; k--) args[k] = pop();
          push(foldIndy(indyExpr(cf, r, args, md), m)); continue;
        }
        if (op === 187) { push({ k: 'uninit', origin: x.pc, cls: cp[x.cpi].name, jt: 'L' + cp[x.cpi].name + ';' }); continue; }
        if (op === 188 || op === 189) {
          const size = pop(); const et = op === 188 ? x.atype : (cp[x.cpi].name[0] === '[' ? cp[x.cpi].name : 'L' + cp[x.cpi].name + ';');
          const e = { k: 'newarr', origin: x.pc, et, dims: [size], jt: '[' + et };
          if (size.k === 'lit' && typeof size.v === 'number' && size.v <= 65536) { e.init = []; e.building = true; e.size = size.v; }
          push(e); continue;
        }
        if (op === 190) { push({ k: 'alen', a: pop(), jt: 'I' }); continue; }
        if (op === 191) { emit({ k: 'throw', e: pop() }); b.term = { t: 'throw' }; break; }
        if (op === 192) { const a = pop(); const t = cp[x.cpi].name; const d = t[0] === '[' ? t : 'L' + t + ';'; push(a.jt === d || a.k === 'lit' && a.v === null ? Object.assign({}, a, { jt: d }) : { k: 'cast', t: d, a, jt: d }); continue; }
        if (op === 193) { const a = pop(); const t = cp[x.cpi].name; push({ k: 'inst', a, t: t[0] === '[' ? t : 'L' + t + ';', jt: 'Z' }); continue; }
        if (op === 194) { emit({ k: 'expr', e: { k: 'raw', s: 'synchronized (' + '\u0000' + ')', a: pop(), mon: 'enter' } }); continue; }
        if (op === 195) { emit({ k: 'expr', e: { k: 'raw', s: '/* monitorexit */', a: pop(), mon: 'exit' } }); continue; }
        if (op === 197) { const dims = []; for (let k = 0; k < x.dims; k++) dims.unshift(pop()); const t = cp[x.cpi].name; let base = t; for (let k = 0; k < x.dims; k++) base = base.slice(1); push({ k: 'newarr', et: base, dims, jt: t, total: t.length - base.length }); continue; }
        if (op === 168 || op === 201 || op === 169) { b.term = { t: 'goto', target: x.target || b.end, jsr: true }; emit({ k: 'comment', s: 'jsr/ret subroutine (legacy finally)' }); break; }
        if (x.invalid) { emit({ k: 'comment', s: 'invalid opcode 0x' + op.toString(16) + ' at ' + x.pc }); b.term = { t: 'throw' }; break; }
      }
      // finalize
      if (!b.term) b.term = b.end < codeLen ? { t: 'fall', target: b.end } : { t: 'ret' };
      b.exitStack = b.term.t === 'ret' || b.term.t === 'throw' ? [] : stack.slice();
    }
    function isBoolish(e) { return e.k === 'inst' || e.k === 'cond' || e.k === 'not' || e.k === 'and' || e.k === 'or' || (e.k === 'lit' && typeof e.v === 'boolean'); }
    function incExpr(ref, inc) {
      if (inc === 1) return { k: 'postinc', target: ref, delta: 1, jt: 'I', stmt: true };
      if (inc === -1) return { k: 'postinc', target: ref, delta: -1, jt: 'I', stmt: true };
      return { k: 'compound', target: ref, op: inc < 0 ? '-' : '+', v: lit(Math.abs(inc), 'I'), jt: 'I' };
    }
    function foldBin(op, a, b2, jt) {
      if (a.k === 'lit' && b2.k === 'lit' && typeof a.v === 'number' && typeof b2.v === 'number' && env.opts.foldConstants !== false && jt === 'I') {
        let v;
        switch (op) {
          case '+': v = (a.v + b2.v) | 0; break; case '-': v = (a.v - b2.v) | 0; break; case '*': v = Math.imul(a.v, b2.v); break;
          case '/': if (b2.v) v = (a.v / b2.v) | 0; break; case '%': if (b2.v) v = (a.v % b2.v) | 0; break;
          case '<<': v = a.v << (b2.v & 31); break; case '>>': v = a.v >> (b2.v & 31); break; case '>>>': v = (a.v >>> (b2.v & 31)) | 0; break;
          case '&': v = a.v & b2.v; break; case '|': v = a.v | b2.v; break; case '^': v = a.v ^ b2.v; break;
        }
        if (v !== undefined) return lit(v, 'I');
      }
      return { k: 'bin', op, a, b: b2, jt };
    }

    /* ---- deobfuscation folds ---- */
    function constOf(e) {
      if (!e) return undefined;
      if (e.k === 'lit') return e.v === null ? null : (typeof e.v === 'boolean' ? (e.v ? 1 : 0) : e.v);
      if (e.k === 'newarr' && e.init && e.init.length === e.size && e.dims.length === 1) {
        const d = []; for (const x of e.init) { const c = constOf(x); if (c === undefined) return undefined; d.push(c); }
        return { arr: true, t: e.et, d };
      }
      if (e.k === 'cast') { const c = constOf(e.a); if (typeof c === 'number') { if (e.t === 'C') return c & 0xffff; if (e.t === 'B') return (c << 24) >> 24; if (e.t === 'I') return c | 0; } return undefined; }
      if (e.k === 'field' && !e.obj && e.owner === 'java/nio/charset/StandardCharsets') return { charset: e.name.replace('_', '-') };
      return undefined;
    }
    function markDecrypted(v, how, orig) {
      const e = lit(v, STR); e.note = how; e.orig = orig;
      env.decrypted.push({ value: v, how, method: m.name + m.desc });
      return e;
    }
    function bytesToStr(d, cs) {
      const u = new Uint8Array(d.length); for (let i = 0; i < d.length; i++) u[i] = d[i] & 255;
      cs = (cs || 'utf-8').toLowerCase().replace('_', '-');
      try { return new TextDecoder(cs === 'iso-8859-1' || cs === 'us-ascii' ? 'latin1' : cs).decode(u); } catch (e) { return new TextDecoder().decode(u); }
    }
    function foldNew(e) {
      if (env.opts.fold === false) return e;
      if (e.cls === 'java/lang/String' && e.args.length >= 1) {
        const a0 = constOf(e.args[0]);
        if (a0 && a0.arr) {
          let s;
          if (a0.t === 'C') s = String.fromCharCode.apply(null, a0.d.map(c => c & 0xffff));
          else if (a0.t === 'B') { const cs = e.args[1] ? constOf(e.args[1]) : null; s = bytesToStr(a0.d, cs && cs.charset ? cs.charset : typeof cs === 'string' ? cs : 'utf-8'); }
          if (s !== undefined && printable(s) && e.args.length <= 2) return markDecrypted(s, a0.t === 'C' ? 'char[] string' : 'byte[] string', e);
        }
        if (typeof a0 === 'string' && e.args.length === 1) return lit(a0, STR);
        if (e.args[0].k === 'call' && e.args[0].decodedBytes) {
          const s = bytesToStr(e.args[0].decodedBytes);
          if (printable(s)) return markDecrypted(s, 'Base64', e);
        }
      }
      return e;
    }
    function foldCall(c, meth) {
      if (env.opts.fold === false) return c;
      // Base64 decode of a literal
      if (c.name === 'decode' && /Base64\$Decoder$|Base64Decoder|util\/Base64$/.test(c.owner) && c.args.length === 1) {
        const a = constOf(c.args[0]);
        if (typeof a === 'string') { try { const bin = atob(a.replace(/\s/g, '').replace(/-/g, '+').replace(/_/g, '/')); c.decodedBytes = Array.from(bin, ch => ch.charCodeAt(0)); c.note = bytesToStr(c.decodedBytes).slice(0, 200); } catch (e) {} }
      }
      if (c.k === 'call' && c.owner === 'java/lang/String' && c.name === 'valueOf' && c.args.length === 1) {
        const a = constOf(c.args[0]); if (a && a.arr && a.t === 'C') { const s = String.fromCharCode.apply(null, a.d); if (printable(s)) return markDecrypted(s, 'char[] string', c); }
      }
      if (c.k === 'call' && c.name === 'intern' && c.obj && c.obj.k === 'lit' && typeof c.obj.v === 'string') return c.obj;
      // emulated decryptors: static call, String return, all-constant args, owner in archive
      if (c.static && c.jt === STR && c.args.length && env.opts.resolveCall) {
        const vals = c.args.map(constOf);
        if (vals.every(v => v !== undefined)) {
          const r = env.opts.resolveCall(c.owner, c.name, c.desc, vals, { cls: env.thisName.replace(/\//g, '.'), method: meth.name });
          if (r && r.ok && typeof r.value === 'string') return markDecrypted(r.value, 'emulated ' + c.owner.slice(c.owner.lastIndexOf('/') + 1) + '.' + c.name, c);
        }
      }
      // StringBuilder chain of constants
      if (c.name === 'toString' && c.obj && /StringBuilder|StringBuffer/.test(c.owner)) {
        const parts = sbParts(c.obj);
        if (parts) { if (parts.every(p => p.k === 'lit' && p.v !== null)) return lit(parts.map(p => p.jt === 'C' ? String.fromCharCode(p.v) : String(p.v)).join(''), STR); return { k: 'concat', parts, jt: STR }; }
      }
      return c;
    }
    function sbParts(e) {
      const parts = [];
      let cur = e;
      while (cur && cur.k === 'call' && cur.name === 'append' && cur.args.length === 1 && /StringBuilder|StringBuffer/.test(cur.owner)) {
        let a = cur.args[0];
        const d = parseMethodDesc(cur.desc).args[0];
        if (d === 'C') a = coerce(a, 'C');
        if (d === '[C') return null;
        parts.unshift(a); cur = cur.obj;
      }
      if (!cur || cur.k !== 'new' || !/StringBuilder|StringBuffer/.test(cur.cls)) return null;
      if (cur.args.length === 1) { if (cur.desc === '(I)V') { /* capacity */ } else parts.unshift(cur.args[0]); }
      if (!parts.length) return null;
      if (!parts.some(p => p.jt === STR)) parts.unshift(lit('', STR));
      return parts;
    }
    function foldGetstatic(f) { return f; }
    function foldAget(e) {
      if (env.opts.resolveStatic && e.a.k === 'field' && !e.a.obj && e.i2.k === 'lit' && typeof e.i2.v === 'number') {
        const arr = env.opts.resolveStatic(e.a.owner, e.a.name);
        if (arr && arr.arr && typeof arr.d[e.i2.v] === 'string') return markDecrypted(arr.d[e.i2.v], 'emulated <clinit> table ' + e.a.name + '[' + e.i2.v + ']', e);
      }
      return e;
    }
    function foldIndy(e, meth) {
      if (e.k === 'concat' && e.parts.every(p => p.k === 'lit' && p.v !== null && typeof p.v !== 'object')) return lit(e.parts.map(p => p.jt === 'C' ? String.fromCharCode(p.v) : p.jt === 'Z' ? String(!!p.v) : String(p.v)).join(''), STR);
      return e;
    }

    function indyExpr(cf, r, args, md) {
      const bsms = cf.attrs.BootstrapMethods || [];
      const bsm = bsms[r.bsm]; const h = bsm && cp[bsm.ref]; const href = h && h.ref;
      const owner = href ? href.owner : '?';
      if (owner === 'java/lang/invoke/StringConcatFactory') {
        const parts = [];
        if (href.name === 'makeConcatWithConstants') {
          const recipe = cp[bsm.args[0]] ? cp[bsm.args[0]].v : '';
          let ai = 0, ci = 1, buf = '';
          for (const ch of recipe) {
            if (ch === '\u0001') { if (buf) { parts.push(lit(buf, STR)); buf = ''; } parts.push(coerce(args[ai], md.args[ai])); ai++; }
            else if (ch === '\u0002') { const c = cp[bsm.args[ci++]]; buf += c ? String(c.v) : ''; }
            else buf += ch;
          }
          if (buf) parts.push(lit(buf, STR));
        } else args.forEach((a, i) => parts.push(coerce(a, md.args[i])));
        if (!parts.length) parts.push(lit('', STR));
        if (parts[0].jt !== STR && !(parts[1] && parts[1].jt === STR)) parts.unshift(lit('', STR));
        return { k: 'concat', parts, jt: STR };
      }
      if (owner === 'java/lang/invoke/LambdaMetafactory') {
        const impl = cp[bsm.args[1]]; const iref = impl && impl.ref;
        const samType = cp[bsm.args[0]] ? cp[bsm.args[0]].desc : '()V';
        return { k: 'lambda', iface: md.ret, sam: r.name, samDesc: samType, impl: iref, kind: impl ? impl.kind : 0, args, jt: md.ret };
      }
      if (owner === 'java/lang/runtime/ObjectMethods') return { k: 'raw', s: 'ObjectMethods.' + r.name + '(this)', jt: md.ret };
      if (owner === 'java/lang/runtime/SwitchBootstraps') return { k: 'call', obj: null, owner: 'java/lang/runtime/SwitchBootstraps', name: r.name, desc: r.desc, args, jt: md.ret, static: true, note: 'pattern switch' };
      return { k: 'indy', name: r.name, bsm: href ? href.owner + '.' + href.name : '?', args, jt: md.ret };
    }

    // ---------------- short-circuit condition merging ----------------
    const reach = new Set(visited);
    if (!webs && insns.length) webs = buildWebs(); // needs the original blocks
    condense();
    function condense() {
      const edge = pc => exc.some(e => e.start === pc || e.end === pc || e.handler === pc), only = (Y, X) => Y.preds.length === 1 && Y.preds[0] === X.start && reach.has(Y.start) && !Y.handler && !edge(Y.start);
      const copies = Y => Y.stmts.every(q => q.k === 'assign' && q.synth && q.target.k === 'stk' && q.v.k === 'stk'), alike = (a, b) => a.length === b.length && a.every((q, k) => sameRef(q.target, b[k].target) && sameExpr(q.v, b[k].v));
      const synths = Y => Y.stmts.length > 0 && Y.stmts.every(q => q.k === 'assign' && q.target.k === 'stk' && q.synth), to = Y => Y.term.t === 'fall' ? Y.end : Y.term.t === 'goto' ? Y.term.target : -1;
      const settle = () => { // put temporaries that are used once where they are used
        const list = []; for (const b of blocks) { if (!reach.has(b.start)) continue; b.stmts = b.stmts.filter(q => !(q.k === 'assign' && q.target.k === 'stk' && q.v.k === 'stk' && q.v.name === q.target.name)); const t = b.term, tail = !t ? null : t.t === 'if' ? { k: 'if', c: t.cond, then: [], els: null } : t.t === 'switch' ? { k: 'switch', e: t.e, cases: [] } : null; list.push({ k: 'block', body: tail ? b.stmts.concat([tail]) : b.stmts.slice(), b, tail }); }
        inlineSynthetic(list); for (const q of list) { q.b.stmts = q.tail ? q.body.slice(0, -1) : q.body; if (q.tail && q.tail.k === 'if') q.b.term.cond = q.tail.c; else if (q.tail) q.b.term.e = q.tail.e; }
      };
      const swallow = (X, ys, term) => { // X takes over the blocks that follow it directly
        const last = ys[ys.length - 1], gone = new Set(ys.map(y => y.start)); X.end = last.end; X.i1 = last.i1; X.term = term; X.exitStack = last.exitStack;
        for (const y of ys) { reach.delete(y.start); blockAt.delete(y.start); blocks.splice(blocks.indexOf(y), 1); }
        X.succ = term.t === 'if' ? Array.from(new Set([X.end, term.target])) : term.t === 'fall' ? [X.end] : term.t === 'goto' ? [term.target] : X.succ;
        for (const b of blocks) if (b.preds.some(p => gone.has(p))) b.preds = b.preds.filter(p => !gone.has(p)); for (const sc of X.succ) { const q = blockAt.get(sc); if (q && !q.preds.includes(X.start)) q.preds.push(X.start); }
      };
      const stacky = blocks.some(b => reach.has(b.start) && b.exitStack && b.exitStack.length); if (stacky) settle();
      for (let changed = true, rounds = 0; changed && rounds++ < 2000;) {
        changed = false;
        for (const X of blocks) {
          if (!reach.has(X.start) || !X.term || X.term.t !== 'if') continue; const T = X.term.target, Y = blockAt.get(X.end); if (!Y || !Y.term || T <= X.start || !only(Y, X)) { if (!Y || !Y.term || !only(Y, X) || !copies(Y) || Y.term.t !== 'if') continue; }
          if (Y.term.t === 'if' && copies(Y)) { // a || b, a && b
            const T2 = Y.term.target; let cond = null, target = null;
            if (T2 === T) { cond = { k: 'or', a: X.term.cond, b: Y.term.cond, jt: 'Z' }; target = T; } else if (Y.end === T) { cond = { k: 'and', a: neg(X.term.cond), b: Y.term.cond, jt: 'Z' }; target = T2; }
            if (cond && Y.stmts.length) cond = null;
            if (cond) { swallow(X, [Y], { t: 'if', cond, target }); changed = true; break; }
            // (c ? a : b) used as a condition
            const hop = blockAt.get(Y.end), F = blockAt.get(T); let no = Y.end, mid = [];
            if (hop && hop !== F && only(hop, Y) && !hop.stmts.length && hop.term && hop.term.t === 'goto' && hop.end === T) { no = hop.term.target; mid = [hop]; }
            if (F && only(F, X) && alike(F.stmts, Y.stmts) && F.term && F.term.t === 'if' && (mid.length || Y.end === T) && mid.length) {
              const A = F.term.target, B = F.end, same = T2 === A && no === B; if (same || (T2 === B && no === A)) { X.stmts = X.stmts.concat(Y.stmts); swallow(X, [Y, ...mid, F], { t: 'if', cond: { k: 'tern', c: neg(X.term.cond), a: same ? Y.term.cond : neg(Y.term.cond), b: F.term.cond, jt: 'Z' }, target: A }); changed = true; break; }
            }
          }
          const F = blockAt.get(T); // c ? a : b as a value
          if (!F || F === Y || Y.end !== F.start || !F.term || !only(F, X) || !synths(Y) || !synths(F) || to(Y) < 0 || to(Y) !== to(F) || Y.stmts.length !== F.stmts.length || !Y.stmts.every((q, k) => sameRef(q.target, F.stmts[k].target))) continue;
          const diff = Y.stmts.filter((q, k) => !sameExpr(q.v, F.stmts[k].v)).length; if (diff > 1 && !isPure(X.term.cond)) continue;
          const J = blockAt.get(to(Y)), c = neg(X.term.cond); if (!J) continue;
          const vals = Y.stmts.map((q, k) => ({ k: 'assign', target: q.target, v: sameExpr(q.v, F.stmts[k].v) ? q.v : makeTern(c, q.v, F.stmts[k].v), synth: true })); X.stmts = X.stmts.concat(vals);
          const join = J.start === F.end && J.preds.every(p => p === Y.start || p === F.start) && !J.handler && !edge(J.start) && J.term;
          if (join) { X.stmts = X.stmts.concat(J.stmts); const st = J.succ; swallow(X, [Y, F, J], J.term); X.succ = st.slice(); for (const sc of st) { const q = blockAt.get(sc); if (q && !q.preds.includes(X.start)) q.preds.push(X.start); } }
          else swallow(X, [Y, F], F.end === J.start ? { t: 'fall' } : { t: 'goto', target: J.start });
          settle(); changed = true; break;
        }
      }
    }

    // ---------------- structuring ----------------
    const emitted = new Set();
    const labelsNeeded = new Set();
    const backPreds = new Map(); // header -> max end of back-edge sources
    for (const b of blocks) if (reach.has(b.start)) for (const s of b.succ) if (s <= b.start && reach.has(s)) backPreds.set(s, Math.max(backPreds.get(s) || 0, b.end));
    const tryGroups = [];
    {
      const byRange = new Map();
      for (const e of exc) { if (!reach.has(e.handler)) continue; const k = e.start + ':' + e.end; if (!byRange.has(k)) byRange.set(k, { start: e.start, end: e.end, handlers: [] }); const g = byRange.get(k); let h = g.handlers.find(h => h.pc === e.handler); if (!h) g.handlers.push(h = { pc: e.handler, types: [] }); h.types.push(e.type); }
      for (const g of byRange.values()) { g.handlers.sort((a, b) => a.pc - b.pc); tryGroups.push(g); }
      tryGroups.sort((a, b) => a.start - b.start || b.end - a.end);
    }
    const doneTry = new Set();
    let guard = 0;

    function firstBlockFrom(pc, to) {
      for (const b of blocks) if (b.start >= pc && b.start < to && reach.has(b.start) && !emitted.has(b.start)) return b;
      return null;
    }
    function jumpTo(target, ctx, hops) {
      for (let k = ctx.brk.length - 1; k >= 0; k--) {
        const L = ctx.brk[k];
        if (L.kind === 'loop' && target === L.head) { const lab = k === lastLoopIdx(ctx) ? null : L.label; if (lab) { L.labelUsed = true; } return { k: 'continue', label: lab }; }
        if (target === L.exit) { const lab = k === ctx.brk.length - 1 ? null : L.label; if (lab) L.labelUsed = true; return { k: 'break', label: lab }; }
      }
      const via = blockAt.get(target); // a block that only jumps on: go where it goes
      if (via && reach.has(target) && !via.stmts.length && via.term && via.term.t === 'goto' && via.term.target > target && (hops || 0) < 8) return jumpTo(via.term.target, ctx, (hops || 0) + 1);
      labelsNeeded.add(target);
      return { k: 'goto', pc: target };
    }
    function lastLoopIdx(ctx) { for (let k = ctx.brk.length - 1; k >= 0; k--) if (ctx.brk[k].kind === 'loop') return k; return -1; }
    function isControlTarget(t, ctx) { return ctx.brk.some(L => L.exit === t || (L.kind === 'loop' && L.head === t)); }

    function emitRange(from, to, ctx) {
      const outS = [];
      let pc = from;
      while (pc < to) {
        if (++guard > 20000) throw new Error('structuring did not converge');
        const b = firstBlockFrom(pc, to);
        if (!b) break;
        if (b.start !== pc && labelsNeeded.has(b.start)) { /* label inserted later */ }
        pc = b.start;
        // try/catch starting here
        const tg = tryGroups.find(g => g.start === b.start && !doneTry.has(g) && g.end <= to && g.handlers.every(h => !emitted.has(h.pc)) && !(backPreds.has(b.start) && !ctx.loopHeads.has(b.start) && (backPreds.get(b.start) > g.end)));
        if (tg) { pc = emitTry(tg, to, ctx, outS); continue; }
        // loop header
        if (backPreds.has(b.start) && !ctx.loopHeads.has(b.start)) { pc = emitLoop(b, to, ctx, outS); continue; }
        emitted.add(b.start);
        if (labelsNeeded.has(b.start)) outS.push({ k: 'label', pc: b.start });
        for (const s of b.stmts) outS.push(s);
        const t = b.term;
        if (t.t === 'ret' || t.t === 'throw') { pc = b.end; continue; }
        if (t.t === 'fall') {
          pc = b.end;
          if (b.end >= to && b.end !== ctx.follow && !isFallOk(b.end, ctx)) { const j = jumpTo(b.end, ctx); if (j.k !== 'goto') outS.push(j); }
          continue;
        }
        if (t.t === 'goto') {
          pc = b.end;
          if (b.end >= to && (t.target === ctx.follow || (t.target === to && ctx.follow == null))) continue;
          if (t.target === b.end && !isControlTarget(t.target, ctx)) continue;
          // forward goto over a block that is the head of a loop (javac-old / ecj "while" layout)
          outS.push(jumpTo(t.target, ctx)); continue;
        }
        if (t.t === 'if') { pc = emitIf(b, to, ctx, outS); continue; }
        if (t.t === 'switch') { pc = emitSwitch(b, to, ctx, outS); continue; }
      }
      return outS;
    }
    function isFallOk(pc, ctx) { return ctx.brk.length && ctx.brk[ctx.brk.length - 1].exit === pc; }

    function emitIf(b, to, ctx, outS) {
      const t = b.term; const T = t.target; const cond = t.cond;
      const F = b.end;
      // jump that is a break/continue
      if (isControlTarget(T, ctx)) {
        outS.push({ k: 'if', c: cond, then: [jumpTo(T, ctx)], els: null });
        return F;
      }
      if (T <= b.start || T > to && T !== ctx.follow || T === to && ctx.follow != null && ctx.follow !== to) {
        outS.push({ k: 'if', c: cond, then: [jumpTo(T, ctx)], els: null });
        return F;
      }
      const thenEnd = Math.min(T, to);
      // else detection
      let L = null;
      for (const x of blocks) if (x.start >= F && x.start < thenEnd && reach.has(x.start) && !emitted.has(x.start)) L = x;
      if (L && L.end === thenEnd && L.term.t === 'goto' && L.term.target > thenEnd && !isControlTarget(L.term.target, ctx) && (L.term.target <= to || L.term.target === ctx.follow) && !blocks.some(x => x.start >= F && x.start < thenEnd && reach.has(x.start) && x.succ.includes(thenEnd))) { // an else only if nothing in the first branch runs on into it
        const E = L.term.target; const elseEnd = Math.min(E, to);
        const sub = Object.assign({}, ctx, { follow: E });
        const thenS = emitRange(F, thenEnd, sub);
        const elseS = emitRange(thenEnd, elseEnd, sub);
        pushIf(outS, neg(cond), thenS, elseS);
        return elseEnd;
      }
      const thenS = emitRange(F, thenEnd, Object.assign({}, ctx, { follow: T }));
      pushIf(outS, neg(cond), thenS, null);
      return thenEnd;
    }
    function pushIf(outS, c, thenS, elseS) {
      if (!thenS.length && elseS && elseS.length) { outS.push({ k: 'if', c: neg(c), then: elseS, els: null }); return; }
      if (!thenS.length && (!elseS || !elseS.length)) { if (!isPure(c)) outS.push({ k: 'expr', e: c }); return; }
      outS.push({ k: 'if', c, then: thenS, els: elseS && elseS.length ? elseS : null });
    }

    function emitLoop(b, to, ctx, outS) {
      const head = b.start;
      let end = Math.min(backPreds.get(head), to);
      // natural exit: smallest jump target >= end from inside the loop
      let exitPc = end;
      let targetsEnd = false; let minOut = Infinity;
      for (const x of blocks) {
        if (x.start < head || x.start >= end || !reach.has(x.start)) continue;
        for (const s of x.succ) { if (s === end) targetsEnd = true; else if (s > end && s < minOut) minOut = s; }
      }
      if (minOut !== Infinity && minOut <= to) {
        // Blocks placed after the latch that never flow out (return/throw paths of the
        // loop body) belong inside the loop; the real exit is then the later target.
        const cands = [];
        for (const x of blocks) { if (x.start < head || x.start >= end || !reach.has(x.start)) continue; for (const sc of x.succ) if (sc > end && sc <= to) cands.push(sc); }
        cands.sort((a, b) => a - b);
        for (const C of new Set(cands)) {
          let ok = true; let hasBlocks = false;
          for (const x of blocks) {
            if (x.start < end || x.start >= C || !reach.has(x.start)) continue;
            hasBlocks = true;
            if (x.preds.some(p => p < head)) { ok = false; break; }
            if (x.succ.some(sc => sc > C || sc < head)) { ok = false; break; }
            if (x.end === C && x.term && (x.term.t === 'fall')) { ok = false; break; }
          }
          if (!ok || !hasBlocks) continue;
          // every exit of the extended loop must go to C
          let allC = true;
          for (const x of blocks) { if (x.start < head || x.start >= C || !reach.has(x.start)) continue; for (const sc of x.succ) if (sc >= C && sc !== C) allC = false; }
          if (allC) { exitPc = C; break; }
        }
        if (exitPc === end && !targetsEnd) {
          let onlyInner = true;
          for (const x of blocks) if (x.start >= end && x.start < minOut && reach.has(x.start)) for (const p of x.preds) if (p < head) onlyInner = false;
          if (onlyInner) exitPc = minOut;
        }
      }
      const L = { kind: 'loop', head, exit: exitPc, label: 'label' + head, labelUsed: false };
      const sub = { follow: null, brk: ctx.brk.concat([L]), loopHeads: new Set(ctx.loopHeads).add(head) };
      let bodyS = emitRange(head, Math.min(exitPc, to), sub);
      const loop = { k: 'loop', c: null, body: bodyS, labelObj: L, dowhile: false };
      // trailing continue is implicit
      const last = bodyS[bodyS.length - 1];
      if (last && last.k === 'continue' && !last.label) bodyS.pop();
      else if (last && !endsAbruptly(last)) bodyS.push({ k: 'break', label: null });
      // do-while: body ends with `if (c) continue;` and no other continue targets this loop
      const l2 = bodyS[bodyS.length - 2], l1 = bodyS[bodyS.length - 1];
      if (l1 && l1.k === 'break' && !l1.label && l2 && l2.k === 'if' && !l2.els && l2.then.length === 1 && l2.then[0].k === 'continue' && !l2.then[0].label && countContinues(bodyS, 0) === 1) {
        bodyS.splice(bodyS.length - 2, 2); loop.dowhile = true; loop.c = l2.c;
      } else if (bodyS[0] && bodyS[0].k === 'if' && !bodyS[0].els && bodyS[0].then.length === 1 && bodyS[0].then[0].k === 'break' && !bodyS[0].then[0].label) {
        loop.c = neg(bodyS[0].c); bodyS.shift();
      }
      outS.push(loop);
      return Math.min(exitPc, to);
    }
    function countContinues(list, depth, own) { // own: also count jumps to this loop's label from inner loops
      let n = 0;
      for (const s of list) {
        if (s.k === 'continue' && (s.label ? s.label === own : depth === 0)) n++;
        if (s.k === 'if') { n += countContinues(s.then, depth, own); if (s.els) n += countContinues(s.els, depth, own); }
        if (s.k === 'try') { n += countContinues(s.body, depth, own); s.catches.forEach(c => n += countContinues(c.body, depth, own)); if (s.fin) n += countContinues(s.fin, depth, own); }
        if (s.k === 'switch') s.cases.forEach(c => n += countContinues(c.body, depth, own));
        if (s.k === 'block' || s.k === 'sync') n += countContinues(s.body, depth, own);
        if (s.k === 'loop' && own) n += countContinues(s.body, depth + 1, own);
      }
      return n;
    }
    function endsAbruptly(s) {
      if (!s) return false;
      if (s.k === 'ret' || s.k === 'throw' || s.k === 'break' || s.k === 'continue' || s.k === 'goto') return true;
      if (s.k === 'if' && s.els) return endsAbruptly(s.then[s.then.length - 1]) && endsAbruptly(s.els[s.els.length - 1]);
      if (s.k === 'loop' && !s.c && !hasBreak(s.body, true)) return true;
      if (s.k === 'try') return endsAbruptly(s.body[s.body.length - 1]) && s.catches.every(c => endsAbruptly(c.body[c.body.length - 1]));
      return false;
    }
    function hasBreak(list, top) {
      for (const s of list) {
        if (s.k === 'break') return true;
        if (s.k === 'if' && (hasBreak(s.then) || s.els && hasBreak(s.els))) return true;
        if (s.k === 'try' && (hasBreak(s.body) || s.catches.some(c => hasBreak(c.body)))) return true;
      }
      return false;
    }

    function emitSwitch(b, to, ctx, outS) {
      const t = b.term;
      const targets = Array.from(new Set([t.def, ...t.cases.map(c => c.target)])).sort((a, c) => a - c);
      const inside = targets.filter(x => x > b.start && x <= to), maxT = inside.length ? inside[inside.length - 1] : b.end;
      let exit = Infinity; const outs = [];
      // jumps written before the last target decide where the switch ends; later ones may belong to the code after it
      const early = new Set(); for (const x of blocks) if (x.start >= b.end && x.start < maxT && reach.has(x.start) && x.term && x.term.t === 'goto' && x.term.target >= maxT && !isControlTarget(x.term.target, ctx)) early.add(x);
      for (const x of blocks) {
        if (x.start < b.end || x.start >= to || !reach.has(x.start)) continue;
        if (x.start < maxT ? !early.has(x) : early.size || t.def === maxT) { if (x.term && x.term.t === 'goto' && x.term.target > x.start) outs.push(x.term.target); continue; }
        if (x.term && x.term.t === 'goto' && x.term.target >= maxT && x.term.target > b.start && !isControlTarget(x.term.target, ctx)) { if (x.start < x.term.target) { exit = Math.min(exit, x.term.target); outs.push(x.term.target); } }
      }
      if (exit === Infinity || exit > to) exit = t.def === maxT ? t.def : to;
      if (exit < maxT) exit = maxT;
      for (let n = 0; n < 50; n++) { // a try that starts in a case has its handlers in that case too
        let h = -1; for (const g of tryGroups) if (g.start >= b.end && g.start < exit && !doneTry.has(g)) for (const q of g.handlers) if (q.pc >= exit && q.pc < to) h = Math.max(h, q.pc);
        if (h < 0) break; const next = outs.filter(o => o > h && o <= to); exit = next.length ? Math.min(...next) : to;
      }
      const S = { kind: 'switch', exit, label: 'switch' + b.start, labelUsed: false };
      const sub = { follow: exit, brk: ctx.brk.concat([S]), loopHeads: ctx.loopHeads };
      const cases = [];
      const bodyTargets = targets.filter(x => x > b.start && x < Math.min(exit, to));
      for (let k = 0; k < bodyTargets.length; k++) {
        const s = bodyTargets[k]; const e = k + 1 < bodyTargets.length ? bodyTargets[k + 1] : exit;
        const keys = t.def === s ? [] : t.cases.filter(c => c.target === s).map(c => c.key);
        const body = emitRange(s, Math.min(e, to), Object.assign({}, sub, { follow: e }));
        cases.push({ keys, def: t.def === s, body });
      }
      for (const s of targets) if (!bodyTargets.includes(s)) { // cases that only leave the switch
        const def = t.def === s; if (def && s === exit) continue;
        if (cases.length && !ending(cases[cases.length - 1].body)) cases[cases.length - 1].body.push(jumpTo(exit, sub));
        cases.push({ keys: def ? [] : t.cases.filter(c => c.target === s).map(c => c.key), def, body: [jumpTo(s, sub)] });
      }
      outS.push({ k: 'switch', e: t.e, cases, labelObj: S });
      return Math.min(exit, to);
    }

    function emitTry(g, to, ctx, outS) {
      doneTry.add(g);
      for (const o of tryGroups) if (o !== g && o.start === g.start && o.end === g.end) doneTry.add(o);
      const firstH = g.handlers[0].pc;
      let after = null;
      const tb = blockAt.get(g.end);
      if (tb && reach.has(tb.start) && !tb.stmts.length && tb.term.t === 'goto' && tb.term.target > firstH) { after = tb.term.target; }
      else {
        // last block of try body ending in goto
        let last = null; for (const x of blocks) if (x.start >= g.start && x.start < g.end && reach.has(x.start)) last = x;
        if (last && last.term.t === 'goto' && last.term.target > firstH) after = last.term.target;
      }
      const hs = g.handlers;
      const hEnds = hs.map((h, i) => i + 1 < hs.length ? hs[i + 1].pc : null);
      // find end of last handler
      let lastEnd = after;
      if (lastEnd == null) {
        // handler ends: look for a goto out of each handler
        for (const h of hs) { const own = new Set([h.pc]), q = [h.pc]; while (q.length) { const x = blockAt.get(q.pop()); if (x) for (const n of x.succ) if (!own.has(n)) { own.add(n); q.push(n); } }
          for (const x of blocks) if (own.has(x.start) && x.start >= h.pc && x.start < to && reach.has(x.start) && x.term && x.term.t === 'goto' && x.term.target > x.start) { if (lastEnd == null || x.term.target < lastEnd) lastEnd = x.term.target; break; } }
      }
      if (lastEnd == null) {
        // reachability extent of the last handler
        const hp = hs[hs.length - 1].pc; let mx = hp; const seen = new Set([hp]); const q = [hp];
        while (q.length) { const s = q.pop(); const x = blockAt.get(s); if (!x) continue; mx = Math.max(mx, x.end); for (const n of x.succ) if (n > hp && n < to && !seen.has(n)) { seen.add(n); q.push(n); } }
        lastEnd = mx;
      }
      for (let n = 0; n < 50; n++) { // a try inside a handler keeps its own handlers inside too
        let hp = -1; for (const o of tryGroups) if (o !== g && !doneTry.has(o) && o.start >= firstH && o.start < lastEnd) for (const q of o.handlers) if (q.pc >= lastEnd && q.pc < to) hp = Math.max(hp, q.pc);
        if (hp < 0) break; let next = to; for (const x of blocks) if (x.start >= firstH && x.start < to && reach.has(x.start) && x.term && x.term.t === 'goto' && x.term.target > hp && x.term.target > x.start && x.term.target < next && x.start <= next) next = x.term.target;
        lastEnd = next;
      }
      lastEnd = Math.min(lastEnd, to);
      const follow = after == null ? lastEnd : after === lastEnd || after === ctx.follow ? after : -1; // -1: leaving needs a real jump, because other code comes next
      const sub = Object.assign({}, ctx, { follow });
      // the compiler's closing code sits between the protected range and the first handler: one region
      const body = emitRange(g.start, firstH <= to ? firstH : g.end, sub);
      const catches = [];
      hs.forEach((h, i) => {
        const hend = Math.min(hEnds[i] != null ? hEnds[i] : lastEnd, to);
        let hb = emitRange(h.pc, Math.max(hend, h.pc), sub);
        if (hend <= h.pc) hb = [jumpTo(h.pc, sub)]; // the handler sits outside this region
        let v = 'ex';
        if (hb[0] && hb[0].k === 'assign' && hb[0].caught) { v = hb[0].target.name; hb = hb.slice(1); }
        else if (hb[0] && hb[0].k === 'expr' && hb[0].caughtPop) { v = 'ignored'; hb = hb.slice(1); }
        catches.push({ types: h.types.map(x => x || null), v, body: hb });
      });
      outS.push({ k: 'try', body, catches });
      return Math.max(lastEnd, g.end);
    }

    let stmts;
    let linear = false;
    try {
      stmts = emitRange(0, codeLen, { follow: codeLen, brk: [], loopHeads: new Set() });
      // anything not emitted (irreducible flow / unusual layouts): append with labels
      const left = blocks.filter(b => reach.has(b.start) && !emitted.has(b.start));
      if (left.length) {
        stmts.push({ k: 'comment', s: 'unstructured remainder (irreducible control flow)' });
        for (const b of left) { emitted.add(b.start); labelsNeeded.add(b.start); stmts.push(...linearBlock(b)); }
      }
    } catch (e) {
      linear = true;
      emitted.clear();
      stmts = [{ k: 'comment', s: 'control flow could not be structured (' + e.message + '); showing linear form' }];
      for (const b of blocks) if (reach.has(b.start)) { labelsNeeded.add(b.start); stmts.push(...linearBlock(b)); }
    }
    function linearBlock(b) {
      const r = [{ k: 'label', pc: b.start }].concat(b.stmts);
      const t = b.term;
      if (t.t === 'goto') { labelsNeeded.add(t.target); r.push({ k: 'goto', pc: t.target }); }
      else if (t.t === 'if') { labelsNeeded.add(t.target); r.push({ k: 'if', c: t.cond, then: [{ k: 'goto', pc: t.target }], els: null }); }
      else if (t.t === 'switch') { r.push({ k: 'switch', e: t.e, cases: t.cases.map(c => ({ keys: [c.key], body: [{ k: 'goto', pc: c.target }] })).concat([{ keys: [], def: true, body: [{ k: 'goto', pc: t.def }] }]) }); [t.def, ...t.cases.map(c => c.target)].forEach(x => labelsNeeded.add(x)); }
      return r;
    }
    const unreachable = blocks.filter(b => !reach.has(b.start)).length;

    // ---------------- clean-up passes ----------------
    {
      const gt = new Set();
      (function g(l) { for (const x of l) { if (x.k === 'goto') gt.add(x.pc); for (const key of ['then', 'els', 'body']) if (x[key]) g(x[key]); if (x.cases) x.cases.forEach(c => g(c.body)); if (x.catches) x.catches.forEach(c => g(c.body)); } })(stmts);
      const strip = l => l.filter(x => { for (const key of ['then', 'els', 'body']) if (x[key]) x[key] = strip(x[key]); if (x.cases) x.cases.forEach(c => c.body = strip(c.body)); if (x.catches) x.catches.forEach(c => c.body = strip(c.body)); return !(x.k === 'label' && !gt.has(x.pc)); });
      stmts = strip(stmts);
    }
    for (let pass = 0; pass < 4; pass++) { stmts = simplifyList(stmts); }
    stmts = inlineSynthetic(stmts);
    for (let pass = 0; pass < 3; pass++) { stmts = simplifyList(stmts); }
    stmts = inlineSynthetic(stmts);
    stmts = simplifyList(stmts);
    // drop trailing "return;" of void method
    if (pd.ret === 'V' && stmts.length && stmts[stmts.length - 1].k === 'ret' && !stmts[stmts.length - 1].e) stmts.pop();
    if (m.name === '<init>') { const at = stmts.findIndex(q => q.k === 'expr' && q.e.k === 'ctorcall'); if (at > 0 && stmts.slice(0, at).every(q => q.k === 'assign' && q.target.k === 'field' && q.target.obj && q.target.obj.k === 'this' && q.v.k === 'local')) stmts.unshift(stmts.splice(at, 1)[0]); }
    if (env.ownParams && env.subst) stmts = stmts.filter(q => !(q.k === 'assign' && q.target.k === 'field' && q.target.obj && q.target.obj.k === 'this' && env.subst.has(q.target.name) && q.v.k === 'local'));
    if (env.enumCtor) stmts = stmts.filter(s => { // name and ordinal are passed behind the scenes
      const c = s.k === 'expr' && s.e.k === 'ctorcall' ? s.e : null; if (!c || c.args.length < 2 || !c.args.slice(0, 2).every((a, i) => a.k === 'local' && a.name === paramNames[i])) return true;
      if (c.kind === 'super') return c.args.length > 2; c.args = c.args.slice(2); return true;
    });
    if (unreachable && env.opts.showDead !== false) stmts.push({ k: 'comment', s: unreachable + ' unreachable block(s) omitted (dead code / junk inserted by an obfuscator?)' });

    // ---------------- printing ----------------
    const P = { simple: env.simple, mapField: env.mapField, mapMethod: env.mapMethod, thisName: env.thisName, lambdaBody: env.lambdaBody, anonBody: env.anonBody, subst: env.subst, up: env.up, outerOf: env.outerOf, outer: { names: usedNames, base: (env.slotBase || 0) + code.maxLocals } };
    const outLines = [];
    const labelUsed = new Set();
    (function collect(list) { for (const s of list) { if (s.k === 'goto') labelUsed.add(s.pc); for (const key of ['then', 'els', 'body']) if (s[key]) collect(s[key]); if (s.cases) s.cases.forEach(c => collect(c.body)); if (s.catches) s.catches.forEach(c => collect(c.body)); } })(stmts);
    tidyStructure(); labelUsed.clear(); eachStmt(stmts, s => { if (s.k === 'goto') labelUsed.add(s.pc); });
    placeDecls(stmts, new Set(declared));
    const inits = m.name === '<clinit>' && env.hoist ? env.hoist(stmts, e => printExpr(e, P, 1), noteOf, P) : null;
    printList(stmts, 0);
    function declType(target, v) {
      let t = target.gdesc ? sigTypeSafe(target.gdesc) : target.ldesc ? typeName(target.ldesc, env.simple) : target.web ? typeName(webType(target.web), env.simple) : null;
      if (!t) t = target.jt && target.jt !== OBJ && target.jt !== 'null' ? env.simple && typeName(target.jt, env.simple) : null;
      if (!t && v && v.jt && v.jt !== 'null' && v.jt !== 'V') t = typeName(v.jt, env.simple);
      return t || 'Object';
    }
    function assignText(s) {
      const aop = assignOp(s), rhs = assignRhs(s);
      if (s.v && s.v.k === 'compound') return printExpr(s.v, P);
      if (!s.dcl && (aop === '+=' || aop === '-=') && rhs.k === 'lit' && rhs.v === 1 && /^[IJSB]$/.test(s.target.jt || '')) return lhs(s) + (aop === '+=' ? '++' : '--');
      return lhs(s) + ' ' + aop + ' ' + printExpr(rhs, P, 1);
    }
    /** Final static fields may only be assigned by their simple name. */
    function lhs(s) { const t = s.target; return m.name === '<clinit>' && t.k === 'field' && !t.obj && t.owner === env.thisName ? P.mapField(t.owner, t.name, t.desc) : printExpr(t, P); }
    function sigTypeSafe(s) { try { return sigParser(s, env.simple).field(); } catch (e) { return null; } }
    function emitText(pad, text) { const parts = text.split('\n'); outLines.push(pad + parts[0]); for (let k = 1; k < parts.length; k++) outLines.push(pad + parts[k]); }
    function printList(list, d) {
      const pad = '    '.repeat(d);
      for (let i = 0; i < list.length; i++) {
        const s = list[i];
        switch (s.k) {
          case 'label': if (labelUsed.has(s.pc)) outLines.push(pad.slice(4) + 'L' + s.pc + ':'); break;
          case 'comment': outLines.push(pad + '// ' + s.s); break;
          case 'expr': {
            while (s.e.k === 'cast') s.e = s.e.a; // a value nobody uses: Java only allows calls and the like as statements
            if (/^(bin|cond|and|or|not|neg|tern|inst|field|aget|alen|lambda|concat|newarr|cls|lit|cmp)$/.test(s.e.k)) { let n = 'unused'; for (let q = 2; usedNames.has(n); q++) n = 'unused' + q; usedNames.add(n); emitText(pad, (s.e.k === 'lambda' ? typeName(s.e.jt, env.simple) : 'var') + ' ' + n + ' = ' + printExpr(s.e, P, 1) + ';'); break; }
            if (s.e.k === 'raw' && s.e.mon === 'enter') { outLines.push(pad + '// monitorenter(' + printExpr(s.e.a, P) + ')  -- synchronized block'); break; }
            if (s.e.k === 'raw' && s.e.mon === 'exit') { outLines.push(pad + '// monitorexit(' + printExpr(s.e.a, P) + ')'); break; }
            emitText(pad, printExpr(s.e, P, 0, true) + ';' + noteOf(s.e)); break;
          }
          case 'assign': {
            emitText(pad, (s.dcl ? declType(s.target, s.v) + ' ' : '') + assignText(s) + ';' + noteOf(s.v)); break;
          }
          case 'sync': emitText(pad, 'synchronized (' + printExpr(s.e, P) + ') {'); printList(s.body, d + 1); outLines.push(pad + '}'); break;
          case 'decl': outLines.push(pad + declType(s.target, s.v) + ' ' + s.target.name + ';'); break;
          case 'ret': emitText(pad, 'return' + (s.e ? ' ' + printExpr(s.e, P) : '') + ';' + noteOf(s.e)); break;
          case 'throw': outLines.push(pad + 'throw ' + printExpr(s.e, P) + ';'); break;
          case 'break': outLines.push(pad + 'break' + (s.label ? ' ' + s.label : '') + ';'); break;
          case 'continue': outLines.push(pad + 'continue' + (s.label ? ' ' + s.label : '') + ';'); break;
          case 'goto': outLines.push(pad + 'goto L' + s.pc + ';  // unstructured jump'); break;
          case 'if': {
            let cur = s; let first = true;
            while (cur) {
              outLines.push(pad + (first ? '' : '} else ') + 'if (' + printExpr(cur.c, P) + ') {');
              printList(cur.then, d + 1);
              first = false;
              if (cur.els && cur.els.length === 1 && cur.els[0].k === 'if') { cur = cur.els[0]; continue; }
              if (cur.els) { outLines.push(pad + '} else {'); printList(cur.els, d + 1); }
              cur = null;
            }
            outLines.push(pad + '}'); break;
          }
          case 'loop': {
            const lab = s.labelObj && s.labelObj.labelUsed ? s.labelObj.label + ': ' : '';
            if (s.each) { const en = s.each.target.name, alt = s.each.dcl ? en : en + '_each'; emitText(pad, lab + 'for (' + declType(s.each.target, s.each.v) + ' ' + alt + ' : ' + printExpr(s.src, P) + ') {'); if (!s.each.dcl) outLines.push(pad + '    ' + en + ' = ' + alt + ';'); printList(s.body, d + 1); outLines.push(pad + '}'); break; }
            if (s.forInit !== undefined) {
              outLines.push(pad + lab + 'for (' + (s.forInit.dcl ? declType(s.forInit.target, s.forInit.v) + ' ' : '') + assignText(s.forInit) + '; ' + (s.c ? printExpr(s.c, P) : '') + '; ' + (s.forUpd.k === 'expr' ? printExpr(s.forUpd.e, P, 0, true) : assignText(s.forUpd)) + ') {');
              printList(s.body, d + 1); outLines.push(pad + '}'); break;
            }
            if (s.dowhile) { outLines.push(pad + lab + 'do {'); printList(s.body, d + 1); outLines.push(pad + '} while (' + printExpr(s.c, P) + ');'); break; }
            outLines.push(pad + lab + 'while (' + (s.c ? printExpr(s.c, P) : 'true') + ') {');
            printList(s.body, d + 1); outLines.push(pad + '}'); break;
          }
          case 'switch': {
            const lab = s.labelObj && s.labelObj.labelUsed ? s.labelObj.label + ': ' : '';
            const se = s.e;
            outLines.push(pad + lab + 'switch (' + printExpr(se, P) + ') {');
            for (const c of s.cases) {
              for (const k of c.keys) outLines.push(pad + '    case ' + (typeof k === 'string' ? strLit(k) : se.jt === 'C' ? printExpr(lit(k, 'C'), P) : k) + ':');
              if (c.def) outLines.push(pad + '    default:');
              printList(c.body, d + 2);
            }
            outLines.push(pad + '}'); break;
          }
          case 'try': {
            outLines.push(pad + 'try ' + (s.res ? '(' + declType(s.res.target, s.res.v) + ' ' + assignText(s.res) + ') ' : '') + '{'); printList(s.body, d + 1);
            for (const c of s.catches) {
              const isFinally = c.types.every(t => t === null);
              const types = c.types.map(t => t ? env.simple(t) : 'Throwable').join(' | ');
              outLines.push(pad + '} catch (' + types + ' ' + c.v + ') {' + (isFinally ? '  // finally / cleanup handler' : ''));
              printList(c.body, d + 1);
            }
            if (s.fin) { outLines.push(pad + '} finally {'); printList(s.fin, d + 1); }
            outLines.push(pad + '}'); break;
          }
          case 'block': if (s.name) { outLines.push(pad + s.name + ': {'); printList(s.body, d + 1); outLines.push(pad + '}'); } else printList(s.body, d); break;
          default: outLines.push(pad + '/* ? ' + s.k + ' */');
        }
      }
    }
    function noteOf(e) { return e && e.note && e.k === 'lit' ? ' // ' + e.note : (e && e.k === 'call' && e.note ? ' // ' + JSON.stringify(e.note) : ''); }
    function assignOp(s) {
      const v = s.v;
      if (v && v.k === 'bin' && ['+', '-', '*', '/', '%', '&', '|', '^', '<<', '>>', '>>>'].includes(v.op) && sameRef(v.a, s.target) && !(v.op === '+' && v.jt === STR)) return v.op + '=';
      return '=';
    }
    function assignRhs(s) { const v = s.v; if (assignOp(s) !== '=') return v.b; return v; }
    return { lines: outLines, gotos: labelUsed.size, linear, inits };

    /* ---- recover source-level statements ---- */
    function eachStmt(l, fn) { for (const s of l) { fn(s); if (s.res) fn(s.res); for (const q of listsOf(s)) eachStmt(q, fn); if (s.fin) eachStmt(s.fin, fn); } }
    function mapStmts(l, fn) { eachStmt(l, s => { const f = e => e && mapExpr(e, fn); if (s.k === 'assign') { if (!(s.target.k === 'local' || s.target.k === 'stk')) s.target = f(s.target); s.v = f(s.v); } else if (s.e) s.e = f(s.e); if (s.c && s.c.k) s.c = f(s.c); if (s.forInit) { s.forInit.v = f(s.forInit.v); if (s.forUpd.k === 'expr') s.forUpd.e = f(s.forUpd.e); else s.forUpd.v = f(s.forUpd.v); } }); }
    function webCounts(l) { const n = new Map(), add = e => walkExpr(e, x => { if (x.web) n.set(x.web, (n.get(x.web) || 0) + 1); }); eachStmt(l, s => { exprsOf(s).forEach(add); if (s.k === 'assign' && s.target.web) add(s.target); if (s.forInit) { add(s.forInit.target); if (s.forUpd.k !== 'expr' && s.forUpd.target.web && exprsOf(s).indexOf(s.forUpd.target) < 0) add(s.forUpd.target); } }); return n; }
    function leaves(l, label, own) { return l.some(s => (s.k === 'break' && (s.label ? s.label === label : own)) || listsOf(s).concat(s.fin ? [s.fin] : []).some(q => leaves(q, label, own && s.k !== 'loop' && s.k !== 'switch'))); }
    function ending(l) { const x = l[l.length - 1]; return !!x && (/^(ret|throw|break|continue|goto)$/.test(x.k) || (x.k === 'if' && x.els && ending(x.then) && ending(x.els)) || (x.k === 'block' && !x.name && ending(x.body)) || (x.k === 'sync' && ending(x.body)) || (x.k === 'loop' && !x.c && !x.each && !x.forInit && !x.dowhile && !leaves(x.body, x.labelObj && x.labelObj.label, true)) || (x.k === 'try' && ending(x.body) && x.catches.every(c => ending(c.body)))); }
    /** if (c) break; rest; break;  ->  if (!c) { rest } break; - and nothing after a statement that never completes. */
    function norm(l, used) {
      for (const s of l) { for (const k of ['then', 'els', 'body', 'fin']) if (s[k]) s[k] = norm(s[k], used); if (s.cases) s.cases.forEach(c => c.body = norm(c.body, used)); if (s.catches) s.catches.forEach(c => c.body = norm(c.body, used)); }
      const o = []; let dead = false; for (const s of l) { if (s.k === 'label' && used.has(s.pc)) dead = false; if (dead && /^(break|continue|goto)$/.test(s.k)) continue; /* only jumps: code that was placed wrongly must stay visible */ o.push(s); if (ending([s])) dead = true; }
      const out = q => q && /^(break|continue|goto)$/.test(q.k) ? q.k + (q.label || '') + (q.pc || '') : null, end = out(o[o.length - 1]);
      if (end) for (let i = o.length - 2; i >= 0 && o[i].k !== 'label'; i--) { const s = o[i]; if (s.k !== 'if' || s.els || s.then.length !== 1 || out(s.then[0]) !== end) continue; const rest = o.splice(i + 1, o.length - i - 2); if (!rest.length) o.splice(i, 1, ...(isPure(s.c) ? [] : [{ k: 'expr', e: s.c }])); else { s.c = neg(s.c); s.then = rest; } }
      return o;
    }
    function unlabel(l, to) {
      const kept = []; let gone = false; // what follows a removed label can only be reached from above
      for (const s of l) { if (s.k === 'label') { if (to.has(s.pc)) gone = false; else { if (kept.length && kept[kept.length - 1].k !== 'label' && ending(kept)) gone = true; continue; } } if (!gone) kept.push(s); }
      l = kept;
      for (const s of l) { for (const k of ['then', 'els', 'body', 'fin']) if (s[k]) s[k] = unlabel(s[k], to); if (s.cases) s.cases.forEach(c => c.body = unlabel(c.body, to)); if (s.catches) s.catches.forEach(c => c.body = unlabel(c.body, to)); }
      return l;
    }
    function tidyStructure() {
      const used = () => { const t = new Set(); eachStmt(stmts, s => { if (s.k === 'goto') t.add(s.pc); }); return t; };
      typeInts(); stmts = tailGotos(stmts, new Set(), null); stmts = norm(stmts, used()); stmts = catches(stmts); stmts = tailGotos(stmts, new Set(), null);
      stmts = unlabel(stmts, used()); // labels nothing jumps to any more
      if (used().size) { jumps(); stmts = unlabel(stmts, used()); stmts = catches(stmts); }
      stmts = norm(stmts, used());
      settleTemps(stmts); counted(stmts);
      const n = webCounts(stmts); stmts = sugar(stmts, n);
      // a catch inside another catch needs a name of its own
      (function own(l, held) { for (const s of l) {
        for (const k of ['then', 'els', 'body', 'fin']) if (s[k]) own(s[k], held); if (s.cases) s.cases.forEach(c => own(c.body, held));
        if (s.catches) for (const c of s.catches) {
          if (held.has(c.v)) { const was = c.v; let k = 2, now; do now = was.replace(/_\d+$/, '') + '_' + k++; while (held.has(now) || usedNames.has(now)); usedNames.add(now); c.v = now;
            const at = e => walkExpr(e, x => { if (x.k === 'local' && x.name === was) Object.defineProperty(x, 'name', { value: now, writable: true, enumerable: true, configurable: true }); });
            eachStmt(c.body, q => { exprsOf(q).forEach(at); if (q.target) at(q.target); }); }
          own(c.body, new Set(held).add(c.v));
        } } })(stmts, new Set());
    }
    /** Express the jumps that are left as Java: nested ifs, continue, a copy of a short ending, or a labelled block. */
    function jumps() {
      const gone = () => { const t = new Set(); eachStmt(stmts, s => { if (s.k === 'goto') t.add(s.pc); }); return t; };
      const hop = new Map(), has = (l, pc) => { let f = false; eachStmt(l, q => { if (q.k === 'goto' && q.pc === pc) f = true; }); return f; };
      (function scan(l) { l.forEach((s, i) => { if (s.k === 'label') { let j = i + 1; while (j < l.length && l[j].k === 'label') j++; if (l[j] && l[j].k === 'goto' && l[j].pc !== s.pc) hop.set(s.pc, l[j].pc); } for (const q of listsOf(s)) scan(q); }); })(stmts); // label in front of a goto
      eachStmt(stmts, s => { if (s.k === 'goto') for (let n = 0; n < 20 && hop.has(s.pc); n++) s.pc = hop.get(s.pc); });
      // the code after a try that ended up inside its last handler
      const pull = l => {
        for (const s of l) for (const k of ['then', 'els', 'body', 'fin']) if (s[k]) s[k] = pull(s[k]);
        for (const s of l) { if (s.cases) s.cases.forEach(c => c.body = pull(c.body)); if (s.catches) s.catches.forEach(c => c.body = pull(c.body)); }
        for (let i = 0; i < l.length; i++) {
          const t = l[i]; if (t.k !== 'try' || t.fin || t.res || !t.catches.length) continue;
          for (const c of t.catches) {
            const at = c.body.findIndex(q => q.k === 'label' && (has(t.body, q.pc) || t.catches.some(o => o !== c && has(o.body, q.pc)))); if (at < 0 || mentions(c.body.slice(at), c.v)) continue;
            const falls = [t.body, ...t.catches.filter(o => o !== c).map(o => o.body)].filter(b => !ending(b)), pc = c.body[at].pc, tail = c.body.slice(at); if (!ending(tail) && falls.length) continue;
            c.body.splice(at);
            if (falls.length) { for (const b of falls) b.push({ k: 'break', label: 'after' + pc }); l.splice(i, 1, { k: 'block', name: 'after' + pc, body: [t, ...tail] }); } else l.splice(i + 1, 0, ...tail);
            break;
          }
        }
        return l;
      };
      stmts = tailGotos(pull(stmts), new Set(), null); stmts = tailGotos(catches(norm(stmts, gone())), new Set(), null);
      // if (c) goto end; rest  ->  if (!c) { rest }
      const nest = (l, next) => {
        for (let i = l.length - 1; i >= 0; i--) {
          const s = l[i], fol = new Set(); let j = i + 1; while (j < l.length && (l[j].k === 'label' || l[j].k === 'comment')) { if (l[j].k === 'label') fol.add(l[j].pc); j++; } if (j >= l.length) next.forEach(q => fol.add(q));
          if (s.k === 'if' && !s.els && i + 1 < l.length) { const g = s.then[s.then.length - 1], end = l.findIndex((q, k) => k > i && q.k === 'label'), upto = end < 0 ? l.length : end, hit = new Set(); if (end < 0) next.forEach(q => hit.add(q)); else for (let k = end; k < l.length && l[k].k === 'label'; k++) hit.add(l[k].pc); if (g && g.k === 'goto' && hit.has(g.pc) && upto > i + 1) { const rest = l.splice(i + 1, upto - i - 1); s.then.pop(); if (s.then.length) s.els = rest; else { s.c = neg(s.c); s.then = rest; } fol.clear(); hit.forEach(q => fol.add(q)); } }
          if (s.k === 'if') { nest(s.then, fol); if (s.els) nest(s.els, fol); } else if (s.k === 'try') { nest(s.body, fol); s.catches.forEach(c => nest(c.body, fol)); } else if (s.k === 'block' || s.k === 'sync') nest(s.body, fol); else if (s.k === 'loop') nest(s.body, new Set()); else if (s.k === 'switch') s.cases.forEach((c, k) => nest(c.body, into(s.cases, k, fol)));
        }
      };
      nest(stmts, new Set()); stmts = tailGotos(stmts, new Set(), null);
      // continue and break of an outer loop
      const loops = (l, up, next) => l.forEach((s, i) => {
        const fol = new Set(); let j = i + 1; while (j < l.length && l[j].k === 'label') fol.add(l[j++].pc); if (j >= l.length) next.forEach(q => fol.add(q));
        if (s.k === 'goto') { for (let k = up.length - 1; k >= 0; k--) { const u = up[k], kind = u.tail.has(s.pc) ? 'continue' : u.after.has(s.pc) ? 'break' : null; if (!kind) continue; const inner = kind === 'break' ? k === up.length - 1 : !up.slice(k + 1).some(q => q.loop); if (!inner) { if (!u.s.labelObj) u.s.labelObj = { label: 'label' + s.pc }; u.s.labelObj.labelUsed = true; } delete s.pc; s.k = kind; s.label = inner ? null : u.s.labelObj.label; return; } return; }
        if (s.k === 'loop') { const tail = new Set(); for (let k = s.body.length - 1; k >= 0 && s.body[k].k === 'label'; k--) tail.add(s.body[k].pc); loops(s.body, up.concat({ s, tail, after: fol, loop: true }), tail); }
        else if (s.k === 'switch') s.cases.forEach((c, k) => loops(c.body, up.concat({ s, tail: new Set(), after: fol }), k === s.cases.length - 1 ? fol : new Set()));
        else for (const q of listsOf(s)) loops(q, up, s.k === 'try' && s.fin ? new Set() : fol);
      });
      loops(stmts, [], new Set());
      // a short ending that several places jump to: write it out at each of them
      // an ending may only be copied to a place with the same handlers around it, unless it cannot throw
      const guards = new Map(), guardOf = (s, g) => { if (s.k !== 'try') return g; if (!guards.has(s)) guards.set(s, guards.size + 1); return g + '/' + guards.get(s); };
      const calm = t => t.every(q => { let ok = q.k !== 'throw'; for (const e of exprsOf(q)) walkExpr(e, x => { if (!/^(lit|this|local|stk|bin|cond|and|or|not|neg|inst|tern)$/.test(x.k) || (x.k === 'bin' && /[/%]/.test(x.op))) ok = false; }); return ok; });
      const tailAt = new Map(); const tails = new Map(); (function scan(l, g, shut) { l.forEach((s, i) => { if (s.k === 'label' && !shut) { const t = []; for (let j = i + 1; j < l.length && t.length < 3; j++) { if (l[j].k === 'label') continue; t.push(l[j]); if (/^(ret|throw)$/.test(l[j].k)) { tails.set(s.pc, t); tailAt.set(s.pc, calm(t) ? null : g); break; } if (!/^(expr|assign)$/.test(l[j].k)) break; } } for (const q of listsOf(s)) scan(q, q === s.body ? guardOf(s, g) : g, shut || !!s.fin || !!s.res || s.k === 'sync'); }); })(stmts, '', false);
      const copyE = e => { if (!e || typeof e !== 'object' || !e.k) return e; const o = Object.create(Object.prototype, Object.getOwnPropertyDescriptors(e)); for (const k of ['a', 'b', 'c', 'obj', 'v', 'target', 'i2', 'size', 'e']) if (o[k] && typeof o[k] === 'object' && o[k].k) o[k] = copyE(o[k]); for (const k of ['args', 'init', 'dims', 'parts']) if (Array.isArray(o[k])) o[k] = o[k].map(copyE); return o; };
      const copyS = s => { const o = Object.assign({}, s); for (const k of ['e', 'v', 'target']) if (o[k]) o[k] = copyE(o[k]); return o; };
      const fill = (l, shut, g) => { const o = []; for (const s of l) { if (!shut && s.k === 'goto' && tails.has(s.pc) && (tailAt.get(s.pc) == null || tailAt.get(s.pc) === g)) { o.push(...tails.get(s.pc).map(copyS)); continue; } const sh = shut || !!s.fin || !!s.res || s.k === 'sync'; /* closing code runs before the jump arrives */ for (const k of ['then', 'els', 'body', 'fin']) if (s[k]) s[k] = fill(s[k], sh, k === 'body' ? guardOf(s, g) : g); if (s.cases) s.cases.forEach(c => c.body = fill(c.body, sh, g)); if (s.catches) s.catches.forEach(c => c.body = fill(c.body, sh, g)); o.push(s); } return o; };
      stmts = fill(stmts, false, '');
      // any other jump forward and out: label: { ... break label; ... }
      const wrap = l => {
        for (let j = 0; j < l.length; j++) {
          if (l[j].k !== 'label') continue; const pc = l[j].pc, i = l.findIndex((q, k) => k < j && has([q], pc)); if (i < 0) continue;
          const inside = new Set(l.slice(i, j).filter(q => q.k === 'label').map(q => q.pc)); let clash = false; if (inside.size) l.forEach((q, k) => { if (k < i || k > j) inside.forEach(n => { if (has([q], n)) clash = true; }); }); if (clash) continue;
          const body = l.slice(i, j); eachStmt(body, q => { if (q.k === 'goto' && q.pc === pc) { delete q.pc; q.k = 'break'; q.label = 'block' + pc; } }); l.splice(i, j - i, { k: 'block', body, name: 'block' + pc }); j = i + 1;
        }
        for (const s of l) for (const q of listsOf(s)) wrap(q);
      };
      wrap(stmts);
    }
    /** Decide which int variables are really boolean or char. */
    function typeInts() {
      const got = new Map(), put = a => { if (a && a.k === 'assign' && a.target.web && !a.caught) { if (!got.has(a.target.web)) got.set(a.target.web, []); got.get(a.target.web).push(a.v); } }; eachStmt(stmts, s => { put(s); put(s.forInit); });
      for (const [w, v] of got) { if (w.int) w.vals = v; else if (!w.name && v.every(x => x.jt)) { const t = new Set(v.map(x => x.jt).filter(x => x !== 'null')); if (t.size) w.types = t; } }
      const ints = new Set(), bad = new Set(), see = new Set(); const ok01 = v => v.k === 'lit' && (v.v === 0 || v.v === 1 || typeof v.v === 'boolean');
      const zish = (v, d) => v.jt === 'Z' || isBoolish(v) || ok01(v) || (v.k === 'tern' && zish(v.a, d) && zish(v.b, d)) || (v.web && v.web.int && d < 6 && !v.web.arith && v.web.vals.length > 0 && v.web.vals.every(q => zish(q, d + 1)) && v.web.vals.some(q => !ok01(q)));
      const touch = e => { if (e && e.web && e.web.int) { ints.add(e.web); return e.web; } return null; };
      const use = (e, ctx) => { // ctx: the type the surrounding code expects
        if (!e || typeof e !== 'object' || !e.k) return; const w = touch(e); if (w) { if (ctx !== 'Z') bad.add(w); else see.add(w); return; }
        if (e.k === 'cond' && (e.op === '==' || e.op === '!=') && (ok01(e.b) || ok01(e.a) || (e.a.web && e.b.web))) { use(e.a, 'Z'); use(e.b, 'Z'); return; }
        if (e.k === 'and' || e.k === 'or') { use(e.a, 'Z'); use(e.b, 'Z'); return; } if (e.k === 'not') { use(e.a, 'Z'); return; } if (e.k === 'tern') { use(e.c, 'Z'); use(e.a, ctx); use(e.b, ctx); return; }
        if (e.k === 'bin' && /^[&|^]$/.test(e.op) && e.jt === 'Z') { use(e.a, 'Z'); use(e.b, 'Z'); return; }
        const pd2 = (e.k === 'call' || e.k === 'new' || e.k === 'ctorcall') && e.desc ? parseMethodDesc(e.desc).args : null;
        for (const key of ['a', 'b', 'c', 'obj', 'v', 'target', 'i2', 'size', 'e']) if (e[key] && typeof e[key] === 'object' && e[key].k) use(e[key], null);
        for (const key of ['args', 'init', 'dims', 'parts']) if (Array.isArray(e[key])) e[key].forEach((q, i) => use(q, key === 'args' && pd2 && pd2.length === e.args.length ? pd2[i] : key === 'init' && e.et ? e.et : null));
      };
      const assignTo = (t, v) => { if (t.web && t.web.int) { touch(t); use(v, 'Z'); } else { if (t.k !== 'local' && t.k !== 'stk') use(t, null); use(v, t.jt); } };
      eachStmt(stmts, s => { if (s.k === 'assign') assignTo(s.target, s.v); else if (s.k === 'ret') use(s.e, pd.ret); else if (s.k === 'switch') use(s.e, 'I'); else { if (s.e) use(s.e, null); if (s.c && s.c.k) use(s.c, 'Z'); } if (s.forInit) { assignTo(s.forInit.target, s.forInit.v); if (s.forUpd.k === 'expr') use(s.forUpd.e, null); else assignTo(s.forUpd.target, s.forUpd.v); } });
      let any = false;
      for (const w of ints) {
        if (w.arith || !w.vals.length) continue; const all = w.vals;
        if (all.every(v => v.jt === 'C' || (v.k === 'lit' && v.v >= 32 && v.v < 65536)) && all.some(v => v.jt === 'C')) { w.kind = 'C'; any = true; }
        else if (all.every(v => v.jt === 'B')) w.kind = 'B'; else if (all.every(v => v.jt === 'S')) w.kind = 'S';
        else if (all.every(v => zish(v, 0)) && (all.some(v => !ok01(v)) ? true : see.has(w)) && !bad.has(w)) { w.kind = 'Z'; any = true; }
      }
      for (let ch = true; ch;) { ch = false; for (const w of ints) if (w.kind === 'Z' && w.vals.some(v => v.web && v.web.int && v.web.kind !== 'Z')) { w.kind = null; ch = true; } } // a boolean never takes its value from an int
      const set = x => { if (x.web && x.web.kind) x.jt = x.web.kind; };
      const fit = x => {
        set(x); if (x.k !== 'cond' || !x.a || !x.b) return null; let { a, b } = x; if (a.jt === 'C' && b.k === 'lit' && b.jt !== 'C') x.b = coerce(b, 'C'); if (b.jt === 'C' && a.k === 'lit') x.a = coerce(a, 'C');
        if (a.k === 'lit' && b.jt === 'Z') [a, b] = [b, a]; if (a.jt === 'Z' && b.k === 'lit' && (x.op === '==' || x.op === '!=')) { const t = b.v === 1 || b.v === true; return (x.op === '==') === t ? a : neg(a); } return null;
      };
      eachStmt(stmts, s => { if (s.target) set(s.target); if (s.forInit) set(s.forInit.target); if (s.forUpd && s.forUpd.target) set(s.forUpd.target); }); mapStmts(stmts, fit);
      eachStmt(stmts, s => { for (const q of [s, s.forInit]) if (q && q.k === 'assign' && q.target.web && q.target.web.kind) q.v = coerce(q.v, q.target.web.kind); });
      // the JVM has no boolean: say so explicitly where one is used as a number, or the other way round
      const num = e => !e || e.jt !== 'Z' && !isBoolish(e) ? e : e.k === 'lit' ? lit(e.v ? 1 : 0, 'I') : { k: 'tern', c: e, a: lit(1, 'I'), b: lit(0, 'I'), jt: 'I' };
      const boo = e => !e || e.jt !== 'I' && e.jt !== 'B' ? e : e.k === 'lit' ? (e.v === 0 || e.v === 1 ? lit(!!e.v, 'Z') : e) : e.k === 'tern' ? { k: 'tern', c: e.c, a: boo(e.a), b: boo(e.b), jt: 'Z' } : { k: 'cond', op: '!=', a: e, b: lit(0, 'I'), jt: 'Z' };
      const as = (e, t) => t === 'Z' ? boo(e) : t && /^[IJBSC]$/.test(t) ? num(e) : e, z = e => e.jt === 'Z' || isBoolish(e), one = e => e.k === 'lit' && (e.v === 0 || e.v === 1);
      mapStmts(stmts, x => {
        if (x.k === 'bin') {
          if (/^[&|^]$/.test(x.op) && (z(x.a) || z(x.b))) { if ((z(x.a) || one(x.a)) && (z(x.b) || one(x.b))) { x.a = boo(x.a); x.b = boo(x.b); x.jt = 'Z'; } else { x.a = num(x.a); x.b = num(x.b); } } else if (!/^[&|^]$/.test(x.op)) { x.a = num(x.a); x.b = num(x.b); }
        } else if (x.k === 'cond') {
          if (x.op === '==' || x.op === '!=') { if (z(x.a) !== z(x.b)) { if (z(x.a) && one(x.b)) return (x.op === '!=') === !x.b.v ? x.a : neg(x.a); if (z(x.b) && one(x.a)) return (x.op === '!=') === !x.a.v ? x.b : neg(x.b); if (/^[IJBSC]$/.test((z(x.a) ? x.b : x.a).jt || '')) { x.a = num(x.a); x.b = num(x.b); } } } else { x.a = num(x.a); x.b = num(x.b); }
        } else if (x.k === 'aget') x.i2 = num(x.i2); else if (x.k === 'neg') x.a = num(x.a); else if (x.k === 'cast' && /^[IJFDBSC]$/.test(x.t)) x.a = num(x.a); else if (x.k === 'newarr') { x.dims = x.dims.map(num); if (x.init) x.init = x.init.map(q => as(q, x.et)); }
        else if (x.k === 'tern') { x.c = boo(x.c); if (z(x.a) !== z(x.b) && (x.a.jt === 'I' || x.b.jt === 'I' || x.a.jt === 'Z' || x.b.jt === 'Z')) { if ((z(x.a) || one(x.a)) && (z(x.b) || one(x.b))) { const t = makeTern(x.c, x.a, x.b); if (t.k === 'tern') { t.a = boo(t.a); t.b = boo(t.b); t.jt = 'Z'; } return t; } x.a = num(x.a); x.b = num(x.b); x.jt = 'I'; } }
        else if ((x.k === 'call' || x.k === 'new' || x.k === 'ctorcall') && x.desc) { const ds = parseMethodDesc(x.desc).args, off = ds.length - x.args.length; x.args = x.args.map((q, i) => as(q, ds[i + off])); }
        return null;
      });
      eachStmt(stmts, s => { for (const q of [s, s.forInit, s.forUpd]) if (q && q.k === 'assign') q.v = as(q.v, q.target.jt); if (s.k === 'ret') s.e = as(s.e, pd.ret); if (s.k === 'switch') s.e = num(s.e); if ((s.k === 'if' || s.k === 'loop') && s.c) s.c = boo(s.c); });
    }
    /** Labels that the end of case k runs into. */
    function into(cases, k, fol) { const t = new Set(); for (let i = k + 1; i < cases.length; i++) { for (const q of cases[i].body) { if (q.k !== 'label') return t; t.add(q.pc); } } fol.forEach(q => t.add(q)); return t; }
    /** Jumps to the place control would reach anyway, and jumps that are really a break. */
    function tailGotos(l, next, brk) {
      let out = l;
      for (let i = l.length - 1; i >= 0; i--) {
        const s = l[i]; let j = i + 1; const fol = new Set(); while (j < l.length && (l[j].k === 'label' || l[j].k === 'comment')) { if (l[j].k === 'label') fol.add(l[j].pc); j++; } if (j >= l.length) next.forEach(q => fol.add(q));
        if (s.k === 'goto') { if (fol.has(s.pc)) { out = out.slice(0, i).concat(out.slice(i + 1)); continue; } if (brk && brk.has(s.pc)) l[i] = out[i] = { k: 'break' }; continue; }
        if (s.k === 'if') { s.then = tailGotos(s.then, fol, brk); if (s.els) { s.els = tailGotos(s.els, fol, brk); if (!s.els.length) s.els = null; } if (!s.then.length && s.els) { s.c = neg(s.c); s.then = s.els; s.els = null; } }
        else if (s.k === 'try') { s.body = tailGotos(s.body, fol, brk); s.catches.forEach(c => c.body = tailGotos(c.body, fol, brk)); }
        else if (s.k === 'block' || s.k === 'sync') s.body = tailGotos(s.body, fol, brk);
        else if (s.k === 'loop') s.body = tailGotos(s.body, new Set(), fol);
        else if (s.k === 'switch') s.cases.forEach((c, k) => c.body = tailGotos(c.body, into(s.cases, k, fol), fol));
      }
      return out;
    }
    /** try/finally and try-with-resources, undoing the copies the compiler makes of the closing code. */
    function catches(l) {
      for (const s of l) for (const k of ['then', 'els', 'body']) if (s[k]) s[k] = catches(s[k]);
      for (const s of l) { if (s.cases) s.cases.forEach(c => c.body = catches(c.body)); if (s.catches) s.catches.forEach(c => c.body = catches(c.body)); }
      for (let i = 0; i < l.length; i++) {
        const t = l[i]; if (t.k !== 'try' || !t.catches.length) continue;
        const open = t.catches.filter(c => !ending(c.body)); // code after the try that only this handler can reach
        if (open.length === 1 && ending(t.body) && i + 1 < l.length && !l.slice(i + 1).some(q => q.k === 'label') && mentions(l.slice(i + 1), open[0].v)) { open[0].body.push(...l.slice(i + 1)); l = l.slice(0, i + 1); }
        const c = t.catches[t.catches.length - 1], th = c.body[c.body.length - 1]; if (!th || th.k !== 'throw' || !th.e || th.e.name !== c.v) continue; const F = c.body.slice(0, -1);
        const any = c.types.every(q => q === null), rs = l[i - 1];
        if (t.catches.length === 1 && !t.fin && rs && rs.k === 'assign' && rs.target.k === 'local' && F.length === 1) { // resource = ...; try { ... } catch (Throwable t) { close, addSuppressed; throw t; }
          const g = F[0].k === 'if' && !F[0].els && F[0].then.length === 1 ? F[0].then[0] : F[0], nm = rs.target.name; const isClose = q => q && q.k === 'expr' && q.e.k === 'call' && q.e.name === 'close' && q.e.desc === '()V' && q.e.obj && q.e.obj.name === nm;
          if (g.k === 'try' && g.body.length === 1 && isClose(g.body[0]) && g.catches.length === 1 && g.catches[0].body.length === 1 && g.catches[0].body[0].k === 'expr' && g.catches[0].body[0].e.name === 'addSuppressed') {
            const shut = q => isClose(q) || (q.k === 'if' && !q.els && q.then.length === 1 && isClose(q.then[0])), b = unfinally(t.body, 1, q => shut(q[0]), true, F);
            if (b) { t.body = b; t.res = rs; t.catches = []; l = l.slice(0, i - 1).concat(l.slice(i)); i--; continue; }
          }
        }
        if (!any || !F.length || mentions(F, c.v)) continue; const key = text(F), same = q => text(q) === key; let ok = true;
        const b = unfinally(t.body, F.length, same, true, F); if (!b) continue; const cs = []; for (const q of t.catches.slice(0, -1)) { const d = unfinally(q.body, F.length, same, true, F); if (!d) { ok = false; break; } cs.push(d); } if (!ok) continue;
        const kept = t.catches.slice(0, -1); cs.forEach((d, k) => kept[k].body = d);
        if (t.fin) { t.body = [{ k: 'try', body: b, catches: kept, fin: F }]; t.catches = []; continue; } // an outer finally was recovered earlier: this one goes inside it
        t.body = catches(b); t.catches = kept; t.fin = F; // with the outer copies gone, an inner finally may show
        const en = l[i - 1]; // monitorenter; try { ... } finally { monitorexit }
        if (!t.catches.length && F.length === 1 && F[0].k === 'expr' && F[0].e.mon === 'exit' && en && en.k === 'expr' && en.e.mon === 'enter') {
          let on = en.e.a, from = i - 1; const pv = l[i - 2]; if (pv && pv.k === 'assign' && pv.target.k === 'local' && on.k === 'local' && pv.target.name === on.name && !mentions(t.body, on.name) && !mentions(l.slice(i + 1), on.name)) { on = pv.v; from--; }
          l = l.slice(0, from).concat([{ k: 'sync', e: on, body: t.body }], l.slice(i + 1)); i = from; continue;
        }
        if (!t.catches.length && t.body.length === 1 && t.body[0].k === 'try' && !t.body[0].fin) { const q = t.body[0]; t.body = q.body; t.catches = q.catches; t.res = q.res; if (t.catches.length) i--; }
      }
      for (const t of l) if (t.k === 'try' && !t.res && !t.fin && t.catches.length && t.body.length === 1 && t.body[0].k === 'try' && t.body[0].res && !t.body[0].catches.length) { t.res = t.body[0].res; t.body = t.body[0].body; }
      return l;
    }
    function mentions(l, n) { let hit = false; eachStmt(l, s => { for (const e of exprsOf(s)) walkExpr(e, x => { if (x.name === n && (x.k === 'local' || x.k === 'stk')) hit = true; }); if (s.target && s.target.name === n) hit = true; }); return hit; }
    function text(l) { return l.map(s => { let t = s.k + (s.label || '') + (s.pc || ''); if (s.target) t += printExpr(s.target, P) + '='; for (const e of exprsOf(s)) if (e) t += '(' + printExpr(e, P) + ')'; if (s.cases) t += JSON.stringify(s.cases.map(c => [c.keys, c.def])); return t + listsOf(s).map(q => '{' + text(q) + '}').join('') + (s.fin ? 'F' + text(s.fin) : ''); }).join(';'); }
    /** Remove the copy of the closing code in front of every way out. Null when one of them has no copy. */
    function unfinally(l, n, same, fall, F) {
      const set = new Set(); eachStmt(F || [], s => { const t = s.target; if (t && t.name) set.add(t.name); for (const e of exprsOf(s)) walkExpr(e, x => { if ((x.k === 'postinc' || x.k === 'compound') && x.target && x.target.name) set.add(x.target.name); }); });
      const steady = e => { let ok = true; walkExpr(e, x => { if (!/^(lit|this|cls|local|stk|bin|cond|and|or|not|neg|cast|inst|tern)$/.test(x.k) || (x.name && set.has(x.name)) || (x.k === 'bin' && /[/%]/.test(x.op))) ok = false; }); return ok; }; // the value is the same before and after the closing code
      const within = new Set(); eachStmt(l, s => { if (s.k === 'block' && s.name) within.add(s.name); if (s.labelObj) within.add(s.labelObj.label); }); // labels that do not leave the try
      const go = (l, fall, inner) => {
        const out = l.slice(); const cut = i => { if (i >= n && same(out.slice(i - n, i))) { out.splice(i - n, n); return true; } return false; };
        let k = out.length - 1; if (fall && !ending(out)) { // falls out of the try at the end
          if (cut(out.length)) k = out.length - 1; else { const s = out[out.length - 1]; if (!s || !(s.k === 'try' || (s.k === 'if' && s.els) || s.k === 'block')) return null; if (s.k === 'if') { const a = go(s.then, true, inner), b = go(s.els, true, inner); if (!a || !b) return null; out[out.length - 1] = Object.assign({}, s, { then: a, els: b.length ? b : null }); } else if (s.k === 'block') { const a = go(s.body, true, inner); if (!a) return null; out[out.length - 1] = Object.assign({}, s, { body: a }); } else { const a = go(s.body, true, inner), cs = s.catches.map(c => go(c.body, true, inner)); if (!a || cs.some(q => !q)) return null; out[out.length - 1] = Object.assign({}, s, { body: a, catches: s.catches.map((c, q) => Object.assign({}, c, { body: cs[q] })) }); } k = out.length - 2; }
        }
        for (; k >= 0; k--) {
          const s = out[k];
          if (s.k === 'ret' || s.k === 'goto' || ((s.k === 'break' || s.k === 'continue') && (s.label ? !within.has(s.label) : s.k === 'break' ? !inner : inner < 2))) { if (s.k === 'ret' && s.e && !steady(s.e)) return null; if (!cut(k)) return null; k -= n; const a = out[k - 1]; if (s.k === 'ret' && s.e && s.e.web && a && a.k === 'assign' && a.target.web === s.e.web) { out.splice(k - 1, 2, { k: 'ret', e: a.v }); k--; } continue; }
          const sub = {}; for (const key of ['then', 'els', 'body']) if (s[key]) { sub[key] = go(s[key], false, s.k === 'loop' ? 2 : inner); if (!sub[key]) return null; }
          if (s.cases) { sub.cases = s.cases.map(c => { const b = go(c.body, false, Math.max(inner, 1)); return b && Object.assign({}, c, { body: b }); }); if (sub.cases.some(c => !c)) return null; } if (s.catches) { sub.catches = s.catches.map(c => { const b = go(c.body, false, inner); return b && Object.assign({}, c, { body: b }); }); if (sub.catches.some(c => !c)) return null; }
          if (Object.keys(sub).length) out[k] = Object.assign({}, s, sub);
        }
        return out;
      };
      return go(l, fall, 0);
    }
    /** Flattened code repeats the step of a counted loop in front of every jump back: i++; continue;  ->  for (...; i++) { ... continue; } */
    function counted(l) {
      const step = q => { const e = q && q.k === 'expr' && q.e; if (!e || e.target && e.target.k !== 'local') return null; return e.k === 'postinc' ? e.target.name + '+' + e.delta : e.k === 'compound' && e.v && e.v.k === 'lit' ? e.target.name + e.op + e.v.v : null; };
      for (let i = 0; i < l.length; i++) {
        const s = l[i]; for (const q of listsOf(s)) counted(q); if (s.fin) counted(s.fin);
        if (s.k !== 'loop' || s.dowhile || s.forInit || s.each) continue;
        const own = s.labelObj && s.labelObj.label, mine = (q, deep) => q && q.k === 'continue' && (q.label ? q.label === own : !deep);
        const f = s.body[0]; if (!s.c && f && f.k === 'if' && !f.els && f.then.length === 1 && f.then[0].k === 'break' && !f.then[0].label) { s.c = neg(f.c); s.body.shift(); }
        const prev = l[i - 1], t = prev && prev.k === 'assign' && prev.target.k === 'local' && prev.target.web ? prev.target : null;
        if (t && s.c) { let reads = false; walkExpr(s.c, x => { if (x.k === 'local' && x.name === t.name) reads = true; });
          const at = []; let sig = null, ok = reads, upd = null;
          const look = (b, deep, fin) => { b.forEach((q, j) => { if (mine(q, deep)) { const g = step(b[j - 1]); if (!g || fin || (sig !== null && g !== sig)) ok = false; else { sig = g; at.push([b, b[j - 1]]); upd = b[j - 1]; } } for (const c of listsOf(q)) look(c, deep || q.k === 'loop', fin || !!q.fin || q.k === 'sync'); if (q.fin) look(q.fin, deep, true); }); };
          look(s.body, false, false);
          if (ok && at.length) {
            const z = s.body[s.body.length - 1]; let tail = true;
            if (!mine(z, false)) { if (step(z) === sig) at.push([s.body, z]); else if (!endsAbruptly(z)) tail = false; }
            if (tail && sig.startsWith(t.name) && !/[\w$]/.test(sig[t.name.length])) { for (const [b, q] of at) { const j = b.indexOf(q); if (j >= 0) b.splice(j, 1); } s.forInit = prev; s.forUpd = upd; l.splice(i - 1, 1); i--; }
          } }
        const idle = b => { const z = b[b.length - 1]; if (!z) return; if (mine(z, false)) { b.pop(); idle(b); } else if (z.k === 'if') { idle(z.then); if (z.els) { idle(z.els); if (!z.els.length) z.els = null; } if (!z.then.length) { if (z.els) { z.c = neg(z.c); z.then = z.els; z.els = null; } else if (isPure(z.c)) { b.pop(); idle(b); } } } else if (z.k === 'try' && !z.fin && z.body.length > 1) { idle(z.body); z.catches.forEach(c => idle(c.body)); } };
        idle(s.body);
      }
    }
    /** T tmp = f(); ...; T x = tmp;  ->  T x = f(); ...   when tmp has no other use and x is not touched in between. */
    function settleTemps(top) {
      const uses = new Map(), count = e => walkExpr(e, x => { if (x.synthTmp) uses.set(x.name, (uses.get(x.name) || 0) + 1); }); eachStmt(top, s => { exprsOf(s).forEach(count); });
      const touches = (s, name) => { let hit = false; const at = e => walkExpr(e, x => { if (x.k === 'local' && x.name === name) hit = true; }); eachStmt([s], q => { exprsOf(q).forEach(at); if (q.target) at(q.target); if (q.catches && q.catches.some(c => c.v === name)) hit = true; }); return hit; };
      const go = l => { for (const s of l) { for (const q of listsOf(s)) go(q); if (s.fin) go(s.fin); }
        for (let i = 0; i < l.length; i++) { const a = l[i]; if (a.k !== 'assign' || !a.target.synthTmp || uses.get(a.target.name) !== 1) continue;
          for (let j = i + 1; j < l.length; j++) { const b = l[j]; if (b.k === 'assign' && b.target.k === 'local' && !b.target.synthTmp && b.v.k === 'local' && b.v.synthTmp && b.v.name === a.target.name) { if (!l.slice(i, j).some(s => touches(s, b.target.name))) { b.v = a.v; l[i] = b; l.splice(j, 1); } break; } if (b.k === 'label' || touches(b, a.target.name)) break; } } };
      go(top);
    }
    /** for-each loops and switches on strings. */
    function sugar(l, n) {
      for (const s of l) { for (const k of ['then', 'els', 'body', 'fin']) if (s[k]) s[k] = sugar(s[k], n); if (s.cases) s.cases.forEach(c => c.body = sugar(c.body, n)); if (s.catches) s.catches.forEach(c => c.body = sugar(c.body, n)); }
      const cnt = t => t && t.web ? n.get(t.web) || 0 : -1, is = (e, t) => e && e.k === 'local' && t.web && e.web === t.web;
      for (let i = 0; i < l.length; i++) {
        const s = l[i], a = l[i - 1], b = l[i - 2];
        if (s.k === 'loop' && s.forInit && !s.each && a && b && a.k === 'assign' && b.k === 'assign' && a.v.k === 'alen' && is(a.v.a, b.target) && s.body.length) { // T[] arr = x; int len = arr.length; for (int i = 0; i < len; i++) { T v = arr[i];
          const iv = s.forInit.target, f = s.body[0];
          if (s.forInit.v.k === 'lit' && s.forInit.v.v === 0 && s.c.k === 'cond' && s.c.op === '<' && is(s.c.a, iv) && is(s.c.b, a.target) && f.k === 'assign' && f.target.k === 'local' && f.v.k === 'aget' && is(f.v.a, b.target) && is(f.v.i2, iv) && cnt(a.target) === 2 && cnt(b.target) === 3 && cnt(iv) === 4) {
            l.splice(i - 2, 3, { k: 'loop', body: s.body.slice(1), labelObj: s.labelObj, each: f, c: null, src: b.v }); i -= 2; continue;
          }
        }
        if (s.k === 'loop' && !s.forInit && !s.dowhile && a && a.k === 'assign' && a.v.k === 'call' && a.v.name === 'iterator' && a.v.desc === '()Ljava/util/Iterator;' && a.v.obj && s.c && s.c.k === 'call' && s.c.name === 'hasNext' && is(s.c.obj, a.target) && s.body.length && cnt(a.target) === 3) {
          const f = s.body[0]; let v = f.k === 'assign' && f.target.k === 'local' ? f.v : null; if (v && v.k === 'call' && /^(int|long|double|float|boolean|byte|char|short)Value$/.test(v.name) && v.obj) v = v.obj; if (v && v.k === 'cast') v = v.a;
          if (v && v.k === 'call' && v.name === 'next' && is(v.obj, a.target)) { l.splice(i - 1, 2, { k: 'loop', body: s.body.slice(1), labelObj: s.labelObj, each: f, c: null, src: a.v.obj }); i--; continue; }
        }
        if (s.k === 'switch' && i >= 3 && l[i - 1].k === 'switch' && a.e.k === 'call' && a.e.name === 'hashCode' && b.k === 'assign' && b.v.k === 'lit' && b.v.v === -1 && is(s.e, b.target)) {
          const sv = a.e.obj, d = l[i - 3]; if (!sv || d.k !== 'assign' || !is(sv, d.target)) continue; const keys = new Map(); let good = true, eq = 0;
          const strOf = c => c.k === 'call' && c.name === 'equals' && is(c.obj, d.target) && c.args[0].k === 'lit' ? c.args[0].v : null;
          const scan = (q, cur) => { for (const x of q) { if (x.k === 'if') { const p0 = strOf(x.c), n0 = x.c.k === 'not' ? strOf(x.c.a) : null; if (p0 !== null) { eq++; scan(x.then, p0); if (x.els) scan(x.els, null); } else if (n0 !== null) { eq++; scan(x.then, null); if (x.els) scan(x.els, n0); else cur = n0; } else good = false; } else if (x.k === 'assign' && is(x.target, b.target) && x.v.k === 'lit' && cur !== null) { keys.set(x.v.v, (keys.get(x.v.v) || []).concat(cur)); } else if (x.k !== 'break') good = false; } };
          a.cases.forEach(c => scan(c.body, null)); if (!good || cnt(d.target) !== 2 + eq || !s.cases.every(c => c.keys.every(k => keys.has(k)))) continue;
          s.e = d.v; s.cases.forEach(c => c.keys = [].concat(...c.keys.map(k => keys.get(k)))); l.splice(i - 3, 3); i -= 3;
        }
      }
      return l;
    }

    /* ---- declarations ---- */
    function exprsOf(s) { // expressions evaluated by the statement itself, in order; the plain target of an assignment is not a read
      switch (s.k) {
        case 'assign': return s.target.k === 'local' || s.target.k === 'stk' ? [s.v] : [s.target, s.v];
        case 'expr': case 'ret': case 'throw': case 'switch': case 'sync': return [s.e];
        case 'if': return [s.c];
        case 'try': return s.res ? [s.res.v] : [];
        case 'loop': return s.each ? [s.src] : [s.forInit && s.forInit.v, s.c, ...(s.forUpd ? s.forUpd.k === 'expr' ? [s.forUpd.e] : [s.forUpd.v, s.forUpd.target] : [])];
        default: return [];
      }
    }
    function listsOf(s) {
      const l = []; for (const k of ['then', 'els', 'body']) if (s[k]) l.push(s[k]); if (s.cases) s.cases.forEach(c => l.push(c.body)); if (s.catches) s.catches.forEach(c => l.push(c.body)); if (s.fin) l.push(s.fin); return l;
    }
    /** Put every local variable's declaration in the innermost block that covers all its uses. */
    function placeDecls(list, known) {
      const info = new Map(); // statement -> {own: names in its own expressions, all: names anywhere inside}
      const study = s => {
        let i = info.get(s); if (i) return i; i = { own: new Set(), all: new Set(), def: null }; info.set(s, i);
        for (const e of exprsOf(s)) walkExpr(e, x => { if (x.k === 'local' || x.k === 'stk') i.own.add(x.name); });
        if (s.k === 'assign' && (s.target.k === 'local' || s.target.k === 'stk')) i.def = s.target.name; if (s.forInit) i.def = s.forInit.target.name; if (s.each) i.def = s.each.target.name;
        i.own.forEach(n => i.all.add(n)); if (i.def) i.all.add(i.def);
        for (const l of listsOf(s)) for (const q of l) for (const n of study(q).all) i.all.add(n);
        if (s.res) { s.res.dcl = true; i.all.delete(s.res.target.name); }
        if (s.catches) for (const c of s.catches) { const inCatch = new Set(); for (const q of c.body) for (const n of study(q).all) inCatch.add(n); if (inCatch.has(c.v)) { let other = false; for (const l of listsOf(s)) if (l !== c.body) for (const q of l) if (study(q).all.has(c.v)) other = true; if (!other) i.all.delete(c.v); } }
        return i;
      };
      const ends = l => { const x = l[l.length - 1]; return !!x && (/^(ret|throw|break|continue|goto)$/.test(x.k) || (x.k === 'if' && x.els && ends(x.then) && ends(x.els)) || (x.k === 'block' && ends(x.body))); };
      // what a statement does with n first: 'read' (may need an earlier value), 'def' (always assigns), 'maybe', or null
      const stat = (s, n) => {
        const i = study(s); if (!i.all.has(n)) return null;
        if (s.k === 'assign') return i.own.has(n) ? 'read' : 'def';
        if (s.k === 'loop') { if ((s.forInit || s.each) && i.def === n) return 'def'; if (!s.dowhile && i.own.has(n)) return 'read'; const b = statList(s.body, n); return b === 'read' || (s.dowhile && i.own.has(n) && b !== 'def') ? 'read' : b === 'def' && s.dowhile ? 'def' : 'maybe'; }
        if (i.own.has(n)) return 'read';
        if (s.k === 'if') { const a = statList(s.then, n), b = statList(s.els || [], n); if (a === 'read' || b === 'read') return 'read'; return (a === 'def' || ends(s.then)) && (b === 'def' || (s.els && ends(s.els))) ? 'def' : 'maybe'; }
        if (s.k === 'block') return statList(s.body, n);
        for (const l of listsOf(s)) if (statList(l, n) === 'read') return 'read'; return 'maybe';
      };
      const statList = (l, n) => { let seen = null; for (const s of l) { const t = stat(s, n); if (t === 'read') return 'read'; if (t === 'def') return 'def'; if (t) seen = t; } return seen; };
      const firstAssign = (l, n) => { for (const s of l) { if (s.k === 'assign' && s.target.name === n && (s.target.k === 'local' || s.target.k === 'stk')) return s; if (s.forInit && s.forInit.target.name === n) return s.forInit; if (s.each && s.each.target.name === n) return s.each; for (const q of listsOf(s)) { const f = firstAssign(q, n); if (f) return f; } } return null; };
      const place = (l, done) => {
        const order = [], at = new Map(); l.forEach((s, k) => { for (const n of study(s).all) if (!done.has(n)) { if (!at.has(n)) { at.set(n, []); order.push(n); } at.get(n).push(k); } });
        const before = new Map(), inner = new Map(), since = new Map();
        for (const n of order) {
          const ks = at.get(n); const groups = []; let live = false;
          for (let q = ks.length - 1; q >= 0; q--) { const st = stat(l[ks[q]], n); if (live) groups[0].unshift(ks[q]); else groups.unshift([ks[q]]); live = st === 'read' || (live && st !== 'def'); }
          let here = false;
          for (const g of groups) {
            if (here !== false) break; const s0 = l[g[0]], i0 = study(s0); // once declared at this level it stays declared
            if (g.length === 1 && s0.k === 'loop' && (s0.forInit || s0.each) && i0.def === n) { (s0.forInit || s0.each).dcl = true; if (!inner.has(g[0])) inner.set(g[0], new Set()); inner.get(g[0]).add(n); continue; }
            if (s0.k === 'assign' && i0.def === n && !i0.own.has(n)) { s0.dcl = true; here = g[0]; continue; }
            const holders = s0.k === 'switch' ? s0.cases.filter(c => c.body.some(q => study(q).all.has(n))).length : 0;
            if (g.length === 1 && !i0.own.has(n) && listsOf(s0).length && holders < 2 && stat(s0, n) !== 'read') continue; // lives entirely inside
            const f = firstAssign(g.map(k => l[k]), n); if (f) { if (!before.has(g[0])) before.set(g[0], []); before.get(g[0]).push({ k: 'decl', target: f.target, v: f.v }); } here = g[0];
          }
          if (here !== false) since.set(n, here);
        }
        l.forEach((s, k) => { const base = new Set(done); for (const [n, at0] of since) if (at0 <= k) base.add(n); if (inner.has(k)) for (const n of inner.get(k)) base.add(n); if (s.catches) { place(s.body, s.res ? new Set([...base, s.res.target.name]) : new Set(base)); if (s.fin) place(s.fin, new Set(base)); for (const c of s.catches) { const d = new Set(base); d.add(c.v); place(c.body, d); } } else for (const q of listsOf(s)) place(q, new Set(base)); });
        for (const k of [...before.keys()].sort((a, b) => b - a)) l.splice(k, 0, ...before.get(k));
      };
      place(list, known);
    }

    /* ---- simplification ---- */
    function simplifyList(list) {
      const r = [];
      for (let i = 0; i < list.length; i++) {
        let s = list[i];
        if (s.k === 'if') { s.then = simplifyList(s.then); if (s.els) s.els = simplifyList(s.els); }
        if (s.k === 'loop' || s.k === 'block') s.body = simplifyList(s.body);
        if (s.k === 'switch') s.cases.forEach(c => c.body = simplifyList(c.body));
        if (s.k === 'try') { s.body = simplifyList(s.body); s.catches.forEach(c => c.body = simplifyList(c.body)); }
        // if (c) { X = a } else { X = b }  ->  X = c ? a : b
        if (s.k === 'if' && s.els) {
          // hoist identical leading synthetic assignments
          while (s.then.length > 1 && s.els.length > 1 && s.then[0].k === 'assign' && s.els[0].k === 'assign' && s.then[0].synth && sameRef(s.then[0].target, s.els[0].target) && sameExpr(s.then[0].v, s.els[0].v)) {
            r.push(s.then[0]); s.then = s.then.slice(1); s.els = s.els.slice(1);
          }
          const a = s.then, b2 = s.els;
          if (a.length === 1 && b2.length === 1 && a[0].k === 'assign' && b2[0].k === 'assign' && a[0].target.k === 'stk' && sameRef(a[0].target, b2[0].target)) {
            r.push({ k: 'assign', target: a[0].target, v: makeTern(s.c, a[0].v, b2[0].v), synth: true }); continue;
          }
          if (a.length === 1 && b2.length === 1 && a[0].k === 'ret' && b2[0].k === 'ret' && a[0].e && b2[0].e && isBoolLit(a[0].e) && isBoolLit(b2[0].e)) {
            r.push({ k: 'ret', e: makeTern(s.c, a[0].e, b2[0].e) }); continue;
          }
          // multiple synthetic assigns to same targets in both branches
          if (a.length > 1 && a.length === b2.length && a.every((x, k) => x.k === 'assign' && x.target.k === 'stk' && b2[k].k === 'assign' && sameRef(x.target, b2[k].target))) {
            a.forEach((x, k) => r.push({ k: 'assign', target: x.target, v: sameExpr(x.v, b2[k].v) ? x.v : makeTern(s.c, x.v, b2[k].v), synth: true })); continue;
          }
        }
        // if with empty then and else
        if (s.k === 'if' && !s.then.length && s.els && s.els.length) { s = { k: 'if', c: neg(s.c), then: s.els, els: null }; }
        // collapse "if (a) { if (b) {X} }" -> if (a && b) {X}
        if (s.k === 'if' && !s.els && s.then.length === 1 && s.then[0].k === 'if' && !s.then[0].els) { s = { k: 'if', c: { k: 'and', a: s.c, b: s.then[0].c, jt: 'Z' }, then: s.then[0].then, els: null }; }
        // javac emits Objects.requireNonNull(recv) before bound method references
        if (s.k === 'expr' && s.e.k === 'call' && s.e.owner === 'java/util/Objects' && s.e.name === 'requireNonNull' && s.e.args.length === 1 && isPure(s.e.args[0]) && list[i + 1]) {
          let uses = false; const tgt = s.e.args[0];
          const nx = list[i + 1];
          [nx.e, nx.v, nx.c].forEach(e => walkExpr(e, x => { if (x.k === 'lambda' && x.args.some(a => sameExpr(a, tgt))) uses = true; }));
          if (uses) continue;
        }
        // for-loop recovery
        if (s.k === 'loop' && !s.dowhile && s.c && s.forInit === undefined && r.length) {
          const prev = r[r.length - 1]; const lastB = s.body[s.body.length - 1];
          if (prev.k === 'assign' && prev.target.k === 'local' && lastB && isIncOf(lastB, prev.target) && refsLocal(s.c, prev.target.i) && countContinues(s.body, 0, s.labelObj && s.labelObj.label) === 0) {
            r.pop();
            s.forInit = prev; s.body.pop(); s.forUpd = lastB;
          }
        }
        r.push(s);
      }
      return r;
    }
    function isBoolLit(e) { return e.k === 'lit' && (typeof e.v === 'boolean' || e.v === 0 || e.v === 1) && (e.jt === 'Z' || e.jt === 'I'); }
    function isIncOf(s, t) {
      if (s.k === 'expr' && (s.e.k === 'postinc' || s.e.k === 'compound') && s.e.target.k === 'local' && s.e.target.i === t.i) return true;
      if (s.k === 'assign' && s.target.k === 'local' && s.target.i === t.i && s.v.k === 'bin' && s.v.a.k === 'local' && s.v.a.i === t.i) return true;
      return false;
    }
    function makeTern(c, a, b2) {
      const bv = x => x.k === 'lit' && (x.v === 1 || x.v === true) ? true : x.k === 'lit' && (x.v === 0 || x.v === false) ? false : null;
      const av = bv(a), bb = bv(b2);
      if (av === true && bb === false) return c;
      if (av === false && bb === true) return neg(c);
      if (bb === false && isBoolish(a)) return { k: 'and', a: c, b: a, jt: 'Z' };
      if (av === true && isBoolish(b2)) return { k: 'or', a: c, b: b2, jt: 'Z' };
      if (av === false && isBoolish(b2)) return { k: 'and', a: neg(c), b: b2, jt: 'Z' };
      if (bb === true && isBoolish(a)) return { k: 'or', a: neg(c), b: a, jt: 'Z' };
      return { k: 'tern', c, a, b: b2, jt: a.jt && b2.jt && /^[L[]/.test(a.jt) && /^[L[]/.test(b2.jt) ? commonType(a.jt, b2.jt, env.opts.supersOf) : a.jt !== 'null' ? a.jt : b2.jt };
    }
    function inlineSynthetic(list) {
      // count reads/writes of stk vars over the whole method
      const reads = new Map(), writes = new Map();
      (function count(l) {
        for (const s of l) {
          const ex = [];
          if (s.k === 'assign') { if (s.target.k === 'stk' || s.target.synthTmp) { const n = s.target.name; writes.set(n, (writes.get(n) || 0) + 1); } else ex.push(s.target); ex.push(s.v); }
          else if (s.k === 'expr' || s.k === 'ret' || s.k === 'throw') ex.push(s.e);
          if (s.k === 'if' || s.k === 'loop') ex.push(s.c); if (s.forInit) ex.push(s.forInit.v, s.forUpd.k === 'expr' ? s.forUpd.e : s.forUpd.v);
          if (s.k === 'switch') ex.push(s.e);
          for (const e of ex) walkExpr(e, x => { if (x.k === 'stk' || x.synthTmp) reads.set(x.name, (reads.get(x.name) || 0) + 1); });
          for (const key of ['then', 'els', 'body']) if (s[key]) count(s[key]);
          if (s.cases) s.cases.forEach(c => count(c.body));
          if (s.catches) s.catches.forEach(c => count(c.body));
        }
      })(list);
      function inl(l) {
        for (let i = 0; i < l.length; i++) {
          const s = l[i];
          for (const key of ['then', 'els', 'body']) if (s[key]) s[key] = inl(s[key]);
          if (s.cases) s.cases.forEach(c => c.body = inl(c.body));
          if (s.catches) s.catches.forEach(c => c.body = inl(c.body));
        }
        let changed = true;
        while (changed) {
          changed = false;
          for (let i = 0; i < l.length - 1; i++) {
            const s = l[i];
            if (s.k !== 'assign' || !(s.target.k === 'stk' || s.target.synthTmp)) continue;
            const n = s.target.name;
            if (writes.get(n) !== 1 || reads.get(n) !== 1) continue;
            let at = i + 1; while (at < l.length - 1 && l[at].k === 'assign' && (l[at].target.k === 'stk' || l[at].target.synthTmp) && !usesName(l[at].v, n) && commute(s.v, l[at].v)) at++;
            const nx = l[at];
            let done = false;
            const rep = e => mapExpr(e, x => { if (!done && (x.k === 'stk' || x.synthTmp) && x.name === n) { done = true; return s.v; } return null; });
            if (nx.k === 'assign') { if (!(nx.target.k === 'stk' || nx.target.synthTmp)) nx.target = rep(nx.target); nx.v = rep(nx.v); }
            else if (nx.k === 'expr' || nx.k === 'ret' || nx.k === 'throw') nx.e = rep(nx.e);
            else if (nx.k === 'loop' && nx.forInit) nx.forInit.v = rep(nx.forInit.v); else if (nx.k === 'if' || nx.k === 'loop' && !nx.dowhile && isPure(s.v)) nx.c = rep(nx.c);
            else if (nx.k === 'switch') nx.e = rep(nx.e);
            if (done) { l.splice(i, 1); changed = true; break; }
          }
        }
        return l;
      }
      return inl(list);
    }
  }

  function usesName(e, n) { let f = false; walkExpr(e, x => { if (x.name === n && (x.k === 'stk' || x.synthTmp)) f = true; }); return f; }
  /** Can the two be evaluated in either order? */
  function commute(a, b) {
    const still = e => { let ok = isPure(e) || e.k === 'tern'; walkExpr(e, x => { if (!/^(lit|this|cls|local|stk|caught|bin|cond|and|or|not|neg|cast|inst|tern)$/.test(x.k) || (x.k === 'bin' && /[/%]/.test(x.op))) ok = false; }); return ok; };
    const moves = e => { let f = false; walkExpr(e, x => { if (x.k === 'postinc' || x.k === 'compound' || x.k === 'assign') f = true; }); return f; };
    if (moves(a) || moves(b)) return false; return still(a) || still(b) || (isPure(a) && isPure(b));
  }
  function sameRef(a, b) {
    if (!a || !b || a.k !== b.k) return false;
    if (a.k === 'stk') return a.name === b.name;
    if (a.k === 'local') return a.i === b.i && a.name === b.name;
    if (a.k === 'field') return a.owner === b.owner && a.name === b.name && (a.obj ? b.obj && sameExpr(a.obj, b.obj) : !b.obj);
    if (a.k === 'this') return true;
    if (a.k === 'aget') return sameExpr(a.a, b.a) && sameExpr(a.i2, b.i2);
    return false;
  }
  function sameExpr(a, b) {
    if (a === b) return true;
    if (!a || !b || a.k !== b.k) return false;
    if (a.k === 'lit') return a.v === b.v;
    if (a.k === 'stk' || a.k === 'local' || a.k === 'field' || a.k === 'this' || a.k === 'aget') return sameRef(a, b);
    return false;
  }

  /* ---------------- expression printer ---------------- */
  function strLit(s) {
    let o = '"';
    for (const ch of s) {
      const c = ch.codePointAt(0);
      if (ch === '"') o += '\\"'; else if (ch === '\\') o += '\\\\'; else if (ch === '\n') o += '\\n'; else if (ch === '\r') o += '\\r'; else if (ch === '\t') o += '\\t';
      else if (c < 32 || c === 127 || (c >= 0x200b && c <= 0x200f) || (c >= 0x202a && c <= 0x202e) || c === 0xfeff) o += '\\u' + c.toString(16).padStart(4, '0');
      else o += ch;
    }
    return o + '"';
  }
  function charLit(v) {
    const m = { 39: "\\'", 92: '\\\\', 10: '\\n', 13: '\\r', 9: '\\t', 0: '\\0' };
    if (m[v]) return "'" + m[v] + "'";
    if (v < 32 || v > 126) return "'\\u" + v.toString(16).padStart(4, '0') + "'";
    return "'" + String.fromCharCode(v) + "'";
  }
  function numLit(v, jt) {
    if (jt === 'J') { const s = String(v); return s + 'L'; }
    if (jt === 'F' || jt === 'D') {
      if (Number.isNaN(v)) return jt === 'F' ? 'Float.NaN' : 'Double.NaN';
      if (v === Infinity) return jt === 'F' ? 'Float.POSITIVE_INFINITY' : 'Double.POSITIVE_INFINITY';
      if (v === -Infinity) return jt === 'F' ? 'Float.NEGATIVE_INFINITY' : 'Double.NEGATIVE_INFINITY';
      let s = jt === 'F' ? String(Math.fround(v) === v ? +v.toPrecision(8) : v) : String(v);
      if (!/[.eE]/.test(s)) s += '.0';
      return s + (jt === 'F' ? 'F' : '');
    }
    if (jt === 'Z') return v ? 'true' : 'false';
    if (v === 2147483647) return 'Integer.MAX_VALUE';
    if (v === -2147483648) return 'Integer.MIN_VALUE';
    return String(v);
  }
  function printExpr(e, P, minPrec, asStmt) {
    const s = pe(e, P);
    return s.s;
    function wrap(r, prec) { return prec < (minPrec || 0) ? '(' + r + ')' : r; }
  }
  /** Arguments as text; int constants going to byte/short/char parameters get the cast javac wants. */
  function argsText(args, desc, P, skip) {
    let ds = null; if (desc) try { ds = parseMethodDesc(desc).args; } catch (x) { ds = null; }
    // a trailing null for a parameter typed as an anonymous class only selects a synthetic access constructor
    if (ds && ds.length === args.length && /\$\d+;$/.test(ds[ds.length - 1]) && args.length && args[args.length - 1] && args[args.length - 1].k === 'lit' && args[args.length - 1].v === null) args = args.slice(0, -1);
    return args.slice(skip || 0).map((a, i) => {
      const d = ds && ds[i + (skip || 0)];
      if (d && a && a.k === 'lit' && typeof a.v === 'number' && a.jt !== d) {
        if (d === 'C' && a.v >= 0 && a.v <= 0xffff) return charLit(a.v);
        if (d === 'B' && a.v >= -128 && a.v <= 127) return '(byte) ' + (a.v < 0 ? '(' + a.v + ')' : a.v);
        if (d === 'S' && a.v >= -32768 && a.v <= 32767) return '(short) ' + (a.v < 0 ? '(' + a.v + ')' : a.v);
      }
      return pe(a, P).s;
    }).join(', ');
  }
  function pe(e, P) {
    const sub = (x, prec) => { const r = pe(x, P); return r.p < prec ? '(' + r.s + ')' : r.s; };
    const R = (s, p) => ({ s, p });
    if (!e) return R('/* null expr */', 15);
    switch (e.k) {
      case 'lit': {
        if (e.v === null) return R('null', 15);
        if (typeof e.v === 'string') return R(strLit(e.v), 15);
        if (typeof e.v === 'boolean') return R(e.v ? 'true' : 'false', 15);
        if (typeof e.v === 'bigint') return R(e.v + 'L', e.v < 0n ? 13 : 15);
        if (e.jt === 'C') return R(charLit(e.v), 15);
        const t = numLit(e.v, e.jt); return R(t, t.startsWith('-') ? 13 : 15);
      }
      case 'cls': return R(typeName(e.name[0] === '[' ? e.name : 'L' + e.name + ';', P.simple) + '.class', 15);
      case 'this': return R('this', 15);
      case 'local': case 'stk': return R(e.name, 15);
      case 'caught': return R('/* caught */ ex', 15);
      case 'raw': return R(e.s, 15);
      case 'field': {
        if (P.subst && e.obj && e.obj.k === 'this' && e.owner === P.thisName && P.subst.has(e.name)) return R(P.subst.get(e.name), 14);
        if (P.up && P.subst && e.obj && e.obj.k === 'field' && e.obj.obj && e.obj.obj.k === 'this' && P.subst.get(e.obj.name) === '\u0002' && P.up.has(e.name)) return R(P.up.get(e.name), 14); // captured two levels up
        const n = P.mapField ? P.mapField(e.owner, e.name, e.desc) : e.name;
        if (e.obj) return R(sub(e.obj, 14) + '.' + n, 14);
        return R((e.owner === P.thisName ? P.simple(e.owner) : P.simple(e.owner)) + '.' + n, 14);
      }
      case 'call': {
        const n = P.mapMethod ? P.mapMethod(e.owner, e.name, e.desc) : e.name;
        const args = argsText(e.args, e.desc, P);
        if (e.static || !e.obj) return R(P.simple(e.owner) + '.' + n + '(' + args + ')', 14);
        if (e.special === 'super') return R('super.' + n + '(' + args + ')', 14);
        return R(sub(e.obj, 14) + '.' + n + '(' + args + ')', 14);
      }
      case 'ctorcall': if (e.args.length && e.args[0].k === 'local' && P.outerOf && P.outerOf(e.owner) && /\.this$/.test(e.args[0].name)) return R(e.kind + '(' + argsText(e.args, e.desc, P, 1) + ')', 14); return R(e.kind + '(' + argsText(e.args, e.desc, P) + ')', 14);
      case 'new': {
        const args = argsText(e.args, e.desc, P);
        const n = P.simple(e.cls);
        const anon = /\$\d+$/.test(e.cls), inl = P.anonBody && !/^java/.test(e.cls) ? P.anonBody(e, P) : null;
        if (inl) return R('new ' + inl.type + '(' + inl.args.join(', ') + ') {' + (inl.lines.length ? '\n' + inl.lines.join('\n') + '\n' : '') + '}', 14);
        if (P.outerOf && e.args.length && P.outerOf(e.cls)) { const o = e.args[0], rest = e.args.slice(1).map(a => pe(a, P).s).join(', '), own = P.outerOf(e.cls) === P.thisName && o.k === 'this'; const ot = own ? '' : sub(o, 14); return R(own || ot === P.simple(P.outerOf(e.cls)) + '.this' ? 'new ' + n + '(' + rest + ')' : ot + '.new ' + n.slice(n.lastIndexOf('.') + 1) + '(' + rest + ')', 14); }
        return R('new ' + n + '(' + args + ')' + (anon ? ' /* anonymous class */' : ''), 14);
      }
      case 'uninit': return R('new ' + P.simple(e.cls) + '(/* uninitialized */)', 14);
      case 'newarr': {
        if (e.init && e.init.length === e.size && e.dims.length === 1 && e.size > 0) return R('new ' + typeName(e.et, P.simple) + '[]{' + e.init.map(x => pe(x, P).s).join(', ') + '}', 14);
        if (e.init && e.init.length && e.init.length < e.size) return R('new ' + typeName(e.et, P.simple) + '[' + e.size + '] /* partially initialised: {' + e.init.map(x => pe(x, P).s).join(', ') + '} */', 14);
        let base = typeName(e.et, P.simple); let extra = '';
        if (e.total) { let b = e.jt; for (let k = 0; k < e.total; k++) b = b.slice(1); base = typeName(b, P.simple); extra = '[]'.repeat(e.total - e.dims.length); const q = base.match(/(\[\])+$/); if (q) { extra += q[0]; base = base.slice(0, -q[0].length); } }
        else { const m = base.match(/(\[\])+$/); if (m) { extra = m[0]; base = base.slice(0, -m[0].length); } }
        return R('new ' + base + e.dims.map(d => '[' + pe(d, P).s + ']').join('') + extra, 14);
      }
      case 'aget': return R(sub(e.a, 14) + '[' + pe(e.i2, P).s + ']', 14);
      case 'alen': return R(sub(e.a, 14) + '.length', 14);
      case 'bin': {
        const p = PREC[e.op];
        return R(sub(e.a, p) + ' ' + e.op + ' ' + sub(e.b, p + 1), p);
      }
      case 'neg': return R('-' + sub(e.a, 13), 13);
      case 'not': {
        if (e.a.k === 'inst' || e.a.k === 'bin' || e.a.k === 'cond') return R('!(' + pe(e.a, P).s + ')', 13);
        return R('!' + sub(e.a, 13), 13);
      }
      case 'cmp': return R('Long.compare(' + pe(e.a, P).s + ', ' + pe(e.b, P).s + ')', 14);
      case 'cond': {
        const p = PREC[e.op];
        let b = e.b;
        if (e.a.jt === 'C' && b.k === 'lit' && typeof b.v === 'number' && b.jt !== 'C' && b.v > 0) b = lit(b.v, 'C');
        if (e.a.jt === 'Z' && b.k === 'lit' && typeof b.v === 'number') b = lit(!!b.v, 'Z');
        return R(sub(e.a, p) + ' ' + e.op + ' ' + sub(b, p + 1), p);
      }
      case 'and': return R(sub(e.a, 4) + ' && ' + sub(e.b, 4), 4);
      case 'or': return R(sub(e.a, 3) + ' || ' + sub(e.b, 3), 3);
      case 'tern': return R(sub(e.c, 3) + ' ? ' + sub(e.a, 3) + ' : ' + sub(e.b, 2), 2);
      case 'cast': return R('(' + typeName(e.t, P.simple) + ') ' + sub(e.a, 13), 13);
      case 'inst': return R(sub(e.a, 9) + ' instanceof ' + typeName(e.t, P.simple), 9);
      case 'postinc': {
        const t = pe(e.target, P).s;
        if (e.delta === 1) return R(t + '++', 14);
        if (e.delta === -1) return R(t + '--', 14);
        return R(t + (e.delta < 0 ? ' -= ' + (-e.delta) : ' += ' + e.delta), 1);
      }
      case 'compound': return R(pe(e.target, P).s + ' ' + e.op + '= ' + pe(e.v, P).s, 1);
      case 'concat': {
        const str = x => x && (x.jt === STR || x.k === 'concat'), vo = x => x.k === 'call' && x.static && x.owner === 'java/lang/String' && x.name === 'valueOf' && x.desc === '(Ljava/lang/Object;)Ljava/lang/String;'; const ps = e.parts.slice();
        for (let i = 0; i < ps.length; i++) if (vo(ps[i]) && (i ? true : ps.length > 1 && str(ps[1]) && !vo(ps[1]))) ps[i] = ps[i].args[0]; // one neighbour has to stay a String
        return R(ps.map((x, i) => sub(x, i === 0 ? 11 : 12)).join(' + '), 11);
      }
      case 'lambda': {
        const im = e.impl;
        if (!im) return R('/* lambda */', 15);
        const sd = parseMethodDesc(e.samDesc);
        const iname = P.mapMethod ? P.mapMethod(im.owner, im.name, im.desc) : im.name;
        if (!im.name.startsWith('lambda$') && e.args.length <= 1) {
          if (im.name === '<init>') return R(P.simple(im.owner) + '::new', 14);
          if (e.args.length === 1) return R(sub(e.args[0], 14) + '::' + iname, 14);
          return R(P.simple(im.owner) + '::' + iname, 14);
        }
        const ps = sd.args.map((_, i) => 'p' + i);
        const recv = e.kind !== 6 ? 1 : 0, caps = e.args.slice(recv);
        if ((!recv || (e.args[0] && e.args[0].k === 'this')) && caps.every(a => a.k === 'local') && P.lambdaBody && im.owner === P.thisName) {
          const lb = P.lambdaBody(im.name, im.desc, caps.map(a => a.name), P.outer);
          if (lb) {
            const hd = lb.params.length === 1 ? lb.params[0] : '(' + lb.params.join(', ') + ')';
            const body = lb.lines.filter(l => l.trim() !== '');
            if (body.length === 0) return R(hd + ' -> {}', 1);
            if (body.length === 1 && /^return .*;$/.test(body[0].trim()) && !body[0].includes('//')) return R(hd + ' -> ' + body[0].trim().slice(7, -1), 1);
            if (body.length === 1 && body[0].trim().endsWith(';') && !/^(return|throw)\b/.test(body[0].trim()) && !body[0].includes('//')) return R(hd + ' -> ' + body[0].trim().slice(0, -1), 1);
            return R(hd + ' -> {\n' + body.map(l => '    ' + l).join('\n') + '\n}', 1);
          }
        }
        const head = ps.length === 1 ? ps[0] : '(' + ps.join(', ') + ')';
        const callArgs = e.args.map(a => pe(a, P).s).concat(ps);
        const isStaticImpl = e.kind === 6;
        const target = isStaticImpl ? P.simple(im.owner) + '.' + iname : (e.args.length ? callArgs.shift() : 'this') + '.' + iname;
        return R(head + ' -> ' + target + '(' + callArgs.join(', ') + ')', 1);
      }
      case 'indy': return R('/* invokedynamic ' + e.bsm + ' */ ' + e.name + '(' + e.args.map(a => pe(a, P).s).join(', ') + ')', 14);
      case 'assign': return R(pe(e.target, P).s + ' = ' + pe(e.v, P).s, 1);
      default: return R('/* ' + e.k + ' */', 15);
    }
  }

  /* ---------------- bytecode listing (javap -c style) ---------------- */
  function cpRefStr(cp, i) {
    const c = cp[i]; if (!c) return '#' + i;
    switch (c.tag) {
      case 8: return '"' + (c.v.length > 120 ? c.v.slice(0, 120) + '…' : c.v).replace(/\n/g, '\\n') + '"';
      case 3: case 4: case 5: case 6: return String(c.v);
      case 7: return 'class ' + c.name;
      case 9: case 10: case 11: return c.owner + '.' + c.name + ':' + c.desc;
      case 18: return '#' + c.bsm + ':' + c.name + c.desc;
      case 16: return 'MethodType ' + c.desc;
      case 15: return 'MethodHandle ' + (c.ref ? c.ref.owner + '.' + c.ref.name : '');
      default: return '#' + i;
    }
  }
  function bytecodeLines(cf, m) {
    if (!m.code) return [];
    const out = [];
    const ins = disassemble(m.code.code);
    for (const x of ins) {
      let s = String(x.pc).padStart(5) + ': ' + x.name;
      if (x.idx !== undefined && x.op !== 0x84 && !(x.op >= 0x1a && x.op <= 0x2d) && !(x.op >= 0x3b && x.op <= 0x4e)) s += ' ' + x.idx;
      if (x.op === 0x84) s += ' ' + x.idx + ', ' + x.inc;
      if (x.val !== undefined) s += ' ' + x.val;
      if (x.cpi !== undefined) s += ' #' + x.cpi + '  // ' + cpRefStr(cf.cp, x.cpi);
      if (x.target !== undefined) s += ' ' + x.target;
      if (x.atype) s += ' ' + typeName(x.atype);
      if (x.cases) { s += ' { ' + x.cases.map(c => c.key + ': ' + c.target).join(', ') + ', default: ' + x.def + ' }'; }
      if (x.invalid) s += '   // INVALID';
      out.push(s);
    }
    if (m.code.exc.length) { out.push('Exception table:'); for (const e of m.code.exc) out.push('   ' + e.start + ' -> ' + e.end + ' handler ' + e.handler + ' ' + (e.type || 'any')); }
    return out;
  }
  function bytecodeText(cf) {
    const out = [];
    out.push('// class version ' + cf.major + '.' + cf.minor + ' (Java ' + root.UClass.javaVersion(cf.major) + ')');
    out.push('// access flags 0x' + cf.access.toString(16));
    out.push((root.UClass.accessString(cf.access, 'class') + ' class ' + cf.name).trim() + (cf.superName ? ' extends ' + cf.superName : '') + (cf.interfaces.length ? ' implements ' + cf.interfaces.join(', ') : ''));
    if (cf.attrs.SourceFile) out.push('// source: ' + cf.attrs.SourceFile);
    out.push('');
    for (const f of cf.fields) out.push('  ' + (root.UClass.accessString(f.access, 'field') + ' ' + f.desc + ' ' + f.name).trim() + ';');
    if (cf.fields.length) out.push('');
    for (const m of cf.methods) {
      out.push('  ' + (root.UClass.accessString(m.access, 'method') + ' ' + m.name + m.desc).trim());
      if (m.code) { out.push('    // maxStack=' + m.code.maxStack + ' maxLocals=' + m.code.maxLocals + ' length=' + m.code.code.length); bytecodeLines(cf, m).forEach(l => out.push('    ' + l)); }
      out.push('');
    }
    return out.join('\n');
  }
  function constantPoolText(cf) {
    const out = [];
    for (let i = 1; i < cf.cp.length; i++) {
      const c = cf.cp[i]; if (!c) continue;
      const tag = (root.UClass.CP_TAGS[c.tag] || '?').padEnd(18);
      let v = '';
      switch (c.tag) {
        case 1: v = JSON.stringify(c.v.length > 200 ? c.v.slice(0, 200) + '…' : c.v); break;
        case 3: case 4: case 5: case 6: v = String(c.v); break;
        default: v = cpRefStr(cf.cp, i);
      }
      out.push(('#' + i).padStart(6) + ' = ' + tag + ' ' + v);
    }
    return out.join('\n');
  }

  root.UDecompiler = { nestParent, decompileClass, bytecodeText, constantPoolText, sigParser };
})(typeof self !== 'undefined' ? self : this);
