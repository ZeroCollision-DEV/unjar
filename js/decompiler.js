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

  /* ---------------- Main ---------------- */
  function decompileClass(cf, opts) {
    opts = opts || {};
    const names = opts.names || {};
    const mapCls = n => (names.cls ? names.cls(n) : n) || n;
    const mapField = (o, n, d) => (names.field ? names.field(o, n, d) : n) || n;
    const mapMethod = (o, n, d) => (names.method ? names.method(o, n, d) : n) || n;
    const imports = new Set();
    const thisName = mapCls(cf.name);
    const thisPkg = thisName.includes('/') ? thisName.slice(0, thisName.lastIndexOf('/')) : '';
    const decrypted = [];
    const simple = internal => {
      const n = mapCls(internal);
      const pkg = n.includes('/') ? n.slice(0, n.lastIndexOf('/')) : '';
      let s = n.slice(n.lastIndexOf('/') + 1);
      if (pkg && pkg !== thisPkg && pkg !== 'java/lang') imports.add(n.replace(/\//g, '.').replace(/\$/g, '.'));
      // inner classes: Outer$Inner -> Outer.Inner (if not anonymous)
      s = s.replace(/\$(?=[A-Za-z_])/g, '.');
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
    let kind = isAnno ? '@interface' : isIface ? 'interface' : isEnum ? 'enum' : rec ? 'record' : 'class';
    let mods = root.UClass.accessString(cf.access & ~(ACC.SYNCHRONIZED) & ~(isIface ? ACC.ABSTRACT : 0) & ~(isEnum || rec ? ACC.FINAL : 0), 'class');
    if (cf.access & ACC.SYNTHETIC) mods = (mods + ' /* synthetic */').trim();
    const shortName = thisName.slice(thisName.lastIndexOf('/') + 1);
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
    if (rec) head += '(' + rec.map(c => tn(c.desc) + ' ' + c.name).join(', ') + ')';
    if (sup && !isIface) head += ' extends ' + sup;
    if (ifs.length) head += (isIface ? ' extends ' : ' implements ') + ifs.join(', ');

    const body = [];
    let ind = 1;
    const B = (s, i) => body.push('    '.repeat(i == null ? ind : i) + s);

    // enum constants
    if (isEnum) {
      const consts = cf.fields.filter(f => f.access & ACC.ENUM).map(f => mapField(cf.name, f.name, f.desc));
      if (consts.length) { B(consts.join(',\n    ') + ';'); B(''); }
    }

    // fields
    const fieldDescs = {};
    for (const f of cf.fields) {
      fieldDescs[f.name] = f.desc;
      if (isEnum && (f.access & ACC.ENUM)) continue;
      if (rec && !(f.access & ACC.STATIC)) continue;
      const fm = annotationLines(f.attrs, simple);
      fm.forEach(a => B(a));
      let t = tn(f.desc);
      if (f.attrs.Signature && typeof f.attrs.Signature === 'string') { try { t = sigParser(f.attrs.Signature, simple).field(); } catch (e) {} }
      const m = root.UClass.accessString(f.access, 'field');
      let line = (m ? m + ' ' : '') + t + ' ' + mapField(cf.name, f.name, f.desc);
      if (f.attrs.ConstantValue) { const c = cf.cp[f.attrs.ConstantValue]; if (c) line += ' = ' + printExpr(coerce(lit(c.tag === 8 ? c.v : c.v, c.tag === 8 ? STR : c.tag === 5 ? 'J' : c.tag === 4 ? 'F' : c.tag === 6 ? 'D' : 'I'), f.desc), { simple, mapField, mapMethod, thisName: cf.name }); }
      if (f.access & ACC.SYNTHETIC) line += ' /* synthetic */';
      memberLines.push({ line: body.length, kind: 'field', name: f.name, desc: f.desc });
      B(line + ';');
    }
    if (cf.fields.length) B('');

    // lambda bodies (inlined at their use sites)
    const lambdaCache = new Map(); const inlinedLambdas = new Set();
    const lambdaBody = (name, desc) => {
      const key = name + desc;
      if (lambdaCache.has(key)) { const v = lambdaCache.get(key); if (v) inlinedLambdas.add(key); return v; }
      lambdaCache.set(key, null);
      const lm = cf.methods.find(x => x.name === name && x.desc === desc);
      if (!lm || !lm.code || !(lm.access & ACC.SYNTHETIC)) return null;
      const lpd = parseMethodDesc(lm.desc); const lvt = lm.code.attrs.LocalVariableTable || [];
      let sl = lm.access & ACC.STATIC ? 0 : 1; const used = new Set(); const params = [];
      lpd.args.forEach(d => { const e = lvt.find(v => v.index === sl && v.start === 0); let n = e && validIdent(e.name) ? e.name : guessName(d, sl, simple); while (used.has(n)) n += '_'; used.add(n); params.push(n); sl += cat(d); });
      try {
        const r = decompileMethod(cf, lm, params, { simple, mapCls, mapField, mapMethod, opts, fieldDescs, decrypted, thisName: cf.name, lambdaBody });
        const v = { params, lines: r.lines };
        lambdaCache.set(key, v); inlinedLambdas.add(key); return v;
      } catch (e) { return null; }
    };
    if (opts.inlineLambdas !== false) {
      // decompile users first so we know which lambdas got inlined
      for (const m of cf.methods) if (!m.name.startsWith('lambda$') && m.code) { try { decompileMethod(cf, m, parseMethodDesc(m.desc).args.map((d, i) => 'p' + i), { simple: () => '', mapCls, mapField, mapMethod, opts: Object.assign({}, opts, { resolveCall: null, resolveStatic: null }), fieldDescs, decrypted: [], thisName: cf.name, lambdaBody }); } catch (e) {} }
    }
    // methods
    const stats = { methods: 0, failed: 0, gotos: 0, lambdas: 0 };
    for (const m of cf.methods) {
      if (inlinedLambdas.has(m.name + m.desc) && opts.inlineLambdas !== false) { stats.lambdas++; continue; }
      if (isEnum && (m.name === 'values' || m.name === 'valueOf' || m.name === '$values') && (m.access & ACC.STATIC) && !opts.showSynthetic) { /* keep: still useful for analysis */ }
      stats.methods++;
      const ml = body.length;
      memberLines.push({ line: ml, kind: 'method', name: m.name, desc: m.desc });
      annotationLines(m.attrs, simple).forEach(a => B(a));
      let header;
      const pd = parseMethodDesc(m.desc);
      const isStatic = !!(m.access & ACC.STATIC);
      let gsig = null;
      if (m.attrs.Signature && typeof m.attrs.Signature === 'string') { try { gsig = sigParser(m.attrs.Signature, simple).method(); if (gsig.params.length !== pd.args.length) gsig = null; } catch (e) { gsig = null; } }
      const lvt = (m.code && m.code.attrs.LocalVariableTable) || [];
      const paramNames = [];
      let slot = isStatic ? 0 : 1;
      const used = new Set();
      pd.args.forEach((d, i) => {
        const e = lvt.find(v => v.index === slot && v.start === 0);
        let n = e && validIdent(e.name) ? e.name : guessName(d, slot, simple);
        while (used.has(n)) n += '_';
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
      }).join(', ');
      const thr = m.attrs.Exceptions && m.attrs.Exceptions.length ? ' throws ' + m.attrs.Exceptions.map(simple).join(', ') : '';
      if (m.name === '<clinit>') header = 'static';
      else if (m.name === '<init>') header = (mmods ? mmods + ' ' : '') + (gsig && gsig.tp ? gsig.tp + ' ' : '') + shortName.slice(shortName.lastIndexOf('$') + 1) + '(' + params + ')' + thr;
      else header = (mmods ? mmods + ' ' : '') + (gsig && gsig.tp ? gsig.tp + ' ' : '') + (gsig ? gsig.ret : tn(pd.ret)) + ' ' + mapMethod(cf.name, m.name, m.desc) + '(' + params + ')' + thr;
      if (!m.code) {
        let tail = ';';
        if (m.attrs.AnnotationDefault) tail = ' default ' + fmtElement(m.attrs.AnnotationDefault, simple) + ';';
        B(header + tail); B(''); continue;
      }
      B(header + ' {');
      let lines2;
      try {
        const r = decompileMethod(cf, m, paramNames, { simple, mapCls, mapField, mapMethod, opts, fieldDescs, decrypted, thisName: cf.name, lambdaBody: opts.inlineLambdas !== false ? lambdaBody : null });
        lines2 = r.lines; if (r.gotos) stats.gotos += r.gotos;
      } catch (e) {
        stats.failed++;
        lines2 = ['// Decompilation failed: ' + e.message, '// Bytecode:'].concat(bytecodeLines(cf, m).map(l => '//   ' + l));
      }
      for (const l of lines2) B('    ' + l);
      B('}'); B('');
    }
    while (body.length && body[body.length - 1] === '') body.pop();

    const res = [];
    if (pkg) res.push('package ' + pkg.replace(/\//g, '.') + ';', '');
    const imps = Array.from(imports).filter(i => i.replace(/\.[^.]*$/, '') !== pkg.replace(/\//g, '.')).sort();
    if (imps.length) { imps.forEach(i => res.push('import ' + i + ';')); res.push(''); }
    annLines.forEach(a => res.push(a));
    const headerLine = res.length;
    res.push(head + ' {');
    const offset = res.length;
    for (const l of body) res.push(l);
    res.push('}');
    return { text: res.join('\n'), members: memberLines.map(x => Object.assign(x, { line: x.line + offset })), headerLine, decrypted, stats };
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
        let n = t.slice(1, -1); n = n.slice(n.lastIndexOf('/') + 1); n = n.slice(n.lastIndexOf('$') + 1);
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
    let exc = code.exc.filter(e => idxOf.has(e.start) && idxOf.has(e.handler) && (e.end === codeLen || idxOf.has(e.end)) && !(e.handler >= e.start && e.handler < e.end) && e.start < e.end);
    // merge split ranges of the same handler/type
    exc.sort((a, b) => a.start - b.start || b.end - a.end);
    const merged = [];
    for (const e of exc) {
      const prev = merged.find(p => p.handler === e.handler && p.type === e.type && e.start >= p.start && e.start <= p.end + 24 && !(p.handler >= p.end && p.handler <= e.start));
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
    const declared = new Set();
    const localNames = new Map(); // key slot|kind -> name
    const usedNames = new Set(paramNames);
    if (!isStatic) usedNames.add('this');
    const paramSlots = new Map();
    { let s = isStatic ? 0 : 1; pd.args.forEach((d, i) => { paramSlots.set(s, { name: paramNames[i], desc: d }); declared.add(paramNames[i]); s += cat(d); }); }
    function lvtEntry(slot, pc) {
      for (const v of lvt) if (v.index === slot && pc >= v.start && pc <= v.start + v.len) return v;
      return null;
    }
    function localRef(slot, pc, jtHint) {
      if (!isStatic && slot === 0) return { k: 'this', jt: 'L' + env.thisName + ';' };
      const ps = paramSlots.get(slot);
      const v = lvtEntry(slot, pc);
      if (v && validIdent(v.name)) {
        const gt = lvtt.find(t => t.index === slot && t.start === v.start);
        return { k: 'local', i: slot, name: v.name, jt: v.desc, gdesc: gt ? gt.desc : null };
      }
      if (ps && (!jtHint || kindOf(ps.desc) === kindOf(jtHint))) return { k: 'local', i: slot, name: ps.name, jt: ps.desc };
      const kind = kindOf(jtHint || OBJ);
      if (kind === 'a' && !jtHint && lastRef.has(slot)) { const lr = lastRef.get(slot); return { k: 'local', i: slot, name: lr.name, jt: lr.jt }; }
      const key = slot + '|' + (kind === 'a' ? (jtHint || OBJ) : kind);
      let n = localNames.get(key);
      if (!n) {
        n = guessName(jtHint && jtHint !== OBJ ? jtHint : (kind === 'a' ? OBJ : kind.toUpperCase()), slot, env.simple);
        if (kind === 'a' && (!jtHint || jtHint === OBJ)) n = 'var' + slot;
        while (usedNames.has(n)) n += '_';
        usedNames.add(n); localNames.set(key, n);
      }
      if (kind === 'a' && jtHint) lastRef.set(slot, { name: n, jt: jtHint });
      return { k: 'local', i: slot, name: n, jt: jtHint || OBJ };
    }
    const lastRef = new Map();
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
      else { stack = []; for (let i = 0; i < d; i++) stack.push(stk(s, i, stkTypes.get(s + ':' + i))); }
      execBlock(b, stack);
      const exitDepth = b.exitStack.length;
      if (exitDepth && b.succ.length) {
        for (let k = 1; k < b.succ.length; k++) union(b.succ[0], b.succ[k]);
        const g = b.succ[0];
        b.exitStack.forEach((e, i) => {
          stkTypes.set(g + ':' + i, e.jt || OBJ);
          for (const sc of b.succ) stkTypes.set(sc + ':' + i, e.jt || OBJ);
          if (e.k === 'stk' && find(e.blk) === find(g) && e.i === i) return;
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
              const t = { k: 'local', i: -1, name: 'tmp' + b.start + '_' + i, jt: e.jt || OBJ, synthTmp: true };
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
          else if (c.tag === 8) push(lit(c.v, STR));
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
          if (base === 0 && v.jt === 'Z' && !(target.jt && target.jt !== 'I')) target.jt = 'Z';
          const value = coerce(v, target.jt);
          if (v.k === 'caught') { emit({ k: 'assign', target, v: value, caught: true }); continue; }
          const st = { k: 'assign', target, v: value };
          emit(st);
          // a dup'd value still on the stack now equals the local
          for (let k = 0; k < stack.length; k++) if (stack[k] === v) stack[k] = Object.assign({}, target);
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
          case 87: { const v = pop(); if (!isPure(v) || v.k === 'call') emit({ k: 'expr', e: v }); else if (v.k === 'caught') emit({ k: 'expr', e: v, caughtPop: true }); continue; }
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
          const ref = localRef(x.idx, x.pc, 'I');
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
              obj.k = 'new'; obj.args = args; obj.desc = r.desc; obj.owner = r.owner; obj.jt = 'L' + obj.cls + ';';
              const folded = foldNew(obj);
              if (folded !== obj) { for (let k = 0; k < stack.length; k++) if (stack[k] === obj) stack[k] = folded; }
              if (!inStack) emit({ k: 'expr', e: folded });
              continue;
            }
            // super(...) / this(...)
            const kind = r.owner === env.thisName ? 'this' : 'super';
            if (!(kind === 'super' && args.length === 0) && m.name === '<init>' && obj.k === 'this') emit({ k: 'expr', e: { k: 'ctorcall', kind, args, desc: r.desc } });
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
        if (op === 187) { push({ k: 'uninit', cls: cp[x.cpi].name, jt: 'L' + cp[x.cpi].name + ';' }); continue; }
        if (op === 188 || op === 189) {
          const size = pop(); const et = op === 188 ? x.atype : (cp[x.cpi].name[0] === '[' ? cp[x.cpi].name : 'L' + cp[x.cpi].name + ';');
          const e = { k: 'newarr', et, dims: [size], jt: '[' + et };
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
      for (const e of stack) if (e.k === 'newarr') finalizeArr(e);
      if (!b.term) b.term = b.end < codeLen ? { t: 'fall', target: b.end } : { t: 'ret' };
      b.exitStack = b.term.t === 'ret' || b.term.t === 'throw' ? [] : stack.slice();
      b.exitStack.forEach(finalizeArr);
    }
    function isBoolish(e) { return e.k === 'inst' || e.k === 'cond' || e.k === 'not' || e.k === 'and' || e.k === 'or' || (e.k === 'lit' && typeof e.v === 'boolean'); }
    function finalizeArr(e) { if (e && e.k === 'newarr' && e.building) e.building = false; }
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
    {
      let changed = true; let rounds = 0;
      while (changed && rounds++ < 500) {
        changed = false;
        for (const X of blocks) {
          if (!reach.has(X.start) || !X.term || X.term.t !== 'if' || X.exitStack.length) continue;
          const Y = blockAt.get(X.end);
          if (!Y || !reach.has(Y.start) || Y.handler || Y.stmts.length || !Y.term || Y.term.t !== 'if' || Y.exitStack.length) continue;
          if (Y.preds.length !== 1 || Y.preds[0] !== X.start) continue;
          if (exc.some(e => e.start === Y.start || e.end === Y.start || e.handler === Y.start)) continue;
          const T = X.term.target, T2 = Y.term.target, Z = Y.end;
          let nc = null, nt = null;
          if (T2 === T) { nc = { k: 'or', a: X.term.cond, b: Y.term.cond, jt: 'Z' }; nt = T; }
          else if (Z === T) { nc = { k: 'and', a: neg(X.term.cond), b: Y.term.cond, jt: 'Z' }; nt = T2; }
          if (!nc) continue;
          X.term = { t: 'if', cond: nc, target: nt };
          X.end = Y.end; X.i1 = Y.i1;
          X.succ = Array.from(new Set([X.end, nt]));
          reach.delete(Y.start); blockAt.delete(Y.start); blockAt.set(X.start, X);
          for (const sc of Y.succ) { const sb = blockAt.get(sc); if (sb) sb.preds = sb.preds.filter(p => p !== Y.start); }
          for (const sc of X.succ) { const sb = blockAt.get(sc); if (sb && !sb.preds.includes(X.start)) sb.preds.push(X.start); }
          const ix = blocks.indexOf(Y); if (ix >= 0) blocks.splice(ix, 1);
          changed = true; break;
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
    function jumpTo(target, ctx) {
      for (let k = ctx.brk.length - 1; k >= 0; k--) {
        const L = ctx.brk[k];
        if (L.kind === 'loop' && target === L.head) { const lab = k === lastLoopIdx(ctx) ? null : L.label; if (lab) { L.labelUsed = true; } return { k: 'continue', label: lab }; }
        if (target === L.exit) { const lab = k === ctx.brk.length - 1 ? null : L.label; if (lab) L.labelUsed = true; return { k: 'break', label: lab }; }
      }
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
          if ((t.target === to || t.target === ctx.follow) && b.end >= to) continue;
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
      if (T <= b.start || T > to && T !== ctx.follow) {
        outS.push({ k: 'if', c: cond, then: [jumpTo(T, ctx)], els: null });
        return F;
      }
      const thenEnd = Math.min(T, to);
      // else detection
      let L = null;
      for (const x of blocks) if (x.start >= F && x.start < thenEnd && reach.has(x.start) && !emitted.has(x.start)) L = x;
      if (L && L.end === thenEnd && L.term.t === 'goto' && L.term.target > thenEnd && !isControlTarget(L.term.target, ctx) && (L.term.target <= to || L.term.target === ctx.follow)) {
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
    function countContinues(list, depth) {
      let n = 0;
      for (const s of list) {
        if (s.k === 'continue' && !s.label && depth === 0) n++;
        if (s.k === 'if') { n += countContinues(s.then, depth); if (s.els) n += countContinues(s.els, depth); }
        if (s.k === 'try') { n += countContinues(s.body, depth); s.catches.forEach(c => n += countContinues(c.body, depth)); }
        if (s.k === 'switch') s.cases.forEach(c => n += countContinues(c.body, depth));
        if (s.k === 'block') n += countContinues(s.body, depth);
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
      const maxT = targets[targets.length - 1];
      let exit = Infinity;
      for (const x of blocks) {
        if (x.start < b.end || x.start >= to || !reach.has(x.start)) continue;
        if (x.term && x.term.t === 'goto' && x.term.target >= maxT && x.term.target > b.start && !isControlTarget(x.term.target, ctx)) { if (x.start < x.term.target) exit = Math.min(exit, x.term.target); }
      }
      if (exit === Infinity || exit > to) exit = t.def === maxT ? t.def : to;
      if (exit < maxT) exit = maxT;
      const S = { kind: 'switch', exit, label: 'switch' + b.start, labelUsed: false };
      const sub = { follow: exit, brk: ctx.brk.concat([S]), loopHeads: ctx.loopHeads };
      const cases = [];
      const bodyTargets = targets.filter(x => x < exit || (x === exit && false));
      for (let k = 0; k < bodyTargets.length; k++) {
        const s = bodyTargets[k]; const e = k + 1 < bodyTargets.length ? bodyTargets[k + 1] : exit;
        const keys = t.def === s ? [] : t.cases.filter(c => c.target === s).map(c => c.key);
        const body = emitRange(s, Math.min(e, to), Object.assign({}, sub, { follow: e }));
        cases.push({ keys, def: t.def === s, body });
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
        for (const h of hs) for (const x of blocks) if (x.start >= h.pc && x.start < to && reach.has(x.start) && x.term && x.term.t === 'goto' && x.term.target > x.start) { if (lastEnd == null || x.term.target < lastEnd) lastEnd = x.term.target; break; }
      }
      if (lastEnd == null) {
        // reachability extent of the last handler
        const hp = hs[hs.length - 1].pc; let mx = hp; const seen = new Set([hp]); const q = [hp];
        while (q.length) { const s = q.pop(); const x = blockAt.get(s); if (!x) continue; mx = Math.max(mx, x.end); for (const n of x.succ) if (n > hp && n < to && !seen.has(n)) { seen.add(n); q.push(n); } }
        lastEnd = mx;
      }
      lastEnd = Math.min(lastEnd, to);
      const follow = after != null ? after : lastEnd;
      const sub = Object.assign({}, ctx, { follow });
      const body = emitRange(g.start, g.end, sub);
      // blocks between try end and first handler (e.g. the jump over handlers)
      if (tb && after != null && !tb.stmts.length && tb.term.t === 'goto') emitted.add(tb.start);
      const between = emitRange(g.end, firstH, sub);
      body.push(...between.filter(s => !(s.k === 'goto' && s.pc === follow)));
      const catches = [];
      hs.forEach((h, i) => {
        const hend = Math.min(hEnds[i] != null ? hEnds[i] : lastEnd, to);
        let hb = emitRange(h.pc, Math.max(hend, h.pc), sub);
        let v = 'ex';
        if (hb[0] && hb[0].k === 'assign' && hb[0].caught) { v = hb[0].target.name; declared.add(v); hb = hb.slice(1); }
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
    if (m.name === '<init>' || m.name === '<clinit>') { /* nothing */ }
    if (unreachable && env.opts.showDead !== false) stmts.push({ k: 'comment', s: unreachable + ' unreachable block(s) omitted (dead code / junk inserted by an obfuscator?)' });

    // ---------------- printing ----------------
    const P = { simple: env.simple, mapField: env.mapField, mapMethod: env.mapMethod, thisName: env.thisName, lambdaBody: env.lambdaBody };
    const outLines = [];
    const labelUsed = new Set();
    (function collect(list) { for (const s of list) { if (s.k === 'goto') labelUsed.add(s.pc); for (const key of ['then', 'els', 'body']) if (s[key]) collect(s[key]); if (s.cases) s.cases.forEach(c => collect(c.body)); if (s.catches) s.catches.forEach(c => collect(c.body)); } })(stmts);
    printList(stmts, 0);
    function declPrefix(target, v) {
      if (target.k !== 'local' && target.k !== 'stk') return '';
      const n = target.k === 'stk' ? target.name : target.name;
      if (declared.has(n)) return '';
      declared.add(n);
      let t = target.gdesc ? sigTypeSafe(target.gdesc) : null;
      if (!t) t = target.jt && target.jt !== OBJ && target.jt !== 'null' ? env.simple && typeName(target.jt, env.simple) : null;
      if (!t && v && v.jt && v.jt !== 'null' && v.jt !== 'V') t = typeName(v.jt, env.simple);
      return (t || 'Object') + ' ';
    }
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
            if (s.e.k === 'raw' && s.e.mon === 'enter') { outLines.push(pad + '// monitorenter(' + printExpr(s.e.a, P) + ')  -- synchronized block'); break; }
            if (s.e.k === 'raw' && s.e.mon === 'exit') { outLines.push(pad + '// monitorexit(' + printExpr(s.e.a, P) + ')'); break; }
            emitText(pad, printExpr(s.e, P, 0, true) + ';' + noteOf(s.e)); break;
          }
          case 'assign': {
            if (s.v && s.v.k === 'compound') { outLines.push(pad + printExpr(s.v, P) + ';'); break; }
            const dp = declPrefix(s.target, s.v);
            const aop = assignOp(s), rhs = assignRhs(s);
            if (!dp && (aop === '+=' || aop === '-=') && rhs.k === 'lit' && rhs.v === 1 && (s.target.jt === 'I' || s.target.jt === 'J' || s.target.jt === 'S' || s.target.jt === 'B')) { outLines.push(pad + printExpr(s.target, P) + (aop === '+=' ? '++' : '--') + ';'); break; }
            emitText(pad, dp + printExpr(s.target, P) + ' ' + aop + ' ' + printExpr(rhs, P, 1) + ';' + noteOf(s.v)); break;
          }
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
            if (s.forInit !== undefined) {
              outLines.push(pad + lab + 'for (' + s.forInit + '; ' + (s.c ? printExpr(s.c, P) : '') + '; ' + s.forUpd + ') {');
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
              for (const k of c.keys) outLines.push(pad + '    case ' + (se.jt === 'C' ? printExpr(lit(k, 'C'), P) : k) + ':');
              if (c.def) outLines.push(pad + '    default:');
              printList(c.body, d + 2);
            }
            outLines.push(pad + '}'); break;
          }
          case 'try': {
            outLines.push(pad + 'try {'); printList(s.body, d + 1);
            for (const c of s.catches) {
              const isFinally = c.types.every(t => t === null);
              const types = c.types.map(t => t ? env.simple(t) : 'Throwable').join(' | ');
              outLines.push(pad + '} catch (' + types + ' ' + c.v + ') {' + (isFinally ? '  // finally / cleanup handler' : ''));
              printList(c.body, d + 1);
            }
            outLines.push(pad + '}'); break;
          }
          case 'block': printList(s.body, d); break;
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
    return { lines: outLines, gotos: labelUsed.size, linear };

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
          if (prev.k === 'assign' && prev.target.k === 'local' && lastB && isIncOf(lastB, prev.target) && refsLocal(s.c, prev.target.i) && countContinues(s.body, 0) === 0) {
            r.pop();
            const dp = declPrefix(prev.target, prev.v);
            s.forInit = dp + printExpr(prev.target, { simple: env.simple, mapField: env.mapField, mapMethod: env.mapMethod, thisName: env.thisName }) + ' = ' + printExpr(prev.v, { simple: env.simple, mapField: env.mapField, mapMethod: env.mapMethod, thisName: env.thisName });
            s.body.pop();
            s.forUpd = lastB.k === 'expr' ? printExpr(lastB.e, { simple: env.simple, mapField: env.mapField, mapMethod: env.mapMethod, thisName: env.thisName }) : printExpr(lastB.target, { simple: env.simple }) + ' = ' + printExpr(lastB.v, { simple: env.simple, mapField: env.mapField, mapMethod: env.mapMethod, thisName: env.thisName });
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
      return { k: 'tern', c, a, b: b2, jt: a.jt !== 'null' ? a.jt : b2.jt };
    }
    function inlineSynthetic(list) {
      // count reads/writes of stk vars over the whole method
      const reads = new Map(), writes = new Map();
      (function count(l) {
        for (const s of l) {
          const ex = [];
          if (s.k === 'assign') { if (s.target.k === 'stk' || s.target.synthTmp) { const n = s.target.name; writes.set(n, (writes.get(n) || 0) + 1); } else ex.push(s.target); ex.push(s.v); }
          else if (s.k === 'expr' || s.k === 'ret' || s.k === 'throw') ex.push(s.e);
          if (s.k === 'if' || s.k === 'loop') ex.push(s.c);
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
            const nx = l[i + 1];
            let done = false;
            const rep = e => mapExpr(e, x => { if (!done && (x.k === 'stk' || x.synthTmp) && x.name === n) { done = true; return s.v; } return null; });
            if (nx.k === 'assign') { if (!(nx.target.k === 'stk' || nx.target.synthTmp)) nx.target = rep(nx.target); nx.v = rep(nx.v); }
            else if (nx.k === 'expr' || nx.k === 'ret' || nx.k === 'throw') nx.e = rep(nx.e);
            else if (nx.k === 'if' || nx.k === 'loop' && !nx.dowhile) nx.c = rep(nx.c);
            else if (nx.k === 'switch') nx.e = rep(nx.e);
            if (done) { l.splice(i, 1); changed = true; break; }
          }
        }
        return l;
      }
      return inl(list);
    }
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
        const n = P.mapField ? P.mapField(e.owner, e.name, e.desc) : e.name;
        if (e.obj) return R(sub(e.obj, 14) + '.' + n, 14);
        return R((e.owner === P.thisName ? P.simple(e.owner) : P.simple(e.owner)) + '.' + n, 14);
      }
      case 'call': {
        const n = P.mapMethod ? P.mapMethod(e.owner, e.name, e.desc) : e.name;
        const args = e.args.map(a => pe(a, P).s).join(', ');
        if (e.static || !e.obj) return R(P.simple(e.owner) + '.' + n + '(' + args + ')', 14);
        if (e.special === 'super') return R('super.' + n + '(' + args + ')', 14);
        return R(sub(e.obj, 14) + '.' + n + '(' + args + ')', 14);
      }
      case 'ctorcall': return R(e.kind + '(' + e.args.map(a => pe(a, P).s).join(', ') + ')', 14);
      case 'new': {
        const args = e.args.map(a => pe(a, P).s).join(', ');
        const n = P.simple(e.cls);
        const anon = /\$\d+$/.test(e.cls);
        return R('new ' + n + '(' + args + ')' + (anon ? ' /* anonymous class */' : ''), 14);
      }
      case 'uninit': return R('new ' + P.simple(e.cls) + '(/* uninitialized */)', 14);
      case 'newarr': {
        if (e.init && e.init.length === e.size && e.dims.length === 1 && e.size > 0) return R('new ' + typeName(e.et, P.simple) + '[]{' + e.init.map(x => pe(x, P).s).join(', ') + '}', 14);
        if (e.init && e.init.length && e.init.length < e.size) return R('new ' + typeName(e.et, P.simple) + '[' + e.size + '] /* partially initialised: {' + e.init.map(x => pe(x, P).s).join(', ') + '} */', 14);
        let base = typeName(e.et, P.simple); let extra = '';
        if (e.total) { let b = e.jt; for (let k = 0; k < e.total; k++) b = b.slice(1); base = typeName(b, P.simple); extra = '[]'.repeat(e.total - e.dims.length); }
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
      case 'concat': return R(e.parts.map((x, i) => sub(x, i === 0 ? 11 : 12)).join(' + '), 11);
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
        const capturesOnlyThis = e.kind !== 6 ? e.args.length === 1 && e.args[0].k === 'this' : e.args.length === 0;
        if (capturesOnlyThis && P.lambdaBody && im.owner === P.thisName) {
          const lb = P.lambdaBody(im.name, im.desc);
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

  root.UDecompiler = { decompileClass, bytecodeText, constantPoolText, sigParser };
})(typeof self !== 'undefined' ? self : this);
