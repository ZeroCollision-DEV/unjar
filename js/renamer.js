/* Unjar — readable names for obfuscated classes, fields and methods.
 *
 * Original names are gone once an obfuscator has run, but some survive as data: enum constants pass their
 * name to the constructor, records keep component names for toString(), SourceFile is often left in place.
 * Those are used first. Everything else gets a name that says what the thing is or does. Names stay
 * consistent through a class hierarchy, so an override always carries the name of what it overrides. */
(function (root) {
  'use strict';
  const { parseMethodDesc, disassemble } = root.UClass;
  const KEYWORDS = new Set('abstract assert boolean break byte case catch char class const continue default do double else enum extends final finally float for goto if implements import instanceof int interface long native new package private protected public return short static strictfp super switch synchronized this throw throws transient try void volatile while true false null var record yield'.split(' '));
  const valid = n => /^[A-Za-z_$][\w$]*$/.test(n) && !KEYWORDS.has(n);
  const cap = s => s.charAt(0).toUpperCase() + s.slice(1), low = s => /^[A-Z]{2,}/.test(s) ? s.toLowerCase() : s.charAt(0).toLowerCase() + s.slice(1);
  const leaf = n => n.slice(Math.max(n.lastIndexOf('/'), n.lastIndexOf('$')) + 1);
  const SHORT = new Set('get set add put pop run sum min max mix map log abs key tag end row col msg pos dir len cfg ctx mod dev api app net gui hud cmd uri url sql xml rgb day sin cos tan inc dec mul div not and lhs rhs src dst out err val idx buf env arg def ref hex str num box vec dot inv one zip mat top low mid hit all any use try has is'.split(' '));
  const PRIM = { I: 'int', J: 'long', Z: 'flag', B: 'byte', C: 'char', S: 'short', F: 'float', D: 'double' };

  // what a class does, judged by the library it talks to most; first match wins
  const ROLES = [
    [/^(java\/net\/(http\/|HttpURL|URL\.|URLConnection)|okhttp3\/|org\/apache\/http\/)/, 'Http'], [/^java\/net\/(Server)?Socket/, 'Socket'], [/^javax\/crypto\//, 'Crypto'],
    [/(ClassLoader\.|Lookup\.define)/, 'Loader'], [/^java\/lang\/(ProcessBuilder|Runtime\.exec)/, 'Process'], [/^java\/awt\/Robot/, 'Screen'], [/^java\/util\/(zip|jar)\//, 'Archive'],
    [/^(java\/nio\/file\/Files|java\/io\/File(Input|Output)?)/, 'File'], [/^com\/google\/gson\//, 'Json'], [/^java\/lang\/reflect\//, 'Reflection']
  ];

  /** classes: Map name -> classfile. opts: {nameScore(name), threshold, mappings (names() object whose names win)} */
  class Renamer {
    constructor(classes, opts) {
      this.classes = classes; this.opts = Object.assign({ nameScore: () => 0, threshold: 0.6 }, opts || {});
      this.cls = new Map(); this.fld = new Map(); this.mth = new Map(); this.why = new Map(); this.renamed = { classes: 0, fields: 0, methods: 0, recovered: 0 };
      this.build();
    }
    bad(n) { return !valid(n) || (!SHORT.has(n) && this.opts.nameScore(n) >= this.opts.threshold); }

    build() {
      this.enums = new Map(); this.roles = new Map(); this.access = new Map();
      for (const cf of this.classes.values()) this.study(cf);
      this.nameClasses(); this.nameFields(); this.nameMethods();
      this.roles = null;
    }

    /** One walk over the code: role of the class, getters and setters, names handed to enum constructors. */
    study(cf) {
      const role = new Map(), cp = cf.cp;
      for (const c of cp) if (c && (c.tag === 10 || c.tag === 11) && c.owner) { const k = c.owner + '.' + c.name; for (const [re, r] of ROLES) if (re.test(k)) { role.set(r, (role.get(r) || 0) + 1); break; } }
      let best = null, n = 0; for (const [r, c] of role) if (c > n) { best = r; n = c; } if (best) this.roles.set(cf.name, best);
      for (const m of cf.methods) {
        if (!m.code) continue; const len = m.code.code.length; if (len > 40 && !(m.name === '<clinit>' && (cf.access & 0x4000))) continue;
        let ins; try { ins = disassemble(m.code.code).filter(x => x.op); } catch (e) { continue; }
        if (m.name === '<clinit>') { // new E; dup; ldc "NAME"; ...; putstatic E.x
          let name = null; for (let i = 0; i < ins.length; i++) {
            const x = ins[i], r = cp[x.cpi]; if (x.op === 187 && r && ins[i + 1] && ins[i + 1].op === 89) { const s = ins[i + 2] && cp[ins[i + 2].cpi]; name = s && s.tag === 8 && (ins[i + 2].op === 18 || ins[i + 2].op === 19) ? s.v : null; }
            else if (x.op === 179 && r && r.owner === cf.name && name) { if (valid(name)) this.enums.set(cf.name + '.' + r.name + ':' + r.desc, name); name = null; }
          }
          continue;
        }
        const st = m.access & 8, f = k => cp[ins[k].cpi]; let a = null;
        if (st && ins.length === 2 && ins[0].op === 178 && ins[1].op >= 172 && ins[1].op <= 176) a = ['get', f(0)];
        else if (!st && ins.length === 3 && ins[0].op === 42 && ins[1].op === 180 && ins[2].op >= 172 && ins[2].op <= 176) a = ['get', f(1)];
        else if (!st && ins.length === 4 && ins[0].op === 42 && ins[2].op === 181 && ins[3].op === 177) a = ['set', f(2)];
        else if (st && ins.length === 3 && ins[1].op === 179 && ins[2].op === 177) a = ['set', f(1)];
        if (a && a[1] && a[1].owner === cf.name) this.access.set(cf.name + '.' + m.name + m.desc, a);
      }
    }

    external(n) { const cf = this.classes.get(n); return !cf; }
    /** Every class or interface above `n`, nearest first. */
    supers(n) { const out = [], seen = new Set([n]), q = [n]; while (q.length) { const cf = this.classes.get(q.shift()); if (!cf) continue; for (const s of [cf.superName, ...cf.interfaces]) if (s && !seen.has(s)) { seen.add(s); out.push(s); q.push(s); } } return out; }

    nameClasses() {
      const used = new Set(), count = {}; const given = n => { const m = this.opts.mappings && this.opts.mappings.cls && this.opts.mappings.cls(n); return m && m !== n ? m : null; };
      for (const n of this.classes.keys()) used.add((given(n) || n).toLowerCase());
      const pkgs = new Map(), pkgOf = p => { // package parts are only replaced when they are not valid identifiers or look like noise
        if (pkgs.has(p)) return pkgs.get(p); const parts = p.split('/'); const r = parts.map((x, i) => { if (valid(x) && (parts.length > 1 ? !/^([Il1]{3,}|.{60,})$/.test(x) : true)) return x; const k = 'p' + parts.slice(0, i + 1).join('/'); if (!pkgs.has(k)) pkgs.set(k, 'pkg' + ([...pkgs.keys()].filter(q => q[0] === 'p' && q.slice(1).split('/').length === i + 1).length + 1)); return pkgs.get(k); }).join('/');
        pkgs.set(p, r); return r;
      };
      const names = [...this.classes.keys()].sort((a, b) => a.split('$').length - b.split('$').length || (a < b ? -1 : 1));
      for (const n of names) {
        if (given(n)) continue; const cf = this.classes.get(n), di = n.lastIndexOf('$'), outer = di > 0 && this.classes.has(n.slice(0, di)) ? n.slice(0, di) : null;
        const slash = n.lastIndexOf('/'), pkg = slash > 0 ? pkgOf(n.slice(0, slash)) : '', own = outer ? n.slice(di + 1) : n.slice(slash + 1), pre = outer ? (this.cls.get(outer) || outer) + '$' : pkg ? pkg + '/' : '';
        let to = own;
        if (outer && /^\d+$/.test(own)) to = own; // anonymous classes keep their number
        else if (this.bad(own)) {
          const src = typeof cf.attrs.SourceFile === 'string' && !outer ? cf.attrs.SourceFile.replace(/\.(java|kt|scala|groovy)$/, '') : null;
          if (src && valid(src) && src !== own && !this.bad(src) && !/^(SourceFile|Unknown|Source|a)$/i.test(src)) { to = src; this.renamed.recovered++; let k = 2; while (used.has((pre + to).toLowerCase())) to = src + k++; }
          else { const base = this.describe(cf); let k; do { k = count[pre + base] = (count[pre + base] || 0) + 1; to = base + k; } while (used.has((pre + to).toLowerCase())); }
          this.renamed.classes++;
        }
        const full = pre + to; if (full !== n) { this.cls.set(n, full); used.add(full.toLowerCase()); }
      }
    }
    describe(cf) {
      const s = cf.superName || '', ifs = cf.interfaces;
      if (cf.access & 0x2000) return 'Annotation'; if (cf.access & 0x4000) return 'Enum'; if (cf.attrs.Record) return 'Record';
      if (/(Exception|Error)$/.test(s)) return 'CustomException'; if (/^java\/lang\/Thread$/.test(s)) return 'WorkerThread'; if (/ClassLoader$/.test(s)) return 'CustomClassLoader';
      const anns = [].concat(cf.attrs.RuntimeInvisibleAnnotations || [], cf.attrs.RuntimeVisibleAnnotations || []); if (anns.some(a => /mixin\/Mixin;$/.test(a.type))) return 'Mixin';
      if (ifs.some(i => /^net\/fabricmc\/api\/.*ModInitializer$/.test(i))) return 'ModMain'; if (/JavaPlugin$/.test(s)) return 'PluginMain';
      if (cf.access & 0x200) return 'Interface';
      const named = n => { const m = this.opts.mappings && this.opts.mappings.cls && this.opts.mappings.cls(n), l = leaf(m || n); return valid(l) && !this.bad(l) && !/^class_\d+$/.test(l) ? l : null; };
      if (s && s !== 'java/lang/Object' && this.external(s)) { const l = named(s); if (l) return 'Custom' + l; }
      for (const i of ifs) if (this.external(i)) { const l = named(i); if (l && l !== 'Serializable' && l !== 'Cloneable') return l + 'Impl'; }
      const statics = cf.methods.filter(m => m.name[0] !== '<'), util = statics.length > 1 && statics.every(m => m.access & 8);
      const role = this.roles.get(cf.name); if (role) return role + (util ? 'Util' : 'Helper'); return util ? 'Util' : 'Class';
    }

    typeWord(d) {
      const arr = d.lastIndexOf('[') + 1, t = d.slice(arr); let w = PRIM[t];
      if (!w) { const n = t.slice(1, -1), m = this.cls.get(n) || (this.opts.mappings && this.opts.mappings.cls && this.opts.mappings.cls(n)) || n; w = low(leaf(m)); if (!valid(w) || /^class_\d+$/.test(w)) w = valid(w) ? 'value' : w === 'class' ? 'type' : /^\w+$/.test(w) ? w + 'Value' : 'value'; }
      return arr ? (w === 'flag' ? 'flag' : w) + (w.endsWith('s') ? 'Array' : 's') : w;
    }

    nameFields() {
      for (const cf of this.classes.values()) {
        const used = new Set(), count = {}; for (const s of [cf.name, ...this.supers(cf.name)]) { const c = this.classes.get(s); if (c) for (const f of c.fields) used.add(this.fld.get(s + '.' + f.name + ':' + f.desc) || f.name); }
        for (const f of cf.fields) {
          const key = cf.name + '.' + f.name + ':' + f.desc; const m = this.opts.mappings && this.opts.mappings.field && this.opts.mappings.field(cf.name, f.name, f.desc); if (m && m !== f.name) continue;
          const clash = cf.fields.some(q => q !== f && q.name === f.name); if (!this.bad(f.name) && !clash) continue; let to = null;
          const en = (f.access & 0x4000) && this.enums.get(key); if (en && !used.has(en)) { to = en; this.renamed.recovered++; }
          if (!to) { const base = (f.access & 0x1000) && f.desc === '[L' + cf.name + ';' ? '$VALUES' : (f.access & 0x1018) === 0x18 && f.desc.length === 1 && f.attrs.ConstantValue ? this.typeWord(f.desc).toUpperCase() + '_CONST' : this.typeWord(f.desc); do { count[base] = (count[base] || 0) + 1; to = base === '$VALUES' && count[base] === 1 ? base : base + count[base]; } while (used.has(to)); }
          used.add(to); this.fld.set(key, to); this.renamed.fields++;
        }
      }
    }

    nameMethods() {
      // group every virtual method with all the methods it overrides or implements
      const par = new Map(), find = k => { let r = k; while (par.get(r) !== r) r = par.get(r); while (par.get(k) !== r) { const n = par.get(k); par.set(k, r); k = n; } return r; }; const own = new Map();
      for (const cf of this.classes.values()) for (const m of cf.methods) { const k = cf.name + '.' + m.name + m.desc; par.set(k, k); own.set(k, { cf, m }); }
      const virt = m => !(m.access & 10) && m.name[0] !== '<';
      const ext = new Set(); // signatures that may belong to a library type keep their name unless it is plain noise
      for (const cf of this.classes.values()) {
        const sup = this.supers(cf.name), first = new Map(); if (sup.some(s => this.external(s) && s !== 'java/lang/Object')) ext.add(cf.name);
        for (const m of cf.methods) if (virt(m)) for (const s of sup) { const k = s + '.' + m.name + m.desc, o = own.get(k); if (o && virt(o.m)) par.set(find(cf.name + '.' + m.name + m.desc), find(k)); }
        // a class can inherit the implementation of an interface method from its superclass
        if (cf.interfaces.length) for (const s of sup) { const c = this.classes.get(s); if (c) for (const m of c.methods) if (virt(m)) { const sig = m.name + m.desc; if (first.has(sig)) par.set(find(first.get(sig)), find(s + '.' + sig)); else first.set(sig, s + '.' + sig); } }
      }
      const groups = new Map(); for (const k of own.keys()) { const r = find(k); if (!groups.has(r)) groups.set(r, []); groups.get(r).push(k); }
      const taken = new Map(), usedIn = c => { let s = taken.get(c); if (!s) { s = new Set(); taken.set(c, s); const cf = this.classes.get(c); if (cf) for (const m of cf.methods) if (!this.bad(m.name)) s.add(m.name); } return s; }; const count = {};
      for (const ks of groups.values()) {
        const { m } = own.get(ks[0]); if (m.name[0] === '<' || !this.bad(m.name) || ((m.access & 0x1008) === 0x1008 && /^(lambda\$|access\$|\$)/.test(m.name))) continue;
        if (this.opts.mappings && this.opts.mappings.method && ks.some(k => { const o = own.get(k), q = this.opts.mappings.method(o.cf.name, m.name, m.desc); return q && q !== m.name; })) continue;
        if (valid(m.name) && m.name.length > 2 && !/^[Il1]+$/.test(m.name) && ks.some(k => ext.has(own.get(k).cf.name)) && virt(m)) continue; // e.g. run(), get()
        const acc = ks.map(k => this.access.get(k)).find(Boolean), pd = parseMethodDesc(m.desc); let base, plain = false;
        if (acc) { const f = acc[1], fn = this.fld.get(f.owner + '.' + f.name + ':' + f.desc) || f.name; base = (acc[0] === 'get' && f.desc === 'Z' ? 'is' : acc[0]) + cap(fn); plain = true; }
        else if (this.opts.isDecryptor && (m.access & 8) && pd.ret === 'Ljava/lang/String;' && pd.args.length && this.opts.isDecryptor(own.get(ks[0]).cf.name, m.name, m.desc)) { base = 'decryptString'; plain = true; }
        else if (pd.ret === 'V') base = 'run'; else if (pd.ret === 'Z') base = 'check'; else base = 'get' + cap(this.typeWord(pd.ret));
        const cs = new Set(ks.map(k => own.get(k).cf.name)); for (const k of ks) for (const s of this.supers(own.get(k).cf.name)) if (this.classes.has(s)) cs.add(s);
        let to = plain ? base : null, i = 2; if (!to || [...cs].some(c => usedIn(c).has(to))) do { const n = plain ? i++ : (count[base] = (count[base] || 0) + 1); to = base + n; } while ([...cs].some(c => usedIn(c).has(to)));
        for (const c of cs) usedIn(c).add(to); for (const k of ks) { this.mth.set(k, to); this.renamed.methods++; }
      }
    }

    /** The interface the decompiler expects. References may name a subclass, so look upwards from the owner. */
    names() {
      const M = this.opts.mappings || {}; const up = (map, o, key) => { const a = map.get(o + '.' + key); if (a || !this.classes.has(o)) return a || null; for (const s of this.supers(o)) { const v = map.get(s + '.' + key); if (v) return v; } return null; };
      return {
        cls: n => (M.cls && M.cls(n)) || this.cls.get(n) || null,
        field: (o, n, d) => (M.field && M.field(o, n, d)) || up(this.fld, o, n + ':' + d),
        method: (o, n, d) => (M.method && M.method(o, n, d)) || up(this.mth, o, n + d)
      };
    }
    /** Renaming table, Tiny v2, so the same names can be applied in other tools. */
    tiny() {
      const L = ['tiny\t2\t0\tofficial\tnamed'], esc = s => s.replace(/\\/g, '\\\\').replace(/\n/g, '\\n').replace(/\r/g, '\\r').replace(/\t/g, '\\t').replace(/\0/g, '\\0');
      for (const cf of this.classes.values()) {
        const rows = []; for (const f of cf.fields) { const t = this.fld.get(cf.name + '.' + f.name + ':' + f.desc); if (t) rows.push('\tf\t' + esc(f.desc) + '\t' + esc(f.name) + '\t' + t); } for (const m of cf.methods) { const t = this.mth.get(cf.name + '.' + m.name + m.desc); if (t) rows.push('\tm\t' + esc(m.desc) + '\t' + esc(m.name) + '\t' + t); }
        const to = this.cls.get(cf.name); if (to || rows.length) L.push('c\t' + esc(cf.name) + '\t' + (to || cf.name), ...rows);
      }
      return L.join('\n') + '\n';
    }
  }
  root.URenamer = { Renamer };
})(typeof self !== 'undefined' ? self : this);
