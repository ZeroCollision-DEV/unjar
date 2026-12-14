/* Unjar - builds the downloadable archives: source trees, cleaned jars, string lists, renaming maps. */
(function (root) {
  'use strict';
  const { UAnalyzer, UDeobf } = root;

  /** A path that unpacks safely on every system: no traversal, no reserved Windows names, no control characters. */
  function safePath(p) {
    return p.split(/[\\/]/).filter(s => s && s !== '.' && s !== '..').map(s => {
      s = s.replace(/[\x00-\x1f<>:"|?*\x7f-\x9f\u200b-\u200f\u202a-\u202e\u2066-\u2069\ufeff]/g, c => '_u' + c.charCodeAt(0).toString(16)).replace(/[. ]+$/, '_');
      if (/^(con|prn|aux|nul|com\d|lpt\d)(\.|$)/i.test(s)) s = '_' + s;
      return s.length > 120 ? s.slice(0, 90) + '~' + hash(s) + (s.match(/\.\w{1,8}$/) || [''])[0] : s;
    }).join('/') || '_';
  }
  const hash = s => { let h = 0; for (let i = 0; i < s.length; i++) h = h * 31 + s.charCodeAt(i) | 0; return (h >>> 0).toString(36); };

  /** Collects files; names that differ only in case would overwrite each other on Windows and macOS, so they get a suffix. */
  class Tree {
    constructor() { this.files = []; this.seen = new Set(); }
    add(name, data) {
      name = safePath(name); let n = name, i = 2; while (this.seen.has(n.toLowerCase())) n = name.replace(/(\.[^./]*)?$/, e => '~' + i + e), i++;
      this.seen.add(n.toLowerCase()); this.files.push({ name: n, data }); return n;
    }
  }

  const countClasses = st => { let n = st.classes.size; for (const c of st.children.values()) n += countClasses(c); return n; };
  const quote = v => JSON.stringify(v).replace(/[\x7f-\x9f\u200b-\u200f\u2028-\u202e\u2066-\u2069\ufeff]/g, c => '\\u' + c.charCodeAt(0).toString(16).padStart(4, '0'));

  function stringsText(state) {
    const rows = [];
    const walk = (st, label) => {
      const list = [...(st.strings ? st.strings.values() : [])].filter(s => s.decrypted);
      if (list.length) { rows.push('# ' + label + ' (' + list.length + ')', ''); for (const s of list) { const l = s.locs[0]; rows.push(quote(s.value) + '\t' + (s.how || 'decrypted') + '\t' + (l ? l.cls ? l.cls.replace(/\//g, '.') + (l.m ? '.' + l.m : '') : l.file || '' : '')); } rows.push(''); }
      for (const [n, c] of st.children) walk(c, label + '!/' + n);
    };
    walk(state, state.fileName); return rows.length ? rows.join('\n') : 'No encrypted strings were recovered from ' + state.fileName + '.\n';
  }

  const README = (state, clean, renamed, failed) => [
    'Source recovered from ' + state.fileName, '',
    'src/main/java        ' + (clean ? 'deobfuscated source: strings decrypted, control flow restored, hidden calls resolved' : 'plain decompiler output, nothing cleaned up'),
    'src/main/resources   text and image resources from the jar', ...(state.children.size ? ['nested/              the same layout for each jar bundled inside'] : []),
    ...(clean ? ['strings.txt          every string that was encrypted or assembled, and where it was found'] : []), ...(renamed ? ['mapping.tiny         compiled name -> name used here (Tiny v2), loadable in other tools'] : []), '',
    'This is reconstructed code for reading. It usually needs manual fixes before it compiles, and names that the',
    'obfuscator deleted cannot be recovered: names such as decryptString or CryptoUtil1 describe what the code does.', 'Files that are programs themselves (dll, exe, so, and nested jars as such) are left out on purpose.',
    ...(failed ? ['', failed + ' method(s) could not be turned into Java and are shown as bytecode comments.'] : []), ''].join('\n');

  /** kind: 'source' | 'raw' | 'jar' | 'strings' | 'tiny'. Returns {name suffix, files} or {text}. */
  async function build(state, kind, o, progress, extra) {
    const tick = progress || (() => {});
    if (kind === 'strings') return { suffix: '-strings.txt', text: stringsText(state) };
    if (kind === 'tiny') return { suffix: '-names.tiny', text: UAnalyzer.renamerOf(state, o.remap).tiny() };
    const tree = new Tree(), total = Math.max(1, countClasses(state)); let done = 0, last = 0;
    const step = async what => { done++; const now = Date.now(); if (now - last > 120) { last = now; tick(Math.round(100 * done / total), what + ' ' + done + '/' + total); await new Promise(r => setTimeout(r, 0)); } };
    if (kind === 'jar') {
      const seen = new Set(); let changed = 0;
      const byEntry = new Map([...state.classEntry].map(([c, e]) => [e, c]));
      for (const [name, e] of state.entries) {
        if (/^META-INF\/[^/]+\.(SF|RSA|DSA|EC)$/i.test(name) || seen.has(name)) continue; seen.add(name); let data = e.data; const cls = byEntry.get(name);
        if (cls) { const r = state.deobf.get(cls); if (r.changed) { data = UDeobf.writeClass(e.data, r.cf); changed++; } await step('Cleaning class'); }
        tree.files.push({ name: cls ? cls + '.class' : name, data });
      }
      return { suffix: '-cleaned.jar', files: tree.files, changed };
    }
    const clean = kind === 'source', opts = clean ? { fold: true, emulate: true, inlineLambdas: true, remap: o.remap, rename: o.rename } : { fold: false, emulate: false, inlineLambdas: false, remap: false, rename: false };
    let failed = 0;
    const walk = async (st, prefix) => {
      const plan = UAnalyzer.sourceLayout(st, opts), full = Object.assign({}, opts, { innerOf: plan.innerOf }); done += st.classes.size - plan.tops.length;
      for (const n of plan.tops) {
        try { const r = UAnalyzer.decompileWith(st, n, full); failed += r.stats.failed; tree.add(prefix + 'src/main/java/' + (r.mappedName || n) + '.java', r.text + '\n'); } catch (e) { failed++; tree.add(prefix + 'src/main/java/' + n + '.java', '// ' + n + ' could not be decompiled: ' + e.message + '\n'); }
        await step(clean ? 'Deobfuscating class' : 'Decompiling class');
      }
      for (const [name, e] of st.entries) if (/^(text|png|jpeg|gif|ogg)$/.test(e.info.type) && !/\.class$/i.test(name)) tree.add(prefix + 'src/main/resources/' + name, e.data);
      if (clean && o.rename) { const R = UAnalyzer.renamerOf(st, o.remap).renamed; if (R.classes + R.fields + R.methods) tree.add(prefix + 'mapping.tiny', UAnalyzer.renamerOf(st, o.remap).tiny()); }
      for (const [n, c] of st.children) await walk(c, prefix + 'nested/' + n.slice(n.lastIndexOf('/') + 1).replace(/\.(jar|zip)$/i, '') + '/');
    };
    await walk(state, '');
    if (clean) tree.add('strings.txt', stringsText(state));
    for (const f of extra || []) tree.add(f.name, f.data);
    tree.add('README.txt', README(state, clean, clean && o.rename, failed));
    return { suffix: clean ? '-deobfuscated.zip' : '-decompiled.zip', files: tree.files, failed };
  }

  root.UExporter = { build, safePath, stringsText };
})(typeof self !== 'undefined' ? self : this);
