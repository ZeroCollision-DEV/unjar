/* Unjar — code explorer (tree + tabbed viewer). */
(function (root) {
  'use strict';
  const { h, icon, clear, fmtBytes, fmtNum, dots, simple, toast, copy, download, modal } = root.UI;
  const HL = root.UHL;

  class CodeExplorer {
    constructor(app, report, scanId) {
      this.app = app; this.report = report; this.scanId = scanId;
      this.tabs = []; this.active = null; this.cache = new Map();
      this.opts = { fold: true, emulate: true, inlineLambdas: true, remap: !!(report.mapping && !report.mapping.error), outline: false, rename: !!(report.obf && report.obf.nameScore >= 20) };
      this.mapLabel = report.mapping && report.mapping.label || null;
      this.expanded = new Set();
      this.filter = '';
      this.index = this.buildIndex();
      this.el = this.render();
    }

    buildIndex() {
      const files = [];
      const add = (rep, prefix, nestedName) => {
        const byEntry = new Map(rep.classes.map(c => [c.entry, c]));
        for (const e of rep.entries) {
          const c = byEntry.get(e.name);
          files.push({ path: prefix + e.name, display: e.name, entry: e, cls: c ? prefix + c.name : null, clsInfo: c || null, risk: c ? c.risk : 0, nested: nestedName || null, isJar: e.type === 'zip' });
        }
        for (const n of rep.nested || []) if (n.report) add(n.report, prefix + n.path + '!/', n.path);
      };
      add(this.report, '', null);
      this.byPath = new Map(files.map(f => [f.path, f]));
      this.byClass = new Map(files.filter(f => f.cls).map(f => [f.cls, f]));
      return files;
    }

    buildTree() {
      const rootN = { name: '', children: new Map(), files: [], path: '' };
      for (const f of this.index) {
        const parts = f.path.split('/'); let n = rootN; let acc = '';
        for (let i = 0; i < parts.length - 1; i++) {
          acc += parts[i] + '/';
          if (!n.children.has(parts[i])) n.children.set(parts[i], { name: parts[i], children: new Map(), files: [], path: acc, risk: 0, count: 0 });
          n = n.children.get(parts[i]);
        }
        n.files.push(f);
      }
      const agg = n => { let r = 0, c = n.files.length; for (const f of n.files) r = Math.max(r, f.risk || 0); for (const ch of n.children.values()) { agg(ch); r = Math.max(r, ch.risk); c += ch.count; } n.risk = r; n.count = c; };
      agg(rootN);
      // collapse single-child chains (com/example/mod)
      const compact = n => { for (const [k, ch] of Array.from(n.children)) { let cur = ch; while (cur.files.length === 0 && cur.children.size === 1) { const only = cur.children.values().next().value; cur = Object.assign({}, only, { name: cur.name + '/' + only.name }); } n.children.set(k, cur); compact(cur); } };
      compact(rootN);
      return rootN;
    }

    render() {
      this.treeEl = h('div.tree', { role: 'tree' });
      const modeSel = h('select.in', { 'aria-label': 'What to search', on: { change: () => { hint(); go(false); } } }, h('option', { value: 'files' }, 'Files'), h('option', { value: 'text' }, 'Text and calls'), h('option', { value: 'code' }, 'Source code'), h('option', { value: 'regex' }, 'Regex'));
      const hint = () => { this.filterIn.placeholder = modeSel.value === 'files' ? 'Find a file' : 'Search, then Enter'; };
      const go = enter => { const v = this.filterIn.value.trim(); if (modeSel.value === 'files') { this.filter = v; this.renderTree(); } else if (enter) this.search(v, modeSel.value); else if (!v) { this.filter = ''; this.renderTree(); } };
      this.filterIn = h('input.in', { 'aria-label': 'Search this mod', on: { input: () => go(false), keydown: e => { if (e.key === 'Enter') go(true); } } }); hint();
      const side = h('div.ide-side', h('div.s-h', this.filterIn, modeSel), this.treeEl);
      this.tabsEl = h('div.ide-tabs');
      this.barEl = h('div.ide-bar');
      this.viewEl = h('div.ide-view', h('div.empty', h('b', 'Choose a file')));
      this.statusEl = h('div.ide-status', h('span', fmtNum(this.report.stats.classes) + ' classes'), h('span', this.mapLabel ? 'Names: ' + this.mapLabel : 'Names: as compiled'));
      const main = h('div.ide-main', this.tabsEl, this.barEl, this.viewEl, this.statusEl);
      this.tree = this.buildTree();
      // expand the first-level dirs with classes
      for (const ch of this.tree.children.values()) if (!/^(assets|data|META-INF)$/.test(ch.name)) this.expanded.add(ch.path);
      this.renderTree();
      return h('div.ide', side, main);
    }

    renderTree() {
      clear(this.treeEl);
      const q = this.filter.toLowerCase();
      if (q) {
        const hits = this.index.filter(f => f.path.toLowerCase().includes(q)).slice(0, 400);
        for (const f of hits) this.treeEl.appendChild(this.fileNode(f, 0, true));
        if (!hits.length) this.treeEl.appendChild(h('div.empty', 'No files match'));
        return;
      }
      const walk = (n, depth) => {
        const dirs = Array.from(n.children.values()).sort((a, b) => a.name.localeCompare(b.name));
        for (const d of dirs) {
          const open = this.expanded.has(d.path);
          this.treeEl.appendChild(h('div.n', { style: { paddingLeft: 10 + depth * 14 + 'px' }, on: { click: () => { open ? this.expanded.delete(d.path) : this.expanded.add(d.path); this.renderTree(); } } },
            h('span.tw', open ? '▾' : '▸'), h('span.ic', icon(/\.jar!?$/.test(d.name) ? 'jar' : 'folder')), h('span.nm', d.name), d.risk >= 2 && !open ? h('span.dot.r' + d.risk) : null));
          if (open) walk(d, depth + 1);
        }
        const files = n.files.slice().sort((a, b) => (b.cls ? 1 : 0) - (a.cls ? 1 : 0) || a.path.localeCompare(b.path));
        for (const f of files) this.treeEl.appendChild(this.fileNode(f, depth));
      };
      walk(this.tree, 0);
    }
    fileNode(f, depth, full) {
      const name = full ? f.path : simple(f.path);
      const ic = f.cls ? 'cls' : f.isJar ? 'jar' : /^(png|jpeg|gif)$/.test(f.entry.type) ? 'img' : 'file';
      const on = this.active && this.active.path === f.path;
      return h('div.n' + (on ? '.on' : ''), { style: { paddingLeft: 10 + depth * 14 + 'px' }, title: f.path, on: { click: () => this.open(f.path) } },
        h('span.tw', ''), h('span.ic', icon(ic)), h('span.nm', f.cls ? name.replace(/\.class$/, '') : name), f.entry.disguised ? h('span.sev.critical', f.entry.type) : null, f.risk >= 2 ? h('span.dot.r' + f.risk) : null);
    }

    /** open by entry path or class internal name. opts: {method, line, find} */
    open(pathOrClass, opts) {
      let f = this.byPath.get(pathOrClass) || this.byClass.get(pathOrClass) || this.byPath.get(pathOrClass + '.class');
      if (!f) { toast('Not found: ' + pathOrClass, true); return; }
      let t = this.tabs.find(t => t.path === f.path);
      if (!t) { t = { path: f.path, f, view: f.cls ? 'java' : 'auto' }; this.tabs.push(t); if (this.tabs.length > 12) this.tabs.shift(); }
      this.active = t; t.goto = opts || null;
      this.renderTabs(); this.renderView(); this.renderTree();
    }
    close(t) { const i = this.tabs.indexOf(t); this.tabs.splice(i, 1); if (this.active === t) this.active = this.tabs[i] || this.tabs[i - 1] || null; this.renderTabs(); this.renderView(); }
    renderTabs() {
      clear(this.tabsEl);
      for (const t of this.tabs) this.tabsEl.appendChild(h('div.t' + (t === this.active ? '.on' : ''), { title: t.path, on: { click: () => { this.active = t; this.renderTabs(); this.renderView(); }, auxclick: e => { if (e.button === 1) this.close(t); } } },
        simple(t.path).replace(/\.class$/, t.f.cls ? '.java' : '.class'), h('span.x', { on: { click: e => { e.stopPropagation(); this.close(t); } } }, icon('x'))));
    }

    renderBar(t) {
      clear(this.barEl);
      if (!t) return;
      const f = t.f;
      if (f.cls) {
        const seg = h('div.seg', [['java', 'Java'], ['bytecode', 'Bytecode'], ['cp', 'Constants'], ['hex', 'Hex']].map(([k, l]) => h('button' + (t.view === k ? '.on' : ''), { on: { click: () => { t.view = k; this.renderView(); } } }, l)));
        const mapSel = h('select.in', { on: { change: e => this.setMappings(e.target.value) } },
          h('option', { value: 'none' }, 'As compiled'),
          h('option', { value: 'builtin' }, 'Yarn (built in)'),
          ...this.yarnTargets().map(v => h('option', { value: 'yarn:' + v }, 'Yarn ' + v + ' (download)')),
          h('option', { value: 'file' }, 'Load a mapping file…'));
        mapSel.value = this.opts.remap ? (this.mapChoice || 'builtin') : 'none';
        const tg = (k, label) => h('label.chk', h('input', { type: 'checkbox', checked: this.opts[k], on: { change: e => { this.opts[k] = e.target.checked; this.popOpen = true; this.renderView(); } } }), label);
        const pop = h('div.pop', t.view === 'java' ? [h('label', 'Minecraft names', mapSel), tg('fold', 'Undo obfuscation'), tg('rename', 'Replace scrambled names'), tg('inlineLambdas', 'Show lambdas inline'), tg('outline', 'Show method list')] : tg('fold', 'Undo obfuscation'));
        const optBtn = h('button.btn.xs', { 'aria-expanded': String(!!this.popOpen), on: { click: e => { e.stopPropagation(); this.popOpen ? shut() : open(); } } }, 'Options');
        const away = e => { if (!pop.contains(e.target) && !optBtn.contains(e.target)) shut(); };
        const open = () => { this.popOpen = true; optBtn.setAttribute('aria-expanded', 'true'); this.barEl.appendChild(pop); document.addEventListener('mousedown', away); document.addEventListener('keydown', esc); };
        const esc = e => { if (e.key === 'Escape') shut(); };
        const shut = () => { this.popOpen = false; optBtn.setAttribute('aria-expanded', 'false'); pop.remove(); document.removeEventListener('mousedown', away); document.removeEventListener('keydown', esc); };
        this.barEl.append(...[seg, h('div.sp'), t.view === 'java' || t.view === 'bytecode' ? optBtn : null,
          h('button.btn.xs', { on: { click: e => copy(this.currentText(), e.currentTarget) } }, h('span.lbl', 'Copy')),
          h('button.btn.xs', { on: { click: () => this.app.openDownloads() } }, 'Download')].filter(Boolean));
        if (this.popOpen && (t.view === 'java' || t.view === 'bytecode')) open(); else this.popOpen = false;
      } else {
        const isText = f.entry.type === 'text';
        const seg = h('div.seg', [['auto', isText ? 'Text' : /png|jpeg|gif/.test(f.entry.type) ? 'Preview' : 'Info'], ['hex', 'Hex']].map(([k, l]) => h('button' + (t.view === k ? '.on' : ''), { on: { click: () => { t.view = k; this.renderView(); } } }, l)));
        this.barEl.append(seg, h('span.dim.small', fmtBytes(f.entry.size)), h('div.sp'),
          isText ? h('button.btn.xs', { on: { click: e => copy(this.currentText(), e.currentTarget) } }, h('span.lbl', 'Copy')) : null,
          h('button.btn.xs', { on: { click: () => this.downloadCurrent() } }, 'Download'));
      }
    }
    yarnTargets() { const rows = this.report.versions.rows.filter(r => r.obf && (r.status === true || r.status === 'warn')).map(r => r.v); return rows.length ? rows.slice(-3) : ['1.21.11']; }

    async setMappings(choice) {
      if (choice === 'file') {
        const inp = h('input', { type: 'file', accept: '.tiny,.txt,.tsrg,.srg,.csrg,.map,.mappings,.jar', on: { change: async () => {
          const file = inp.files[0]; if (!file) return;
          let text;
          if (/\.jar$/i.test(file.name)) { const z = root.UZipLite ? null : null; toast('Unzipping mapping jar…'); const buf = new Uint8Array(await file.arrayBuffer()); text = await this.app.unzipText(buf, /mappings\/mappings\.tiny$|\.tiny$|\.tsrg$/); }
          else text = await file.text();
          try { const r = await this.app.api('mappings', { scanId: this.scanId, source: 'text', text, label: file.name }); this.afterMap(r, 'file'); } catch (e) { toast(e.message, true); }
        } } });
        inp.click(); return;
      }
      try {
        let r;
        if (choice === 'none') { this.opts.remap = false; this.mapChoice = null; this.cache.clear(); this.statusEl.lastChild.textContent = 'Names: as compiled'; this.renderView(); return; }
        if (choice === 'builtin') r = await this.app.api('mappings', { scanId: this.scanId, source: 'builtin' });
        else if (choice.startsWith('yarn:')) { toast('Downloading Yarn ' + choice.slice(5) + ' from maven.fabricmc.net…'); r = await this.app.api('mappings', { scanId: this.scanId, source: 'yarn', gameVersion: choice.slice(5) }); }
        this.afterMap(r, choice);
      } catch (e) { toast('Mappings failed: ' + e.message, true); }
    }
    afterMap(r, choice) { this.opts.remap = !!r; this.mapChoice = choice; this.mapLabel = r && r.label; this.cache.clear(); this.statusEl.lastChild.textContent = 'Names: ' + (r ? r.label + ' · ' + fmtNum(r.size) + ' names' : 'as compiled'); toast(r ? 'Using ' + r.label : 'Mappings cleared'); this.renderView(); }

    key(t) { return t.path + '|' + t.view + '|' + JSON.stringify([this.opts.fold, this.opts.emulate, this.opts.inlineLambdas, this.opts.remap, this.opts.rename, this.mapLabel]); }

    async renderView() {
      const t = this.active; this.renderBar(t);
      if (!t) { clear(this.viewEl).appendChild(h('div.empty', h('b', 'No file open'), 'Pick a class or resource from the tree.')); return; }
      const f = t.f; const k = this.key(t); const token = this.tok = {};
      clear(this.viewEl).appendChild(h('div.loading', f.cls && t.view === 'java' ? 'Decompiling ' + dots(f.cls) + '…' : 'Loading…'));
      try {
        let content = this.cache.get(k);
        if (!content) {
          if (f.cls && t.view === 'java') content = await this.app.api('decompile', { scanId: this.scanId, path: f.cls, o: { fold: this.opts.fold, emulate: this.opts.fold, inlineLambdas: this.opts.inlineLambdas, remap: this.opts.remap, rename: this.opts.rename } });
          else if (f.cls && (t.view === 'bytecode' || t.view === 'cp')) content = { text: await this.app.api('bytecode', { scanId: this.scanId, path: f.cls, kind: t.view, clean: t.view === 'bytecode' && this.opts.fold }) };
          else content = { bytes: await this.app.api('entry', { scanId: this.scanId, path: f.path }) };
          this.cache.set(k, content);
        }
        if (token !== this.tok) return;
        this.paint(t, content);
      } catch (e) { if (token === this.tok) clear(this.viewEl).appendChild(h('div.empty', h('b', 'Could not open this file'), e.message)); }
    }

    paint(t, content) {
      const f = t.f; const v = this.viewEl; clear(v);
      this.current = { t, content };
      if (content.text != null) {
        const lines = t.view === 'java' ? HL.java(content.text) : HL.bytecode(content.text);
        const code = h('div.code');
        const frag = document.createDocumentFragment();
        lines.forEach((l, i) => { const row = document.createElement('div'); row.className = 'l'; row.innerHTML = '<span class="g">' + (i + 1) + '</span><span class="c">' + (l || ' ') + '</span>'; frag.appendChild(row); });
        code.appendChild(frag); v.appendChild(code);
        // mark lines with IOC strings
        code.querySelectorAll('.tk-str.ioc').forEach(s => s.closest('.l').classList.add('mark'));
        if (t.view === 'java' && this.opts.outline && content.members) {
          v.appendChild(h('div.outline', content.members.filter(m => m.kind !== 'class').map(m => h('div', { on: { click: () => this.gotoLine(m.line) } }, m.name + (m.kind === 'field' ? '' : '()')))));
        }
        const st = content.stats;
        this.statusEl.firstChild.textContent = t.view === 'java' && st ? st.methods + ' methods · ' + (st.failed ? st.failed + ' failed · ' : '') + (content.decrypted && content.decrypted.length ? content.decrypted.length + ' decrypted strings · ' : '') + (content.cleaned ? this.app.cleanedText(content.cleaned) + ' · ' : '') + lines.length + ' lines' : lines.length + ' lines';
        if (t.goto) { const g = t.goto; t.goto = null; requestAnimationFrame(() => this.goto(g, content)); }
        return;
      }
      const bytes = content.bytes;
      if (t.view === 'hex' || (f.entry.type !== 'text' && !/png|jpeg|gif/.test(f.entry.type) && !f.isJar)) { v.appendChild(this.hexView(bytes, f)); return; }
      if (/png|jpeg|gif/.test(f.entry.type)) {
        const url = URL.createObjectURL(new Blob([bytes], { type: 'image/' + f.entry.type }));
        const img = h('img', { src: url, alt: f.path, on: { load: () => { this.statusEl.firstChild.textContent = img.naturalWidth + ' × ' + img.naturalHeight + ' px'; } } });
        v.appendChild(h('div.imgview', img)); return;
      }
      if (f.isJar) {
        const nested = (this.report.nested || []).find(n => n.path === f.path);
        v.appendChild(h('div.empty', h('b', 'Nested archive'), nested && nested.report ? 'Scanned: ' + nested.report.verdict.verdict + ' (' + nested.report.verdict.score + '/100), ' + nested.report.stats.classes + ' classes. Its files are in the tree under ' + f.path + '.' : 'This archive was not scanned (depth limit).'));
        return;
      }
      let text = new TextDecoder().decode(bytes);
      if (/\.json$|\.mcmeta$/i.test(f.path)) { try { text = JSON.stringify(JSON.parse(text), null, 2); } catch (e) {} }
      const lines = HL.forName(f.path, text);
      const code = h('div.code');
      lines.slice(0, 20000).forEach((l, i) => { const row = document.createElement('div'); row.className = 'l'; row.innerHTML = '<span class="g">' + (i + 1) + '</span><span class="c">' + (l || ' ') + '</span>'; code.appendChild(row); });
      v.appendChild(code);
      this.statusEl.firstChild.textContent = lines.length + ' lines';
      if (t.goto) { const g = t.goto; t.goto = null; requestAnimationFrame(() => this.goto(g, content)); }
    }

    hexView(bytes, f) {
      const max = Math.min(bytes.length, this.hexLimit || 65536);
      const out = [];
      for (let i = 0; i < max; i += 16) {
        let hex = '', asc = '';
        for (let j = 0; j < 16; j++) { if (i + j < max) { const b = bytes[i + j]; hex += b.toString(16).padStart(2, '0') + (j === 7 ? '  ' : ' '); asc += b >= 32 && b < 127 ? String.fromCharCode(b) : '.'; } else hex += '   ' + (j === 7 ? ' ' : ''); }
        out.push('<span class="o">' + i.toString(16).padStart(8, '0') + '</span>  ' + hex + ' <span class="a">' + HL.esc(asc) + '</span>');
      }
      const box = h('div', h('div.hex', { html: out.join('\n') }));
      if (bytes.length > max) box.appendChild(h('div', { style: { padding: '10px 14px' } }, h('button.btn.sm', { on: { click: () => { this.hexLimit = (this.hexLimit || 65536) * 4; this.paint(this.current.t, this.current.content); } } }, 'Show more (' + fmtBytes(bytes.length - max) + ' left)')));
      this.statusEl.firstChild.textContent = fmtBytes(bytes.length);
      return box;
    }

    goto(g, content) {
      let line = g.line || null;
      if (!line && g.method && content.members) {
        const m = content.members.find(m => m.kind === 'method' && m.name === g.method && (!g.d || m.desc === g.d)) || content.members.find(m => m.kind === 'method' && m.name === g.method);
        if (m) line = m.line;
      }
      if (g.find) {
        const rows = Array.from(this.viewEl.querySelectorAll('.code .l'));
        const needle = String(g.find).slice(0, 60);
        let idx = -1;
        const startIdx = line ? line - 1 : 0;
        for (let i = startIdx; i < rows.length; i++) if (rows[i].textContent.includes(needle)) { idx = i; break; }
        if (idx < 0) for (let i = 0; i < rows.length; i++) if (rows[i].textContent.includes(needle)) { idx = i; break; }
        if (idx >= 0) line = idx + 1;
      }
      if (line) this.gotoLine(line);
    }
    gotoLine(n) {
      const row = this.viewEl.querySelectorAll('.code .l')[n - 1]; if (!row) return;
      this.viewEl.scrollTop = row.offsetTop - this.viewEl.clientHeight / 3;
      row.classList.remove('flash'); void row.offsetWidth; row.classList.add('flash');
    }

    currentText() { const c = this.current; return !c ? '' : c.content.text != null ? c.content.text : new TextDecoder().decode(c.content.bytes); }
    downloadCurrent() {
      const c = this.current; if (!c) return; const t = c.t;
      if (c.content.text != null) { const pub = t.view === 'java' && /^(?:[\w@ ]+ )?(?:class|interface|enum|record|@interface) ([\w$]+)/m.exec(c.content.text); download((pub ? pub[1] : simple(t.path).replace(/\.class$/, '')) + (t.view === 'java' ? '.java' : '.txt'), c.content.text, 'text/plain'); }
      else download(simple(t.path), c.content.bytes);
    }

    async search(q, mode) {
      if (!q) { this.renderTree(); return; }
      clear(this.treeEl).appendChild(h('div.loading', mode === 'code' ? 'Decompiling everything and searching…' : 'Searching…'));
      try {
        if (mode === 'regex') new RegExp(q);
        const res = await this.app.api('search', { scanId: this.scanId, q, mode: mode === 'regex' ? 'regex' : mode === 'code' ? 'code' : 'text' });
        clear(this.treeEl);
        this.treeEl.appendChild(h('div', { style: { padding: '4px 10px 8px', display: 'flex' } }, h('span.dim', fmtNum(res.length) + (res.length === 1 ? ' result' : ' results')), h('span.sp'), h('button.link', { on: { click: () => { this.filterIn.value = ''; this.filter = ''; this.renderTree(); } } }, 'Back to files')));
        for (const r of res.slice(0, 600)) {
          const target = r.kind === 'class' ? r.value : r.kind === 'code' ? r.cls : r.locs && r.locs[0] && r.locs[0].cls;
          const loc = r.kind === 'code' ? { line: r.line } : r.locs && r.locs[0] ? { method: r.locs[0].m, find: r.kind === 'string' ? r.value : simple(r.value).split('.').pop() } : null;
          this.treeEl.appendChild(h('div.n.hit', { on: { click: () => { if (target) this.open(target, loc); else if (r.locs && r.locs[0] && r.locs[0].file) this.open(r.locs[0].file, { find: r.value }); } } },
            h('div.dim', target ? simple(target) : r.kind), h('div.mono', r.kind === 'class' || r.kind === 'call' ? dots(r.value) : r.value)));
        }
      } catch (e) { clear(this.treeEl).appendChild(h('div.empty', h('b', 'Search failed'), e.message)); }
    }
  }
  root.CodeExplorer = CodeExplorer;
})(window);
