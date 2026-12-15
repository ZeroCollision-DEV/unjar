/* Unjar — application shell: routing, scanning, report views, reference pages. */
(function () {
  'use strict';
  const { h, $, $$, clear, icon, fmtBytes, fmtNum, dots, simple, ago, toast, copy, copyBtn, modal, confirmModal, download, esc } = UI;

  // ------------------------------------------------------------------ settings
  const DEFAULTS = { online: true, autoRemap: true, emulate: true, budget: 12, theme: 'dark', history: true, scene: 'auto', customRules: '' };
  const settings = Object.assign({}, DEFAULTS, JSON.parse(localStorage.getItem('unjar.settings') || '{}'));
  const saveSettings = () => localStorage.setItem('unjar.settings', JSON.stringify(settings));
  const applyTheme = () => { document.documentElement.dataset.theme = settings.theme; };
  applyTheme();

  // ------------------------------------------------------------------ worker api
  let worker = null; let reqId = 0; const pending = new Map(); let progressCb = null;
  function startWorker() {
    worker = new Worker('js/worker.js');
    worker.onmessage = ev => {
      const d = ev.data;
      if (d.progress) { progressCb && progressCb(d); return; }
      const p = pending.get(d.id); if (!p) return; pending.delete(d.id);
      d.ok ? p.res(d.data) : p.rej(Object.assign(new Error(d.data.message), { stack: d.data.stack }));
    };
    worker.onerror = e => { for (const p of pending.values()) p.rej(new Error(e.message || 'Worker crashed')); pending.clear(); };
  }
  startWorker();
  const api = (type, args, transfer) => new Promise((res, rej) => { const id = ++reqId; pending.set(id, { res, rej }); worker.postMessage({ id, type, args }, transfer || []); });

  // ------------------------------------------------------------------ history (IndexedDB)
  const DB = {
    db: null,
    open() { if (this.db) return Promise.resolve(this.db); return new Promise((res, rej) => { const r = indexedDB.open('unjar', 1); r.onupgradeneeded = () => r.result.createObjectStore('scans', { keyPath: 'id' }); r.onsuccess = () => { this.db = r.result; res(this.db); }; r.onerror = () => rej(r.error); }); },
    async tx(mode, fn) { const db = await this.open(); return new Promise((res, rej) => { const t = db.transaction('scans', mode); const s = t.objectStore('scans'); const out = fn(s); t.oncomplete = () => res(out && out.result !== undefined ? out.result : out); t.onerror = () => rej(t.error); }); },
    put(rec) { return this.tx('readwrite', s => s.put(rec)); },
    get(id) { return this.tx('readonly', s => s.get(id)); },
    del(id) { return this.tx('readwrite', s => s.delete(id)); },
    clear() { return this.tx('readwrite', s => s.clear()); },
    all() { return this.tx('readonly', s => s.getAll()); }
  };

  // ------------------------------------------------------------------ state
  const state = { report: null, scanId: null, file: null, code: null, tab: 'overview', bytes: null };
  const app = { api, unzipText, openCode, state };
  window.UnjarApp = app;

  // ------------------------------------------------------------------ chrome
  const main = $('#main');
  const toggleTheme = () => { settings.theme = settings.theme === 'dark' ? 'light' : 'dark'; saveSettings(); applyTheme(); setScene(location.hash.replace(/^#\/?/, '').split('/')[0]); };
  function header() {
    const navs = [['#/', 'Scan'], ['#/history', 'History'], ['#/families', 'Malware families'], ['#/docs', 'How it works']];
    document.body.prepend(h('header.top', h('div.wrap',
      h('a.brand', { href: '#/' }, UJar.jar(null, { size: 1 }), h('span', 'Unjar')),
      h('nav.nav', { 'aria-label': 'Main' }, navs.map(([href, l]) => h('a', { href, 'data-nav': href }, l))),
      h('div.sp'),
      h('div.top-actions',
        h('button.ibtn', { title: 'Search (Ctrl K)', 'aria-label': 'Search', on: { click: openPalette } }, icon('search')),
        h('button.ibtn', { title: 'Light or dark', 'aria-label': 'Switch between light and dark', on: { click: toggleTheme } }, icon('sun')),
        h('button.ibtn', { title: 'Settings', 'aria-label': 'Settings', on: { click: openSettings } }, icon('gear'))))));
  }
  function setScene(page) {
    if (page === 'scan') UScene.set('cave', 'full');
    else if (!page) UScene.set(UScene.home(settings.theme), 'hero');
    else UScene.set(null, 'none');
  }
  function markNav() { const r = '#/' + (location.hash.replace(/^#\/?/, '').split('/')[0] || ''); $$('.nav a').forEach(a => a.classList.toggle('on', a.dataset.nav === r || (/^#\/(report|scan)$/.test(r) && a.dataset.nav === '#/'))); }
  function footer() {
    return h('footer.foot', h('div.wrap',
      h('span', 'A clean result is not a guarantee. Only install mods from sources you trust.'),
      h('nav', { 'aria-label': 'More' }, [['#/rules', 'Detection rules'], ['#/versions', 'Supported versions'], ['#/docs/privacy', 'Privacy'], ['#/docs/limits', 'Limitations']].map(([href, l]) => h('a', { href }, l)))));
  }
  /** A titled part of a page. opts: {count, side: control} */
  function sec(title, opts, ...kids) {
    return h('section', h('div.sec-h', h('h2', title, opts && opts.count != null ? h('span.count', fmtNum(opts.count)) : null), h('span.sp'), opts && opts.side), kids);
  }

  // ------------------------------------------------------------------ files
  function pickFile() {
    const inp = h('input', { type: 'file', accept: '.jar,.zip,.class,.litemod,.mrpack', on: { change: () => inp.files[0] && scanFile(inp.files[0]) } });
    inp.click();
  }
  async function unzipText(buf, re) {
    const z = await import_zip(); const archive = z.open(buf);
    const e = archive.entries.find(e => re.test(e.name)); if (!e) throw new Error('No mapping file inside the jar');
    return new TextDecoder().decode(await e.read());
  }
  let zipLoaded = null;
  function import_zip() { if (window.UZip) return Promise.resolve(window.UZip); if (!zipLoaded) zipLoaded = new Promise((res, rej) => { const s = h('script', { src: 'js/zip.js', on: { load: () => res(window.UZip), error: rej } }); document.head.appendChild(s); }); return zipLoaded; }

  async function scanFile(file, fromHistory) {
    if (file.size > 512 * 1024 * 1024) { toast('That file is over 512 MB', true); return; }
    const buf = new Uint8Array(await file.arrayBuffer());
    return scanBytes(buf, file.name, fromHistory);
  }
  async function scanBytes(buf, name, fromHistory) {
    location.hash = '#/scan';
    const scanId = 's' + Date.now();
    const view = renderScanning(name, buf.length);
    progressCb = d => { if (d.scanId === scanId) view.set(d.pct, d.msg); };
    if (state.scanId) api('drop', { scanId: state.scanId }).catch(() => {});
    const copyBuf = buf.slice();
    try {
      const report = await api('analyze', { scanId, name, buffer: copyBuf.buffer, opts: { online: settings.online, emulate: settings.emulate, deepBudgetMs: settings.budget * 1000, autoRemap: settings.autoRemap } }, [copyBuf.buffer]);
      applyCustomRules(report);
      view.set(100, 'Done');
      state.report = report; state.scanId = scanId; state.bytes = buf; state.code = null; state.tab = 'overview'; state.rendered = null;
      if (settings.history && !fromHistory) saveHistory(report, buf).catch(() => {});
      location.hash = '#/report';
      route();
    } catch (e) {
      console.error(e);
      clear(main).appendChild(h('div.scanning', UJar.jar(null, { size: 6 }), h('h1', 'Could not scan ' + name), h('p.dim', { style: { marginTop: '8px' } }, e.message), h('div.acts', h('button.btn.pri', { on: { click: pickFile } }, 'Choose another file'), h('a.btn', { href: '#/' }, 'Back'))));
    }
  }
  async function trySample() {
    try {
      const resp = await fetch('assets/samples/unjar-sample-webhook.jar');
      if (!resp.ok) throw new Error('HTTP ' + resp.status);
      // fromHistory=true keeps the sample out of scan history
      await scanBytes(new Uint8Array(await resp.arrayBuffer()), 'unjar-sample-webhook.jar', true);
    } catch (e) { toast('Could not load the sample: ' + e.message, true); }
  }
  async function saveHistory(r, buf) {
    const rec = { id: r.hashes.sha256, name: r.file, size: r.size, time: Date.now(), verdict: r.verdict.verdict, score: r.verdict.score, loader: r.meta.loader, modId: r.meta.id, version: r.meta.version, families: r.families.filter(f => !f.partial).map(f => f.name), webhooks: r.iocs.webhooks.length, bytes: buf.length <= 40 * 1024 * 1024 ? buf : null };
    await DB.put(rec);
    recent.add({ id: rec.id, name: rec.name, time: rec.time, verdict: rec.verdict });
  }

  function applyCustomRules(report) {
    const lines = (settings.customRules || '').split('\n').map(l => l.trim()).filter(l => l && !l.startsWith('#'));
    for (const l of lines) {
      const m = /^(critical|high|medium|low|info)\s*\|\s*(.+?)\s*\|\s*\/(.+)\/([gimsuy]*)$/i.exec(l);
      if (!m) continue;
      let re; try { re = new RegExp(m[3], m[4].replace('g', '')); } catch (e) { continue; }
      const ev = report.strings.filter(s => re.test(s.value)).slice(0, 20).map(s => ({ value: s.value, locs: s.locs, decrypted: s.decrypted }));
      if (ev.length) report.findings.push({ id: 'custom-' + m[2].toLowerCase().replace(/\W+/g, '-'), sev: m[1].toLowerCase(), cat: 'custom', catName: 'Your rules', title: m[2], desc: 'Matched your custom rule /' + m[3] + '/' + m[4] + '.', fp: 'Defined in Settings.', evidence: ev, custom: true });
    }
    const order = { critical: 0, high: 1, medium: 2, low: 3, info: 4 };
    report.findings.sort((a, b) => order[a.sev] - order[b.sev]);
  }

  // ------------------------------------------------------------------ scanning view
  function renderScanning(name, size) {
    const jar = UJar.jar(null, { size: 8, fill: true }), step = h('div.step', 'Reading the file'), pct = h('div.pct.px', '0%');
    let shown = 0;
    clear(main).appendChild(h('div.scanning.busy', jar, pct, h('h1', name), step,
      size > 15 * 1024 * 1024 ? h('p.dim.small', { style: { marginTop: '12px' } }, 'This is a large file (' + fmtBytes(size) + '), so it can take up to a minute.') : null));
    return { set(p, msg) { if (p != null) { shown = Math.max(shown, Math.min(100, p)); jar.level(shown); pct.textContent = Math.round(shown) + '%'; } if (msg) step.textContent = /nested:/.test(msg) ? 'Checking jars inside this file' : msg; } };
  }

  // ------------------------------------------------------------------ recent scans (names only; the files are in IndexedDB)
  const recent = {
    get() { try { return JSON.parse(localStorage.getItem('unjar.recent') || '[]'); } catch (e) { return []; } },
    set(l) { localStorage.setItem('unjar.recent', JSON.stringify(l.slice(0, 5))); },
    add(x) { this.set([x, ...this.get().filter(y => y.id !== x.id)]); },
    drop(id) { this.set(id ? this.get().filter(y => y.id !== id) : []); }
  };
  async function reopen(id) {
    const x = await DB.get(id).catch(() => null);
    if (!x) { recent.drop(id); toast('That scan is no longer saved', true); route(); return; }
    if (!x.bytes) { toast('This file was too large to keep. Scan it again.', true); return; }
    scanBytes(new Uint8Array(x.bytes), x.name, true);
  }
  const histRow = (x, extra) => h('div.hist', { role: 'button', tabindex: '0', on: { click: () => reopen(x.id), keydown: e => { if (e.key === 'Enter' && e.target === e.currentTarget) reopen(x.id); } } },
    UJar.forVerdict(x.verdict, { size: 1 }), h('div.nm', { title: x.name }, x.name), verdictTag(x.verdict), h('span.ago', ago(x.time)), extra || null);

  // ------------------------------------------------------------------ home
  const FAQ = [
    ['Is my file uploaded?', 'No. The jar is opened by JavaScript in this tab. If the Modrinth check is on, only the file\'s SHA-1 hash is sent to modrinth.com.'],
    ['Can a clean result be wrong?', 'Yes. Unjar never runs the mod for real (its sandbox only pretends), so it can miss code that is downloaded later or hidden in native libraries. Treat "no threats found" as "nothing found", and stick to Modrinth, CurseForge and the developer\'s own page.'],
    ['Why does a mod I trust have findings?', 'Many good mods use networking, reflection or files. Unjar lists that so you can see it. The verdict mostly depends on combinations that stealers use, such as reading your login token and sending it to a webhook.'],
    ['Does it work on obfuscated mods?', 'Usually. Unjar decrypts strings, restores scrambled control flow, resolves hidden calls and gives destroyed names readable replacements. Some protectors still defeat parts of it, and code turned into native libraries cannot be read.'],
    ['What is the sample?', 'A fake mod made for Unjar. It hides a Discord webhook behind encryption and looks up the login token. It has no entry point and its code is switched off, so it does nothing if you run it.']
  ];
  function renderHome() {
    const drop = h('div.slot', { tabindex: '0', role: 'button', 'aria-label': 'Choose a file to scan', on: { click: pickFile, keydown: e => { if (e.key === 'Enter' || e.key === ' ') { e.preventDefault(); pickFile(); } } } },
      UJar.jar(null, { size: 7 }),
      h('div', h('div.t1', 'Drop a mod in here'), h('div.t2', '.jar, .zip, .class or .mrpack'), h('span.btn.pri', 'Choose a file')));
    let dragN = 0;
    drop.addEventListener('dragenter', e => { e.preventDefault(); dragN++; drop.classList.add('over'); });
    drop.addEventListener('dragover', e => e.preventDefault());
    drop.addEventListener('dragleave', () => { if (--dragN <= 0) { dragN = 0; drop.classList.remove('over'); } });
    drop.addEventListener('drop', () => { dragN = 0; drop.classList.remove('over'); });
    const last = settings.history ? recent.get() : [];
    clear(main).append(h('div.hero',
      h('h1.px', 'What\'s in the jar?'),
      h('div.panel', h('p.lede', 'Check a Minecraft mod before you install it. Unjar never runs it for real. It opens the file, shows you the source code and finds stealers and webhooks.'),
      drop,
      h('div.slot-note', h('span', 'Your file stays on this computer.'), h('button.link', { on: { click: trySample } }, 'No mod at hand? Try a harmless sample')))),
      h('div.home',
      last.length ? h('section', h('div.sec-h', h('h2', 'Recent scans'), h('span.sp'), h('a.link', { href: '#/history' }, 'All scans')), h('div.box', last.map(x => histRow(x)))) : null,
      h('div.facts', [['Opens the code', 'Every class turned back into Java, obfuscation undone.'], ['Runs it safely', 'Starts the mod on a pretend computer and watches what it tries.'], ['Stays on your PC', 'Nothing is uploaded. It all runs in this tab.']].map(([t, d]) => h('div', h('b', t), h('span', d))))),
      footer());
  }

  // ------------------------------------------------------------------ report
  const TABS = [['overview', 'Overview'], ['findings', 'Findings'], ['sandbox', 'Sandbox'], ['code', 'Code'], ['strings', 'Strings'], ['network', 'Network'], ['metadata', 'Details']];
  const DETAILS = [['metadata', 'Mod info'], ['archive', 'Files'], ['versions', 'Versions'], ['capabilities', 'Capabilities'], ['mixins', 'Mixins'], ['technical', 'Technical'], ['diff', 'Compare']];
  const ALIAS = { families: 'findings', webhooks: 'network', details: 'metadata' }; // older links
  const topOf = t => DETAILS.some(d => d[0] === t) ? 'metadata' : t;
  const VERDICT_TEXT = {
    malicious: ['Malicious', 'Do not run this file. It behaves like malware.'],
    suspicious: ['Suspicious', 'This file does risky things that mods rarely need. Read the findings before you use it.'],
    review: ['Worth a look', 'Nothing clearly malicious, but a few things deserve a look.'],
    clean: ['No threats found', 'Nothing malicious was found. That is not a guarantee.']
  };
  const VSEV = { malicious: 'critical', suspicious: 'high', review: 'medium', clean: 'ok' };
  const verdictTag = v => h('span.sev.' + VSEV[v], VERDICT_TEXT[v][0]);
  const SEV_NAME = { critical: 'Critical', high: 'High', medium: 'Medium', low: 'Low', info: 'Note' };

  function renderReport(tab) {
    const r = state.report;
    if (!r) { location.hash = '#/'; return; }
    tab = ALIAS[tab] || tab;
    state.tab = TABS.concat(DETAILS).some(t => t[0] === tab) ? tab : 'overview';
    if (state.rendered === r && $('#tabbody')) { switchTab(r); return; }
    const v = r.verdict, m = r.meta;
    const iconBox = h('div.rh-icon', UJar.jar(null, { size: 2 }));
    if (r.iconPath) api('entry', { scanId: state.scanId, path: r.iconPath }).then(b => { clear(iconBox).appendChild(h('img', { src: URL.createObjectURL(new Blob([b], { type: 'image/png' })), alt: '' })); }).catch(() => {});
    const risky = r.findings.filter(f => f.sev !== 'info' && !f.id.startsWith('family-')).length;
    const tabs = h('div.tabs', { role: 'tablist' }, TABS.map(([k, l]) => h('button', { role: 'tab', 'data-tab': k, on: { click: () => { location.hash = '#/report/' + k; } } }, l, k === 'findings' && risky ? h('span.n', risky) : null)));
    const named = m.name && m.name !== r.file;
    const head = h('div.rep-head', h('div.wrap',
      h('div.rh-top', iconBox, h('div', h('h1', named ? m.name + (m.version && m.version.length < 24 ? ' ' + m.version : '') : r.file),
        h('div.rh-sub', h('span.rh-v', verdictTag(v.verdict), ' · '), [named ? r.file : null, fmtBytes(r.size)].filter(Boolean).join(', '))),
        h('div.rh-actions', h('button.btn', { on: { click: () => exportMenu() } }, 'Export'), h('button.btn', { on: { click: pickFile } }, 'Scan another')))));
    clear(main).append(head, h('div.tabbar', h('div.wrap', tabs)), h('div.rep-body', h('div.wrap', h('div#tabbody'))));
    state.rendered = r;
    switchTab(r, true);
  }
  function switchTab(r, first) {
    const tabs = $('.tabbar .tabs'), top = topOf(state.tab);
    tabs.querySelectorAll('button').forEach(b => { const on = b.dataset.tab === top; b.classList.toggle('on', on); b.setAttribute('aria-selected', String(on)); });
    const on = tabs.querySelector('button.on');
    if (on && !first) { const tl = tabs.getBoundingClientRect(), bl = on.getBoundingClientRect(); if (bl.left < tl.left || bl.right > tl.right) on.scrollIntoView({ block: 'nearest', inline: 'center' }); }
    const old = $('#tabbody'), tb = h('div#tabbody');
    old.replaceWith(tb);
    if (!first) { const hd = $('.rep-head'), y = hd.offsetTop + hd.offsetHeight + 18 - $('.top').offsetHeight; if (window.scrollY > y) window.scrollTo(0, y); }
    let into = tb;
    if (top === 'metadata') {
      into = h('div.stack');
      const skip = k => k === 'mixins' && !r.mixins.length && !r.mixinConfigs.length;
      tb.appendChild(h('div.side', h('nav.subnav', { 'aria-label': 'Details' }, DETAILS.filter(([k]) => !skip(k) || state.tab === k).map(([k, l]) => h('a' + (k === state.tab ? '.on' : ''), { href: '#/report/' + k }, l))), into));
    }
    const R = { overview: tabOverview, findings: tabFindings, sandbox: tabSandbox, network: tabNetwork, strings: tabStrings, code: tabCode, mixins: tabMixins, capabilities: tabCaps, archive: tabArchive, versions: tabVersions, metadata: tabMeta, technical: tabTechnical, diff: tabDiff };
    try { R[state.tab](into, r); } catch (e) { console.error(e); into.appendChild(h('div.empty', h('b', 'This view failed to load'), e.message)); }
    $('.rep-head').classList.toggle('with-v', state.tab !== 'overview');
    document.title = r.file + ' · Unjar';
  }
  function ranIt() {
    modal({ title: 'If you already ran it', body: h('div', h('p', 'Assume your accounts are exposed. Do this from a different device if you can.'), h('ol',
      h('li', 'Change your Microsoft password, then choose to sign out everywhere in your account\'s security settings.'),
      h('li', 'Change your Discord password. This logs out every device and cancels a stolen token.'),
      h('li', 'Change passwords saved in your browser, starting with your email.'),
      h('li', 'Move any crypto to a new wallet made on a clean device.'),
      h('li', 'Delete the mod and run a full antivirus scan. If anything comes back, reinstall Windows.'),
      h('li', 'Report the file to the site or person you got it from.'))) });
  }
  function loaderName(l) { return String(l).replace(/\bfabric\b/, 'Fabric').replace('quilt', 'Quilt').replace('neoforge', 'NeoForge').replace(/\bforge-legacy\b/, 'Forge (legacy)').replace(/\bforge\b/, 'Forge').replace('bukkit', 'Bukkit/Spigot').replace('paper', 'Paper').replace('velocity', 'Velocity').replace('bungeecord', 'BungeeCord').replace('library', 'Java library').replace('fabric-loader', 'Fabric Loader').replace('minecraft', 'Minecraft'); }
  function verdictSentence(r) {
    const base = VERDICT_TEXT[r.verdict.verdict][1], fam = r.families.filter(f => !f.partial);
    if (fam.length) return 'This matches ' + fam.map(f => f.name).join(' and ') + ', a known malware family. Do not run it.';
    const note = trustNote(r); return note ? base + ' ' + note : base;
  }
  function trustNote(r) {
    const v = r.verdict, t = v.trust;
    if (!t || t.level === 'none' || v.base === v.score) return '';
    return 'Score lowered from ' + v.base + ' to ' + v.score + ' because this exact file is on Modrinth' + (t.level === 'full' ? ' under an established project.' : '. The reduction is small because ' + t.why + '.');
  }

  function openCode(target, loc) {
    state.pendingCode = { target, loc };
    if (state.tab === 'code' && state.code) { state.code.open(target, loc); state.pendingCode = null; }
    else location.hash = '#/report/code';
  }
  function locChip(l) {
    if (!l) return null;
    if (l.file) return h('span.loc', { title: l.file, on: { click: () => openCode(l.file, {}) } }, l.file);
    const label = dots(simple(l.cls)) + (l.m ? '.' + l.m + (l.m === '<clinit>' || l.m === '<init>' ? '' : '()') : l.field ? '.' + l.field : '');
    return h('span.loc', { title: dots(l.cls), on: { click: e => { e.stopPropagation(); openCode(l.cls, { method: l.m, d: l.d, find: l._find }); } } }, label);
  }
  const locsOf = (locs, find, max) => (locs || []).slice(0, max || 6).map(l => locChip(Object.assign({}, l, { _find: find })));

  const kvs = pairs => pairs.filter(([, v]) => v != null && v !== '').flatMap(([k, v]) => [h('div.k', k), v instanceof Node ? v : h('div', String(v))]);
  const copyable = (v, show) => h('div.copyable', h('span.mono', { style: { minWidth: 0 } }, show || v), copyBtn(v, null, '.xs.ghost'));

  // ---- overview
  /** Score as a row of ten blocks, like a meter in a game. */
  function meter(score, verdict) {
    const full = Math.floor(score / 10), part = score % 10;
    return h('div.meter.m-' + verdict, { role: 'img', 'aria-label': 'Risk ' + score + ' out of 100' }, Array.from({ length: 10 }, (_, i) => h('i' + (i < full ? '.on' : i === full && part >= 5 ? '.half' : ''))));
  }
  function whyScore(r) {
    const v = r.verdict, parts = (v.parts || []).filter(p => p.points > 0);
    const conf = { high: 'High', medium: 'Medium', low: 'Low' }[v.confidence] || 'Medium';
    const max = Math.max(1, ...parts.map(p => p.points));
    return h('div.why',
      h('div.why-top', meter(v.score, v.verdict), h('div', h('b', 'Confidence: ' + conf), h('span.dim', v.confidenceWhy || ''))),
      parts.length ? h('div.why-rows', parts.slice(0, 6).map(p => h('div.why-row', h('span', p.label), h('span.bar', h('i', { style: { width: Math.max(4, Math.round(100 * p.points / max)) + '%' } })), h('span.num', (p.points > 0 ? '+' : '') + p.points), h('span.dim.small', p.findings ? p.findings + (p.findings === 1 ? ' finding' : ' findings') + (p.seen ? ', ' + p.seen + ' seen running' : '') : '')))) : h('p.dim', 'Nothing added to the score.'),
      trustNote(r) ? h('p.dim.small', trustNote(r)) : null);
  }
  const RUN_WHEN = ['when the game starts (static setup)', 'when the game starts', 'before the game loads', 'when Java starts (agent)', 'in a background thread', 'on a timer', 'when the game closes', 'when opened by double-click', 'when run on its own', 'when one of its classes is first used', 'not reached from startup'];
  function eventRow(e) {
    return h('div.evt', h('span.sev.' + (e.sev === 'info' ? 'info' : e.sev), SEV_NAME[e.sev]), h('div', { style: { minWidth: 0 } }, h('div.evt-t', e.title, e.count > 2 ? h('span.dim', ' ×' + e.count) : null), e.detail ? h('div.ev-v', e.detail.length > 400 ? e.detail.slice(0, 400) + '…' : e.detail) : null, e.at ? h('div.ev-locs', locChip({ cls: e.at.cls, m: e.at.m })) : null));
  }
  function tabOverview(tb, r) {
    const left = h('div.stack'), m = r.meta, v = r.verdict;
    tb.appendChild(h('div.verdict.v-' + v.verdict,
      UJar.forReport(r, { size: 6 }), h('div', h('h2.px', VERDICT_TEXT[v.verdict][0]), h('p', verdictSentence(r)), v.verdict === 'malicious' || v.verdict === 'suspicious' ? h('button.link', { on: { click: ranIt } }, 'I already ran it. What now?') : null),
      h('div.score', { title: 'Higher is worse. 22 and up is worth a look, 45 and up is suspicious, 80 and up is malicious.' }, h('b.px', String(v.score)), 'risk out of 100')));
    const fam = r.families.filter(f => !f.partial);
    if (fam.length) left.appendChild(sec('What it does', null, h('p', { style: { color: 'var(--fg-1)' } }, (UFamilies.FAMILIES.find(x => x.id === fam[0].id) || fam[0]).plain || fam[0].summary), h('a.link', { href: '#/report/findings', style: { display: 'inline-block', marginTop: '6px' } }, 'See the evidence')));
    if (r.iocs.webhooks.length) left.appendChild(sec(r.iocs.webhooks.length === 1 ? 'Webhook' : 'Webhooks', { side: r.iocs.webhooks.length > 2 ? h('a.link', { href: '#/report/network' }, 'All ' + r.iocs.webhooks.length) : null }, h('div.box', r.iocs.webhooks.slice(0, 2).map(hookCard))));
    left.appendChild(sec('Why this score', null, h('div.box.pad', whyScore(r))));
    const b = r.behaviour, risky = e => e.sev === 'critical' || e.sev === 'high' || e.sev === 'medium';
    const seen = b && b.events ? b.events.filter(e => risky(e) && e.when !== 'not reached from startup') : [], direct = b && b.events ? b.events.filter(e => (e.sev === 'critical' || e.sev === 'high') && e.when === 'not reached from startup') : [];
    if (b && b.events) left.appendChild(sec('Seen in the sandbox', { side: h('a.link', { href: '#/report/sandbox' }, 'Full run') },
      h('div.box', seen.length ? seen.slice(0, 4).map(eventRow) : direct.length ? [h('div.box-note', 'Nothing ran on its own at startup' + (b.entries && b.entries.length ? '' : ' (the mod has no startup code)') + '. Running its methods directly showed:')].concat(direct.slice(0, 4).map(eventRow))
        : h('div.empty.sm', h('b', 'Nothing risky happened'), b.entries && b.entries.length ? 'Its startup code ran without touching anything sensitive.' : 'The mod has no startup code the sandbox could run.'))));
    const top = r.findings.filter(f => f.sev !== 'info' && !f.id.startsWith('family-'));
    left.appendChild(sec(top.length > 5 ? 'Main findings' : 'Findings', { side: top.length > 5 ? h('a.link', { href: '#/report/findings' }, 'All ' + top.length) : null },
      h('div.box', top.length ? top.slice(0, 5).map(f => findingRow(f)) : h('div.empty', h('b', 'No risky behaviour found')))));
    const RANK = ['webhook', 'telegram', 'url', 'command', 'ip', 'registry', 'wallet', 'path'];
    const rank = s => { const i = RANK.findIndex(t => s.tags.includes(t)); return i < 0 ? 99 : i; };
    const dec = r.strings.filter(s => s.decrypted && s.value.length > 4), best = dec.filter(s => rank(s) < 99).sort((a, b) => rank(a) - rank(b)).slice(0, 5);
    if (best.length) left.appendChild(sec('Text it tried to hide', { side: h('a.link', { href: '#/report/strings', on: { click: () => { state.stringsPreset = 'decrypted'; } } }, 'All ' + fmtNum(dec.length)) }, h('div.box', best.map(s => stringRow(s)))));

    const mr = r.modrinth;
    const get = h('section.get', h('div.sec-h', h('h2', 'Source code')), h('div.box.pad',
      h('p', r.deobf && r.deobf.classes ? 'Readable Java for all ' + fmtNum(r.stats.classes) + ' classes, with ' + fmtNum(r.deobf.classes) + ' obfuscated ' + (r.deobf.classes === 1 ? 'class' : 'classes') + ' cleaned up.' : 'Readable Java for all ' + fmtNum(r.stats.classes) + (r.stats.classes === 1 ? ' class.' : ' classes.')),
      h('p.dim.small', 'Plus resources, a Gradle project and this report, in one .zip.'),
      h('div.get-acts', h('button.btn.pri', { on: { click: e => quickSource(e.currentTarget) } }, icon('down'), 'Download source'), h('button.btn.sm.ghost', { on: { click: () => openDownloads() } }, 'More formats'))));
    const right = h('div.stack', get, h('section', h('div.sec-h', h('h2', 'About this file')), h('div.kv', kvs([
      ['Loader', m.loaders.length ? loaderName(m.loaders.join(', ')) : null], ['Minecraft', m.mcRangeRaw], ['Author', m.authors.slice(0, 3).join(', ')],
      ['Modrinth', !mr ? 'Not checked' : mr.found ? h('div', mr.slug ? h('a.link', { href: 'https://modrinth.com/mod/' + mr.slug, target: '_blank', rel: 'noopener' }, mr.title || 'Published there') : 'Published there', mr.downloads ? h('div.dim', fmtNum(mr.downloads) + ' downloads') : null) : mr.error ? 'Could not be reached' : 'This file is not published there'],
      ['Obfuscated', r.obf.obfuscators.length ? 'Yes, ' + r.obf.obfuscators.join(', ') : r.deobf && r.deobf.classes ? 'Yes' : r.obf.nameScore >= 45 ? 'Names only' : 'No'],
      ['SHA-256', copyable(r.hashes.sha256, r.hashes.sha256.slice(0, 16) + '…')]]))));
    tb.appendChild(h('div.cols', left, right));
  }

  // ---- sandbox
  function tabSandbox(tb, r) {
    const b = r.behaviour, st = h('div.stack'); tb.appendChild(st);
    st.appendChild(h('p.lede-sm', 'Unjar started this mod on a pretend computer and wrote down what it tried to do. Nothing real is touched: files, the network, programs and the clipboard are stand-ins that only record the request. Where the code checks something the sandbox cannot know, it tries both answers.'));
    if (!b || b.error || !b.events) { st.appendChild(h('div.box', h('div.empty', h('b', 'The sandbox did not run'), b && b.error ? b.error : 'Turn on "Decrypt hidden text" in Settings and scan again.'))); return; }
    let minor = false;
    const list = h('div.stack.tight');
    const draw = () => {
      clear(list);
      const groups = new Map();
      for (const e of b.events) { if (!minor && (e.sev === 'info' || e.sev === 'low')) continue; const k = e.when || 'when the game starts'; if (!groups.has(k)) groups.set(k, []); groups.get(k).push(e); }
      const keys = [...groups.keys()].sort((a, c) => { const ia = RUN_WHEN.indexOf(a), ic = RUN_WHEN.indexOf(c); return (ia < 0 ? 5 : ia) - (ic < 0 ? 5 : ic); });
      if (!keys.length) list.appendChild(h('div.box', h('div.empty', h('b', 'Nothing risky happened'), b.events.length ? 'Show minor events to see everything it did.' : 'The run finished without touching files, the network or other programs.')));
      for (const k of keys) list.appendChild(h('section', h('h3.when', k.charAt(0).toUpperCase() + k.slice(1), k === 'not reached from startup' ? h('span.dim', ' (run directly: nothing seen calls it on its own)') : null), h('div.box', groups.get(k).map(eventRow))));
    };
    st.appendChild(h('div.sec-h', h('h2', 'What it did'), h('span.sp'), h('label.chk', h('input', { type: 'checkbox', on: { change: e => { minor = e.target.checked; draw(); } } }), 'Show minor events')));
    st.appendChild(list); draw();
    if (b.entries && b.entries.length) st.appendChild(sec('How it starts', { count: b.entries.length }, h('div.box', h('table.tbl', h('thead', h('tr', h('th', 'Entry point'), h('th', 'Kind'), h('th', 'Result'))),
      h('tbody', b.entries.map(e => h('tr', h('td', locChip({ cls: e.cls.replace(/\./g, '/'), m: e.method })), h('td', e.how), h('td', e.status === 'ok' ? 'Ran to the end' : e.status === 'not found' ? 'Method not found' : 'Stopped early (' + e.status + ')'))))))));
    const s = b.stats || {};
    st.appendChild(h('p.dim.small', 'Ran ' + fmtNum(s.methods || 0) + ' methods and ' + fmtNum(s.steps || 0) + ' instructions in ' + fmtNum(s.ms || 0) + ' ms' + (s.callbacks ? ', including ' + s.callbacks + ' registered callbacks' : '') + (s.outOfTime ? '. The time limit was reached, so some code did not run.' : '.')));
  }

  // ---- findings
  function findingRow(f, open) {
    const row = h('div.f' + (open ? '.open' : ''));
    const flip = () => { head.setAttribute('aria-expanded', String(row.classList.toggle('open'))); };
    const head = h('div.f-h', { role: 'button', tabindex: '0', 'aria-expanded': String(!!open), on: { click: flip, keydown: e => { if (e.key === 'Enter' || e.key === ' ') { e.preventDefault(); flip(); } } } }, h('span.sev.' + f.sev, SEV_NAME[f.sev]), h('div.f-t', f.title), h('span.chev', icon('chev')));
    const all = f.evidence || [], ev = h('div.ev');
    const put = l => l.forEach(e => ev.appendChild(h('div.ev-row', h('div', { style: { minWidth: 0 } }, h('div.ev-v', String(e.value)), e.locs && e.locs.length ? h('div.ev-locs', locsOf(e.locs, e.ref ? simple(String(e.value)).split('.').pop() : String(e.value).slice(0, 50), 3)) : null), e.decrypted ? h('span.tag', 'was hidden') : null)));
    put(all.slice(0, 6));
    const more = all.length > 6 ? h('button.link', { style: { paddingTop: '8px' }, on: { click: () => { more.remove(); put(all.slice(6)); } } }, 'Show ' + (all.length - 6) + ' more') : null;
    row.append(head, h('div.f-b', h('p.desc', f.desc), f.fp && !/^(rare|practically none)\.?$/i.test(f.fp) ? h('p.fp', 'Can also mean: ' + f.fp) : null, ev, more));
    return row;
  }
  function tabFindings(tb, r) {
    const full = r.families.filter(f => !f.partial), part = r.families.filter(f => f.partial);
    const st = h('div.stack'); tb.appendChild(st);
    if (full.length) st.appendChild(sec('Known malware', null, full.map(f => familyCard(f, true))));
    const main = r.findings.filter(f => f.sev !== 'info' && !f.id.startsWith('family-')), notes = r.findings.filter(f => f.sev === 'info');
    const list = h('div.box');
    const draw = q => { clear(list); const l = main.filter(f => !q || (f.title + ' ' + f.desc + ' ' + (f.evidence || []).map(e => e.value).join(' ')).toLowerCase().includes(q)); l.forEach(f => list.appendChild(findingRow(f))); if (!l.length) list.appendChild(h('div.empty', main.length ? 'No finding matches that' : h('b', 'No risky behaviour found'))); };
    draw('');
    st.appendChild(sec('Findings', { count: main.length, side: main.length > 8 ? h('input.in', { placeholder: 'Filter', 'aria-label': 'Filter findings', on: { input: e => draw(e.target.value.toLowerCase()) } }) : null }, list));
    if (part.length) st.appendChild(h('details.more', h('summary', 'Weak resemblance to ' + part.map(f => f.name).join(', ')), h('p.dim', { style: { margin: '8px 0 18px' } }, 'Some signs match, but too few to call it that family.'), part.map(f => familyCard(f, true))));
    if (notes.length) st.appendChild(sec('Notes', { count: notes.length }, h('div.box', notes.map(f => findingRow(f)))));
  }

  // ---- families
  function familyCard(f, inReport) {
    const def = UFamilies.FAMILIES.find(x => x.id === f.id) || f;
    const hits = inReport && f.hits || [];
    return h('article.fam', { id: inReport ? null : 'fam-' + def.id }, UJar.forFamily(def.id, { size: 5 }), h('div', h(inReport ? 'h3' : 'h2', def.name), def.aliases && def.aliases.length ? h('div.dim', 'Also called ' + def.aliases.join(', ')) : null, h('p', def.plain || def.summary),
      h('div.meta', [f.confidence ? f.confidence[0].toUpperCase() + f.confidence.slice(1) + (f.confidence === 'confirmed' ? '' : ' confidence') : null, def.kind, def.firstSeen ? 'first seen ' + def.firstSeen : null, f.via ? 'inside ' + f.via : null].filter(Boolean).join(' · ')),
      (def.sources || []).length ? h('div.src', h('span.dim', 'Research:'), def.sources.map(s => h('a.link', { href: s.u, target: '_blank', rel: 'noopener' }, s.t))) : null,
      h('details', h('summary', hits.length ? 'Technical details and ' + hits.length + (hits.length === 1 ? ' matching sign' : ' matching signs') : 'Technical details'), h('p', { style: { marginTop: '8px', color: 'var(--fg-1)', maxWidth: '74ch' } }, def.summary), h('div.ev', hits.slice(0, 30).map(x => h('div.ev-row', h('div', { style: { minWidth: 0 } }, h('div.ev-v', x.label), x.evidence && x.evidence.locs ? h('div.ev-locs', locsOf(x.evidence.locs, x.evidence.value, 3)) : null)))))));
  }

  // ---- webhooks
  function hookCard(w) {
    const res = h('div.hook-res', { role: 'status' });
    const typeName = { discord: 'Discord webhook', 'discord-partial': 'Discord webhook (start of the address only)', slack: 'Slack webhook', guilded: 'Guilded webhook', telegram: 'Telegram bot' }[w.type] || w.type;
    const shown = w.type === 'telegram' ? w.token : w.url;
    return h('div.hook',
      h('div.hook-top', h('b', typeName), w.decrypted ? h('span.tag', w.assembled ? 'was split into pieces' : 'was encrypted') : null, h('span.sp'), locsOf(w.locs, w.type === 'telegram' ? w.token : w.url.slice(0, 40), 1)),
      h('code.hook-url', shown),
      w.note ? h('p.dim', w.note) : null,
      h('div.hook-acts', copyBtn(shown, 'Copy', '.sm'),
        w.type === 'discord' ? h('button.btn.sm', { on: { click: () => checkDiscord(w, res) } }, 'Check if live') : null,
        w.type === 'telegram' ? h('button.btn.sm', { on: { click: () => checkTelegram(w, res) } }, 'Check if live') : null,
        w.type === 'discord' ? h('button.btn.sm.danger', { on: { click: () => deleteDiscord(w, res) } }, 'Delete webhook') : null), res);
  }
  async function checkDiscord(w, out) {
    clear(out).append('Checking…');
    try {
      const resp = await fetch(w.url, { method: 'GET', referrerPolicy: 'no-referrer', credentials: 'omit' });
      if (resp.status === 200) {
        const j = await resp.json();
        const av = j.avatar ? 'https://cdn.discordapp.com/avatars/' + j.id + '/' + j.avatar + '.png?size=64' : null;
        clear(out).appendChild(h('span', av ? h('img', { src: av, alt: '', referrerPolicy: 'no-referrer' }) : null, h('b', { style: { color: 'var(--crit)' } }, 'Still live.'), ' Name "' + (j.name || '') + '", channel ' + j.channel_id + ', server ' + j.guild_id + (j.application_id ? ', app ' + j.application_id : '') + '.'));
      } else if (resp.status === 404) clear(out).appendChild(h('span', h('b', { style: { color: 'var(--ok)' } }, 'Already gone.'), '  Discord says this webhook no longer exists (deleted or never valid).'));
      else if (resp.status === 401) clear(out).appendChild(h('span', h('b', 'Not valid.'), '  The token part is wrong; the webhook ID may exist but this URL cannot use it.'));
      else if (resp.status === 429) clear(out).appendChild(h('span', 'Rate limited by Discord. Try again in a minute.'));
      else clear(out).appendChild(h('span', 'Discord answered HTTP ' + resp.status + '.'));
    } catch (e) { clear(out).appendChild(h('span', 'Request blocked (' + e.message + '). An ad blocker or network filter may be stopping requests to discord.com.')); }
  }
  async function deleteDiscord(w, out) {
    const ok = await confirmModal('Delete this webhook?', h('div', h('p', 'This sends a DELETE request for the webhook below directly to Discord. Once deleted, this copy of the malware can no longer post stolen data to it. It cannot be undone, and anyone who has the URL can do the same.'), h('code.hook-url', { style: { marginTop: '12px' } }, w.url)), 'Delete webhook', true);
    if (!ok) return;
    clear(out).append('Deleting…');
    try {
      const resp = await fetch(w.url, { method: 'DELETE', referrerPolicy: 'no-referrer', credentials: 'omit' });
      if (resp.status === 204) { clear(out).appendChild(h('span', h('b', { style: { color: 'var(--ok)' } }, 'Deleted.'), '  Discord confirmed the webhook was removed.')); toast('Webhook deleted'); }
      else if (resp.status === 404) clear(out).appendChild(h('span', h('b', 'Already gone.'), '  The webhook did not exist any more.'));
      else clear(out).appendChild(h('span', 'Discord answered HTTP ' + resp.status + '. The webhook was not deleted.'));
    } catch (e) { clear(out).appendChild(h('span', 'Request blocked (' + e.message + ').')); }
  }
  async function checkTelegram(w, out) {
    clear(out).append('Checking…');
    try {
      const j = await fetch('https://api.telegram.org/bot' + w.token + '/getMe', { referrerPolicy: 'no-referrer', credentials: 'omit' }).then(x => x.json());
      if (j.ok) clear(out).appendChild(h('span', h('b', { style: { color: 'var(--crit)' } }, 'Still live.'), ' Bot @' + j.result.username + ' ("' + j.result.first_name + '"), ID ' + j.result.id + '. Report it to @BotSupport or abuse@telegram.org.'));
      else clear(out).appendChild(h('span', h('b', 'Not valid.'), '  ' + (j.description || 'Telegram rejected the token.')));
    } catch (e) { clear(out).appendChild(h('span', 'Request blocked (' + e.message + ').')); }
  }

  // ---- network
  function tabNetwork(tb, r) {
    const io = r.iocs, st = h('div.stack'); tb.appendChild(st);
    if (io.webhooks.length) st.appendChild(sec('Webhooks', { count: io.webhooks.length, side: io.webhooks.length > 1 ? copyBtn(io.webhooks.map(x => x.url).join('\n'), 'Copy all', '.sm') : null },
      h('p.dim', { style: { margin: '-4px 0 12px', maxWidth: '74ch' } }, 'In a mod, a webhook is almost always where stolen data is sent. Deleting a Discord webhook stops this copy from sending anything there. Requests go straight from your browser, and only when you click.'), h('div.box', io.webhooks.map(hookCard))));
    const row = i => h('tr', h('td.m', i.value), h('td', { style: { width: '34%' } }, h('div.ev-locs', locsOf(i.locs, i.value.slice(0, 40), 2))), h('td.r', { style: { width: '100px' } }, i.decrypted ? h('span.tag.dec', 'was hidden') : null));
    const table = l => h('div.box', h('div.tscroll', h('table.tbl', h('tbody', l.map(row)))));
    const part = (title, items, common) => {
      const odd = items.filter(i => !common(i)), usual = items.filter(common); if (!items.length) return;
      st.appendChild(sec(title, { count: odd.length || null, side: odd.length > 1 ? copyBtn(odd.map(i => i.value).join('\n'), 'Copy all', '.sm') : null }, odd.length ? table(odd) : null,
        usual.length ? h('details.more', { style: odd.length ? {} : { marginTop: 0 } }, h('summary', usual.length + ' well-known ' + (usual.length === 1 ? 'address' : 'addresses')), h('div', { style: { marginTop: '10px' } }, table(usual))) : null));
    };
    part('Links', io.urls, i => benignUrl(i.value)); part('Domains', io.domains, i => !!i.benign); part('IP addresses', io.ips, i => !!i.private); part('Email addresses', io.emails, () => false); part('Crypto wallets', io.wallets, () => false);
    if (!st.children.length) st.appendChild(h('div.box', h('div.empty', h('b', 'No addresses found'), 'Unjar looked for webhooks, links, domains, IP addresses, emails and wallets, including encrypted ones.')));
  }
  const benignUrl = u => /^https?:\/\/([\w-]+\.)*(github\.com|githubusercontent\.com|modrinth\.com|curseforge\.com|fabricmc\.net|quiltmc\.org|neoforged\.net|minecraftforge\.net|mojang\.com|minecraft\.net|apache\.org|w3\.org|oracle\.com|java\.com|eclipse\.org|opensource\.org|gnu\.org|spongepowered\.org|maven\.org|jitpack\.io|creativecommons\.org|json-schema\.org|google\.com|microsoft\.com|xboxlive\.com|wiki\.vg|minecraft\.wiki)(\/|$|:)/i.test(u);

  // ---- strings
  function stringRow(s, q, re) {
    const v = h('div.v'), i = q && !re ? s.value.toLowerCase().indexOf(q) : -1;
    if (i >= 0) v.append(s.value.slice(0, i), h('mark', s.value.slice(i, i + q.length)), s.value.slice(i + q.length)); else v.textContent = s.value;
    return h('div.srow', h('div', { style: { minWidth: 0 } }, v, s.locs.length ? h('div.ev-locs', locsOf(s.locs, s.value.slice(0, 40), 2)) : null), h('div.t', s.decrypted && re !== undefined ? h('span.tag.dec', 'was hidden') : null, copyBtn(s.value, null, '.xs.ghost')));
  }
  function tabStrings(tb, r) {
    const NAMES = { url: 'Links', webhook: 'Webhooks', telegram: 'Telegram', ip: 'IP addresses', path: 'File paths', registry: 'Registry keys', command: 'Commands', secret: 'Possible secrets', base64: 'Base64', wallet: 'Wallets', email: 'Emails', class: 'Class names' };
    const counts = {}; for (const s of r.strings) for (const t of s.tags) counts[t] = (counts[t] || 0) + 1;
    const decN = r.strings.filter(s => s.decrypted).length;
    const tiny = s => s.value.trim().length < 4 && !s.tags.length ? 1 : 0, sorted = r.strings.slice().sort((a, b) => tiny(a) - tiny(b)); // separators and single letters go last
    let q = '', limit = 300, re = null;
    const list = h('div.box'), info = h('span.dim');
    const kind = h('select.in', { 'aria-label': 'Kind of text', on: { change: () => { limit = 300; draw(); } } }, h('option', { value: '' }, 'Everything'), decN ? h('option', { value: 'decrypted' }, 'Hidden by the mod (' + fmtNum(decN) + ')') : null, Object.keys(NAMES).filter(t => counts[t]).map(t => h('option', { value: t }, NAMES[t] + ' (' + fmtNum(counts[t]) + ')')));
    if (state.stringsPreset === 'decrypted' && decN) kind.value = 'decrypted';
    state.stringsPreset = null;
    const draw = () => {
      clear(list); const k = kind.value;
      const items = sorted.filter(s => (!k || (k === 'decrypted' ? s.decrypted : s.tags.includes(k))) && (!q || (re ? re.test(s.value) : s.value.toLowerCase().includes(q))));
      info.textContent = fmtNum(items.length) + (items.length === 1 ? ' string' : ' strings');
      const frag = document.createDocumentFragment(); for (const s of items.slice(0, limit)) frag.appendChild(stringRow(s, q, re)); list.appendChild(frag);
      if (items.length > limit) list.appendChild(h('div', { style: { padding: '12px 14px' } }, h('button.btn.sm', { on: { click: () => { limit += 600; draw(); } } }, 'Show more')));
      if (!items.length) list.appendChild(h('div.empty', 'No text matches'));
    };
    const regex = h('input', { type: 'checkbox' });
    const input = h('input.in', { placeholder: 'Search text in the mod', 'aria-label': 'Search text in the mod', style: { flex: '1 1 240px' }, on: { input: () => { q = regex.checked ? input.value : input.value.toLowerCase(); re = null; input.style.borderColor = ''; if (regex.checked && q) try { re = new RegExp(q, 'i'); } catch (err) { re = /$^/; input.style.borderColor = 'var(--crit)'; } limit = 300; draw(); } } });
    regex.addEventListener('change', () => input.dispatchEvent(new Event('input')));
    tb.append(h('div.sec-h', input, kind, h('label.chk', regex, 'Regex'), info), list);
    draw();
  }

  // ---- code
  function tabCode(tb, r) {
    if (!state.code || state.code.report !== r) state.code = new CodeExplorer(app, r, state.scanId);
    tb.appendChild(state.code.el);
    const p = state.pendingCode; state.pendingCode = null;
    if (p) state.code.open(p.target, p.loc);
    else if (!state.code.active) {
      const first = r.classes.slice().sort((a, b) => (b.risk || 0) - (a.risk || 0))[0];
      if (first) state.code.open(first.name);
    } else state.code.renderView();
  }

  // ---- mixins
  function tabMixins(tb, r) {
    if (!r.mixins.length && !r.mixinConfigs.length) { tb.appendChild(h('div.empty', h('b', 'No mixins'), 'This file does not change Minecraft classes with Mixin.')); return; }
    const sens = new Set(r.findings.filter(f => f.id === 'mixin-sensitive').flatMap(f => f.evidence.map(e => String(e.value).split(' → ')[0])));
    const sans = { style: { fontFamily: 'var(--sans)' } };
    tb.appendChild(sec('Classes this mod changes', { count: r.mixins.length }, h('div.box', h('div.tscroll', h('table.tbl', h('thead', h('tr', h('th', 'Mixin'), h('th', 'Changes'), h('th', 'Where'))),
      h('tbody', r.mixins.map(mx => h('tr.click', { on: { click: () => openCode(mx.cls, {}) } },
        h('td.m', { title: dots(mx.cls) }, dots(simple(mx.cls)), sens.has(dots(mx.cls)) ? h('div.sev.high', sans, 'Sensitive') : null),
        h('td.m', mx.targets.map(t => h('div', { title: dots(t) }, dots(simple(t))))),
        h('td.m', mx.injections.slice(0, 8).map(i => h('div', h('span.dim', '@' + i.kind + ' '), String(i.target).slice(0, 80))), mx.injections.length > 8 ? h('div.dim', (mx.injections.length - 8) + ' more') : null)))))))));
    if (r.mixinConfigs.length) tb.appendChild(sec('Mixin configs', null, h('div.box', h('table.tbl', h('thead', h('tr', h('th', 'File'), h('th', 'Package'), h('th', 'Plugin'))),
      h('tbody', r.mixinConfigs.map(c => h('tr.click', { on: { click: () => openCode(c.file, {}) } }, h('td.m', c.file), h('td.m', c.package || (c.missing ? 'File is missing' : '')), h('td.m', c.plugin || 'None'))))))));
  }

  // ---- capabilities
  function tabCaps(tb, r) {
    const used = r.capabilities.filter(c => c.count).sort((a, b) => b.count - a.count), not = r.capabilities.filter(c => !c.count);
    tb.appendChild(sec('What the code can do', null, used.length ? h('div.box', used.map(c => {
      const row = h('div.f'), flip = () => head.setAttribute('aria-expanded', String(row.classList.toggle('open')));
      const head = h('div.f-h', { role: 'button', tabindex: '0', 'aria-expanded': 'false', style: { gridTemplateColumns: 'minmax(0, 1fr) auto auto' }, on: { click: flip, keydown: e => { if (e.key === 'Enter' || e.key === ' ') { e.preventDefault(); flip(); } } } }, h('div.f-t', c.name), h('span.dim.num', fmtNum(c.count) + (c.count === 1 ? ' use' : ' uses')), h('span.chev', icon('chev')));
      row.append(head, h('div.f-b', { style: { paddingLeft: '14px' } }, c.sites.map(s => h('div.ev-row', h('div', { style: { minWidth: 0 } }, h('div.ev-v', s.ref), h('div.ev-locs', locsOf(s.locs, simple(s.ref).split('.').pop(), 3)))))));
      return row;
    })) : h('div.empty', 'None of the tracked abilities are used.'), not.length ? h('p.dim', { style: { marginTop: '14px' } }, 'Not used: ' + not.map(c => c.name).join(', ') + '.') : null));
  }

  // ---- files
  function tabArchive(tb, r) {
    const ent = r.entries, sans = { style: { fontFamily: 'var(--sans)' } };
    const tbody = h('tbody'); let sortK = 'name', dir = 1, q = '';
    const draw = () => {
      clear(tbody);
      const items = ent.filter(e => !q || e.name.toLowerCase().includes(q)).sort((a, b) => (a[sortK] > b[sortK] ? 1 : a[sortK] < b[sortK] ? -1 : 0) * dir).slice(0, 2000);
      for (const e of items) tbody.appendChild(h('tr.click', { on: { click: () => openCode(e.name, {}) } }, h('td.m', e.name, e.disguised ? h('div.sev.critical', sans, 'Really a ' + e.type + ' file') : null, e.duplicate ? h('div.dim', sans, 'Duplicate entry') : null), h('td.dim', e.type), h('td.r', fmtBytes(e.size)), h('td.r', { style: { color: e.entropy > 7.6 && !/png|jpeg|gif|ogg|zip/.test(e.type) ? 'var(--high)' : '' } }, e.entropy.toFixed(2))));
    };
    const th = (k, l, right, title) => h('th' + (right ? '.r' : ''), { title, style: { cursor: 'pointer' }, on: { click: () => { dir = sortK === k ? -dir : (k === 'name' || k === 'type' ? 1 : -1); sortK = k; draw(); } } }, l);
    tb.appendChild(sec('Files', { count: ent.length, side: h('input.in', { placeholder: 'Filter', 'aria-label': 'Filter files', on: { input: e => { q = e.target.value.toLowerCase(); draw(); } } }) },
      h('div.box', h('div.tscroll', { style: { maxHeight: '480px' } }, h('table.tbl', h('thead', h('tr', th('name', 'Name'), th('type', 'Type'), th('size', 'Size', 1), th('entropy', 'Entropy', 1, 'Bits per byte. Above 7.6 usually means packed or encrypted.'))), tbody)))));
    draw();
    if (r.nested.length) tb.appendChild(sec('Jars inside this file', { count: r.nested.length }, h('div.box', h('div.tscroll', { style: { maxHeight: '340px' } }, h('table.tbl', h('tbody', r.nested.map(n => h('tr', h('td.m', { title: n.path }, simple(n.path)), h('td.r', n.report ? verdictTag(n.report.verdict.verdict) : h('span.dim', n.error || 'Not scanned'))))))))));
    const pk = new Map();
    const pkgs = r.classes.map(c => c.name.includes('/') ? c.name.slice(0, c.name.lastIndexOf('/')) : '(default)');
    let common = pkgs.length > 1 ? pkgs.reduce((a, b) => { let i = 0; while (i < a.length && a[i] === b[i]) i++; return a.slice(0, i); }) : '';
    common = common.slice(0, common.lastIndexOf('/') + 1);
    for (const c of r.classes) { const p = c.name.includes('/') ? c.name.slice(0, c.name.lastIndexOf('/')) : '(default)'; const x = pk.get(p) || { label: dots(p.slice(common.length) || p), value: 0, risk: 0, n: 0, pkg: p }; x.value += c.size; x.risk = Math.max(x.risk, c.risk || 0); x.n++; pk.set(p, x); }
    const tm = h('div.treemap'); let drawn = false;
    tb.appendChild(h('details.more', { style: { marginTop: 0 }, on: { toggle: () => { if (drawn) return; drawn = true; UViz.treemap(tm, Array.from(pk.values()), it => { const c = r.classes.filter(c => c.name.startsWith(it.pkg + '/')).sort((a, b) => (b.risk || 0) - (a.risk || 0))[0]; if (c) openCode(c.name, {}); }, it => it.label + '\n' + it.n + ' classes, ' + fmtBytes(it.value)); } } }, h('summary', 'Charts'),
      pk.size > 1 ? [h('h3', { style: { marginTop: '18px' } }, 'Packages by size'), h('p.dim.small', 'Coloured by the most serious finding inside.'), tm] : null,
      h('h3', { style: { marginTop: '24px' } }, 'Entropy of each file'), h('p.dim.small', 'Tall orange bars are packed or encrypted. Red bars are Windows, Linux or macOS programs.'), UViz.barcode(ent, e => openCode(e.name, {}))));
  }

  // ---- versions
  function tabVersions(tb, r) {
    const v = r.versions, m = r.meta;
    const ns = { intermediary: 'Fabric intermediary (class_1234). Works on 1.21 to 1.21.11; 26.x no longer uses it.', mojang: 'Mojang names. Native on 26.x. On 1.21.x only NeoForge, Forge and Paper use them at runtime.', yarn: 'Yarn names. Unusual: a development build or a remapped jar.', srg: 'SRG names (legacy Forge).', none: 'No references to Minecraft classes.' }[v.namespace];
    const say = row => row.status === true ? h('span.sev.ok', 'Supported') : row.status === 'warn' ? h('span', h('span.sev.medium', 'Claimed, may not work'), row.notes.length ? h('div.dim', row.notes.join('; ')) : null) : row.status === false ? h('span.dim', 'Not supported') : h('span.dim', 'Unknown');
    tb.append(sec('Build', null, h('div.kv', kvs([['Declared', m.mcRangeRaw || 'No Minecraft version given'], ['Java', v.maxJava ? 'Java ' + v.maxJava : null], ['Names used', ns]]))),
      sec('Minecraft versions', null, h('div.box', h('table.tbl', h('tbody', v.rows.slice().reverse().map(row => h('tr', h('td.num', { style: { width: '110px' } }, row.v), h('td', say(row)), h('td.r.dim', 'Java ' + row.java))))))));
  }

  // ---- mod info
  function tabMeta(tb, r) {
    const m = r.meta, link = u => u ? (/^https?:\/\//.test(u) ? h('div', h('a.link', { href: u, target: '_blank', rel: 'noopener noreferrer' }, u)) : u) : null;
    if (m.warnings.length) tb.appendChild(h('div.note', m.warnings.map(w => h('p', w))));
    tb.appendChild(sec('Mod info', null, h('div.kv', kvs([['Name', m.name], ['ID', m.ids.join(', ')], ['Version', m.version], ['Loader', m.loaders.map(loaderName).join(', ')], ['About', m.description], ['Authors', m.authors.join(', ')], ['License', m.license], ['Runs on', { '*': 'Client and server', client: 'Client', server: 'Server' }[m.environment] || m.environment], ['Homepage', link(m.homepage)], ['Source', link(m.sources)], ['Issues', link(m.issues)]]))));
    if (m.entrypoints.length) tb.appendChild(sec('Where it starts', null, h('div.box', h('table.tbl', h('tbody', m.entrypoints.map(e => h('tr.click', { on: { click: () => openCode(String(e.value).split('::')[0].replace(/\./g, '/'), { method: String(e.value).split('::')[1] }) } }, h('td.dim', { style: { width: '130px' } }, e.kind), h('td.m', e.value))))))));
    if (m.deps.length) tb.appendChild(sec('Dependencies', { count: m.deps.length }, h('div.box', h('table.tbl', h('tbody', m.deps.map(d => h('tr', h('td.m', d.id), h('td.m', d.range || 'Any version'), h('td.dim', d.kind))))))));
    const mf = Object.entries(m.manifest || {}), raw = Object.entries(m.raw);
    if (raw.length) tb.appendChild(sec('Metadata files', null, raw.map(([name]) => h('div', h('button.link.mono', { on: { click: () => openCode(name, {}) } }, name)))));
    if (mf.length) tb.appendChild(h('details.more', { style: { marginTop: 0 } }, h('summary', 'Jar manifest'), h('div.box', { style: { marginTop: '12px' } }, h('table.tbl', h('tbody', mf.slice(0, 60).map(([k, v]) => h('tr', h('td.m', { style: { width: '40%' } }, k), h('td.m', v))))))));
  }

  // ---- technical
  function tabTechnical(tb, r) {
    const o = r.obf, d = r.deobf;
    tb.appendChild(sec('Hashes', null, h('div.kv', [['MD5', r.hashes.md5], ['SHA-1', r.hashes.sha1], ['SHA-256', r.hashes.sha256], ['SHA-512', r.hashes.sha512], ['CurseForge', String(r.hashes.cfFingerprint)]].flatMap(([k, v]) => [h('div.k', k), copyable(v)]))));
    tb.appendChild(sec('Obfuscation', { side: h('button.btn.sm', { on: { click: () => openDownloads() } }, 'Download source') }, h('div.kv', kvs([['Tool', o.obfuscators.join(', ') || 'None recognised'], ['Names', o.nameScore + '% look scrambled'], ['Decryptors', o.decryptors.length || null], ['Hidden calls', o.customIndy ? fmtNum(o.customIndy) : null]])),
      d && d.classes ? h('div', { style: { marginTop: '20px' } }, h('h3', { style: { marginBottom: '8px' } }, 'What Unjar undid'), h('div.undo', cleanedRows(d.counts).flatMap(([n, t]) => [h('b.num', n), h('span', t)])),
        h('p.dim', { style: { marginTop: '10px' } }, 'In ' + fmtNum(d.methods) + (d.methods === 1 ? ' method' : ' methods') + ' across ' + fmtNum(d.classes) + (d.classes === 1 ? ' class' : ' classes') + (d.partial ? '. Time ran out, so the rest is cleaned when you open it' : '') + '.'),
        d.fingerprints.map(f => h('p', { style: { marginTop: '8px' } }, h('b', f.name), ' ', h('span.dim', (f.sure ? '' : 'Possibly. ') + f.why)))) : null));
    tb.appendChild(sec('Scan', null, h('div.kv', kvs([['Classes', fmtNum(r.stats.classes)], ['Methods', fmtNum(r.stats.methods)], ['Instructions', fmtNum(r.stats.instructions)], ['Strings', fmtNum(r.stats.strings) + (r.stats.decrypted ? ', ' + fmtNum(r.stats.decrypted) + ' decrypted' : '')], ['Nested jars', r.stats.nested || null], ['Time', (r.stats.timeMs / 1000).toFixed(1) + ' seconds']]))));
    if (r.anomalies.length) tb.appendChild(sec('Archive notes', null, r.anomalies.slice(0, 12).map(a => h('p', { style: { overflowWrap: 'anywhere' } }, a))));
  }

  // ---- compare
  function tabDiff(tb, r) {
    const out = h('div.stack');
    const pick = () => { const inp = h('input', { type: 'file', accept: '.jar,.zip', on: { change: () => inp.files[0] && run(inp.files[0]) } }); inp.click(); };
    const drop = h('div.drop', { role: 'button', tabindex: '0', on: { click: pick, keydown: e => { if (e.key === 'Enter' || e.key === ' ') { e.preventDefault(); pick(); } } } }, h('div', h('div.t1', 'Compare with another version'), h('div.t2', 'Drop an older or newer jar of this mod to see what changed.')), h('span.btn', 'Choose a file'));
    drop.addEventListener('dragover', e => { e.preventDefault(); e.stopPropagation(); drop.classList.add('over'); });
    drop.addEventListener('dragleave', () => drop.classList.remove('over'));
    drop.addEventListener('drop', e => { e.preventDefault(); e.stopPropagation(); drop.classList.remove('over'); app.dropDone(); const f = e.dataTransfer.files[0]; if (f) run(f); });
    const run = async file => {
      clear(out).appendChild(h('div.loading', 'Comparing…'));
      try {
        const buf = await file.arrayBuffer();
        const d = await api('diff', { scanId: state.scanId, buffer: buf, name: file.name }, [buf]);
        clear(out);
        out.appendChild(h('p', fmtNum(d.added.length) + ' added, ' + fmtNum(d.removed.length) + ' removed, ' + fmtNum(d.changed.length) + ' changed, ' + fmtNum(d.same) + ' identical.'));
        const list = (title, items, fn) => { if (items.length) out.appendChild(sec(title, { count: items.length }, h('div.box', h('div.tscroll', h('table.tbl', h('tbody', items.slice(0, 1000).map(fn))))))); };
        const lines = (l, color, pre) => (l || []).length ? h('div', { style: { color: 'var(--' + color + ')' } }, l.slice(0, 8).map(x => h('div', pre(x)))) : null;
        list('Only in ' + file.name, d.added, e => h('tr', h('td.m', e.name), h('td.r.dim', fmtBytes(e.size))));
        list('Only in ' + r.file, d.removed, e => h('tr.click', { on: { click: () => openCode(e.name, {}) } }, h('td.m', e.name), h('td.r.dim', fmtBytes(e.size))));
        list('Changed', d.changed, c => h('tr.click', { on: { click: () => openCode(c.name, {}) } }, h('td.m', c.name, lines(c.membersAdded, 'ok', x => '+ ' + x), lines(c.membersRemoved, 'crit', x => '− ' + x), lines(c.stringsAdded, 'med', x => '+ "' + x.slice(0, 100) + '"')), h('td.r.dim', fmtBytes(c.a) + ' → ' + fmtBytes(c.b))));
      } catch (e) { clear(out).appendChild(h('div.empty', h('b', 'Could not compare'), e.message)); }
    };
    tb.append(drop, out);
  }

  // ---- export
  function exportMenu() {
    const r = state.report;
    const item = (ic, label, run) => h('button', { on: { click: () => { dlg.close(); run(); } } }, icon(ic), label);
    const dlg = modal({ title: 'Export', body: h('div.menu',
      item('code', 'Source code', () => openDownloads()),
      item('file', 'Report as Markdown', () => download(base(r) + '.unjar.md', markdown(r), 'text/markdown')),
      item('file', 'Report as JSON', () => download(base(r) + '.unjar.json', JSON.stringify(r, null, 2), 'application/json')),
      item('copy', 'Copy the report', () => copy(markdown(r))),
      item('copy', 'Copy webhooks, links, IPs and hashes', () => copy(iocList(r))),
      item('file', 'Print or save as PDF', () => setTimeout(() => window.print(), 50))) });
  }
  const base = r => r.file.replace(/\.(jar|zip|class)$/i, '');

  // ---- source downloads
  const CLEAN_WORDS = [['strings', 'string decrypted', 'strings decrypted'], ['indy', 'hidden call resolved', 'hidden calls resolved'], ['proxies', 'proxy call inlined', 'proxy calls inlined'], ['flattened', 'flattened jump restored', 'flattened jumps restored'], ['branches', 'fake branch removed', 'fake branches removed'], ['throws', 'exception jump restored', 'exception jumps restored'], ['handlers', 'junk exception handler removed', 'junk exception handlers removed'], ['salts', 'key parameter solved', 'key parameters solved'], ['numbers', 'number restored', 'numbers restored'], ['blocksRemoved', 'junk block removed', 'junk blocks removed']];
  const cleanedRows = c => CLEAN_WORDS.filter(([k]) => c[k]).map(([k, one, many]) => [fmtNum(c[k]), c[k] === 1 ? one : many]);
  const cleanedText = c => cleanedRows(c).filter(x => !/decrypted/.test(x[1])).slice(0, 2).map(x => x.join(' ')).join(', ') || 'cleaned';
  app.cleanedText = cleanedText;
  function openDownloads() {
    const r = state.report, opt = { remap: !!(state.code ? state.code.opts.remap : r.mapping && !r.mapping.error), rename: state.code ? state.code.opts.rename : r.obf.nameScore >= 20 };
    const d = r.deobf && r.deobf.classes ? r.deobf : null; let busy = false;
    const note = h('div.dl-note', { 'aria-live': 'polite' }, d ? fmtNum(d.classes) + (d.classes === 1 ? ' class was' : ' classes were') + ' obfuscated and cleaned during the scan.' : 'No class needed deobfuscation, so the cleaned and plain versions are nearly the same.');
    const bar = h('i');
    const run = async (kind, btn) => {
      if (busy) return; busy = true; const was = note.textContent, label = btn.textContent; btn.textContent = 'Working…'; const prev = progressCb;
      progressCb = p => { if (p.scanId !== state.scanId) return; if (p.pct != null) bar.style.width = p.pct + '%'; if (p.msg) note.textContent = p.msg; };
      try {
        const extra = kind === 'source' ? [{ name: 'REPORT.md', data: markdown(r) }] : null;
        const out = await api('export', { scanId: state.scanId, kind, o: opt, extra }); const name = base(r) + out.suffix;
        download(name, out.blob || out.text, 'text/plain'); note.textContent = 'Saved ' + name + (out.count ? ', ' + fmtNum(out.count) + ' files, ' + fmtBytes(out.blob.size) : '') + (out.failed ? ', ' + out.failed + ' methods left as bytecode' : '');
      } catch (e) { note.textContent = was; toast('Download failed: ' + e.message, true); }
      progressCb = prev; btn.textContent = label; bar.style.width = '0'; busy = false;
    };
    const row = (kind, title, ext, text) => h('div.dl', h('div', h('b', title, h('span.mono', ext)), h('p', text)), h('button.btn.sm', { 'aria-label': 'Download ' + title, on: { click: e => run(kind, e.currentTarget) } }, 'Download'));
    const tg = (k, label, title) => h('label.chk', { title }, h('input', { type: 'checkbox', checked: opt[k], on: { change: e => { opt[k] = e.target.checked; } } }), label);
    const one = state.tab === 'code' && state.code && state.code.current && state.code.active;
    modal({ title: 'Download source', wide: true, body: h('div',
      h('div.dl-opts', tg('rename', 'Replace scrambled names', 'Replace names the obfuscator destroyed with descriptive ones'), state.report.mapping && !state.report.mapping.error || (state.code && state.code.mapLabel) ? tg('remap', 'Yarn names for Minecraft', 'Use the mappings active in the Code tab') : null),
      one ? h('div.dl', h('div', h('b', 'This file'), h('p', 'What the viewer shows now: ' + simple(one.path) + '.')), h('button.btn.sm', { 'aria-label': 'Download this file', on: { click: () => state.code.downloadCurrent() } }, 'Download')) : null,
      row('source', 'Whole mod, cleaned up', '.zip', 'Java files with hidden text decrypted and the code untangled, plus resources and the report.'),
      row('raw', 'Whole mod, as compiled', '.zip', 'Java files with nothing cleaned up. Useful for checking Unjar\'s work.'),
      row('jar', 'Cleaned classes', '.jar', 'The jar with cleaned bytecode, for another decompiler. For reading only: it will not run.'),
      row('strings', 'Decrypted strings', '.txt', 'Every recovered string with the class and method it came from.'),
      row('tiny', 'Renaming table', '.tiny', 'Compiled names next to the readable names used here, in Tiny v2 format.'),
      h('div.dl-bar', bar), note) });
  }
  app.openDownloads = openDownloads;
  /** The one-click download: cleaned source, resources, Gradle project and report. */
  let quickBusy = false;
  async function quickSource(btn) {
    if (quickBusy) return; quickBusy = true;
    const r = state.report, label = btn.lastChild.textContent, prev = progressCb;
    progressCb = p => { if (p.scanId === state.scanId && p.pct != null) btn.lastChild.textContent = 'Preparing ' + Math.round(p.pct) + '%'; };
    try {
      const o = { remap: !!(r.mapping && !r.mapping.error), rename: r.obf.nameScore >= 20 };
      const out = await api('export', { scanId: state.scanId, kind: 'source', o, extra: [{ name: 'REPORT.md', data: markdown(r) }] });
      download(base(r) + out.suffix, out.blob, 'application/zip'); toast('Saved ' + fmtNum(out.count) + ' files');
    } catch (e) { toast('Download failed: ' + e.message, true); }
    progressCb = prev; btn.lastChild.textContent = label; quickBusy = false;
  }
  function iocList(r) {
    const L = ['# ' + r.file, 'sha256 ' + r.hashes.sha256, 'sha1 ' + r.hashes.sha1, 'md5 ' + r.hashes.md5, ''];
    r.iocs.webhooks.forEach(w => L.push(w.url)); r.iocs.urls.filter(u => !benignUrl(u.value)).forEach(u => L.push(u.value)); r.iocs.ips.forEach(i => L.push(i.value)); r.iocs.wallets.forEach(w => L.push(w.value));
    return L.join('\n');
  }
  function markdown(r) {
    const v = r.verdict; const L = [];
    L.push('# Unjar report: ' + r.file, '', '**Verdict:** ' + VERDICT_TEXT[v.verdict][0] + ' (' + v.score + '/100)  ', ...(trustNote(r) ? ['**Adjustment:** ' + trustNote(r) + '  '] : []), '**Scanned:** ' + r.scannedAt + '  ', '**SHA-256:** `' + r.hashes.sha256 + '`  ', '**Size:** ' + fmtBytes(r.size), '');
    const m = r.meta; if (m.name || m.id) L.push('**Mod:** ' + (m.name || '') + ' `' + m.ids.join(', ') + '` ' + (m.version || '') + ' · ' + m.loaders.join(', ') + (m.mcRangeRaw ? ' · Minecraft ' + m.mcRangeRaw : ''), '');
    const fam = r.families.filter(f => !f.partial);
    if (fam.length) { L.push('## Malware families', ''); fam.forEach(f => L.push('- **' + f.name + '** (' + f.confidence + ' confidence): ' + f.hits.slice(0, 6).map(x => '`' + x.label + '`').join(', '))); L.push(''); }
    if (r.iocs.webhooks.length) { L.push('## Webhooks', ''); r.iocs.webhooks.forEach(w => L.push('- ' + w.type + ': `' + w.url + '`' + (w.decrypted ? ' (decrypted)' : ''))); L.push(''); }
    if (v.parts && v.parts.length) { L.push('## Why this score', '', '**Confidence:** ' + (v.confidence || 'medium') + '. ' + (v.confidenceWhy || ''), ''); v.parts.filter(p => p.points > 0).forEach(p => L.push('- ' + p.label + ': +' + p.points + ' (' + p.findings + (p.findings === 1 ? ' finding' : ' findings') + (p.seen ? ', ' + p.seen + ' seen running' : '') + ')')); L.push(''); }
    const bh = r.behaviour; if (bh && bh.events && bh.events.length) {
      L.push('## Sandbox run', '', 'The mod was started on a pretend computer; nothing real was touched.', '');
      bh.events.filter(e => e.sev !== 'info').slice(0, 40).forEach(e => L.push('- **[' + e.sev.toUpperCase() + ']** ' + e.title + ' _(' + e.when + ')_' + (e.detail ? ': `' + e.detail.replace(/\n/g, ' ').slice(0, 200).replace(/`/g, "'") + '`' : '')));
      L.push('');
    }
    L.push('## Findings', '');
    r.findings.filter(f => f.sev !== 'info').forEach(f => { L.push('- **[' + f.sev.toUpperCase() + ']** ' + f.title); (f.evidence || []).slice(0, 4).forEach(e => L.push('  - `' + String(e.value).slice(0, 160).replace(/`/g, "'") + '`' + (e.locs && e.locs[0] && e.locs[0].cls ? ' in ' + dots(e.locs[0].cls) + (e.locs[0].m ? '.' + e.locs[0].m : '') : ''))); });
    const urls = r.iocs.urls.filter(u => !benignUrl(u.value));
    if (urls.length || r.iocs.ips.length) { L.push('', '## Network indicators', ''); urls.slice(0, 40).forEach(u => L.push('- `' + u.value + '`')); r.iocs.ips.slice(0, 40).forEach(i => L.push('- `' + i.value + '`')); }
    L.push('', '_Generated by Unjar. Static analysis only; a clean result is not a guarantee._');
    return L.join('\n');
  }

  // ------------------------------------------------------------------ reference pages
  function pageHead(title, sub) { return h('div.page-h', h('h1.px', title), sub ? h('p', sub) : null); }

  function renderRules() {
    const byCat = {};
    for (const r of URules.RULES) (byCat[r.cat] = byCat[r.cat] || []).push(r);
    const body = h('div');
    const draw = q => {
      clear(body);
      for (const [cat, rules] of Object.entries(byCat)) {
        const rs = rules.filter(r => !q || (r.title + ' ' + r.desc + ' ' + r.id).toLowerCase().includes(q));
        if (rs.length) body.appendChild(h('section.rulecat', h('h2', URules.CATS[cat] || cat), rs.map(r => h('div.rule', h('span.sev.' + r.sev, SEV_NAME[r.sev]), h('div', h('h3', r.title), h('p', r.desc))))));
      }
      if (!body.children.length) body.appendChild(h('div.empty', 'No rule matches that'));
    };
    clear(main).append(h('div.page', h('div.wrap', pageHead('Detection rules', 'Unjar checks every file against these ' + URules.RULES.length + ' rules. One match alone is only a lead. Verdicts come from known malware signatures and from risky things found together. You can add your own rules in Settings.'),
      h('input.in.find', { placeholder: 'Filter rules', 'aria-label': 'Filter rules', on: { input: e => draw(e.target.value.toLowerCase()) } }), body)), footer());
    draw('');
  }
  function renderFamilies(anchor) {
    clear(main).append(h('div.page', h('div.wrap', pageHead('Malware families', 'Malware spread through Minecraft mods, fake cheats and "cracked" clients. Unjar recognises these by name. Anything newer is caught by what it does, not by who made it.'),
      h('div.stack', { style: { gap: '32px' } }, UFamilies.FAMILIES.map(f => familyCard(f, false))))), footer());
    const at = anchor && document.getElementById('fam-' + anchor); if (at) setTimeout(() => at.scrollIntoView({ block: 'start' }), 30);
  }
  function renderVersions() {
    const vs = UMeta.MC_VERSIONS;
    clear(main).append(h('div.page', h('div.wrap', pageHead('Supported versions', 'Every Minecraft release from 1.21 to 26.3, for Fabric, Quilt, Forge, NeoForge, Paper, Spigot, Velocity and BungeeCord.'),
      h('div.box', h('table.tbl', h('thead', h('tr', h('th', 'Version'), h('th', 'Released'), h('th', 'Java'), h('th', 'Names in mods'))),
        h('tbody', vs.slice().reverse().map(v => h('tr', h('td.num', v.v, v.name ? h('div.dim', v.name) : null), h('td.dim', v.date), h('td', v.java), h('td', v.obf ? 'Intermediary, shown as Yarn' : 'Mojang names')))))),
      h('div.prose', { style: { marginTop: '8px' } },
        h('h2', 'What changed in 26.1'), h('p', 'Starting with 26.1, Mojang ships the game without obfuscation and requires Java 25. Fabric dropped intermediary names for these versions, so mods use real names such as net.minecraft.client.Minecraft. Unjar notices when a jar built for one scheme claims to support the other.'),
        h('h2', 'Readable names'), h('p', 'A built-in dictionary from Yarn 1.21.11 turns intermediary names into readable ones without any download. In the code viewer, under Options, you can fetch the exact Yarn build for a version or load your own Tiny, ProGuard, TSRG, SRG or CSRG file.')))), footer());
  }
  function renderDocs(anchor) {
    const sections = [
      ['questions', 'Questions', [h('div.faq', FAQ.map(([q, a]) => h('details', h('summary', q, icon('chev')), h('div.a', a))))]],
      ['overview', 'What Unjar does', [h('p', 'Unjar is a static analyzer for Minecraft mods and plugins. It opens the jar, decompiles the classes, decrypts strings that were hidden on purpose, and checks the result against behaviour rules and known malware families. It never runs the mod.'), h('p', 'It was built for players who were sent a "free client" or a "dupe mod" and want to know what it does, and for server owners and moderators who review uploads.')]],
      ['pipeline', 'The analysis pipeline', [h('h3', 'Unpacking'), h('p', 'The zip reader is written from scratch so it can report what other tools hide: data in front of the archive, entries whose local and central names differ, duplicate names, path traversal, and zip bombs. Nested jars (Fabric jar-in-jar, Forge jarjar, or jars hidden as other file types) are scanned recursively.'),
        h('h3', 'Class parsing'), h('p', 'Every class file is parsed: constant pool, fields, methods, code, exception tables, annotations, bootstrap methods, records and signatures. Mixin annotations are read to build the mixin map.'),
        h('h3', 'String decryption'), h('p', 'A small JVM interpreter runs suspected decryptor methods (static methods that take constants and return a String) and static initialisers that fill string tables. It models the harmless parts of the Java library: strings, collections, Base64, ciphers and digests, method handles, and the stack-trace keys used by Allatori. It has a hard step budget and cannot touch files, the network or your system.'),
        h('h3', 'Deobfuscation'), h('p', 'Obfuscated classes are analysed as a graph before decompiling. Unjar works out which values are constant on every path, then removes branches that can never be taken, follows flattening dispatchers back to the original order, turns exception jumps back into plain jumps, resolves invokedynamic call sites to the method they really call, inlines proxy methods, solves key parameters passed between methods and drops junk handlers. Classes without signs of obfuscation are left exactly as compiled.'), h('p', 'It was tested on programs protected with reimplementations of published techniques from Zelix KlassMaster, Allatori, Skidfuscator, qProtect, Branchlock and Grunt, checking that the cleaned code still behaves the same. Commercial tools change between versions, so results on a real client vary.'),
        h('h3', 'Names'), h('p', 'Original names are deleted by obfuscators, not hidden. Where a name survives as data (enum constants, source file attributes) it is put back. Everything else gets a descriptive name such as decryptString or HttpHelper1, applied consistently through class hierarchies. You can turn this off in the code viewer, under Options.'),
        h('h3', 'Decompiling'), h('p', 'Bytecode is turned back into Java: basic blocks, stack simulation, loops, conditionals with && and ||, switch, try/catch, ternaries, string concatenation and lambdas. Decrypted strings replace the decryptor calls and are marked with a comment.'),
        h('h3', 'Detection'), h('p', 'Rules look at strings, method calls, field accesses, referenced classes, archive structure and metadata. Combination rules require several behaviours, often in the same class or method, before they fire, which keeps legitimate mods from looking malicious just because they make HTTP requests.'),
        h('h3', 'Sandbox'), h('p', 'Unjar starts the mod the way the game would: static setup, Fabric, Quilt, Forge and NeoForge entry points, plugin onEnable, main methods and Java agents, then the callbacks they register and any threads they start. It runs inside Unjar\'s own bytecode interpreter against a pretend computer with a made-up Windows profile and Minecraft login. Files, connections, programs, the clipboard and class loaders are stand-ins that only record the request, so nothing real is read, sent or started. When the code checks something the sandbox cannot know, each entry point is run twice with opposite answers. Methods that use risky APIs but are not reached from startup are then run directly and reported separately.'),
        h('h3', 'Scoring'), h('p', 'Each finding adds points by severity, with diminishing returns inside a category. Findings the sandbox saw happen count more; findings that sit only inside well-known libraries the jar bundles (Netty, JNA, OSHI and similar) count a quarter. 0 to 21 is clean, 22 to 44 is worth a look, 45 to 79 is suspicious and 80 or more is malicious. Malicious needs proof: a known family, stealer behaviour, or something the sandbox watched happen. The overview shows which categories made up the score and how sure Unjar is of it.'),
        h('p', 'If the exact file is on Modrinth, the score is reduced. The full reduction needs a listed project with at least 100,000 downloads and a release that is three or more days old, because accounts get hijacked. A critical finding, a family match or a webhook cancels it.')]],
      ['webhooks', 'Webhooks', [h('p', 'Discord, Slack and Guilded webhooks and Telegram bot tokens are extracted from plain strings, decrypted strings, strings the decompiler assembled from concatenations, and text resources. If only the base URL is present, Unjar says so: the ID and token are then built at runtime and may appear on the decompiled line.'), h('p', '"Check if live" sends a GET request to the webhook address. "Delete webhook" sends DELETE. Both go directly from your browser to Discord, and only when you press the button.')]],
      ['privacy', 'Privacy', [h('p', 'Your file is processed in this browser tab. It is not uploaded. History, if enabled, is stored in this browser\'s IndexedDB and can be cleared from the History page.'), h('p', 'Network requests Unjar can make: the SHA-1 of the file to api.modrinth.com (if Check Modrinth is on in Settings); Yarn mappings from meta.fabricmc.net and maven.fabricmc.net (only when you pick a Yarn version in the code viewer); webhook and Telegram checks (only when you click them). Fonts and scripts are served from this site.')]],
      ['limits', 'Limitations', [h('p', 'Code that is downloaded after the mod starts is invisible until it is downloaded; Unjar flags the downloader, not the payload. Java-to-native protectors (JNIC, native-obfuscator) move logic into DLLs that cannot be decompiled here. Control flow that cannot be fully restored may decompile with goto statements. Decryptors that depend on runtime state the emulator does not model stay encrypted, and the report says so.'), h('p', 'Verdicts are heuristics. Read the findings, and when in doubt, don\'t run it.')]],
      ['shortcuts', 'Keyboard shortcuts', [h('div.kv', h('div', h('kbd', 'Ctrl K')), h('div', 'Search pages, actions and classes'), h('div', h('kbd', 'Ctrl O')), h('div', 'Choose a file'), h('div', h('kbd', '1'), ' to ', h('kbd', '7')), h('div', 'Switch report tabs'), h('div', h('kbd', 'Esc')), h('div', 'Close a dialog'))]]
    ];
    clear(main).append(h('div.page', h('div.wrap', pageHead('How Unjar works'),
      h('div.side', h('nav.subnav', { 'aria-label': 'Sections' }, sections.map(([id, t]) => h('a', { href: '#/docs/' + id }, t))), h('div.prose', sections.map(([id, t, body]) => h('section', { id: 'doc-' + id }, h('h2', t), body)))))), footer());
    if (anchor) { const el = document.getElementById('doc-' + anchor); if (el) setTimeout(() => el.scrollIntoView({ block: 'start' }), 30); }
  }
  async function renderHistory() {
    const list = h('div.box', h('div.loading', 'Loading…'));
    clear(main).append(h('div.page', h('div.wrap', pageHead('History', 'Saved in this browser only. Files up to 40 MB are kept so you can open them again.'),
      h('div.sec-h', h('label.chk', h('input', { type: 'checkbox', checked: settings.history, on: { change: e => { settings.history = e.target.checked; saveSettings(); } } }), 'Save new scans'), h('span.sp'), h('button.btn.sm', { on: { click: async () => { if (await confirmModal('Clear history?', 'This removes every saved scan from this browser. It cannot be undone.', 'Clear history', true)) { await DB.clear(); recent.drop(); renderHistory(); } } } }, 'Clear history')),
      list)), footer());
    let rows = [];
    try { rows = (await DB.all()).sort((a, b) => b.time - a.time); } catch (e) { clear(list).appendChild(h('div.empty', 'History is not available in this browser.')); return; }
    clear(list);
    if (!rows.length) { list.appendChild(h('div.empty', UJar.jar(null, { size: 4 }), h('b', 'No scans yet'), 'Files you scan show up here.')); return; }
    for (const x of rows) list.appendChild(h('div', { style: { position: 'relative' } }, histRow(x, h('button.btn.xs.ghost', { title: 'Remove', 'aria-label': 'Remove ' + x.name, style: { marginLeft: '-6px' }, on: { click: async e => { e.stopPropagation(); await DB.del(x.id); recent.drop(x.id); renderHistory(); } } }, icon('x')))));
  }

  // ------------------------------------------------------------------ settings modal
  function openSettings() {
    const tg = (k, label, sub) => h('label.chk', h('input', { type: 'checkbox', checked: settings[k], on: { change: e => { settings[k] = e.target.checked; saveSettings(); } } }), h('span', label, h('div.dim', sub)));
    const rules = h('textarea.in', { rows: 4, placeholder: 'high | Contacts my-bad-domain | /bad-domain\\.example/i', style: { width: '100%' } }); rules.value = settings.customRules;
    modal({ title: 'Settings', body: h('div.form',
      tg('online', 'Check Modrinth', 'Sends the file\'s SHA-1 hash to see whether it is an official release.'),
      tg('emulate', 'Decrypt hidden text', 'Runs decryption code in a sandbox that cannot touch your computer.'),
      tg('autoRemap', 'Readable Minecraft names', 'Shows Yarn names instead of class_1234.'),
      tg('history', 'Save scans in this browser', 'You can clear them on the History page.'),
      h('label', 'Time limit for deobfuscation', h('select.in', { on: { change: e => { settings.budget = +e.target.value; saveSettings(); } } }, [5, 12, 30, 60].map(s => h('option', { value: s, selected: settings.budget === s }, s + ' seconds')))),
      h('label', 'Your own rules', h('div.dim.small', 'One per line: severity | title | /pattern/flags'), rules)),
      actions: [{ label: 'Done', cls: '.pri', run: () => { if (rules.value === settings.customRules) return; settings.customRules = rules.value; saveSettings(); if (state.report) { state.report.findings = state.report.findings.filter(f => !f.custom); applyCustomRules(state.report); if (location.hash.startsWith('#/report')) { state.rendered = null; route(); } } toast('Rules saved'); } }] });
  }

  // ------------------------------------------------------------------ command palette
  function openPalette() {
    if ($('.pal')) return;
    const items = [];
    const add = (k, label, run, d) => items.push({ k, label, run, d });
    add('Action', 'Choose a file…', pickFile);
    add('Action', 'Scan the sample', trySample);
    [['#/', 'Scan'], ['#/history', 'History'], ['#/families', 'Malware families'], ['#/rules', 'Detection rules'], ['#/versions', 'Supported versions'], ['#/docs', 'How it works']].forEach(([href, l]) => add('Page', l, () => { location.hash = href; }));
    add('Action', 'Switch between light and dark', toggleTheme);
    add('Action', 'Settings', openSettings);
    if (state.report) {
      TABS.slice(0, -1).concat(DETAILS).forEach(([k, l]) => add('Report', l, () => { location.hash = '#/report/' + k; }));
      add('Action', 'Export…', () => exportMenu());
      add('Action', 'Download source…', () => openDownloads());
      state.report.classes.forEach(c => add('Class', dots(c.name), () => openCode(c.name, {}), ''));
      state.report.iocs.webhooks.forEach(w => add('Webhook', w.url, () => { location.hash = '#/report/network'; }));
    }
    let sel = 0; let shown = [];
    const input = h('input', { placeholder: 'Search pages, actions and classes', 'aria-label': 'Search' });
    const list = h('div.list');
    const draw = () => {
      const q = input.value.toLowerCase().trim();
      const terms = q.split(/\s+/).filter(Boolean);
      shown = items.filter(i => terms.every(t => (i.k + ' ' + i.label).toLowerCase().includes(t))).slice(0, 60);
      if (!q) shown = shown.filter(i => i.k !== 'Class').concat(items.filter(i => i.k === 'Class').slice(0, 8));
      sel = Math.min(sel, Math.max(0, shown.length - 1));
      clear(list);
      shown.forEach((i, n) => list.appendChild(h('div.it' + (n === sel ? '.on' : ''), { on: { mousemove: () => { if (sel !== n) { sel = n; draw(); } }, click: () => go(i) } }, h('span.k', i.k), h('span', { style: { overflow: 'hidden', textOverflow: 'ellipsis', whiteSpace: 'nowrap' } }, i.label), i.d ? h('span.d', i.d) : null)));
      if (!shown.length) list.appendChild(h('div.empty', 'No matches'));
      const on = list.querySelector('.on'); if (on) on.scrollIntoView({ block: 'nearest' });
    };
    const close = () => scrim.remove();
    const go = i => { close(); i.run(); };
    input.addEventListener('input', () => { sel = 0; draw(); });
    input.addEventListener('keydown', e => {
      if (e.key === 'ArrowDown') { sel = Math.min(sel + 1, shown.length - 1); draw(); e.preventDefault(); }
      else if (e.key === 'ArrowUp') { sel = Math.max(sel - 1, 0); draw(); e.preventDefault(); }
      else if (e.key === 'Enter') { if (shown[sel]) go(shown[sel]); }
      else if (e.key === 'Escape') close();
    });
    const scrim = h('div.scrim', { on: { mousedown: e => { if (e.target === scrim) close(); } } }, h('div.pal', input, list));
    document.body.appendChild(scrim); draw(); input.focus();
  }

  // ------------------------------------------------------------------ router
  function route() {
    const parts = location.hash.replace(/^#\/?/, '').split('/');
    markNav(); setScene(parts[0]);
    const tabSwitch = parts[0] === 'report' && state.rendered === state.report && $('#tabbody');
    if (!tabSwitch) { window.scrollTo(0, 0); if (parts[0] !== 'report') state.rendered = null; }
    switch (parts[0]) {
      case '': renderHome(); break;
      case 'scan': if (!$('.scanning')) { location.hash = state.report ? '#/report' : '#/'; } break;
      case 'report': renderReport(parts[1] || 'overview'); break;
      case 'rules': renderRules(); break;
      case 'families': renderFamilies(parts[1]); break;
      case 'versions': renderVersions(); break;
      case 'docs': renderDocs(parts[1]); break;
      case 'history': renderHistory(); break;
      default: renderHome();
    }
    document.title = state.report && parts[0] === 'report' ? state.report.file + ' · Unjar' : 'Unjar · Minecraft mod analyzer';
  }

  // ------------------------------------------------------------------ global events
  function globals() {
    const veil = h('div.dropveil', h('div', UJar.jar(null, { size: 10 }), h('div.px', 'Drop it in')));
    document.body.appendChild(veil);
    let depth = 0; app.dropDone = () => { depth = 0; veil.classList.remove('on'); };
    window.addEventListener('dragenter', e => { if (e.dataTransfer && Array.from(e.dataTransfer.types).includes('Files')) { depth++; if (!$('.slot') && !(state.tab === 'diff' && $('#tabbody'))) veil.classList.add('on'); } });
    window.addEventListener('dragleave', () => { depth = Math.max(0, depth - 1); if (!depth) veil.classList.remove('on'); });
    window.addEventListener('dragover', e => e.preventDefault());
    window.addEventListener('drop', e => { e.preventDefault(); depth = 0; veil.classList.remove('on'); const f = e.dataTransfer && e.dataTransfer.files[0]; if (f) scanFile(f); });
    document.addEventListener('keydown', e => {
      const typing = /^(INPUT|TEXTAREA|SELECT)$/.test(document.activeElement && document.activeElement.tagName);
      if ((e.ctrlKey || e.metaKey) && e.key.toLowerCase() === 'k') { e.preventDefault(); openPalette(); }
      else if ((e.ctrlKey || e.metaKey) && e.key.toLowerCase() === 'o') { e.preventDefault(); pickFile(); }
      else if (!typing && !e.ctrlKey && !e.metaKey && !e.altKey && /^[1-9]$/.test(e.key) && state.report && location.hash.startsWith('#/report') && !$('.scrim')) { const t = TABS[+e.key - 1]; if (t) location.hash = '#/report/' + t[0]; }
    });
    window.addEventListener('hashchange', route);
    window.addEventListener('paste', e => { const f = e.clipboardData && e.clipboardData.files[0]; if (f && /\.(jar|zip|class)$/i.test(f.name)) scanFile(f); });
  }

  header(); globals(); route();
})();
