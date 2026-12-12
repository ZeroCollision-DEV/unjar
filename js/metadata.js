/* Unjar — mod metadata parsing (Fabric, Quilt, Forge, NeoForge, Bukkit/Paper, Velocity,
 * Bungee, LiteLoader/legacy) and Minecraft version-range evaluation for 1.21 → 26.3. */
(function (root) {
  'use strict';

  // Minecraft releases covered by Unjar. java = runtime Mojang ships; obf = game is obfuscated.
  const MC_VERSIONS = [
    { v: '1.21', date: '2024-06', java: 21, obf: true, name: 'Tricky Trials' },
    { v: '1.21.1', date: '2024-08', java: 21, obf: true },
    { v: '1.21.2', date: '2024-10', java: 21, obf: true, name: 'Bundles of Bravery' },
    { v: '1.21.3', date: '2024-10', java: 21, obf: true },
    { v: '1.21.4', date: '2024-12', java: 21, obf: true, name: 'The Garden Awakens' },
    { v: '1.21.5', date: '2025-03', java: 21, obf: true, name: 'Spring to Life' },
    { v: '1.21.6', date: '2025-06', java: 21, obf: true, name: 'Chase the Skies' },
    { v: '1.21.7', date: '2025-06', java: 21, obf: true },
    { v: '1.21.8', date: '2025-07', java: 21, obf: true },
    { v: '1.21.9', date: '2025-09', java: 21, obf: true, name: 'The Copper Age' },
    { v: '1.21.10', date: '2025-10', java: 21, obf: true },
    { v: '1.21.11', date: '2025-12', java: 21, obf: true, name: 'Mounts of Mayhem' },
    { v: '26.1', date: '2026-03', java: 25, obf: false, name: 'first unobfuscated release' },
    { v: '26.1.1', date: '2026', java: 25, obf: false },
    { v: '26.1.2', date: '2026', java: 25, obf: false },
    { v: '26.2', date: '2026', java: 25, obf: false },
    { v: '26.3', date: '2026', java: 25, obf: false }
  ];

  function vparts(s) {
    s = String(s).trim().replace(/^v/i, '');
    const core = s.split(/[-+ ]/)[0];
    const p = core.split('.').map(x => x === 'x' || x === '*' || x === 'X' ? NaN : parseInt(x, 10));
    while (p.length < 3) p.push(0);
    return p;
  }
  function cmp(a, b) { const A = vparts(a), B = vparts(b); for (let i = 0; i < 3; i++) { const x = A[i] || 0, y = B[i] || 0; if (x !== y) return x < y ? -1 : 1; } return 0; }
  function wildcardMatch(pat, v) {
    const P = pat.split('.'); const V = v.split('.');
    for (let i = 0; i < P.length; i++) { if (P[i] === 'x' || P[i] === 'X' || P[i] === '*') return true; if ((V[i] || '0') !== P[i]) return false; }
    return V.length <= P.length || V.slice(P.length).every(x => x === '0');
  }

  // Fabric / Quilt semantic version predicates
  function fabricTest(pred, v) {
    if (Array.isArray(pred)) return pred.some(p => fabricTest(p, v));
    if (pred && typeof pred === 'object') { if (pred.any) return pred.any.some(p => fabricTest(p, v)); if (pred.all) return pred.all.every(p => fabricTest(p, v)); if (pred.versions) return fabricTest(pred.versions, v); return true; }
    pred = String(pred || '*').trim();
    if (pred === '*' || pred === '') return true;
    return pred.split(/\s+/).every(term => {
      const m = /^(>=|<=|>|<|=|~|\^)?(.+)$/.exec(term); if (!m) return true;
      const op = m[1] || '=', ver = m[2];
      if (/[xX*]/.test(ver)) return wildcardMatch(ver, v);
      const c = cmp(v, ver);
      switch (op) {
        case '>=': return c >= 0; case '<=': return c <= 0; case '>': return c > 0; case '<': return c < 0;
        case '=': return c === 0 || (ver.split('.').length === 2 && false);
        case '~': { const p = vparts(ver); return c >= 0 && cmp(v, p[0] + '.' + (p[1] + 1)) < 0; }
        case '^': { const p = vparts(ver); return c >= 0 && cmp(v, (p[0] + 1) + '.0') < 0; }
      }
      return true;
    });
  }
  // Maven ranges (Forge / NeoForge): [1.21,1.21.2) , [1.21.1] , [1.21,) , unions
  function mavenTest(range, v) {
    range = String(range || '').replace(/\s/g, '');
    if (!range || range === '*') return true;
    const parts = range.match(/[\[(][^\])]*[\])]/g);
    if (!parts) return cmp(v, range) >= 0; // a bare version means "recommended", treat as >=
    return parts.some(p => {
      const lo = p[0], hi = p[p.length - 1];
      const inner = p.slice(1, -1).split(',');
      if (inner.length === 1) return cmp(v, inner[0]) === 0;
      const [a, b] = inner;
      if (a && (lo === '[' ? cmp(v, a) < 0 : cmp(v, a) <= 0)) return false;
      if (b && (hi === ']' ? cmp(v, b) > 0 : cmp(v, b) >= 0)) return false;
      return true;
    });
  }

  function lenientJSON(text) {
    try { return JSON.parse(text); } catch (e) {}
    const stripped = text.replace(/^﻿/, '').replace(/\/\*[\s\S]*?\*\//g, '').replace(/(^|[^:"'])\/\/.*$/gm, '$1').replace(/,\s*([}\]])/g, '$1');
    return JSON.parse(stripped);
  }

  // Small TOML reader good enough for mods.toml / neoforge.mods.toml
  function parseTOML(text) {
    const out = {}; let cur = out;
    const lines = text.replace(/\r/g, '').split('\n');
    const setPath = (obj, path, val) => { let o = obj; for (let i = 0; i < path.length - 1; i++) { o[path[i]] = o[path[i]] || {}; o = o[path[i]]; } o[path[path.length - 1]] = val; };
    const getArrTable = path => { let o = out; for (let i = 0; i < path.length - 1; i++) { if (Array.isArray(o[path[i]])) o = o[path[i]][o[path[i]].length - 1]; else { o[path[i]] = o[path[i]] || {}; o = o[path[i]]; } } const k = path[path.length - 1]; if (!Array.isArray(o[k])) o[k] = []; const t = {}; o[k].push(t); return t; };
    const getTable = path => { let o = out; for (const k of path) { if (Array.isArray(o[k])) o = o[k][o[k].length - 1]; else { o[k] = o[k] || {}; o = o[k]; } } return o; };
    const splitKey = k => k.split('.').map(x => x.trim().replace(/^["']|["']$/g, ''));
    function parseValue(s, i, ctx) {
      s = s.trim();
      if (s.startsWith('"""') || s.startsWith("'''")) {
        const q = s.slice(0, 3); let rest = s.slice(3); let buf = '';
        while (!rest.includes(q)) { buf += rest + '\n'; i++; if (i >= lines.length) break; rest = lines[i]; }
        buf += rest.slice(0, rest.indexOf(q)); ctx.i = i; return buf.replace(/^\n/, '');
      }
      if (s.startsWith('"')) { const m = /^"((?:[^"\\]|\\.)*)"/.exec(s); return m ? JSON.parse('"' + m[1] + '"') : s; }
      if (s.startsWith("'")) { const e = s.indexOf("'", 1); return s.slice(1, e); }
      if (s.startsWith('[')) {
        let buf = s; let depth = 0;
        const count = t => { for (const ch of t) { if (ch === '[') depth++; else if (ch === ']') depth--; } };
        depth = 0; count(s);
        while (depth > 0 && i + 1 < lines.length) { i++; buf += '\n' + lines[i].replace(/#.*$/, ''); count(lines[i].replace(/#.*$/, '')); }
        ctx.i = i;
        try { return JSON.parse(buf.replace(/'/g, '"').replace(/,\s*]/g, ']').replace(/(\w+)\s*=\s*/g, '"$1":').replace(/\{/g, '{').replace(/\n/g, ' ')); } catch (e) { return buf; }
      }
      if (s.startsWith('{')) { const obj = {}; s.slice(1, s.lastIndexOf('}')).split(',').forEach(p => { const eq = p.indexOf('='); if (eq > 0) obj[p.slice(0, eq).trim()] = parseValue(p.slice(eq + 1), i, {}); }); return obj; }
      const v = s.replace(/\s+#.*$/, '');
      if (v === 'true') return true; if (v === 'false') return false;
      if (/^[+-]?\d+(\.\d+)?$/.test(v)) return Number(v);
      return v;
    }
    for (let i = 0; i < lines.length; i++) {
      const raw = lines[i]; const l = raw.trim();
      if (!l || l.startsWith('#')) continue;
      if (l.startsWith('[[')) { cur = getArrTable(splitKey(l.slice(2, l.indexOf(']]')))); continue; }
      if (l.startsWith('[')) { cur = getTable(splitKey(l.slice(1, l.indexOf(']')))); continue; }
      const eq = l.indexOf('='); if (eq < 0) continue;
      const key = splitKey(l.slice(0, eq));
      const ctx = { i };
      const val = parseValue(l.slice(eq + 1), i, ctx); i = ctx.i;
      setPath(cur, key, val);
    }
    return out;
  }

  function parseYAMLish(text) {
    const out = {}; let lastKey = null;
    for (const raw of text.replace(/\r/g, '').split('\n')) {
      if (!raw.trim() || raw.trim().startsWith('#')) continue;
      const top = /^([A-Za-z0-9_-]+):\s*(.*)$/.exec(raw);
      if (top) { lastKey = top[1]; let v = top[2].trim(); if (v.startsWith('[') && v.endsWith(']')) v = v.slice(1, -1).split(',').map(x => x.trim().replace(/^['"]|['"]$/g, '')).filter(Boolean); else v = v.replace(/^['"]|['"]$/g, ''); out[lastKey] = v === '' ? [] : v; continue; }
      const li = /^\s+-\s+(.*)$/.exec(raw);
      if (li && lastKey) { if (!Array.isArray(out[lastKey])) out[lastKey] = out[lastKey] ? [out[lastKey]] : []; out[lastKey].push(li[1].replace(/^['"]|['"]$/g, '')); }
    }
    return out;
  }

  function parseManifest(text) {
    const out = {}; let last = null;
    for (const line of text.replace(/\r/g, '').split('\n')) {
      if (line.startsWith(' ') && last) { out[last] += line.slice(1); continue; }
      const i = line.indexOf(':'); if (i <= 0) { if (!line.trim()) { /* section break: keep main attrs only */ } continue; }
      last = line.slice(0, i).trim(); if (!(last in out)) out[last] = line.slice(i + 1).trim(); else last = null;
    }
    return out;
  }

  /** files: Map name -> text (only small text files are passed). Returns normalized metadata. */
  function read(files, classNames) {
    const meta = { loader: null, loaders: [], id: null, ids: [], name: null, version: null, description: null, authors: [], license: null, icon: null, homepage: null, sources: null, issues: null,
      environment: null, entrypoints: [], mixinConfigs: [], accessWidener: null, jars: [], deps: [], mcRange: null, mcRangeKind: null, mcRangeRaw: null, raw: {}, warnings: [] };
    const get = n => files.get(n);
    const addLoader = l => { if (!meta.loaders.includes(l)) meta.loaders.push(l); if (!meta.loader) meta.loader = l; };
    try {
      const fmj = get('fabric.mod.json');
      if (fmj) {
        const j = lenientJSON(fmj); meta.raw['fabric.mod.json'] = j; addLoader('fabric');
        meta.id = j.id; meta.name = j.name || j.id; meta.version = j.version; meta.description = j.description;
        meta.authors = (j.authors || []).map(a => typeof a === 'string' ? a : a.name).filter(Boolean);
        meta.license = Array.isArray(j.license) ? j.license.join(', ') : j.license; meta.icon = typeof j.icon === 'string' ? j.icon : j.icon && Object.values(j.icon).pop();
        meta.environment = j.environment || '*';
        if (j.contact) { meta.homepage = j.contact.homepage; meta.sources = j.contact.sources; meta.issues = j.contact.issues; }
        for (const [k, v] of Object.entries(j.entrypoints || {})) for (const e of v) meta.entrypoints.push({ kind: k, value: typeof e === 'string' ? e : e.value });
        (j.mixins || []).forEach(m => meta.mixinConfigs.push(typeof m === 'string' ? m : m.config));
        meta.accessWidener = j.accessWidener || null;
        meta.jars = (j.jars || []).map(x => x.file);
        for (const [k, v] of Object.entries(j.depends || {})) meta.deps.push({ id: k, range: Array.isArray(v) ? v.join(' || ') : v, kind: 'depends' });
        for (const [k, v] of Object.entries(j.recommends || {})) meta.deps.push({ id: k, range: String(v), kind: 'recommends' });
        for (const [k, v] of Object.entries(j.breaks || {})) meta.deps.push({ id: k, range: String(v), kind: 'breaks' });
        if (j.depends && j.depends.minecraft) { meta.mcRange = j.depends.minecraft; meta.mcRangeKind = 'fabric'; meta.mcRangeRaw = Array.isArray(j.depends.minecraft) ? j.depends.minecraft.join(' || ') : j.depends.minecraft; }
        meta.ids.push(j.id);
      }
      const qmj = get('quilt.mod.json');
      if (qmj) {
        const j = lenientJSON(qmj); meta.raw['quilt.mod.json'] = j; addLoader('quilt');
        const q = j.quilt_loader || {}; const md = q.metadata || {};
        meta.id = meta.id || q.id; meta.name = meta.name || md.name || q.id; meta.version = meta.version || q.version; meta.description = meta.description || md.description;
        if (!meta.authors.length) meta.authors = Object.keys(md.contributors || {});
        meta.icon = meta.icon || md.icon;
        for (const [k, v] of Object.entries(q.entrypoints || {})) [].concat(v).forEach(e => meta.entrypoints.push({ kind: k, value: typeof e === 'string' ? e : e.value }));
        [].concat(j.mixin || []).forEach(m => meta.mixinConfigs.push(m));
        (q.jars || []).forEach(x => meta.jars.push(x));
        for (const d of (q.depends || [])) { const id = typeof d === 'string' ? d : d.id; const range = typeof d === 'string' ? '*' : d.versions; meta.deps.push({ id, range: typeof range === 'string' ? range : JSON.stringify(range), kind: 'depends' }); if (id === 'minecraft' && !meta.mcRange) { meta.mcRange = range || '*'; meta.mcRangeKind = 'fabric'; meta.mcRangeRaw = typeof range === 'string' ? range : JSON.stringify(range); } }
        if (q.id) meta.ids.push(q.id);
      }
      for (const tomlName of ['META-INF/neoforge.mods.toml', 'META-INF/mods.toml']) {
        const t = get(tomlName); if (!t) continue;
        const j = parseTOML(t); meta.raw[tomlName] = j;
        addLoader(tomlName.includes('neoforge') ? 'neoforge' : (/neoforge/i.test(j.loaderVersion || '') || /neoforge/i.test(t) ? 'neoforge' : 'forge'));
        const mod = (j.mods || [])[0] || {};
        meta.id = meta.id || mod.modId; meta.name = meta.name || mod.displayName || mod.modId; meta.version = meta.version || mod.version; meta.description = meta.description || mod.description;
        if (!meta.authors.length && mod.authors) meta.authors = String(mod.authors).split(/,\s*/);
        meta.license = meta.license || j.license; meta.icon = meta.icon || mod.logoFile; meta.homepage = meta.homepage || mod.displayURL; meta.issues = meta.issues || j.issueTrackerURL;
        (j.mods || []).forEach(m => m.modId && meta.ids.push(m.modId));
        [].concat(j.mixins || []).forEach(m => m && m.config && meta.mixinConfigs.push(m.config));
        const deps = j.dependencies || {};
        for (const [owner, list] of Object.entries(deps)) for (const d of [].concat(list)) {
          if (!d || !d.modId) continue;
          meta.deps.push({ id: d.modId, range: d.versionRange, kind: (d.type || (d.mandatory === false ? 'optional' : 'required')).toLowerCase(), owner });
          if (d.modId === 'minecraft' && !meta.mcRange) { meta.mcRange = d.versionRange; meta.mcRangeKind = 'maven'; meta.mcRangeRaw = d.versionRange; }
        }
      }
      const mcmod = get('mcmod.info');
      if (mcmod) { try { let j = lenientJSON(mcmod); if (j.modList) j = j.modList; const m = [].concat(j)[0] || {}; meta.raw['mcmod.info'] = j; addLoader('forge-legacy'); meta.id = meta.id || m.modid; meta.name = meta.name || m.name; meta.version = meta.version || m.version; if (!meta.authors.length && m.authorList) meta.authors = m.authorList; if (!meta.mcRange && m.mcversion) { meta.mcRange = m.mcversion; meta.mcRangeKind = 'exact'; meta.mcRangeRaw = m.mcversion; } if (m.modid) meta.ids.push(m.modid); } catch (e) { meta.warnings.push('mcmod.info could not be parsed'); } }
      for (const yn of ['paper-plugin.yml', 'plugin.yml', 'bungee.yml']) {
        const y = get(yn); if (!y) continue;
        const j = parseYAMLish(y); meta.raw[yn] = j; addLoader(yn === 'bungee.yml' ? 'bungeecord' : yn === 'paper-plugin.yml' ? 'paper' : 'bukkit');
        meta.name = meta.name || j.name; meta.id = meta.id || (j.name || '').toLowerCase(); meta.version = meta.version || j.version; meta.description = meta.description || j.description;
        if (!meta.authors.length) meta.authors = [].concat(j.authors || j.author || []);
        if (j.main) meta.entrypoints.push({ kind: 'main', value: j.main });
        if (j['api-version'] && !meta.mcRange) { meta.mcRange = '>=' + j['api-version']; meta.mcRangeKind = 'fabric'; meta.mcRangeRaw = 'api-version ' + j['api-version'] + ' (minimum)'; }
        if (j.name) meta.ids.push(String(j.name).toLowerCase());
      }
      const vpj = get('velocity-plugin.json');
      if (vpj) { const j = lenientJSON(vpj); meta.raw['velocity-plugin.json'] = j; addLoader('velocity'); meta.id = meta.id || j.id; meta.name = meta.name || j.name || j.id; meta.version = meta.version || j.version; if (!meta.authors.length) meta.authors = j.authors || []; if (j.main) meta.entrypoints.push({ kind: 'main', value: j.main }); }
      const jj = get('META-INF/jarjar/metadata.json');
      if (jj) { try { const j = lenientJSON(jj); (j.jars || []).forEach(x => x.path && meta.jars.push(x.path)); } catch (e) {} }
      const pack = get('pack.mcmeta');
      if (pack) { try { meta.raw['pack.mcmeta'] = lenientJSON(pack); } catch (e) {} }
    } catch (e) { meta.warnings.push('Metadata parse error: ' + e.message); }
    const mf = get('META-INF/MANIFEST.MF');
    meta.manifest = mf ? parseManifest(mf) : {};
    if (meta.manifest.MixinConfigs) meta.manifest.MixinConfigs.split(',').map(s => s.trim()).filter(Boolean).forEach(c => meta.mixinConfigs.includes(c) || meta.mixinConfigs.push(c));
    if (!meta.loader && meta.manifest['FMLModType']) addLoader('forge');
    if (!meta.loader) {
      if (classNames.some(n => /^net\/minecraft\/client\/main\/Main$/.test(n))) { meta.isMinecraftItself = true; addLoader('minecraft'); }
      else if (classNames.some(n => n.startsWith('net/fabricmc/loader/'))) { meta.isLoaderItself = true; addLoader('fabric-loader'); }
      else addLoader('library');
    }
    meta.ids = Array.from(new Set(meta.ids.filter(Boolean)));
    return meta;
  }

  /** Evaluate the declared Minecraft range against every supported version. */
  function compat(meta, info) {
    const rows = MC_VERSIONS.map(mv => {
      let claimed = null;
      if (meta.mcRange != null) {
        try {
          if (meta.mcRangeKind === 'maven') claimed = mavenTest(meta.mcRange, mv.v);
          else if (meta.mcRangeKind === 'exact') claimed = String(meta.mcRange).split(/[,\s]+/).some(x => wildcardMatch(x, mv.v));
          else claimed = fabricTest(meta.mcRange, mv.v);
        } catch (e) { claimed = null; }
      }
      const notes = [];
      let ok = claimed;
      if (info.maxJava > mv.java) { notes.push('needs Java ' + info.maxJava + ', this version ships Java ' + mv.java); if (claimed) ok = 'warn'; }
      if (info.namespace === 'intermediary' && !mv.obf) { notes.push('uses intermediary names; 26.x has no intermediary'); if (claimed) ok = 'warn'; }
      if (info.namespace === 'mojang' && meta.loader === 'fabric' && mv.obf) { notes.push('references unobfuscated Mojang names; Fabric on 1.21.x runs on intermediary'); if (claimed) ok = 'warn'; }
      return { v: mv.v, name: mv.name, java: mv.java, obf: mv.obf, claimed, status: ok, notes };
    });
    return rows;
  }

  root.UMeta = { MC_VERSIONS, read, compat, fabricTest, mavenTest, parseTOML, parseManifest, lenientJSON, cmp };
})(typeof self !== 'undefined' ? self : this);
