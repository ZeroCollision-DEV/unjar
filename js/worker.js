/* Unjar — Web Worker: runs analysis and serves code/bytes to the UI. Nothing leaves the browser
 * except optional lookups the user enabled (Modrinth hash check, Fabric mapping download). */
importScripts('zip.js', 'classfile.js', 'hash.js', 'emulator.js', 'decompiler.js', 'families.js', 'rules.js', 'metadata.js', 'mappings.js', 'analyzer.js');

const scans = new Map(); // scanId -> state
let builtinMappings = null;

function reply(id, ok, data, transfer) { self.postMessage({ id, ok, data }, transfer || []); }

async function getBuiltin() {
  if (builtinMappings) return builtinMappings;
  const j = await fetch('../data/yarn-names.json').then(r => { if (!r.ok) throw new Error('HTTP ' + r.status); return r.json(); });
  builtinMappings = UMappings.fromBuiltin(j);
  return builtinMappings;
}

self.onmessage = async ev => {
  const { id, type, args } = ev.data;
  try {
    switch (type) {
      case 'analyze': {
        const { scanId, name, buffer, opts } = args;
        const bytes = new Uint8Array(buffer);
        const r = await UAnalyzer.analyze(bytes, name, opts, (pct, msg) => self.postMessage({ progress: true, scanId, pct, msg }));
        scans.set(scanId, r.state);
        // default remapping for intermediary mods
        if (opts && opts.autoRemap !== false && r.report.versions.namespace === 'intermediary') {
          try { const m = await getBuiltin(); r.state.mappings = m; r.state.mapLabel = m.label; r.report.mapping = { label: m.label, size: m.size, auto: true }; } catch (e) { r.report.mapping = { error: 'Built-in mappings unavailable: ' + e.message }; }
        }
        reply(id, true, r.report);
        break;
      }
      case 'decompile': {
        const { scanId, path, o } = args;
        const { st, p } = UAnalyzer.resolveState(scans.get(scanId), path);
        const r = UAnalyzer.decompileWith(st, p, o);
        reply(id, true, { text: r.text, members: r.members, decrypted: r.decrypted, stats: r.stats });
        break;
      }
      case 'bytecode': {
        const { scanId, path, kind } = args;
        const { st, p } = UAnalyzer.resolveState(scans.get(scanId), path);
        const cf = st.classes.get(p); if (!cf) throw new Error('Class not found');
        reply(id, true, kind === 'cp' ? UDecompiler.constantPoolText(cf) : UDecompiler.bytecodeText(cf));
        break;
      }
      case 'entry': {
        const { scanId, path } = args;
        const { st, p } = UAnalyzer.resolveState(scans.get(scanId), path);
        const e = st.entries.get(p); if (!e) throw new Error('Entry not found: ' + p);
        const copy = e.data.slice();
        reply(id, true, copy, [copy.buffer]);
        break;
      }
      case 'xrefs': {
        const { scanId, key, kind } = args;
        const st = scans.get(scanId);
        const map = kind === 'field' ? st.fields : kind === 'class' ? st.classRefs : st.refs;
        const out = [];
        for (const [k, locs] of map) if (k === key || k.startsWith(key)) out.push({ key: k, locs });
        reply(id, true, out.slice(0, 200));
        break;
      }
      case 'search': {
        const { scanId, q, mode } = args;
        const st = scans.get(scanId);
        const out = [];
        const re = mode === 'regex' ? new RegExp(q, 'i') : null;
        const test = s => re ? re.test(s) : s.toLowerCase().includes(q.toLowerCase());
        for (const n of st.classes.keys()) if (test(n.replace(/\//g, '.'))) { out.push({ kind: 'class', value: n }); if (out.length > 300) break; }
        for (const [k, locs] of st.refs) if (test(k.replace(/\//g, '.'))) { out.push({ kind: 'call', value: k, locs: locs.slice(0, 5) }); if (out.length > 600) break; }
        for (const s of st.strings.values()) if (test(s.value)) { out.push({ kind: 'string', value: s.value.slice(0, 300), locs: s.locs.slice(0, 5), decrypted: s.decrypted }); if (out.length > 900) break; }
        if (mode === 'code') {
          for (const n of st.classes.keys()) {
            try { const r = UAnalyzer.decompileWith(st, n, { remap: !!st.mappings }); const lines = r.text.split('\n'); lines.forEach((l, i) => { if (test(l)) out.push({ kind: 'code', value: l.trim().slice(0, 240), cls: n, line: i + 1 }); }); } catch (e) {}
            if (out.length > 1500) break;
          }
        }
        reply(id, true, out);
        break;
      }
      case 'mappings': {
        const { scanId, source, text, gameVersion, label } = args;
        const st = scans.get(scanId);
        let m;
        if (source === 'builtin') m = await getBuiltin();
        else if (source === 'yarn') m = await UMappings.fetchYarn(gameVersion, msg => self.postMessage({ progress: true, scanId, pct: null, msg }));
        else if (source === 'text') m = UMappings.parse(text, { label: label || 'Custom mappings' });
        else if (source === 'none') m = null;
        st.mappings = m; st.mapLabel = m ? m.label : null;
        for (const c of st.children.values()) { c.mappings = m; c.mapLabel = st.mapLabel; }
        reply(id, true, m ? { label: m.label, size: m.size } : null);
        break;
      }
      case 'export': {
        const { scanId, o } = args;
        const st = scans.get(scanId);
        const files = []; let i = 0; const total = st.classes.size;
        for (const n of st.classes.keys()) {
          if (n.includes('$') && !o.inner) { /* inner classes are decompiled separately */ }
          try { const r = UAnalyzer.decompileWith(st, n, o); files.push({ name: (r.mappedName || n) + '.java', data: r.text }); } catch (e) { files.push({ name: n + '.java', data: '// failed: ' + e.message }); }
          if (++i % 25 === 0) self.postMessage({ progress: true, scanId, pct: Math.round(100 * i / total), msg: 'Decompiling ' + i + '/' + total });
        }
        for (const [name, e] of st.entries) if (!/\.class$/i.test(name) && e.info.type === 'text') files.push({ name: 'resources/' + name, data: e.data });
        const blob = UZip.write(files);
        reply(id, true, blob);
        break;
      }
      case 'diff': {
        const { scanId, buffer, name } = args;
        const st = scans.get(scanId);
        const z = UZip.open(new Uint8Array(buffer));
        const other = new Map();
        for (const e of z.entries) if (!e.dir) other.set(e.name, e);
        const added = [], removed = [], changed = [], same = [];
        for (const [n, e] of st.entries) { const o = other.get(n); if (!o) removed.push({ name: n, size: e.info.size }); else if (o.crc !== e.info.crc) changed.push({ name: n, a: e.info.size, b: o.usize }); else same.push(n); }
        for (const [n, o] of other) if (!st.entries.has(n)) added.push({ name: n, size: o.usize });
        // member-level diff for changed classes
        for (const c of changed.filter(c => c.name.endsWith('.class')).slice(0, 200)) {
          try {
            const a = UClass.parse(st.entries.get(c.name).data), b = UClass.parse(await other.get(c.name).read());
            const sig = cf => new Set(cf.methods.map(m => m.name + m.desc).concat(cf.fields.map(f => 'field ' + f.name + ':' + f.desc)));
            const A = sig(a), Bs = sig(b);
            c.membersAdded = [...Bs].filter(x => !A.has(x)); c.membersRemoved = [...A].filter(x => !Bs.has(x));
            const sa = new Set(a.cp.filter(x => x && x.tag === 8).map(x => x.v)), sb = new Set(b.cp.filter(x => x && x.tag === 8).map(x => x.v));
            c.stringsAdded = [...sb].filter(x => !sa.has(x)).slice(0, 40);
          } catch (e) { c.err = e.message; }
        }
        reply(id, true, { name, added, removed, changed, same: same.length });
        break;
      }
      case 'drop': { scans.delete(args.scanId); reply(id, true, null); break; }
      default: throw new Error('Unknown request ' + type);
    }
  } catch (e) {
    reply(id, false, { message: e.message, stack: e.stack });
  }
};
