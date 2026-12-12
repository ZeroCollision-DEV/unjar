/* Unjar — mapping support.
 * Minecraft 1.21–1.21.11 is obfuscated; Fabric mods reference "intermediary" names
 * (class_310, method_1548, field_1983). Unjar can remap them to readable Yarn names:
 *   - built-in dictionary (Yarn 1.21.11, intermediary names are stable across versions)
 *   - exact Yarn for the detected version, fetched from maven.fabricmc.net
 *   - any mapping file you load: Tiny v1/v2, ProGuard (Mojang), TSRG/TSRG2, SRG/CSRG
 * Minecraft 26.1+ ships unobfuscated, so 26.x mods need no remapping. */
(function (root) {
  'use strict';

  class Mappings {
    constructor(label) { this.label = label; this.cls = new Map(); this.fld = new Map(); this.mth = new Map(); this.flatF = new Map(); this.flatM = new Map(); }
    get size() { return this.cls.size + this.fld.size + this.mth.size + this.flatF.size + this.flatM.size; }
    names() {
      const self = this;
      const shortCls = n => self.cls.get(n);
      return {
        cls: n => {
          const direct = shortCls(n); if (direct) return direct;
          // inner classes: net/minecraft/class_310$class_1234
          if (n.includes('$')) { const parts = n.split('$'); const outer = shortCls(parts[0]); if (outer) { return outer + '$' + parts.slice(1).map(p => { const m = /^class_\d+$/.test(p) ? self.cls.get(parts[0] + '$' + p) : null; return m ? m.slice(m.lastIndexOf('$') + 1) : p; }).join('$'); } }
          return null;
        },
        field: (o, n, d) => self.fld.get(o + '.' + n) || self.flatF.get(n) || null,
        method: (o, n, d) => self.mth.get(o + '.' + n + d) || self.mth.get(o + '.' + n) || self.flatM.get(n) || null
      };
    }
  }

  /** The bundled dictionary: {v, c:{"class_310":"client/MinecraftClient"}, m:{"1548":"getSession"}, f:{...}} */
  function fromBuiltin(json) {
    const mp = new Mappings('Yarn ' + json.v + ' (built-in)');
    for (const [k, v] of Object.entries(json.c)) {
      const key = 'net/minecraft/' + k;
      const val = 'net/minecraft/' + v;
      mp.cls.set(key, val);
    }
    for (const [k, v] of Object.entries(json.m)) mp.flatM.set('method_' + k, v);
    for (const [k, v] of Object.entries(json.f)) mp.flatF.set('field_' + k, v);
    return mp;
  }

  function detectFormat(text) {
    const head = text.slice(0, 200);
    if (/^tiny\t2\t/.test(head)) return 'tiny2';
    if (/^v1\t/.test(head)) return 'tiny1';
    if (/^tsrg2 /.test(head)) return 'tsrg2';
    if (/^(CL|FD|MD|PK): /m.test(head)) return 'srg';
    if (/^\S+ -> \S+:$/m.test(text.slice(0, 4000)) || /^#.*\n\S+ -> \S+:/m.test(text.slice(0, 4000))) return 'proguard';
    if (/^\S+ \S+$/m.test(head) && /^\t/m.test(text.slice(0, 2000))) return 'tsrg';
    if (/^\S+ \S+ \S+/m.test(head)) return 'csrg';
    return null;
  }

  /**
   * Parse a mapping file and return Mappings that map FROM `fromNs` TO `toNs`.
   * For tiny files, defaults map intermediary -> named. For ProGuard (Mojang) files the
   * direction is obfuscated -> named, which is useful for unmapped/obfuscated jars.
   */
  function parse(text, opts) {
    opts = opts || {};
    const fmt = opts.format || detectFormat(text);
    if (!fmt) throw new Error('Unrecognised mapping format');
    const mp = new Mappings(opts.label || fmt);
    const lines = text.split(/\r?\n/);
    if (fmt === 'tiny2' || fmt === 'tiny1') {
      const header = lines[0].split('\t');
      const ns = fmt === 'tiny2' ? header.slice(3) : header.slice(1);
      const from = ns.indexOf(opts.from || (ns.includes('intermediary') ? 'intermediary' : ns[0]));
      const to = ns.indexOf(opts.to || (ns.includes('named') ? 'named' : ns[ns.length - 1]));
      if (from < 0 || to < 0) throw new Error('Namespaces not found: ' + ns.join(', '));
      let cur = null; let curFromName = null;
      if (fmt === 'tiny2') {
        for (let i = 1; i < lines.length; i++) {
          const p = lines[i].split('\t');
          if (p[0] === 'c') { curFromName = p[1 + from]; cur = p[1 + to]; if (curFromName && cur && curFromName !== cur) mp.cls.set(curFromName, cur); }
          else if (p[0] === '' && (p[1] === 'm' || p[1] === 'f') && p.length >= 4) {
            const a = p[3 + from], b = p[3 + to]; if (!a || !b || a === b) continue;
            if (p[1] === 'm') { mp.mth.set(curFromName + '.' + a, b); if (/^method_\d+$/.test(a)) mp.flatM.set(a, b); }
            else { mp.fld.set(curFromName + '.' + a, b); if (/^field_\d+$/.test(a)) mp.flatF.set(a, b); }
          }
        }
      } else {
        for (const l of lines) {
          const p = l.split('\t');
          if (p[0] === 'CLASS') { if (p[1 + from] !== p[1 + to]) mp.cls.set(p[1 + from], p[1 + to]); }
          else if (p[0] === 'METHOD' || p[0] === 'FIELD') { const a = p[3 + from], b = p[3 + to]; if (a && b && a !== b) { (p[0] === 'METHOD' ? mp.flatM : mp.flatF).set(a, b); } }
        }
      }
    } else if (fmt === 'proguard') {
      // Mojang mappings: named -> obf ; we invert to obf -> named
      let curObf = null, curNamed = null;
      for (const l of lines) {
        if (!l || l.startsWith('#')) continue;
        if (!l.startsWith(' ')) {
          const m = /^(\S+) -> (\S+):$/.exec(l); if (!m) continue;
          curNamed = m[1].replace(/\./g, '/'); curObf = m[2].replace(/\./g, '/');
          if (curNamed !== curObf) mp.cls.set(curObf, curNamed);
        } else {
          const t = l.trim();
          const mm = /^(?:\d+:\d+:)?\S+ ([^\s(]+)\(([^)]*)\)(?::\d+:\d+)? -> (\S+)$/.exec(t);
          if (mm) { if (mm[1] !== mm[3]) mp.mth.set(curObf + '.' + mm[3], mm[1]); continue; }
          const fm = /^\S+ (\S+) -> (\S+)$/.exec(t);
          if (fm && fm[1] !== fm[2]) mp.fld.set(curObf + '.' + fm[2], fm[1]);
        }
      }
    } else if (fmt === 'tsrg' || fmt === 'tsrg2') {
      let cur = null;
      for (let i = fmt === 'tsrg2' ? 1 : 0; i < lines.length; i++) {
        const l = lines[i]; if (!l.trim()) continue;
        if (!l.startsWith('\t')) { const p = l.split(' '); cur = p[0]; if (p[1] && p[1] !== p[0]) mp.cls.set(p[0], p[1]); continue; }
        if (l.startsWith('\t\t')) continue;
        const p = l.trim().split(' ');
        if (p.length >= 3 && p[1].startsWith('(')) { if (p[0] !== p[2]) { mp.mth.set(cur + '.' + p[0], p[2]); if (/^m_\d+_$|^func_/.test(p[0])) mp.flatM.set(p[0], p[2]); } }
        else if (p.length >= 2) { if (p[0] !== p[1]) { mp.fld.set(cur + '.' + p[0], p[p.length - 1]); if (/^f_\d+_$|^field_/.test(p[0])) mp.flatF.set(p[0], p[p.length - 1]); } }
      }
    } else if (fmt === 'srg') {
      for (const l of lines) {
        const p = l.split(' ');
        if (p[0] === 'CL:') mp.cls.set(p[1], p[2]);
        else if (p[0] === 'FD:') { const a = p[1], b = p[2]; const ao = a.slice(0, a.lastIndexOf('/')), an = a.slice(a.lastIndexOf('/') + 1); mp.fld.set(ao + '.' + an, b.slice(b.lastIndexOf('/') + 1)); mp.flatF.set(an, b.slice(b.lastIndexOf('/') + 1)); }
        else if (p[0] === 'MD:') { const a = p[1], b = p[3]; const ao = a.slice(0, a.lastIndexOf('/')), an = a.slice(a.lastIndexOf('/') + 1); const bn = b.slice(b.lastIndexOf('/') + 1); mp.mth.set(ao + '.' + an, bn); if (/^func_/.test(an)) mp.flatM.set(an, bn); }
      }
    } else if (fmt === 'csrg') {
      for (const l of lines) {
        const p = l.split(' ');
        if (p.length === 2) mp.cls.set(p[0], p[1]);
        else if (p.length === 3) mp.fld.set(p[0] + '.' + p[1], p[2]);
        else if (p.length === 4) mp.mth.set(p[0] + '.' + p[1], p[3]);
      }
    }
    return mp;
  }

  /** Fetch Yarn (merged v2) for a game version from Fabric's maven, unzip, parse. */
  async function fetchYarn(gameVersion, onStatus) {
    const say = m => onStatus && onStatus(m);
    say('Looking up Yarn builds for ' + gameVersion + '…');
    const meta = await fetch('https://meta.fabricmc.net/v2/versions/yarn/' + encodeURIComponent(gameVersion)).then(r => r.json());
    if (!Array.isArray(meta) || !meta.length) throw new Error('No Yarn mappings published for ' + gameVersion + (/^2\d\./.test(gameVersion) ? ' (26.x is unobfuscated: no remapping needed)' : ''));
    const v = meta[0].version;
    const url = 'https://maven.fabricmc.net/net/fabricmc/yarn/' + encodeURIComponent(v) + '/yarn-' + encodeURIComponent(v) + '-mergedv2.jar';
    say('Downloading Yarn ' + v + '…');
    const buf = new Uint8Array(await fetch(url).then(r => { if (!r.ok) throw new Error('HTTP ' + r.status); return r.arrayBuffer(); }));
    const z = root.UZip.open(buf);
    const e = z.entries.find(e => e.name === 'mappings/mappings.tiny');
    if (!e) throw new Error('mappings.tiny missing in Yarn jar');
    const text = new TextDecoder().decode(await e.read());
    say('Parsing Yarn ' + v + '…');
    return parse(text, { label: 'Yarn ' + v, from: 'intermediary', to: 'named' });
  }

  root.UMappings = { Mappings, parse, fromBuiltin, fetchYarn, detectFormat };
})(typeof self !== 'undefined' ? self : this);
