/* Unjar — analysis engine (runs inside the Web Worker). */
(function (root) {
  'use strict';
  const { UZip, UClass, UHash, UEmu, UDeobf, URenamer, UDecompiler, URules, UFamilies, UMeta } = root;

  const TEXT_EXT = /\.(json|json5|txt|md|toml|ya?ml|properties|cfg|conf|ini|xml|mcmeta|lang|js|ts|mf|sf|accesswidener|aw|classtweaker|csv|html?|css|sh|bat|cmd|ps1|vbs|py|kt|java|gradle|log|snbt|mcfunction|glsl|vsh|fsh|frag|vert|list|policy|service|in)$/i;
  const KNOWN_BSM = new Set(['java/lang/invoke/LambdaMetafactory', 'java/lang/invoke/StringConcatFactory', 'java/lang/runtime/ObjectMethods', 'java/lang/runtime/SwitchBootstraps', 'java/lang/invoke/ConstantBootstraps']);
  const NET_REFS = /^(java\/net\/(URL\.openConnection|URL\.openStream|Socket\.<init>|URLClassLoader)|java\/net\/http\/HttpClient\.send|okhttp3\/|org\/apache\/http\/)/;
  const POPULAR = new Set(['sodium', 'iris', 'lithium', 'fabric-api', 'fabric', 'modmenu', 'journeymap', 'xaerominimap', 'xaeroworldmap', 'jei', 'roughlyenoughitems', 'create', 'entityculling', 'ferritecore', 'appleskin', 'jade', 'waystones', 'essential', 'litematica', 'malilib', 'tweakeroo', 'minihud', 'worldedit', 'voicechat', 'cloth-config', 'cloth_config', 'continuity', 'indium', 'sodium-extra', 'sodium_extra', 'reeses-sodium-options', 'reeses_sodium_options', 'krypton', 'c2me', 'immediatelyfast', 'moreculling', 'betterf3', 'zoomify', 'freecam', 'architectury', 'balm', 'yet_another_config_lib_v3', 'yacl', 'lambdynlights', 'dynamic_fps', 'dynamicfps', 'notenoughanimations', 'badoptimizations', 'skinlayers3d', '3dskinlayers', 'chat_heads', 'wthit', 'emi', 'mousetweaks', 'inventoryprofilesnext', 'controlling', 'searchables', 'replaymod', 'axiom', 'distanthorizons', 'starlight', 'puzzle', 'cit-resewn', 'citresewn', 'entity_model_features', 'entity_texture_features', 'optifabric', 'meteor-client', 'baritone', 'carpet', 'servux', 'syncmatica', 'nvidium', 'noisium', 'modernfix', 'ears', 'figura', 'clumps', 'geckolib', 'cardinal-components', 'owo', 'trinkets', 'accessories', 'curios', 'patchouli', 'kotlinforforge', 'fabric-language-kotlin', 'fabric_language_kotlin']);

  function detectType(b, name) {
    if (b.length >= 8 && b[0] === 0xca && b[1] === 0xfe && b[2] === 0xba && b[3] === 0xbe) {
      const major = (b[6] << 8) | b[7]; const nfat = (b[4] << 24) | (b[5] << 16) | (b[6] << 8) | b[7];
      if (major >= 45 && major < 120) return 'class'; if (nfat > 0 && nfat < 20) return 'macho';
    }
    if (b.length >= 4 && b[0] === 0x50 && b[1] === 0x4b && (b[2] === 3 || b[2] === 5)) return 'zip';
    if (b.length >= 2 && b[0] === 0x4d && b[1] === 0x5a) return 'pe';
    if (b.length >= 4 && b[0] === 0x7f && b[1] === 0x45 && b[2] === 0x4c && b[3] === 0x46) return 'elf';
    if (b.length >= 4 && ((b[0] === 0xfe && b[1] === 0xed && b[2] === 0xfa) || (b[0] === 0xce && b[1] === 0xfa && b[2] === 0xed && b[3] === 0xfe) || (b[0] === 0xcf && b[1] === 0xfa && b[2] === 0xed && b[3] === 0xfe))) return 'macho';
    if (b.length >= 4 && b[0] === 0x89 && b[1] === 0x50 && b[2] === 0x4e && b[3] === 0x47) return 'png';
    if (b.length >= 3 && b[0] === 0xff && b[1] === 0xd8 && b[2] === 0xff) return 'jpeg';
    if (b.length >= 4 && b[0] === 0x47 && b[1] === 0x49 && b[2] === 0x46) return 'gif';
    if (b.length >= 4 && b[0] === 0x4f && b[1] === 0x67 && b[2] === 0x67 && b[3] === 0x53) return 'ogg';
    if (b.length >= 4 && b[0] === 0x52 && b[1] === 0x49 && b[2] === 0x46 && b[3] === 0x46) return 'riff';
    if (b.length >= 2 && b[0] === 0x1f && b[1] === 0x8b) return 'gzip';
    if (b.length >= 6 && b[0] === 0x37 && b[1] === 0x7a && b[2] === 0xbc) return '7z';
    if (/\.(class)$/i.test(name)) return 'class-broken';
    if (TEXT_EXT.test(name) || isText(b)) return 'text';
    return 'binary';
  }
  function isText(b) {
    const n = Math.min(b.length, 2048); if (!n) return true; let bad = 0;
    for (let i = 0; i < n; i++) { const c = b[i]; if (c === 0) return false; if (c < 9 || (c > 13 && c < 32)) bad++; }
    return bad / n < 0.02;
  }
  const EXT_OK = { class: /\.class$/i, zip: /\.(jar|zip|litemod|mrpack)$/i, pe: /\.(exe|dll|sys)$/i, elf: /\.(so(\.\d+)*)$/i, macho: /\.(dylib|jnilib)$/i, png: /\.png$/i, jpeg: /\.jpe?g$/i, gif: /\.gif$/i, ogg: /\.(ogg|oga)$/i };

  function obfNameScore(n) {
    if (!n) return 0;
    if (/^[Il1|]{3,}$/.test(n) || /[^\x20-\x7e]/.test(n)) return 1;
    if (/^(if|do|for|int|new|try|var|null|true|false|class|this|super|goto|const)$/.test(n)) return 1;
    if (n.length <= 2 && !/^(id|io|ui|gl|ok|x|y|z|i|j|k|on|of|to|at|is|it|by|up|me|op|fx|db|ip)$/i.test(n)) return 0.9;
    if (n.length >= 8 && /^[a-z]+$/i.test(n)) { const v = (n.match(/[aeiou]/gi) || []).length; if (v / n.length < 0.12) return 0.8; }
    if (/^[a-zA-Z]{1,3}\d*$/.test(n) && n.length <= 3) return 0.6;
    if (/^[A-Z][a-z]{2}[A-Z][a-z]{2}[A-Z]/.test(n) && n.length > 20 && !/[aeiou]{2}/i.test(n)) return 0.5;
    if (n.length > 60) return 0.7;
    return 0;
  }

  /** Main entry. Returns { report, state } */
  /** Files that were added to a signed jar after it was signed: the signer's list (META-INF/*.SF) does not name them. */
  function unsignedFiles(entries) {
    const covered = new Set(), dec = new TextDecoder(); let by = null;
    for (const [name, e] of entries) {
      if (!/^META-INF\/[^\/]+\.SF$/i.test(name) || e.data.length > 32 * 1024 * 1024) continue;
      const text = dec.decode(e.data).replace(/\r\n?/g, '\n').replace(/\n /g, ''); let any = false;
      for (const m of text.matchAll(/^Name: (.*)$/gm)) { covered.add(m[1]); any = true; }
      if (any) by = name;
    }
    if (!by) return null;
    const extra = []; for (const name of entries.keys()) if (!name.endsWith('/') && !/^META-INF\//i.test(name) && !covered.has(name)) extra.push(name);
    return { by, covered: covered.size, classes: extra.filter(n => /\.class$/i.test(n)), other: extra.filter(n => !/\.class$/i.test(n)) };
  }
  async function analyze(bytes, fileName, opts, progress, depth) {
    depth = depth || 0;
    const t0 = Date.now();
    opts = Object.assign({ deepBudgetMs: 12000, emulate: true, online: true, maxNested: 200, nestedBudgetMs: 60000, nestedDepth: 3 }, opts || {});
    const P = (pct, msg) => progress && progress(depth ? null : pct, (depth ? '  nested: ' : '') + msg);
    P(1, 'Hashing ' + fileName);
    const hashes = await UHash.all(bytes);
    const state = { fileName, bytes, entries: new Map(), classes: new Map(), classEntry: new Map(), decompCache: new Map(), children: new Map(), emu: null, statics: {}, refs: null };
    const report = { file: fileName, size: bytes.length, hashes, scannedAt: new Date().toISOString(), version: 1, depth };

    // ---- open archive ----
    let zip;
    const anomalies = [];
    if (bytes[0] === 0xca && bytes[1] === 0xfe && bytes[2] === 0xba && bytes[3] === 0xbe) {
      zip = { entries: [{ name: (fileName.replace(/\.class$/i, '') || 'Unknown') + '.class', csize: bytes.length, usize: bytes.length, method: 0, crc: UZip.crc32(bytes), read: async () => bytes }], comment: '', anomalies: [] };
      report.singleClass = true;
    } else {
      if (!UZip.isZip(bytes) && !(bytes.length > 22 && findSig(bytes))) throw new Error('This is not a .jar/.zip archive or a .class file.');
      zip = UZip.open(bytes);
      anomalies.push(...zip.anomalies);
    }
    report.comment = zip.comment;
    const files = zip.entries.filter(e => !e.dir);
    P(4, 'Reading ' + files.length + ' archive entries');
    const textFiles = new Map();
    const entries = [];
    let readErrors = 0;
    for (let i = 0; i < files.length; i++) {
      const e = files[i];
      let data;
      try { data = await e.read(); } catch (err) { readErrors++; anomalies.push('Could not read ' + e.name + ': ' + err.message); continue; }
      const type = detectType(data, e.name);
      const ext = (e.name.match(/\.[^./]+$/) || [''])[0].toLowerCase();
      const disguised = !!(EXT_OK[type] && !EXT_OK[type].test(e.name)) && !(type === 'zip' && /\.(mrpack|litemod|nupkg|apk|xpi)$/i.test(e.name)) && !(type === 'class' && /\.class(\.bak|\.disabled)?$/i.test(e.name));
      const ent = data.length > 2 * 1024 * 1024 ? UHash.entropy(data.subarray(0, 2 * 1024 * 1024)) : UHash.entropy(data);
      const info = { name: e.name, size: data.length, csize: e.csize, method: e.method, crc: e.crc, time: e.time, type, ext, entropy: Math.round(ent * 1000) / 1000, disguised: disguised && ['class', 'zip', 'pe', 'elf', 'macho'].includes(type) };
      if (e.duplicate) info.duplicate = true;
      entries.push(info);
      state.entries.set(e.name, { info, data });
      if (type === 'text' && data.length < 2 * 1024 * 1024) textFiles.set(e.name, new TextDecoder().decode(data));
      if (i % 64 === 0) P(4 + Math.round(16 * i / files.length), 'Reading entries (' + i + '/' + files.length + ')');
    }
    report.entries = entries;

    // ---- classes ----
    P(20, 'Parsing class files');
    const badClasses = [];
    const classSummaries = [];
    const classFiles = entries.filter(e => e.type === 'class' || e.type === 'class-broken' || /\.class$/i.test(e.name));
    for (let i = 0; i < classFiles.length; i++) {
      const ce = classFiles[i];
      const data = state.entries.get(ce.name).data;
      try {
        const cf = UClass.parse(data);
        if (state.classes.has(cf.name)) { const prev = state.classEntry.get(cf.name); if (!/^META-INF\/versions\//.test(ce.name) && !/^META-INF\/versions\//.test(prev)) { anomalies.push('Class ' + cf.name + ' defined twice (' + prev + ', ' + ce.name + ')'); } if (/^META-INF\/versions\//.test(ce.name)) continue; }
        state.classes.set(cf.name, cf); state.classEntry.set(cf.name, ce.name);
        if (cf.trailing) badClasses.push(ce.name + ': ' + cf.trailing + ' bytes after the class data');
        const expected = cf.name + '.class';
        if (!ce.name.endsWith(expected) && !/^META-INF\/versions\/\d+\//.test(ce.name)) badClasses.push(ce.name + ': declares itself as ' + cf.name.replace(/\//g, '.'));
      } catch (err) { badClasses.push(ce.name + ': ' + err.message); }
      if (i % 200 === 0) P(20 + Math.round(10 * i / Math.max(1, classFiles.length)), 'Parsing classes (' + i + '/' + classFiles.length + ')');
    }
    const classNames = Array.from(state.classes.keys());

    // ---- metadata ----
    P(31, 'Reading mod metadata');
    const meta = UMeta.read(textFiles, classNames);
    report.meta = meta;
    state.meta = meta;
    // mark declared nested jars
    for (const e of entries) if (e.type === 'zip') e.declared = meta.jars.some(j => j === e.name || e.name.endsWith(j));
    // icon
    if (meta.icon && state.entries.has(meta.icon.replace(/^\//, ''))) report.iconPath = meta.icon.replace(/^\//, '');

    // ---- per-class evidence ----
    P(33, 'Scanning bytecode');
    const strings = new Map(); // value -> {value, locs, decrypted, how, sources}
    const refs = new Map(), fields = new Map(), classRefs = new Map(), longs = new Set();
    const methodNames = [];
    const addStr = (v, loc, extra) => {
      if (typeof v !== 'string' || !v.length) return;
      let s = strings.get(v);
      if (!s) { s = { value: v, locs: [], decrypted: false }; strings.set(v, s); }
      if (loc && s.locs.length < 12 && !s.locs.some(l => l.cls === loc.cls && l.m === loc.m && l.file === loc.file)) s.locs.push(loc);
      if (extra && extra.decrypted) { s.decrypted = true; s.how = s.how || extra.how; }
    };
    const addRef = (map, key, loc) => { let a = map.get(key); if (!a) { a = []; map.set(key, a); } if (a.length < 40 && !a.some(l => l.cls === loc.cls && l.m === loc.m)) a.push(loc); };
    let totalMethods = 0, totalInsns = 0, customIndy = 0;
    const decryptorSites = new Map(); // owner.name+desc -> count
    const deepCandidates = new Set();
    let nameTotal = 0, nameObf = 0; const obfExamples = []; const unicodeTricks = [];
    const obfuscators = new Set();
    const mixins = [];
    const entrypointNetwork = [];
    const ownSet = new Set(classNames);
    const entryClasses = new Set(meta.entrypoints.map(e => String(e.value).split('::')[0].replace(/\./g, '/')));
    let nsIntermediary = 0, nsMojang = 0, nsYarn = 0, nsSrg = 0;
    let maxMajor = 0; const majors = {};

    const emu = newEmulator(state, 30000000), deobf = newDeobfuscator(state, emu); state.emu = emu; state.deobf = deobf;
    let ci = 0;
    for (const [cname, cf] of state.classes) {
      ci++;
      if (ci % 150 === 0) P(33 + Math.round(27 * ci / classNames.length), 'Scanning bytecode (' + ci + '/' + classNames.length + ')');
      majors[cf.major] = (majors[cf.major] || 0) + 1; if (cf.major > maxMajor) maxMajor = cf.major;
      const cp = cf.cp;
      // names / obfuscation
      const simple = cname.slice(cname.lastIndexOf('/') + 1).split('$');
      for (const part of simple) { if (/^\d+$/.test(part)) continue; nameTotal++; const sc = obfNameScore(part); nameObf += sc; if (sc >= 0.8 && obfExamples.length < 12) obfExamples.push(part); }
      for (const m of cf.methods) {
        if (m.name.startsWith('<') || m.name.startsWith('lambda$') || m.access & 0x1000) continue;
        nameTotal++; const sc = obfNameScore(m.name); nameObf += sc; if (sc >= 0.8 && obfExamples.length < 12) obfExamples.push(m.name);
      }
      for (const f of cf.fields) { if (f.access & 0x1000 || /^\$/.test(f.name)) continue; nameTotal++; nameObf += obfNameScore(f.name); }
      for (const n of [cname, ...cf.methods.map(m => m.name), ...cf.fields.map(f => f.name)]) if (/[​-‏‪-‮⁦-⁩﻿]/.test(n)) unicodeTricks.push(n.replace(/[​-‏‪-‮⁦-⁩﻿]/g, c => '\\u' + c.charCodeAt(0).toString(16).padStart(4, '0')));
      // constant pool scan
      for (let i = 1; i < cp.length; i++) {
        const c = cp[i]; if (!c) continue;
        if (c.tag === 7 && c.name) {
          const n = c.name[0] === '[' ? c.name.replace(/^\[+L?|;$/g, '') : c.name;
          if (!ownSet.has(n)) addRef(classRefs, n, { cls: cname });
          if (/^net\/minecraft\/class_\d+/.test(n)) nsIntermediary++;
          else if (/^net\/minecraft\/(client\/Minecraft|world\/level\/|world\/entity\/player\/Player|server\/level\/ServerPlayer|network\/chat\/Component|core\/BlockPos|resources\/ResourceLocation|world\/item\/ItemStack)$/.test(n)) nsMojang++;
          else if (/^net\/minecraft\/(client\/MinecraftClient|entity\/player\/PlayerEntity|util\/Identifier|text\/Text|util\/math\/BlockPos|item\/ItemStack|server\/network\/ServerPlayerEntity)$/.test(n)) nsYarn++;
        }
        if ((c.tag === 10 || c.tag === 11) && /^m_\d+_$/.test(c.name || '')) nsSrg++;
        if (c.tag === 5) longs.add(String(c.v));
        if (c.tag === 1 && c.v && /allatori|zelix|klassmaster|skidfuscator|branchlock|paramorphism|bozar|stringer|dasho|jnic|obfuscat/i.test(c.v) && c.v.length < 200) {
          const v = c.v;
          if (/allatori/i.test(v)) obfuscators.add('Allatori'); if (/zelix|klassmaster/i.test(v)) obfuscators.add('Zelix KlassMaster');
          if (/skidfuscator/i.test(v)) obfuscators.add('Skidfuscator'); if (/branchlock/i.test(v)) obfuscators.add('Branchlock');
          if (/paramorphism/i.test(v)) obfuscators.add('Paramorphism'); if (/bozar/i.test(v)) obfuscators.add('Bozar');
          if (/(^|[^a-z0-9])jnic([^a-z0-9]|$)/i.test(v) && !/JNIC(ompressor|ompress|Fast|Safe)|[A-Z0-9]JNIC/.test(v)) obfuscators.add('JNIC (Java-to-native)');
          if (/obfuscat(ed|ion|or) (by|with|using)/i.test(v)) obfuscators.add('Watermark: "' + v.slice(0, 80) + '"');
        }
      }
      if (/^native0\/Loader$/.test(cname)) obfuscators.add('native-obfuscator (Java-to-native)');
      if (/^dev\/jnic\//.test(cname)) obfuscators.add('JNIC (Java-to-native)');
      if (cf.methods.some(m => /ALLATORIxDEMO/.test(m.name)) || /ALLATORIxDEMO/.test(cname)) obfuscators.add('Allatori (demo)');
      // annotations: mixins
      const anns = [].concat(cf.attrs.RuntimeInvisibleAnnotations || [], cf.attrs.RuntimeVisibleAnnotations || []);
      const mixinAnn = anns.find(a => a.type === 'Lorg/spongepowered/asm/mixin/Mixin;');
      if (mixinAnn) {
        const targets = [];
        const v = mixinAnn.values.value; if (v && v.v) for (const x of [].concat(v.v)) if (x.v) targets.push(x.v.replace(/^L|;$/g, ''));
        const t = mixinAnn.values.targets; if (t && t.v) for (const x of [].concat(t.v)) if (x.v) targets.push(String(x.v).replace(/\./g, '/'));
        const inj = [];
        for (const m of cf.methods) {
          for (const a of [].concat(m.attrs.RuntimeInvisibleAnnotations || [], m.attrs.RuntimeVisibleAnnotations || [])) {
            const kind = a.type.slice(a.type.lastIndexOf('/') + 1, -1);
            if (!/^(Inject|Redirect|ModifyArg|ModifyArgs|ModifyVariable|ModifyConstant|ModifyExpressionValue|ModifyReturnValue|WrapOperation|WrapWithCondition|WrapMethod|Overwrite|Accessor|Invoker|Shadow|Unique)$/.test(kind)) continue;
            if (kind === 'Shadow' || kind === 'Unique') continue;
            const target = a.values.method ? [].concat(a.values.method.v).map(x => x.v || x).join(', ') : (a.values.value && a.values.value.v && typeof a.values.value.v === 'string' ? a.values.value.v : m.name);
            let at = '';
            if (a.values.at) { const atv = [].concat(a.values.at.v)[0]; if (atv && atv.v && atv.v.values && atv.v.values.value) at = atv.v.values.value.v; }
            inj.push({ kind, handler: m.name, target, at });
          }
        }
        mixins.push({ cls: cname, targets, injections: inj, priority: mixinAnn.values.priority ? mixinAnn.values.priority.v : null });
      }
      // bytecode scan
      const bsms = cf.attrs.BootstrapMethods || [];
      let hasConcat = false, hasUrlish = false;
      for (const m of cf.methods) {
        methodNames.push({ cls: cname, name: m.name });
        if (!m.code) continue;
        totalMethods++;
        let insns;
        try { insns = UClass.disassemble(m.code.code); } catch (err) { badClasses.push(cname + '.' + m.name + ': ' + err.message); continue; }
        totalInsns += insns.length;
        if (opts.emulate && !insns.some(x => x.invalid)) deobf.scanMethod(cf, m, insns);
        const loc = { cls: cname, m: m.name, d: m.desc };
        const isEntry = m.name === '<clinit>' || entryClasses.has(cname) && (m.name === 'onInitialize' || m.name === 'onInitializeClient' || m.name === '<init>' || m.name === 'onInitializeServer');
        for (let k = 0; k < insns.length; k++) {
          const x = insns[k];
          if (x.invalid) { badClasses.push(cname + '.' + m.name + ': invalid opcode at ' + x.pc); break; }
          const op = x.op;
          if (op === 0x12 || op === 0x13) { const c = cp[x.cpi]; if (c && c.tag === 8) { addStr(c.v, loc); if (/:\/\/|webhook|telegram|\\AppData|%[A-Z]+%/i.test(c.v)) hasUrlish = true; } }
          else if (op >= 0xb6 && op <= 0xb9) {
            const r = cp[x.cpi]; if (!r || !r.owner) continue;
            const key = r.owner + '.' + r.name;
            addRef(refs, key, loc);
            if (isEntry && NET_REFS.test(key)) entrypointNetwork.push(cname.replace(/\//g, '.') + '.' + m.name + ' → ' + key.replace(/\//g, '.'));
            if (/^net\/minecraft\/class_\d+$/.test(r.owner)) nsIntermediary++;
            if (op === 0xb8 && ownSet.has(r.owner) && /\)Ljava\/lang\/String;$/.test(r.desc) && /^\((Ljava\/lang\/String;|[IJCBS]|\[[BC])+\)/.test(r.desc)) {
              // all args are constants pushed right before?
              const n = UClass.parseMethodDesc(r.desc).args.length;
              let constArgs = true;
              for (let q = 1; q <= n; q++) { const p = insns[k - q]; if (!p || !(p.op === 0x12 || p.op === 0x13 || p.op === 0x14 || (p.op >= 0x02 && p.op <= 0x11))) { constArgs = false; break; } }
              if (constArgs) { const dk = r.owner + '.' + r.name + r.desc; decryptorSites.set(dk, (decryptorSites.get(dk) || 0) + 1); deepCandidates.add(cname); }
            }
            if (key === 'java/lang/String.<init>' && /^\(\[[BC]/.test(r.desc)) deepCandidates.add(cname);
            if (/^java\/util\/Base64\$Decoder\.decode$/.test(key)) deepCandidates.add(cname);
            if (key === 'java/lang/StringBuilder.append' || key === 'java/lang/String.concat') hasConcat = true;
          } else if (op === 0xb2 || op === 0xb3 || op === 0xb4 || op === 0xb5) {
            const r = cp[x.cpi]; if (r && r.owner) { addRef(fields, r.owner + '.' + r.name, loc); if (op === 0xb2 && ownSet.has(r.owner) && r.desc === '[Ljava/lang/String;') deepCandidates.add(cname); }
          } else if (op === 0xba) {
            const r = cp[x.cpi]; const b = r && bsms[r.bsm]; const h = b && cp[b.ref]; const owner = h && h.ref && h.ref.owner;
            if (owner === 'java/lang/invoke/StringConcatFactory') hasConcat = true;
            if (owner && !KNOWN_BSM.has(owner)) { customIndy++; addRef(refs, 'invokedynamic.' + owner + '.' + h.ref.name, loc); }
          } else if (op === 0xbb || op === 0xbd || op === 0xc0 || op === 0xc1) {
            const c = cp[x.cpi]; if (c && c.name && !ownSet.has(c.name)) addRef(classRefs, c.name.replace(/^\[+L?|;$/g, ''), loc);
          }
        }
        // constructor refs ("new X" + <init>) are recorded as X.<init>
      }
      if (hasConcat && hasUrlish) deepCandidates.add(cname);
      // strings that live in the constant pool but are not loaded by code (annotation values, ConstantValue)
      for (const f of cf.fields) if (f.attrs.ConstantValue) { const c = cp[f.attrs.ConstantValue]; if (c && c.tag === 8) addStr(c.v, { cls: cname, m: null, field: f.name }); }
      classSummaries.push({ name: cname, entry: state.classEntry.get(cname), super: cf.superName, interfaces: cf.interfaces, access: cf.access, major: cf.major, methods: cf.methods.length, fields: cf.fields.length, size: cf.size, source: typeof cf.attrs.SourceFile === 'string' ? cf.attrs.SourceFile : null, mixin: !!mixinAnn });
    }

    // ---- deep pass: emulate decryptors + fold constant strings ----
    const decrypted = [];
    if (opts.emulate) {
      const deadline = Date.now() + opts.deepBudgetMs;
      deobf.deadline = deadline;
      const list = Array.from(new Set([...deobf.finishScan(), ...deepCandidates]));
      // also classes with <clinit> filling a static String[]: covered by deepCandidates via getstatic
      let k = 0;
      for (const cname of list) {
        if (Date.now() > deadline) { anomalies.push('Deobfuscation time budget reached after ' + k + ' of ' + list.length + ' classes'); break; }
        k++;
        if (k % 10 === 0) P(60 + Math.round(20 * k / list.length), 'Deobfuscating (' + k + '/' + list.length + ')');
        const cf = state.classes.get(cname);
        try {
          // calls that were hidden behind invokedynamic or proxies count like ordinary ones for every rule
          const clean = deobf.get(cname);
          for (const c of clean.calls) addRef(c.op >= 178 && c.op <= 181 ? fields : refs, c.owner + '.' + c.name, { cls: cname, m: c.from });
          const r = decompileWith(state, cname, {}, true), seen = new Set(r.decrypted.map(d => d.value));
          for (const d of clean.decrypted) if (!seen.has(d.value) && d.value.length > 1) { seen.add(d.value); r.decrypted.push(d); } // recovered, but folded away again in the final source
          for (const d of r.decrypted) { decrypted.push({ value: d.value, how: d.how, cls: cname, m: d.method }); addStr(d.value, { cls: cname, m: d.method.split('(')[0] }, { decrypted: true, how: d.how }); }
          // literals the decompiler assembled by folding concatenations / decrypted pieces
          const LIT = /"((?:[^"\\\n]|\\.)*)"/g; let lm; let curM = null;
          const lines = r.text.split('\n');
          for (let li = 0; li < lines.length; li++) {
            const mem = r.members && r.members.find(x => x.line === li + 1 && x.kind === 'method'); if (mem) curM = mem.name;
            LIT.lastIndex = 0;
            while ((lm = LIT.exec(lines[li]))) {
              let v; try { v = JSON.parse('"' + lm[1].replace(/\\'/g, "'").replace(/\\([0-7]{1,3})/g, (q, o) => '\\u' + parseInt(o, 8).toString(16).padStart(4, '0')) + '"'); } catch (e) { continue; }
              if (v.length < 8 || strings.has(v)) continue;
              if (!/:\/\/|webhook|api\.telegram|\\|%[A-Z]+%|powershell|cmd|\d+\.\d+\.\d+\.\d+|\.(exe|jar|bat|ps1|vbs|dll)\b|^\d{17,20}\/[\w-]{60,}$/i.test(v)) continue;
              addStr(v, { cls: cname, m: curM }, { decrypted: true, how: 'assembled' });
              decrypted.push({ value: v, how: 'assembled', cls: cname, m: curM });
            }
          }
        } catch (err) { /* ignore */ }
      }
      report.emulator = Object.assign({}, emu.stats, { candidates: list.length });
      report.deobf = deobf.summary(); for (const f of report.deobf.fingerprints) if (f.sure) obfuscators.add(f.name);
      deobf.resume(); emu.spent = 0; // classes opened later are not bound by the scan's budget
    }

    // ---- Base64 / hex strings that decode to text or binaries ----
    P(81, 'Decoding embedded strings');
    const encodedPayloads = [];
    for (const s of Array.from(strings.values())) {
      const v = s.value;
      if (v.length >= 12 && v.length <= 4000000 && /^[A-Za-z0-9+/_-]+={0,2}$/.test(v) && v.length % 4 !== 1 && /[A-Z]/.test(v) && /[a-z]/.test(v) && /[0-9+/=]/.test(v)) {
        let bin = null; try { bin = atob(v.replace(/-/g, '+').replace(/_/g, '/') + '='.repeat((4 - v.length % 4) % 4)); } catch (e) {}
        if (bin) {
          const b0 = bin.charCodeAt(0), b1 = bin.charCodeAt(1), b2 = bin.charCodeAt(2), b3 = bin.charCodeAt(3);
          let kind = null;
          if (b0 === 0xca && b1 === 0xfe && b2 === 0xba && b3 === 0xbe) kind = 'Java class file';
          else if (b0 === 0x50 && b1 === 0x4b && b2 === 3) kind = 'ZIP/JAR archive';
          else if (b0 === 0x4d && b1 === 0x5a) kind = 'Windows executable';
          else if (b0 === 0x7f && b1 === 0x45 && b2 === 0x4c) kind = 'ELF binary';
          if (kind) encodedPayloads.push({ kind, enc: 'Base64', len: bin.length, locs: s.locs.slice(0, 4) });
          else if (bin.length >= 6 && /^[\x20-\x7e\r\n\t]+$/.test(bin) && (/[a-z]{3}/i.test(bin)) && v.length >= 16) addStr(bin, s.locs[0], { decrypted: true, how: 'Base64' }), decrypted.push({ value: bin, how: 'Base64', cls: s.locs[0] && s.locs[0].cls, m: s.locs[0] && s.locs[0].m });
        }
      }
      if (v.length >= 16 && v.length % 2 === 0 && /^[0-9a-fA-F]+$/.test(v)) {
        const hx = v.slice(0, 8).toLowerCase();
        if (hx === 'cafebabe') encodedPayloads.push({ kind: 'Java class file', enc: 'hex', len: v.length / 2, locs: s.locs.slice(0, 4) });
        else if (hx.startsWith('504b0304')) encodedPayloads.push({ kind: 'ZIP/JAR archive', enc: 'hex', len: v.length / 2, locs: s.locs.slice(0, 4) });
        else if (hx.startsWith('4d5a')) encodedPayloads.push({ kind: 'Windows executable', enc: 'hex', len: v.length / 2, locs: s.locs.slice(0, 4) });
        else if (v.length >= 20 && v.length <= 400) { let t = ''; for (let i = 0; i < v.length; i += 2) t += String.fromCharCode(parseInt(v.substr(i, 2), 16)); if (/^[\x20-\x7e]{6,}$/.test(t) && /[a-z]{3}/i.test(t) && /[.:\/]/.test(t)) { addStr(t, s.locs[0], { decrypted: true, how: 'hex' }); decrypted.push({ value: t, how: 'hex', cls: s.locs[0] && s.locs[0].cls }); } }
      }
    }

    // text resources contribute strings (configs may hide webhooks/URLs)
    for (const [name, text] of textFiles) {
      if (text.length > 1024 * 1024) continue;
      if (/\.(lang|mcfunction)$/i.test(name) || /^assets\/[^/]+\/lang\//.test(name)) continue;
      const found = text.match(/(?:https?|wss?|ftp|stratum\+tcp):\/\/[^\s"'<>`]+|\b\d{8,10}:[A-Za-z0-9_-]{35}\b/g);
      if (found) for (const f of found.slice(0, 200)) addStr(f, { file: name });
      for (const line of text.split(/\r?\n/).slice(0, 2000)) { const l = line.trim(); if (l.length >= 6 && l.length <= 300 && /(webhook|token|password|appdata|powershell|cmd\.exe|discord|leveldb|wallet|exodus|\\\\|Login Data|schtasks|Run\\)/i.test(l)) addStr(l, { file: name }); }
    }

    state.strings = strings; state.refs = refs; state.fields = fields; state.classRefs = classRefs;

    // ---- sandbox run: start the mod's code against a pretend computer and record what it does ----
    report.behaviour = null;
    if (opts.sandbox !== false && typeof UBehave !== 'undefined') {
      P(82, 'Running the mod in a sandbox');
      try {
        report.behaviour = UBehave.run(state, meta, { budgetMs: depth ? 1200 : (opts.sandboxMs || 4000) });
        // what it built at runtime (URLs, commands, paths) is evidence for every other check
        for (const e of report.behaviour.events) if (e.sev !== 'info' && e.detail) {
          const vals = e.url ? [e.url] : e.detail.split('\n');
          for (const v of vals) if (v && v.length >= 6 && !strings.has(v)) addStr(v, e.at ? { cls: e.at.cls, m: e.at.m } : null, { decrypted: true, how: 'sandbox' });
        }
      } catch (err) { report.behaviour = { error: String(err && err.message || err), events: [], entries: [], stats: {} }; }
    }
    const allStrings = Array.from(strings.values());

    // ---- obfuscation summary ----
    const nameScore = nameTotal ? nameObf / nameTotal : 0;
    const zkm = Array.from(state.classes.values()).filter(cf => cf.fields.some(f => f.name === 'z' && (f.access & 8) && /^\[?Ljava\/lang\/String;$/.test(f.desc)) && cf.methods.some(m => m.name === 'z' && /\[C|String/.test(m.desc))).length;
    if (zkm >= 2) obfuscators.add('Zelix KlassMaster-style string tables (' + zkm + ' classes)');
    if (classNames.length > 10 && classNames.filter(n => /(^|\/)[a-z]{1,2}$/.test(n)).length / classNames.length > 0.5) obfuscators.add('ProGuard-style renaming (a, b, c...)');
    if (classNames.filter(n => /^net\/java\/[a-z]$/.test(n)).length >= 3) obfuscators.add('DoomsDay protector (SilentNet)');
    if (customIndy > 20) obfuscators.add('Invokedynamic call obfuscation');
    const obf = { nameScore, examples: obfExamples, obfuscators: Array.from(obfuscators), decryptorCandidates: Array.from(decryptorSites.entries()).filter(([k]) => { if (!opts.emulate) return true; const i = k.indexOf('('), j = k.lastIndexOf('.', i), t = emu.methodOf(k.slice(0, j), k.slice(j + 1, i), k.slice(i)); return !t || !t.m.code || deobf.decryptorLike(k.slice(0, j), k.slice(j + 1, i), k.slice(i)); }).map(([k, n]) => ({ method: k, sites: n })), customIndy, unicodeTricks };

    // ---- namespace & version info ----
    let namespace = 'none';
    if (nsIntermediary > Math.max(nsMojang, nsYarn) && nsIntermediary > 0) namespace = 'intermediary';
    else if (nsMojang > 0 && nsMojang >= nsYarn) namespace = 'mojang';
    else if (nsYarn > 0) namespace = 'yarn';
    else if (nsSrg > 0) namespace = 'srg';
    const javaOf = mj => mj >= 53 ? mj - 44 : mj >= 49 ? mj - 44 : 1;
    const info = { maxJava: javaOf(maxMajor), majors, namespace };
    state.info = info;
    report.versions = { rows: UMeta.compat(meta, info), maxMajor, maxJava: info.maxJava, majors, namespace, counts: { intermediary: nsIntermediary, mojang: nsMojang, yarn: nsYarn, srg: nsSrg } };

    // ---- mixins ----
    const mixinSensitive = [];
    const SENS = /(class_320|class_310|class_2535|class_634|class_437|class_408|client\/session|client\/User|MinecraftClient|client\/Minecraft$|ClientConnection|network\/Connection|LoginScreen|ChatScreen|ClientPlayNetworkHandler|ClientPacketListener|YggdrasilMinecraftSessionService|ProfileKeys|realms|class_7853|class_5520)/;
    for (const mx of mixins) for (const t of mx.targets) if (SENS.test(t)) mixinSensitive.push(mx.cls.replace(/\//g, '.') + ' → ' + t.replace(/\//g, '.'));
    // mixin config files
    const mixinConfigs = [];
    for (const c of meta.mixinConfigs) { const t = textFiles.get(c); if (!t) { mixinConfigs.push({ file: c, missing: true }); continue; } try { const j = UMeta.lenientJSON(t); mixinConfigs.push({ file: c, package: j.package, mixins: j.mixins || [], client: j.client || [], server: j.server || [], plugin: j.plugin || null, refmap: j.refmap || null }); } catch (e) { mixinConfigs.push({ file: c, error: e.message }); } }

    // ---- nested archives ----
    const nested = [];
    const nestedZips = entries.filter(e => e.type === 'zip');
    if (depth < opts.nestedDepth) {
      let n = 0; const until = Date.now() + opts.nestedBudgetMs;
      for (const e of nestedZips.slice().sort((a, b) => (a.declared ? 1 : 0) - (b.declared ? 1 : 0))) { // jars the metadata does not mention go first
        if (n >= opts.maxNested || Date.now() > until) { anomalies.push('Only the first ' + n + ' of ' + nestedZips.length + ' nested archives were scanned'); break; }
        n++;
        P(83, 'Scanning nested archive ' + e.name);
        try {
          const child = await analyze(state.entries.get(e.name).data, e.name.slice(e.name.lastIndexOf('/') + 1), Object.assign({}, opts, { deepBudgetMs: Math.max(1500, opts.deepBudgetMs / 4), online: false }), progress, depth + 1);
          state.children.set(e.name, child.state);
          nested.push({ path: e.name, report: child.report });
        } catch (err) { nested.push({ path: e.name, error: err.message }); }
      }
    }
    report.nested = nested;

    // ---- Modrinth verification / impersonation ----
    let impersonation = null; report.modrinth = null;
    if (opts.online && depth === 0 && typeof fetch === 'function') {
      try {
        P(85, 'Checking Modrinth for this exact file');
        const r = await fetch('https://api.modrinth.com/v2/version_file/' + hashes.sha1 + '?algorithm=sha1', { headers: { 'Accept': 'application/json' } });
        if (r.ok) {
          const v = await r.json();
          let project = null; try { project = await fetch('https://api.modrinth.com/v2/project/' + v.project_id).then(x => x.ok ? x.json() : null); } catch (e) {}
          report.modrinth = { found: true, versionName: v.name, versionNumber: v.version_number, projectId: v.project_id, published: v.date_published, loaders: v.loaders, gameVersions: v.game_versions, title: project && project.title, slug: project && project.slug, icon: project && project.icon_url, downloads: project && project.downloads, status: project && project.status };
        } else report.modrinth = { found: false };
      } catch (e) { report.modrinth = { error: 'Modrinth lookup failed (' + e.message + ')' }; }
      if (report.modrinth && report.modrinth.found === false && meta.ids.some(id => POPULAR.has(String(id).toLowerCase()))) impersonation = 'Claims to be "' + (meta.name || meta.id) + '" (' + meta.ids.join(', ') + ') but this file is not a release published on Modrinth.';
    }

    // ---- rules ----
    P(88, 'Evaluating ' + URules.RULES.length + ' detection rules');
    const iocs = URules.extractIOCs(allStrings);
    const unsigned = unsignedFiles(state.entries);
    const ctx = { unsigned, strings: allStrings, refs, fields, classRefs, entries, manifest: meta.manifest || {}, meta, obf, decrypted, encodedPayloads, badClasses, zipAnomalies: anomalies.filter(a => !/time budget|Only the first/.test(a)), classNames, mixinSensitive, entrypointNetwork: Array.from(new Set(entrypointNetwork)), impersonation };
    // refs for constructor calls: record "X.<init>" from invokespecial — already in refs via 0xb7
    const findings = URules.evaluate(ctx);
    // what the sandbox watched happen joins the findings (marked run: true)
    if (report.behaviour) { const bf = URules.behaviourFindings(report.behaviour); findings.unshift(...bf); }
    // nested results bubble up
    for (const n of nested) {
      if (!n.report) continue;
      const v = n.report.verdict;
      if (v && (v.verdict === 'malicious' || v.verdict === 'suspicious')) {
        findings.unshift({ id: 'nested-' + n.path, sev: v.verdict === 'malicious' ? 'critical' : 'high', cat: 'integrity', catName: URules.CATS.integrity, title: 'Nested archive is ' + v.verdict + ': ' + n.path.slice(n.path.lastIndexOf('/') + 1),
          desc: 'A jar bundled inside this file scored ' + v.score + '/100. Its findings: ' + n.report.findings.filter(f => f.sev !== 'info').slice(0, 5).map(f => f.title).join('; ') + '.', fp: 'Check the nested report.', evidence: [{ value: n.path, nested: n.path }] });
      }
    }
    const fam = UFamilies.match({ allStrings, classNames, methodNames, longs, entries, hashes, fileName, modIds: meta.ids });
    for (const n of nested) if (n.report && n.report.families) for (const f of n.report.families) if (!f.partial) fam.push(Object.assign({}, f, { via: n.path }));
    const families = fam;
    if (families.some(f => !f.partial)) {
      for (const f of families.filter(f => !f.partial)) findings.unshift({ id: 'family-' + f.id, sev: 'critical', cat: 'family', catName: URules.CATS.family, title: 'Matches known malware: ' + f.name + (f.via ? ' (in ' + f.via + ')' : ''), desc: f.summary, fp: 'Signature match (' + f.confidence + ' confidence).', evidence: f.hits.slice(0, 12).map(h => ({ value: h.label, locs: h.evidence && h.evidence.locs, decrypted: h.evidence && h.evidence.decrypted })) });
    }
    const verdict = URules.score(findings, families, URules.trustOf(report.modrinth, findings, families, iocs.webhooks.length), { classNames, behaviour: report.behaviour, obf });
    { const order = { critical: 0, high: 1, medium: 2, low: 3, info: 4 }; findings.sort((a, b) => order[a.sev] - order[b.sev] || (b.run ? 1 : 0) - (a.run ? 1 : 0)); }

    // ---- capabilities matrix ----
    const capDefs = [
      ['Network', /^(java\/net\/|java\/net\/http\/|okhttp3\/|org\/apache\/http\/|javax\/net\/)/],
      ['File system', /^(java\/io\/File(InputStream|OutputStream|Reader|Writer)?\.|java\/nio\/file\/(Files|Paths|Path)\.|java\/io\/RandomAccessFile)/],
      ['Process execution', /^(java\/lang\/Runtime\.exec|java\/lang\/ProcessBuilder\.)/],
      ['Reflection', /^java\/lang\/(Class\.(forName|getDeclared|getMethod|getField)|reflect\/)/],
      ['Runtime class loading', /(ClassLoader\.defineClass|URLClassLoader|Lookup\.define|Unsafe\.define)/],
      ['Native code', /^(java\/lang\/System\.load|java\/lang\/Runtime\.load|com\/sun\/jna\/)/],
      ['Cryptography', /^(javax\/crypto\/|java\/security\/(MessageDigest|KeyFactory|Signature))/],
      ['Clipboard', /(Toolkit\.getSystemClipboard|datatransfer\/Clipboard)/],
      ['Screen capture / input', /^java\/awt\/Robot\./],
      ['System information', /^(java\/lang\/System\.(getenv|getProperty)|java\/net\/InetAddress\.getLocalHost|java\/net\/NetworkInterface)/],
      ['Serialization', /^java\/io\/Object(Input|Output)Stream\./],
      ['Scripting', /^(javax\/script\/|org\/graalvm\/polyglot\/)/],
      ['Compression', /^java\/util\/(zip|jar)\//],
      ['Threads & scheduling', /^(java\/lang\/Thread\.(start|<init>)|java\/util\/concurrent\/(Executors|ScheduledExecutorService))/],
      ['Desktop / browser', /^java\/awt\/Desktop\./],
      ['Minecraft session', /(class_320\.|class_310\.method_1548|session\/Session\.|client\/User\.|Minecraft\.getUser)/]
    ];
    const capabilities = capDefs.map(([name, re]) => {
      const sites = []; let count = 0;
      for (const [k, locs] of refs) if (re.test(k)) { count += locs.length; if (sites.length < 12) sites.push({ ref: k.replace(/\//g, '.'), locs: locs.slice(0, 3) }); }
      return { name, count, sites };
    });

    // ---- package tree ----
    const riskByClass = {};
    const sevRank = { critical: 4, high: 3, medium: 2, low: 1, info: 0 };
    for (const f of findings) for (const ev of f.evidence || []) for (const l of ev.locs || []) if (l.cls) riskByClass[l.cls] = Math.max(riskByClass[l.cls] || 0, sevRank[f.sev]);
    for (const c of classSummaries) c.risk = riskByClass[c.name] || 0;

    // ---- strings list for UI ----
    const stringList = allStrings.map(s => ({ value: s.value.length > 2000 ? s.value.slice(0, 2000) + '…' : s.value, full: s.value.length, locs: s.locs.slice(0, 6), decrypted: s.decrypted, how: s.how || null, tags: tagString(s.value) }));

    Object.assign(report, {
      anomalies, badClasses, classes: classSummaries, strings: stringList, iocs, findings, families, verdict, capabilities, mixins, mixinConfigs, obf: { nameScore: Math.round(nameScore * 100), examples: obfExamples, obfuscators: obf.obfuscators, decryptors: obf.decryptorCandidates.slice(0, 50), customIndy },
      decrypted: decrypted.slice(0, 2000), encodedPayloads,
      stats: { entries: entries.length, classes: state.classes.size, methods: totalMethods, instructions: totalInsns, strings: allStrings.length, decrypted: decrypted.length, refs: refs.size, mixins: mixins.length, nested: nested.length, resources: entries.length - classFiles.length, readErrors, timeMs: Date.now() - t0 },
      entrypointNetwork: ctx.entrypointNetwork
    });
    P(100, 'Done');
    return { report, state };
  }
  function findSig(b) { for (let i = 0; i < Math.min(b.length - 4, 1 << 20); i++) if (b[i] === 0x50 && b[i + 1] === 0x4b && b[i + 2] === 3 && b[i + 3] === 4) return true; return false; }

  function tagString(v) {
    const t = [];
    if (/^(https?|wss?|ftp):\/\//i.test(v) || /:\/\//.test(v)) t.push('url');
    if (/discord(app)?\.com\/api(\/v\d+)?\/webhooks/i.test(v)) t.push('webhook');
    if (/api\.telegram\.org|^\d{8,10}:[A-Za-z0-9_-]{35}$/.test(v)) t.push('telegram');
    if (/\b\d{1,3}(\.\d{1,3}){3}\b/.test(v) && !/^\d+\.\d+\.\d+$/.test(v)) t.push('ip');
    if (/^[A-Za-z]:\\|%[A-Z]+%|\\AppData\\|\/home\/|\/Users\/|APPDATA|LOCALAPPDATA|user\.home/i.test(v)) t.push('path');
    if (/HKEY_|HKCU|HKLM|CurrentVersion\\Run/i.test(v)) t.push('registry');
    if (/powershell|cmd(\.exe)?\s*\/c|\/bin\/sh|schtasks|reg add|curl |wget /i.test(v)) t.push('command');
    if (v.length >= 24 && /^[A-Za-z0-9+/]+={0,2}$/.test(v) && v.length % 4 === 0) t.push('base64');
    if (/^[\w.+-]+@[\w-]+\.[\w.]+$/.test(v)) t.push('email');
    if (/^(bc1|[13])[a-km-zA-HJ-NP-Z1-9]{25,39}$|^0x[a-fA-F0-9]{40}$/.test(v)) t.push('wallet');
    if (/token|password|passwd|secret|cookie|session/i.test(v) && v.length < 80) t.push('secret');
    if (/^(net|com|org|dev|me|io)\/[\w/$]+$/.test(v) || /^L[\w/$]+;$/.test(v)) t.push('class');
    return t;
  }

  /* ---------- on-demand operations ---------- */
  function resolveState(state, path) {
    // "nested/a.jar!/com/x/Y" style
    let st = state; let p = path;
    while (p.includes('!/')) { const i = p.indexOf('!/'); const child = st.children.get(p.slice(0, i)); if (!child) throw new Error('Nested archive not found'); st = child; p = p.slice(i + 2); }
    return { st, p };
  }
  function newEmulator(state, budget) { return new UEmu.Emulator(n => state.classes.get(n) || null, { totalBudget: budget || 60000000, resource: p => { const e = state.entries.get(p); return e ? e.data : null; } }); }
  function newDeobfuscator(state, emu) {
    return new UDeobf.Deobfuscator(state.classes, emu, { nameScore: obfNameScore, measure: cf => { const s = UDecompiler.decompileClass(cf, { inlineLambdas: false }).stats; return s.gotos * 10 + s.failed * 100; } });
  }
  /** Names for obfuscated members, on top of whatever mappings are active. */
  function renamerOf(state, remap) {
    const key = remap && state.mappings ? state.mapLabel || 'm' : ''; if (state.renamer && state.renamerKey === key) return state.renamer;
    state.renamerKey = key; return state.renamer = new URenamer.Renamer(state.classes, { nameScore: obfNameScore, mappings: key ? state.mappings.names() : null, isDecryptor: state.deobf ? (a, b, c) => state.deobf.decryptorLike(a, b, c) : null });
  }
  function decompileWith(state, cname, o, forAnalysis) {
    o = o || {};
    const key = cname + '|' + (o.remap ? state.mapLabel || 'm' : '') + '|' + (o.fold === false ? 0 : 1) + (o.emulate === false ? 0 : 1) + (o.inlineLambdas === false ? 0 : 1) + (o.rename ? 'r' : '');
    if (state.decompCache.has(key) && !forAnalysis && !o.innerOf) return state.decompCache.get(key);
    let cf = state.classes.get(cname); if (!cf) throw new Error('Class not found: ' + cname);
    const emu = state.emu, deobf = state.deobf; let clean = null;
    if (o.fold !== false && o.emulate !== false) { clean = deobf.get(cname); cf = clean.cf; }
    const opts = {
      fold: o.fold !== false, inlineLambdas: o.inlineLambdas !== false,
      classOf: n => { const c = state.classes.get(n); return !c ? null : o.fold !== false && o.emulate !== false ? deobf.get(n).cf : c; },
      supersOf: n => { const out = [], q = [n]; while (q.length && out.length < 60) { const c = state.classes.get(q.shift()); if (c) for (const s of [c.superName, ...c.interfaces]) if (s && !out.includes(s)) { out.push(s); q.push(s); } } return out; },
      names: o.rename ? renamerOf(state, o.remap).names() : o.remap && state.mappings ? state.mappings.names() : null, origin: !!o.rename,
      resolveCall: o.emulate === false ? null : (ow, n, d, a, c) => deobf.decryptorLike(ow, n, d) ? emu.evalStatic(ow, n, d, a, c) : null,
      resolveStatic: o.emulate === false ? null : (ow, f) => { if (!(ow in state.statics)) state.statics[ow] = state.classes.has(ow) ? emu.staticsOf(ow) : null; return state.statics[ow] && state.statics[ow][f]; }
    };
    if (o.innerOf) { opts.innerOf = o.innerOf; return UDecompiler.decompileClass(cf, opts); }
    const r = UDecompiler.decompileClass(cf, opts);
    if (clean && clean.changed) r.cleaned = clean.counts;
    state.decompCache.set(key, r);
    return r;
  }

  /** Which classes become files of their own, and which are written inside them. */
  function sourceLayout(state, o) {
    const names = o.rename ? renamerOf(state, o.remap).names() : o.remap && state.mappings ? state.mappings.names() : null, map = n => (names && names.cls ? names.cls(n) : n) || n, back = new Map(); for (const n of state.classes.keys()) back.set(map(n), n);
    const kids = new Map(), tops = []; for (const n of state.classes.keys()) { const p = UDecompiler.nestParent(map(n)), q = p && back.get(p); if (q && q !== n) { if (!kids.has(q)) kids.set(q, []); kids.get(q).push(n); } else tops.push(n); }
    const get = n => o.fold !== false && o.emulate !== false ? state.deobf.get(n).cf : state.classes.get(n);
    return { tops, size: n => 1 + (kids.get(n) || []).reduce((a, k) => a + 1, 0), innerOf: n => (kids.get(n) || []).map(get) };
  }

  root.UAnalyzer = { sourceLayout, analyze, decompileWith, resolveState, renamerOf, detectType };
})(typeof self !== 'undefined' ? self : this);
