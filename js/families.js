/* Unjar — known malware family signatures for Minecraft mods, fake clients and cracks.
 *
 * Indicators are taken from public write-ups (linked per family). Each indicator has a
 * weight: 3 = unique to the family (C2 host, contract address, private package),
 * 2 = strongly associated, 1 = supporting. A family is reported when the summed
 * weight of distinct indicators reaches its threshold, or on any hash match.
 * Strings are matched against constant-pool strings AND strings recovered by the
 * deobfuscator (emulated decryptors, byte/char arrays, Base64), so plain-text-only
 * signatures still fire on encrypted samples once they are decrypted. */
(function (root) {
  'use strict';

  const FAMILIES = [
    {
      id: 'silentnet',
      name: 'SilentNet',
      aliases: ['Grim Client stealer', 'Farmutils-Loader', 'DoomsDay protector', 'Krypton Client lure'],
      kind: 'Stealer / RAT (malware-as-a-service)',
      firstSeen: '2026',
      plain: 'Pretends to be a Fabric mod or a cheat client. It steals your Minecraft login, then installs a second program in the background that collects passwords and other account data.',
      summary: 'Java loader posing as Fabric mods and "cheat clients" (Grim, Krispy, Larp, Water, Anubis, Clarity, Krypton...). Steals the Minecraft session by reflection, resolves its C2 through a Polygon smart contract (EtherHiding), resolves DNS over HTTPS, then drops a Python 3.12 runtime into %LOCALAPPDATA%\\Microsoft\\Windows\\NtProfileIndex and runs a Nuitka-compiled infostealer hidden in a PNG.',
      sources: [
        { t: 'Malwation: Inside SilentNET', u: 'https://www.malwation.com/blog/inside-silentnet-analysis-of-a-java-based-infostealer-with-blockchain-based-c2' },
        { t: 'Grim Client / SilentNet reverse engineering', u: 'https://github.com/Broshan1337/fake-grim-client-silentnet-analysis' },
        { t: 'Cyberint: SilentNet fake Minecraft mod', u: 'https://cyberint.com/blog/dark-web/silentnet-malware-a-fake-minecraft-mod-opens-the-door-to-data-theft/' },
        { t: 'SonicWall: Polygon blockchain C2', u: 'https://www.sonicwall.com/blog/fake-minecraft-mod-uses-the-polygon-blockchain-to-deliver-a-python-infostealer' },
        { t: 'Broadcom protection bulletin', u: 'https://www.broadcom.com/support/security-center/protection-bulletin/silentnet-a-rat-stealer-masquerading-as-a-minecraft-hack-client' }
      ],
      threshold: 4,
      strings: [
        ['thisisafalsepositive', 3], ['sltnnt.ru', 3], ['0x9c0a507300fd902787bb193d80fca5ce6e1bff9a', 3],
        ['/shard/prefireMc', 3], ['/shard/submitMinecraftLog', 3], ['9f4e7a2c1b8d.png', 3], ['NtProfileIndex', 3],
        ['IManagementEngine', 3], ['jre-embedded', 3], ['X-Edge-Cache-Revalidate', 3], ['185.178.208.191', 3],
        ['mc-modhub.netlify.app', 3], ['mc-modhub.vercel.app', 3], ['taunahi.st', 3], ['Error load DoomsDay', 3], ['--doomsdayargs', 3],
        ['--domsdayversion', 3], ['165.22.196.0', 3], ['AppHost\\main.py', 2], ['AppHost/main.py', 2], ['AppHost/app.pyd', 3],
        ['_stealer.log', 2], ['_spawn.log', 2], ['prefireId', 2], ['submitMinecraftLog', 3], ['=== TRUNCATED ===', 1],
        ['fc4a86d2-38e2-4f28-980c-22860f4037cb', 3], ['4015d0e9-4cab-4ac1-8dfd-5ee8f283bca1', 3], ['fd4ab55f-36ee-44cc-a15d-c6333cfa1a85', 3],
        ['Farmutils', 2], ['stale-if-error', 1], ['DoubleClick', 1]
      ],
      packages: [['net/fabric/', 3, 'Fake "net.fabric" namespace (genuine Fabric is net.fabricmc)']],
      resources: [[/^assets\/[a-z]{8}\.(bin|cache|tmp)$/, 2, 'Random-named high-entropy blob in assets/'], [/^64FV7OQUIMC8I$/, 3], [/^net\/java\/[a-e]$/, 2, 'DoomsDay protector payload resources']],
      fileNames: [/^(Grim_Client|GrimClient|KrispyClient|4eClient|DqrkisClient|LarpClient|WaterClient|AnubisClient|67client|ClarityClient|GoobaaClient|OrchardClient|Farmutils-Loader)/i],
      modIds: ['dd'],
      sha256: ['d707e48f44fb0580201b7878b0c3e707b6f0629b7d927cc9f03dd574c49556ef', 'be181fda1892fb98a22967486f153b70b2435c01c88229070b1a830c7620d0c7', '6936dc93d7ff405bdb88e808f91330a18326de46da7a9bd1599c0666c0021fd8', '2be8883b922700fb70e170b76a8892ff16df3cd98da1c157d41694699d9bfd7d', '0b1ecf0c0fe1a9b12bb069648e1b3c758e7187c3bceb0097bcaea3f2ea61640f', '6852a8d5b1f77d33c61f781227372f94e889bfc18b767519bc51341483857660', '216280939f26f9860c0c1b0f426582bfa79dd2fe34bddac726b6e718b99f23b6', 'f8d4565070892bf89d86c72e0b5b6eed4ef1b3615e47df246f57db43e187b794', '64ae4dc18d3ff543bac7bb4eea180e2bcd438fd2cb573905d1fe3ad40bc6e6e9', '29cea1720479b5e7e692d4e1021c863179f3b8cfea0a7133df0aa9dc7cb9570d', 'b392cfe229033d34ac873353e6ccabfbe83f0fdc3d325dbeb61ffdb26576fdf7', 'a368f5dbaf842d673adcc1dee6805bdb415b30cf7301550fd84949f73f02c526', 'ceeb921fdd7a1ef858274b6e96abadbeb87f150247e9816203f329c42648a7b8', '51a9ca669641377eff11019abd8f07a82a0fedd28267fee6f90fc7a3113b02e9', '2f76413c57ba2fe3e4f519d82c478583dbfa1562becb97e3708eeaa756f43276', '6aa026e657160bd1f66992a25668ed5e597921ec2fb7e93f1cd8a49228c61f11', '14b144f2d84eb8e82b15ad2cf9e7d04cb53df62546c8855e83284f8c01e90041', 'e45b3b40e30f1bbd39df4a421337a872c7286e43e7f6369af1ec2d37079ded7e', '817d9a5e7ff586b81ba3200a1ae8150cd198e999e1b02783a7e7d6c439a4cae9', '24e65aecd23db195e537f3622fc4926596bd657f855b523eb9d4b25bd4d699d3', '4582e3ce5c82eb83ec65b9f43851a8cd38ce58d997f38b2d77d61c29855fbb4f', '0ffe57a6c51699bad9ccf3c4ac0043c4c31a1c52a92d1e47526d2980cf59251b', '400610aee99676d1bc5d42f3104e588ecd7b0b616b9335f6ccf787588621930b', 'd5fa2e2050df64c22d199fbc883cea114253d778765a41503ce26eab1397c3bb', 'f72cecb79c59fc50cde41400d9ca422d303cd444769e7ec9423889136a7a93aa']
    },
    {
      id: 'weedhack',
      name: 'WeedHack',
      aliases: ['Majanito', 'LoaderClient', 'ChromiumClient dupe-mod RAT', 'JavaSecurityUpdater'],
      kind: 'Stealer + RAT (malware-as-a-service)',
      firstSeen: 'late 2025 (as Majanito), Jan 2026',
      plain: 'A stealer sold as a subscription. It takes your Minecraft login when the game starts, downloads more malware, hides from Windows Defender and starts again with Windows.',
      summary: 'Sold as a subscription. A "LoaderClient" Fabric mod steals the session (name, UUID, Microsoft access token) on init, reads its C2 from an Ethereum smart contract (selector 0xce6d41de, getText()), downloads further jars in memory, persists via a Run key, a scheduled task named JavaSecurityUpdater and an Updater.vbs, and adds a Defender exclusion. Native parts are protected with JNIC. McAfee counted more than 116,000 infected endpoints in the first half of 2026.',
      sources: [
        { t: 'WeedHack Stealer analysis (0xresetti)', u: 'https://0xresetti.github.io/weedhack.html' },
        { t: 'McAfee Labs: WeedHack MaaS campaign', u: 'https://www.mcafee.com/blogs/other-blogs/mcafee-labs/weedhack-minecraft-malware-as-a-service-campaign-research/' },
        { t: 'That Minecraft "dupe mod" is a RAT', u: 'https://thereallo.dev/blog/this-minecraft-dupe-mod-is-a-rat' },
        { t: 'BleepingComputer coverage', u: 'https://www.bleepingcomputer.com/news/security/over-116-000-minecraft-systems-infected-in-weedhack-malware-campaign/' }
      ],
      threshold: 4,
      strings: [
        ['receiver.cy', 3], ['weedhack', 3], ['whreceive.ru', 3], ['whreceiver.ru', 3], ['huehnchenfarm.ru', 3], ['marsalek.cy', 3],
        ['initializeWeedhack', 3], ['WeedhackFile', 3], ['JavaSecurityUpdater', 3], ['dev.majanito', 3], ['dev/majanito', 3],
        ['45.141.119.34', 3], ['MIIBIjANBgkqhkiG9w0BAQEFAAOCAQ8AMIIBCgKCAQEAtmNzDf4737', 3], ['Microsoft\\SecurityUpdates', 3],
        ['SecurityInfo.json', 2], ['Updater.vbs', 2], ['security.lock', 2], ['Mod init state: M', 3], ['Resource state: S', 3],
        ['0x1280a841Fbc1F883365d3C83122260E0b2995B74', 3], ['/files/jar/module', 3], ['/files/jar/component', 3], ['/api/component/lastModified', 3],
        ['remotev2.whreceive.ru', 3], ['Pjibf.exe', 3], ['$jnicLoader', 1], ['jnic.dev v3.7.0', 1], ['addDefenderExclusions', 3], ['.xdmf', 2]
      ],
      packages: [['dev/majanito/', 3, 'Majanito / WeedHack namespace'], ['me/mclauncher/', 3, 'WeedHack LoaderClient namespace']],
      classes: [['me/mclauncher/LoaderClient', 3], ['me/mclauncher/StagingHelper', 3], ['me/mclauncher/RPCHelper', 3]],
      resources: [[/^dev\/jnic\/lib\/[0-9a-f-]{36}\.dat$/, 1, 'JNIC native library blob'], [/^fabric\.api\.json$/, 2, 'fabric.api.json build-id file used by the ChromiumClient variant'], [/^cfg\.json$/, 1]],
      modIds: ['loaderclient', 'chromium'],
      sha256: []
    },
    {
      id: 'pussyrat',
      name: 'PussyRAT',
      aliases: ['MaksStealer', 'MaksRAT'],
      kind: 'Stealer + RAT',
      firstSeen: '2025',
      plain: 'Hidden inside altered copies of real mods. It steals your Minecraft login, browser cookies and crypto wallets, can take screenshots and use the webcam, and starts again with Windows.',
      summary: 'Distributed as trojanised Fabric mods (for example a repacked AppleSkin). XOR-encrypted strings seeded from a fixed java.util.Random seed, Skidfuscator-style control flow, reflection on the Minecraft session, screenshots, wallets, cookies and webcam. Persists through %APPDATA%\\AutoStartMini\\javacom-run.bat and a "javacom" Run value; downloads RemoteAccess.jar modules.',
      sources: [
        { t: 'PussyRAT / MaksStealer analysis (DFIR notes)', u: 'https://github.com/dbissell6/DFIR/blob/main/Rev+Pwn/Real_Malware/PussyRAT.md' }
      ],
      threshold: 4,
      strings: [
        ['donutaftersleep.shop', 3], ['foldacces.online', 3], ['foldacces.com', 3], ['avocado.gay', 3], ['maksagain.fun', 3], ['maksgofile.xyz', 3],
        ['test-q8cm.onrender.com', 3], ['AutoStartMini', 3], ['javacom-run.bat', 3], ['C:\\Users\\Public\\Modules', 3], ['RemoteAccess.jar', 2],
        ['/api/debug/jobs', 3], ['/modules/RemoteAccess.jar', 3], ['additionallibraries.jar', 2], ['JavaInt.jar', 2], ['nothing_to_see_here', 2],
        ['104.198.24.41', 2], ['135.181.41.169', 2], ['216.24.57.7', 1]
      ],
      longs: [['-7953460202379592612', 3, 'XOR key seed used by its string encryption']],
      packages: [['Pussy/', 3, 'PussyRAT namespace'], ['qupvnjxdvlazbvuc/', 3]],
      classes: [['Pussy/PussyClient', 3], ['Pussy/Pussss', 3]],
      md5: ['eab057ded8054b94efa28b32f7a6ad06', '46d05fdaa78f76e0c4cb99f11edc55eb']
    },
    {
      id: 'stargazers',
      name: 'Stargazers Ghost Network loader',
      aliases: ['Baikal loader', '44 CALIBER chain', 'Oringo / Taunahi / Polar lures'],
      kind: 'Loader -> Java stealer -> .NET stealer',
      firstSeen: 'March 2025',
      plain: 'Fake Forge mods shared through large numbers of fake GitHub pages. They steal accounts from Minecraft launchers, Discord and Telegram, then install another stealer.',
      summary: 'Fake Forge mods spread through networks of fake GitHub repositories (Oringo, Taunahi, Polar, FunnyMap, SkyblockExtras). Anti-VM checks, then fetches a second-stage URL from Pastebin and loads MixinLoader-v2.4.jar in memory; steals Feather, Lunar and Essential accounts, Discord and Telegram tokens, then drops a .NET stealer.',
      sources: [
        { t: 'Check Point Research: Minecraft mod malware (Stargazers)', u: 'https://research.checkpoint.com/2025/minecraft-mod-malware-stargazers/' },
        { t: 'The Hacker News coverage', u: 'https://thehackernews.com/2025/06/1500-minecraft-players-infected-by-java.html' }
      ],
      threshold: 4,
      strings: [
        ['pastebin.com/raw/xCa3vSiP', 3], ['pastebin.com/raw/C9QvUqi3', 3], ['147.45.79.104', 3], ['185.95.159.125', 3], ['MixinLoader-v2.4.jar', 3],
        ['44 CALIBER', 3], ['microsoft_accounts.jcon', 2], ['HTTPDebuggerSvc.exe', 1], ['prl_cc.exe', 1], ['SharedIntApp.exe', 1]
      ],
      packages: [['me/baikal/club/', 3, 'Stargazers loader namespace']],
      classes: [['me/baikal/club/Baikal', 3], ['me/baikal/club/SSHaccess', 3]],
      fileNames: [/^(FunnyMap-0\.7\.5|Oringo-1\.8\.9|Oringo-Client|Polar-1\.8\.9|PolarClient-v2\.6|SkyblockExtras-1\.8\.9|Taunahi-?V3|TaunahiPlus-V3)/i]
    },
    {
      id: 'fractureiser',
      name: 'fractureiser',
      aliases: ['neko client', 'SkyRage updater'],
      kind: 'Self-propagating stealer / worm',
      firstSeen: 'June 2023',
      plain: 'Infected real mods and plugins on CurseForge and Bukkit in 2023. It steals Microsoft and Discord logins, swaps copied wallet addresses and spreads to every other jar it finds. The campaign is over, but infected copies still circulate.',
      summary: 'Injected into legitimate mods and plugins on CurseForge and Bukkit. Stage 0 sits in a static initializer method named "_" plus 32 hex characters, builds strings from byte arrays (for example "Utility"), and loads the next stage through URLClassLoader from a hard-coded IP. Later stages steal MSA and Discord tokens and browser data, hijack the clipboard, and infect every other jar they can find. The campaign has ended, but infected copies still circulate.',
      sources: [
        { t: 'fractureiser investigation', u: 'https://github.com/fractureiser-investigation/fractureiser' },
        { t: 'fractureiser technical notes', u: 'https://github.com/fractureiser-investigation/fractureiser/blob/main/docs/tech.md' },
        { t: 'Bitdefender Labs', u: 'https://www.bitdefender.com/blog/labs/infected-minecraft-mods-lead-to-multi-stage-multi-platform-infostealer-malware' }
      ],
      threshold: 4,
      strings: [
        ['85.217.144.130', 3], ['107.189.3.101', 3], ['files-8ie.pages.dev', 3], ['dev/neko/nekoclient', 3], ['dev.neko.nekoclient', 3], ['neko.run', 3],
        ['MicrosoftEdgeUpdateTaskMachineVM', 3], ['microsoft-vm-core', 3], ['vmd-gnu', 3], ['connect.skyrage.de', 3], ['skyrage.de', 3],
        ['95.214.27.172', 3], ['libWebGL64.jar', 3], ['nekoinjector', 3], ['WDAGUtilityAccount', 2], ['CryptocurrencyClipboardLogger', 3]
      ],
      packages: [['dev/neko/', 3, 'neko client namespace']],
      methods: [[/^_[0-9a-f]{32}$/, 3, 'Stage-0 injected method name ("_" + 32 hex)']],
      sha1: ['dc43c4685c3f47808ac207d1667cc1eb915b2d82']
    }
  ];

  function buildIndex() {
    // lowercased substring index for quick checks
    return FAMILIES.map(f => ({
      f,
      strings: (f.strings || []).map(([s, w]) => ({ s, ls: s.toLowerCase(), w })),
    }));
  }
  const INDEX = buildIndex();

  /**
   * Match families against a scan context:
   *  ctx.allStrings: array of {value, locs, decrypted}
   *  ctx.classNames: array of internal names
   *  ctx.methodNames: array of {cls, name}
   *  ctx.longs: Set of string-ified long constants
   *  ctx.entries: array of {name}
   *  ctx.hashes: {sha256, sha1, md5}
   *  ctx.fileName, ctx.modIds
   */
  function match(ctx) {
    const out = [];
    const lowerStrings = ctx.allStrings.map(s => ({ v: s.value, l: s.value.toLowerCase(), s }));
    for (const { f, strings } of INDEX) {
      const hits = []; let score = 0; let hashHit = null;
      const add = (label, w, evidence) => { if (hits.some(h => h.label === label)) return; hits.push({ label, w, evidence }); score += w; };
      for (const ind of strings) {
        for (const s of lowerStrings) if (s.l.includes(ind.ls)) { add('string "' + ind.s + '"', ind.w, { value: s.v, locs: s.s.locs.slice(0, 3), decrypted: s.s.decrypted }); break; }
      }
      for (const [p, w, why] of (f.packages || [])) {
        const c = ctx.classNames.find(n => n.startsWith(p));
        if (c) add('package ' + p.replace(/\//g, '.') + (why ? ' (' + why + ')' : ''), w, { value: c });
      }
      for (const [c, w] of (f.classes || [])) if (ctx.classNames.includes(c)) add('class ' + c.replace(/\//g, '.'), w, { value: c });
      for (const [re, w, why] of (f.methods || [])) { const m = ctx.methodNames.find(m => re.test(m.name)); if (m) add('method ' + m.name + (why ? ' (' + why + ')' : ''), w, { value: m.cls + '.' + m.name }); }
      for (const [v, w, why] of (f.longs || [])) if (ctx.longs.has(v)) add('constant ' + v + (why ? ' (' + why + ')' : ''), w, { value: v });
      for (const [re, w, why] of (f.resources || [])) { const e = ctx.entries.find(e => re.test(e.name)); if (e) add('resource ' + e.name + (why ? ' (' + why + ')' : ''), w, { value: e.name }); }
      if (f.fileNames && ctx.fileName && f.fileNames.some(re => re.test(ctx.fileName))) add('file name matches a known lure (' + ctx.fileName + ')', 1, { value: ctx.fileName });
      if (f.modIds && ctx.modIds && ctx.modIds.some(id => f.modIds.includes(id))) add('mod id "' + ctx.modIds.find(id => f.modIds.includes(id)) + '" used by this family', 1, { value: ctx.modIds.join(', ') });
      for (const alg of ['sha256', 'sha1', 'md5']) if (f[alg] && ctx.hashes && ctx.hashes[alg] && f[alg].includes(ctx.hashes[alg])) hashHit = alg;
      if (hashHit) add('known sample (' + hashHit.toUpperCase() + ' match)', 10, { value: ctx.hashes[hashHit] });
      if (hashHit || score >= f.threshold) {
        const strong = hits.filter(h => h.w >= 3).length;
        out.push({ id: f.id, name: f.name, aliases: f.aliases, kind: f.kind, summary: f.summary, sources: f.sources, firstSeen: f.firstSeen,
          confidence: hashHit ? 'confirmed' : strong >= 3 || score >= f.threshold * 2.5 ? 'high' : strong >= 2 ? 'medium' : 'low', score, hits });
      } else if (score > 0) {
        out.push({ id: f.id, name: f.name, partial: true, score, hits, threshold: f.threshold });
      }
    }
    return out;
  }

  root.UFamilies = { FAMILIES, match };
})(typeof self !== 'undefined' ? self : this);
