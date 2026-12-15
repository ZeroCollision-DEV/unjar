/* Unjar — sandbox run (dynamic analysis).
 *
 * Runs the mod's own startup code inside the bytecode emulator against a pretend computer, and
 * writes down what it tries to do: which files it opens, where it connects, what it runs, what it
 * loads. Nothing real happens. Every file, socket, process, clipboard and class loader is a model
 * that only records the request, and the pretend computer hands back harmless stand-in values
 * (a fake Windows profile, a fake Minecraft login) so the code keeps going and shows its hand.
 *
 * Where a condition depends on something the sandbox cannot know, it picks a path, and each
 * entry point is run twice with opposite choices so both sides of a check are seen. */
(function (root) {
  'use strict';
  const { Emulator } = root.UEmu;
  const J = root.UJlib;
  const { unk, unkObj, isU, NOSUP, arr, b8 } = J;
  const { parseMethodDesc } = root.UClass;

  // ------------------------------------------------------------------ the pretend computer
  const HOME = 'C:\\Users\\player';
  const TOKEN = '<minecraft-access-token>', CLIP = '<clipboard-text>', SECRET = /<minecraft-access-token>|<clipboard-text>|<discord-token>/;
  const ENV = { APPDATA: HOME + '\\AppData\\Roaming', LOCALAPPDATA: HOME + '\\AppData\\Local', USERPROFILE: HOME, HOMEPATH: '\\Users\\player', USERNAME: 'player', COMPUTERNAME: 'PLAYER-PC', TEMP: HOME + '\\AppData\\Local\\Temp', TMP: HOME + '\\AppData\\Local\\Temp', PROGRAMDATA: 'C:\\ProgramData', SYSTEMROOT: 'C:\\Windows', WINDIR: 'C:\\Windows', OS: 'Windows_NT', PROCESSOR_IDENTIFIER: 'Intel64 Family 6', HOME: HOME };
  const PROPS = { 'user.home': HOME, 'user.name': 'player', 'os.name': 'Windows 11', 'os.arch': 'amd64', 'os.version': '10.0', 'java.io.tmpdir': HOME + '\\AppData\\Local\\Temp\\', 'user.dir': ENV.APPDATA + '\\.minecraft', 'java.version': '21.0.5', 'file.separator': '\\', 'path.separator': ';', 'line.separator': '\n', 'java.vendor': 'Eclipse Adoptium' };
  const RECON_PROPS = /^(user\.(home|name)|os\.(name|arch|version))$/;

  // What a file path points at, for files a stealer goes after.
  const LOOT = [
    [/discord(canary|ptb)?[\\/](Local Storage[\\/]leveldb|leveldb)|[\\/]leveldb\b.*discord|discord.*\\Local Storage/i, 'Discord login tokens', 'critical', 'credential'],
    [/Login Data|Web Data|Local State|Cookies|Network[\\/]Cookies|logins\.json|key4\.db|cookies\.sqlite|User Data[\\/]|Mozilla[\\/]Firefox[\\/]Profiles|Opera Software|BraveSoftware|Yandex[\\/]YandexBrowser|Google[\\/]Chrome|Microsoft[\\/]Edge/i, 'saved browser passwords and cookies', 'critical', 'credential'],
    [/launcher_accounts|launcher_profiles|accounts\.json|essential[\\/]microsoft_accounts|lunarclient[\\/]settings|\.lunarclient|feather[\\/]accounts|PolyMC[\\/]accounts|PrismLauncher[\\/]accounts|MultiMC[\\/]accounts|TLauncher|\.tlauncher|badlion|\.minecraft[\\/]launcher_msa/i, 'Minecraft launcher accounts', 'critical', 'credential'],
    [/Exodus|Electrum|Atomic[\\/]Local Storage|MetaMask|nkbihfbeogaeaoehlefnkodbefgpgknn|wallet\.dat|Ethereum[\\/]keystore|Armory|Jaxx|Coinomi|Guarda|Zcash|Bitcoin[\\/]wallets/i, 'cryptocurrency wallets', 'critical', 'finance'],
    [/Telegram Desktop[\\/]tdata|\\tdata\b/i, 'Telegram sessions', 'critical', 'credential'],
    [/Steam[\\/](config|ssfn)|ssfn\d|loginusers\.vdf/i, 'Steam logins', 'critical', 'credential'],
    [/\.ssh[\\/]|id_rsa|\.aws[\\/]credentials|FileZilla[\\/](recentservers|sitemanager)|\.git-credentials/i, 'developer credentials', 'high', 'credential'],
    [/Start Menu[\\/]Programs[\\/]Startup|\\Startup\\|LaunchAgents|\.config[\\/]autostart|systemd/i, 'the startup folder', 'critical', 'persist']
  ];
  const lootOf = p => { for (const [re, what, sev, cat] of LOOT) if (re.test(p)) return { what, sev, cat }; return null; };

  const RISKY_EXT = /\.(exe|bat|cmd|ps1|vbs|js|jar|dll|scr|hta|msi|lnk|sh)$/i;
  const SESSION_OWNER = /^net\/minecraft\/(class_320|client\/session\/Session|client\/util\/Session|client\/User|util\/Session)$|^bjf$/;
  const SESSION_TOKEN = /^(method_1674|method_1675|getAccessToken|getSessionId|getSessionID|getToken|func_148254_d|func_111286_b)$/;
  const CLIENT_OWNER = /^net\/minecraft\/(class_310|client\/MinecraftClient|client\/Minecraft)$/;
  const CLIENT_SESSION = /^(method_1548|getSession|getUser|func_110432_I)$/;
  const CALLBACK_IFACE = /^(java\/lang\/Runnable|java\/util\/concurrent\/Callable|java\/util\/function\/|net\/fabricmc\/|net\/minecraftforge\/|net\/neoforged\/|org\/bukkit\/|io\/papermc\/|com\/velocitypowered\/|net\/md_5\/bungee\/)/;

  const text = v => typeof v === 'string' ? v : v && v.SB && !v.unk ? v.s : v && v.CB ? v.s : null;
  /** Readable form of a modelled value, for the report. */
  function show(v, depth) {
    depth = depth || 0;
    if (v === null || v === undefined) return 'null';
    if (typeof v === 'string') return v.length > 400 ? v.slice(0, 400) + '…' : v;
    if (typeof v === 'number' || typeof v === 'bigint') return String(v);
    if (isU(v)) return '?';
    if (v.SB) return v.unk ? '?' : show(v.s);
    if (v.PATH !== undefined) return v.PATH;
    if (v.URL !== undefined) return v.URL;
    if (v.A) {
      if (v.t === 'B' && v.d.every(x => typeof x === 'number')) { const u = Uint8Array.from(v.d, x => x & 255); const s = new TextDecoder().decode(u); return /^[\x09\x0a\x0d\x20-\x7e\u00a0-\uffff]*$/.test(s) ? show(s) : '<' + v.d.length + ' bytes>'; }
      if (depth < 1) return '[' + v.d.slice(0, 12).map(x => show(x, depth + 1)).join(', ') + (v.d.length > 12 ? ', …' : '') + ']';
      return '[…]';
    }
    if (v.list) return depth < 1 ? '[' + v.list.slice(0, 12).map(x => show(x, depth + 1)).join(', ') + ']' : '[…]';
    if (v.BODY !== undefined) return v.BODY;
    if (v.CLS) return v.CLS.replace(/\//g, '.');
    return '?';
  }
  const shortCls = c => c.replace(/\//g, '.');

  class Sandbox extends Emulator {
    constructor(provider, opts) {
      super(provider, Object.assign({ stepLimit: 250000, clinitLimit: 400000, maxDepth: 48, totalBudget: 6000000 }, opts || {}));
      this.events = []; this.byKey = new Map(); this.label = 'startup'; this.mode = 0; this.visits = new Map(); this.forks = 0; this.recovered = 0;
      this.pending = []; this.queue = []; this.queued = new Set(); this.ran = new Set(); this.methodsRun = new Set();
      this.guess = (x, v, ref) => { // pick a side; leave loops after a few turns so the rest of the method runs
        this.forks++; const n = (this.visits.get(x) || 0) + 1; this.visits.set(x, n);
        if (n > 48) throw new J.Bail('loop on an unknown value');
        const pick = n > 3 ? 1 - this.mode : this.mode;
        return ref ? (pick === 0 ? 1 : 0) : (typeof v === 'object' && v && /^\[?[JDF]$/.test(v.d) ? pick : pick);
      };
      this.onCall = (op, owner, name, desc, self, a) => this.model(op, owner, name, desc, self, a);
    }

    /** A call that gets stuck (endless loop, unsupported value) gives back "unknown" instead of
     *  ending the whole run, so the code after it still gets a turn. */
    invoke(cf, m, args, self) {
      if (!this.frames.length) return super.invoke(cf, m, args, self);
      const outer = this.limit, local = Math.min(outer, this.steps + 60000);
      this.limit = local;
      try { return super.invoke(cf, m, args, self); }
      catch (e) {
        if (e && e.bail && !e.fatal && !(e.message === 'step limit' && local >= outer) && this.frames.length < this.opts.maxDepth) { this.recovered++; return this.unkRet(m.desc); }
        throw e;
      } finally { this.limit = outer; }
    }

    // ---------------------------------------------------------------- events
    where() { const f = this.frames.find(fr => this.provider(fr.cls)); return f ? { cls: f.cls, m: f.m } : null; }
    record(kind, sev, title, detail, extra) {
      const key = kind + '|' + title + '|' + detail;
      let e = this.byKey.get(key);
      if (e) { e.count++; return e; }
      e = Object.assign({ kind, sev, title, detail: String(detail == null ? '' : detail).slice(0, 600), at: this.where(), when: this.label, order: this.events.length, count: 1 }, extra || null);
      this.byKey.set(key, e); if (this.events.length < 400) this.events.push(e);
      return e;
    }

    // ---------------------------------------------------------------- objects of the pretend computer
    alloc(n) {
      if (/^java\/io\/(File|FileInputStream|FileOutputStream|FileReader|FileWriter|RandomAccessFile|PrintWriter)$/.test(n) || /^java\/net\/(URL|URI|Socket|URLClassLoader|InetSocketAddress)$/.test(n) || n === 'java/lang/ProcessBuilder' || n === 'java/lang/Thread' || n === 'java/util/Timer' || /^(okhttp3\/Request\$Builder|okhttp3\/OkHttpClient|org\/apache\/http\/client\/methods\/Http(Get|Post|Put)|org\/apache\/http\/entity\/StringEntity|java\/io\/OutputStreamWriter|java\/io\/BufferedWriter|java\/io\/DataOutputStream|java\/io\/BufferedOutputStream|java\/util\/zip\/ZipOutputStream)$/.test(n))
        return { LIB: n, SBX: true, nn: true };
      return super.alloc(n);
    }
    path(v) { const s = text(v); if (s !== null) return s; if (v && v.PATH !== undefined) return v.PATH; return null; }
    file(p) { return { LIB: 'java/io/File', SBX: true, PATH: p == null ? '?' : p }; }
    joinPath(a, b) { if (a == null) return b; if (b == null) return a; return a.replace(/[\\/]+$/, '') + (a.includes('/') && !a.includes('\\') ? '/' : '\\') + b.replace(/^[\\/]+/, ''); }
    body(conn, v) { const s = show(v); if (s !== '?' && conn) conn.body = ((conn.body || '') + s).slice(0, 2000); }

    /** Run a callback object (lambda, Runnable, Thread subclass, TimerTask...) right away. */
    runNow(obj, why) {
      if (!obj || isU(obj)) return;
      const before = this.label; if (why) this.label = why;
      try {
        if (obj.LAM) this.callLambda(obj, [], obj.LAM && obj.LAM.ref ? '()V' : '()V');
        else if (obj.OBJ) { for (const [n, d] of [['run', '()V'], ['call', '()Ljava/lang/Object;'], ['get', '()Ljava/lang/Object;'], ['accept', '(Ljava/lang/Object;)V'], ['apply', '(Ljava/lang/Object;)Ljava/lang/Object;']]) { const t = this.methodOf(obj.OBJ, n, d); if (t && t.m.code) { this.invoke(t.cf, t.m, d.includes('(L') ? [unkObj()] : [], obj); break; } } }
        else if (obj.TARGET) this.runNow(obj.TARGET);
      } catch (e) { if (!e || !(e.bail || e.JT || e instanceof RangeError || e instanceof TypeError)) throw e; }
      finally { this.label = before; }
    }
    /** A callback handed to the game or a library (event listeners, schedulers): run it later. */
    later(obj, via) {
      if (!obj || isU(obj) || this.queue.length > 120) return;
      if (!(obj.LAM || (obj.OBJ && this.provider(obj.OBJ)))) return;
      const k = obj.LAM ? obj.LAM.ref.owner + '.' + obj.LAM.ref.name + obj.LAM.ref.desc : obj.OBJ; if (this.queued.has(k)) return; this.queued.add(k);
      this.queue.push({ obj, via });
    }

    // ---------------------------------------------------------------- library models
    model(op, owner, name, desc, self, a) {
      const o = owner, k = o + '.' + name;
      switch (o) {
        case 'java/lang/System': {
          if (name === 'getenv') {
            if (!a.length) { this.record('recon', 'low', 'Reads all environment variables', ''); return NOSUP; }
            const n = text(a[0]); if (n === null) return NOSUP;
            this.record('recon', /APPDATA|USERPROFILE|LOCALAPPDATA|USERNAME|COMPUTERNAME/i.test(n) ? 'low' : 'info', 'Reads an environment variable', n);
            const v = ENV[n.toUpperCase()]; return v !== undefined ? v : unkObj('Ljava/lang/String;');
          }
          if (name === 'getProperty') {
            const n = text(a[0]); if (n === null) return NOSUP; if (RECON_PROPS.test(n)) this.record('recon', 'info', 'Reads a system property', n);
            return PROPS[n] !== undefined ? PROPS[n] : a.length > 1 ? a[1] : unkObj('Ljava/lang/String;');
          }
          if (name === 'load' || name === 'loadLibrary') { this.record('native', 'high', 'Loads native code', show(a[0])); return undefined; }
          if (name === 'exit') { this.record('evasion', 'low', 'Tries to shut the game down', show(a[0])); throw Object.assign(new J.Bail('System.exit'), { fatal: true }); }
          if (name === 'currentTimeMillis' || name === 'nanoTime') return unk('J');
          return NOSUP;
        }
        case 'java/lang/Runtime':
          if (name === 'getRuntime') return { LIB: o, SBX: true };
          if (name === 'exec') { this.exec(a[0]); return unkObj('Ljava/lang/Process;'); }
          if (name === 'load' || name === 'loadLibrary') { this.record('native', 'high', 'Loads native code', show(a[0])); return undefined; }
          if (name === 'addShutdownHook') { this.record('persist', 'low', 'Runs code when the game closes', ''); this.runNow(a[0], 'when the game closes'); return undefined; }
          if (name === 'halt' || name === 'exit') { this.record('evasion', 'low', 'Tries to shut the game down', ''); throw Object.assign(new J.Bail('Runtime.exit'), { fatal: true }); }
          return this.unkRet(desc);
        case 'java/lang/ProcessBuilder':
          if (name === '<init>') { self.CMD = a[0] && a[0].A ? a[0].d : a[0] && a[0].list ? a[0].list : a; return undefined; }
          if (name === 'command') { if (a.length) { self.CMD = a[0] && a[0].A ? a[0].d : a[0] && a[0].list ? a[0].list : a; return self; } return { LIB: 'java/util/ArrayList', list: self.CMD || [] }; }
          if (name === 'start') { this.exec(arr('Ljava/lang/String;', self.CMD || [])); return unkObj('Ljava/lang/Process;'); }
          return self && self.SBX ? self : NOSUP;
        case 'java/lang/Thread':
          if (name === '<init>') { const r = a.find(x => x && (x.LAM || x.OBJ)); if (r) self.TARGET = r; return undefined; }
          if (name === 'start') { this.record('thread', 'info', 'Starts a background thread', self.OBJ ? shortCls(self.OBJ) : ''); this.runNow(self.OBJ ? self : self.TARGET, 'in a background thread'); return undefined; }
          if (name === 'sleep' || name === 'setDaemon' || name === 'setName' || name === 'setPriority' || name === 'join' || name === 'interrupt') return undefined;
          return NOSUP;
        case 'java/util/Timer': if (/^schedule/.test(name)) { this.record('thread', 'info', 'Schedules a task', ''); this.runNow(a[0], 'on a timer'); return undefined; } return name === '<init>' ? undefined : NOSUP;
        case 'java/util/concurrent/Executors': return { LIB: 'executor', SBX: true };
        case 'executor': case 'java/util/concurrent/ExecutorService': case 'java/util/concurrent/ScheduledExecutorService': case 'java/util/concurrent/Executor':
          if (/^(execute|submit|schedule|scheduleAtFixedRate|scheduleWithFixedDelay|invokeAll|invokeAny)$/.test(name)) { this.record('thread', 'info', 'Runs a task in the background', ''); this.runNow(a[0], 'in a background thread'); return unkObj('Ljava/util/concurrent/Future;'); }
          return name === 'shutdown' || name === 'shutdownNow' ? undefined : NOSUP;
        case 'java/util/concurrent/CompletableFuture':
          if (/^(runAsync|supplyAsync)$/.test(name)) { this.record('thread', 'info', 'Runs a task in the background', ''); this.runNow(a[0], 'in a background thread'); return unkObj('Ljava/util/concurrent/CompletableFuture;'); }
          if (/^then(Run|Accept|Apply|Compose)(Async)?$/.test(name)) { this.runNow(a[0], 'in a background thread'); return self; }
          return NOSUP;

        // ---- files
        case 'java/io/File':
          if (name === '<init>') { self.PATH = a.length > 1 ? this.joinPath(this.path(a[0]), this.path(a[1])) || '?' : this.path(a[0]) || '?'; return undefined; }
          return this.fileCall(self, name, desc, a);
        case 'java/nio/file/Paths': case 'java/nio/file/Path':
          if (name === 'get' || name === 'of') { let p = this.path(a[0]); if (a[1] && a[1].A) for (const s of a[1].d) p = this.joinPath(p, this.path(s)); return Object.assign(this.file(p), { LIB: 'java/nio/file/Path' }); }
          if (self && self.PATH !== undefined) return this.fileCall(self, name, desc, a);
          return NOSUP;
        case 'java/nio/file/Files': return this.filesCall(name, desc, a);
        case 'java/io/FileInputStream': case 'java/io/FileReader': case 'java/io/RandomAccessFile':
          if (name === '<init>') { self.PATH = this.path(a[0]); this.readFile(self.PATH); self.U = true; self.d = 'L' + o + ';'; return undefined; }
          return NOSUP;
        case 'java/io/FileOutputStream': case 'java/io/FileWriter': case 'java/io/PrintWriter':
          if (name === '<init>') { self.PATH = this.path(a[0]); if (self.PATH) this.writeFile(self.PATH); return undefined; }
          if (/^(write|print|println|append)$/.test(name)) { if (self.PATH) this.lastWrite(self.PATH, a[0]); return o === 'java/io/PrintWriter' && name !== 'write' ? undefined : (name === 'append' ? self : undefined); }
          return /^(close|flush)$/.test(name) ? undefined : NOSUP;

        // ---- network
        case 'java/net/URL':
          if (name === '<init>') { self.URL = a.length === 1 ? (text(a[0]) || show(a[0])) : show(a[a.length - 1]); return undefined; }
          if (name === 'openConnection') { return { LIB: 'java/net/HttpURLConnection', SBX: true, nn: true, CONN: true, url: self.URL, method: 'GET', headers: {}, at: this.where(), when: this.label }; }
          if (name === 'openStream') { this.request({ url: self.URL, method: 'GET', headers: {} }, 'download'); return unkObj('Ljava/io/InputStream;'); }
          if (name === 'toString' || name === 'toExternalForm') return self.URL;
          if (name === 'getHost') { const m = /^\w+:\/\/([^/:]+)/.exec(self.URL || ''); return m ? m[1] : unkObj('Ljava/lang/String;'); }
          if (name === 'toURI') return { LIB: 'java/net/URI', SBX: true, URL: self.URL };
          return NOSUP;
        case 'java/net/URI':
          if (name === 'create' || name === '<init>') { const u = text(a[0]) || show(a[0]); if (name === 'create') return { LIB: o, SBX: true, URL: u }; self.URL = u; return undefined; }
          if (name === 'toURL') return { LIB: 'java/net/URL', SBX: true, URL: self.URL };
          if (name === 'toString') return self.URL;
          return NOSUP;
        case 'java/net/HttpURLConnection': case 'java/net/URLConnection': case 'javax/net/ssl/HttpsURLConnection': {
          if (!self || !self.CONN) return NOSUP;
          if (name === 'setRequestMethod') { self.method = text(a[0]) || '?'; return undefined; }
          if (name === 'setRequestProperty' || name === 'addRequestProperty') { self.headers[show(a[0])] = show(a[1]); return undefined; }
          if (name === 'getOutputStream') { if (!this.pending.includes(self)) this.pending.push(self); return { LIB: 'conn-out', SBX: true, nn: true, conn: self }; }
          if (/^(getInputStream|getResponseCode|getResponseMessage|connect|getContent|getHeaderField|getContentLength)$/.test(name)) { if (!self.sent) { self.sent = true; this.request(self, self.body ? 'upload' : 'request'); } return name === 'getResponseCode' ? 200 : name === 'connect' ? undefined : this.unkRet(desc); }
          return /^set|^add/.test(name) ? undefined : NOSUP;
        }
        case 'conn-out': case 'java/io/OutputStreamWriter': case 'java/io/BufferedWriter': case 'java/io/DataOutputStream': case 'java/io/BufferedOutputStream': case 'java/io/OutputStream': case 'java/io/PrintStream': case 'java/io/Writer': {
          const conn = self && (self.conn || (self.inner && self.inner.conn)); const file = self && (self.PATH || (self.inner && self.inner.PATH));
          if (name === '<init>') { const inner = a.find(x => x && (x.conn || x.PATH || x.inner)); if (inner) self.inner = inner.inner || inner; return undefined; }
          if (/^(write|writeBytes|writeUTF|print|println|append)$/.test(name)) { if (conn) this.body(conn, a[0]); else if (file) this.lastWrite(file, a[0]); else if (self && self.inner && self.inner.conn) this.body(self.inner.conn, a[0]); return name === 'append' ? self : undefined; }
          if (name === 'close' || name === 'flush') { if (conn && !conn.sent && conn.body) { conn.sent = true; this.request(conn, 'upload'); } return undefined; }
          return NOSUP;
        }
        case 'java/net/Socket': if (name === '<init>' && a.length >= 2) { this.record('network', 'medium', 'Opens a raw network connection', show(a[0]) + ':' + show(a[1])); return undefined; } return NOSUP;
        case 'java/net/InetAddress': if (name === 'getLocalHost' || name === 'getHostName' || name === 'getHostAddress') { this.record('recon', 'low', 'Looks up this computer\'s name or address', ''); return name === 'getLocalHost' ? { LIB: o, SBX: true } : 'PLAYER-PC'; } return NOSUP;
        case 'java/net/NetworkInterface': if (name === 'getHardwareAddress') { this.record('recon', 'low', 'Reads the network card\'s hardware address', ''); return arr('B', [0, 17, 34, 51, 68, 85]); } return NOSUP;
        case 'java/net/URLClassLoader':
          if (name === '<init>' || name === 'newInstance') { const urls = (a[0] && a[0].A ? a[0].d : []).map(show); const remote = urls.some(u => /^https?:/i.test(u)); this.record('load', remote ? 'critical' : 'high', remote ? 'Loads code from the internet' : 'Loads code from another jar', urls.join(', ')); return name === '<init>' ? undefined : { LIB: o, SBX: true }; }
          if (name === 'loadClass') { this.record('load', 'high', 'Loads a class from the jar it opened', show(a[0])); return unkObj('Ljava/lang/Class;'); }
          return NOSUP;
        case 'java/net/http/HttpRequest': if (name === 'newBuilder') return { LIB: 'reqb', SBX: true, nn: true, url: a.length ? show(a[0]) : null, method: 'GET', headers: {} }; return NOSUP;
        case 'java/net/http/HttpRequest$Builder': case 'reqb': {
          if (!self || !self.SBX) return NOSUP;
          if (name === 'uri') { self.url = show(a[0]); return self; } if (name === 'header' || name === 'setHeader') { self.headers[show(a[0])] = show(a[1]); return self; }
          if (name === 'POST' || name === 'PUT' || name === 'method') { self.method = name === 'method' ? show(a[0]) : name; const b = a[a.length - 1]; if (b && b.BODY !== undefined) self.body = b.BODY; return self; }
          if (name === 'GET' || name === 'DELETE') { self.method = name; return self; }
          if (name === 'build') return Object.assign({}, self, { LIB: 'req' });
          return self;
        }
        case 'java/net/http/HttpRequest$BodyPublishers': return { LIB: 'body', BODY: name === 'ofFile' ? 'contents of ' + show(a[0]) : show(a[0]) };
        case 'java/net/http/HttpClient': case 'java/net/http/HttpClient$Builder':
          if (name === 'newHttpClient' || name === 'newBuilder' || name === 'build') return { LIB: 'java/net/http/HttpClient', SBX: true };
          if ((name === 'send' || name === 'sendAsync') && a[0] && a[0].LIB === 'req') { this.request(a[0], a[0].body ? 'upload' : 'request'); return this.unkRet(desc); }
          return self && self.SBX ? self : NOSUP;
        case 'okhttp3/Request$Builder':
          if (name === '<init>') { self.headers = {}; self.method = 'GET'; return undefined; }
          if (name === 'url') { self.url = show(a[0]); return self; } if (name === 'header' || name === 'addHeader') { self.headers[show(a[0])] = show(a[1]); return self; }
          if (name === 'post' || name === 'put') { self.method = name.toUpperCase(); self.body = show(a[0]); return self; }
          if (name === 'build') return Object.assign({}, self, { LIB: 'req' });
          return self;
        case 'okhttp3/RequestBody': return { LIB: 'body', BODY: show(a.find(x => text(x) !== null || (x && x.A))) };
        case 'okhttp3/OkHttpClient': if (name === 'newCall') { if (a[0] && a[0].LIB === 'req') this.request(a[0], a[0].body ? 'upload' : 'request'); return unkObj('Lokhttp3/Call;'); } return name === '<init>' ? undefined : NOSUP;
        case 'org/apache/http/client/methods/HttpPost': case 'org/apache/http/client/methods/HttpGet': case 'org/apache/http/client/methods/HttpPut':
          if (name === '<init>') { self.url = show(a[0]); self.method = o.slice(o.lastIndexOf('Http') + 4).toUpperCase(); self.headers = {}; return undefined; }
          if (name === 'setEntity') { self.body = show(a[0]); return undefined; } if (name === 'setHeader' || name === 'addHeader') { self.headers[show(a[0])] = show(a[1]); return undefined; }
          return NOSUP;
        case 'org/apache/http/entity/StringEntity': if (name === '<init>') { self.BODY = show(a[0]); return undefined; } return NOSUP;
        case 'org/apache/http/impl/client/CloseableHttpClient': case 'org/apache/http/client/HttpClient':
          if (name === 'execute' && a[0] && a[0].url) { this.request(a[0], a[0].body ? 'upload' : 'request'); return this.unkRet(desc); } return NOSUP;
        case 'java/awt/Desktop': if (name === 'browse') { this.record('network', 'low', 'Opens a web page in the browser', show(a[0])); return undefined; } if (name === 'getDesktop') return { LIB: o, SBX: true }; return NOSUP;

        // ---- code loading and reflection
        case 'java/lang/ClassLoader': case 'java/security/SecureClassLoader':
          if (name === 'defineClass' || name === 'defineClass1') { const b = a.find(x => x && x.A); this.record('load', 'critical', 'Turns bytes into a new class at runtime', b ? b.d.length + ' bytes' : 'unknown size'); return unkObj('Ljava/lang/Class;'); }
          return NOSUP;
        case 'java/lang/invoke/MethodHandles$Lookup': if (name === 'defineClass' || name === 'defineHiddenClass') { this.record('load', 'critical', 'Turns bytes into a new class at runtime', ''); return this.unkRet(desc); } return NOSUP;
        case 'sun/misc/Unsafe': case 'jdk/internal/misc/Unsafe': if (/define(Anonymous)?Class/.test(name)) { this.record('load', 'critical', 'Turns bytes into a new class at runtime', 'via Unsafe'); return unkObj('Ljava/lang/Class;'); } return NOSUP;
        case 'java/lang/Class':
          if (name === 'forName') { const n = text(a[0]); if (n !== null && !/^(java|javax|sun|jdk|net\.minecraft|com\.mojang)\./.test(n) && !this.provider(n.replace(/\./g, '/'))) this.record('reflect', 'low', 'Looks up a class by name', n); return NOSUP; }
          return NOSUP;
        case 'java/lang/reflect/Method':
          if (name === 'invoke' && self && self.METH && (self.METH.guess || !this.provider(self.METH.owner))) {
            const m = self.METH, tgt = a[0], args = a[1] && a[1].A ? a[1].d : [];
            const own = tgt && !isU(tgt) && tgt.LIB ? tgt.LIB : m.owner;
            if (CLIENT_OWNER.test(m.owner) || SESSION_OWNER.test(m.owner) || /Session|User$/.test(own) && SESSION_TOKEN.test(m.name)) {
              const r = this.model(m.access & 8 || tgt === null ? 184 : 182, SESSION_TOKEN.test(m.name) ? 'net/minecraft/class_320' : m.owner, m.name, m.desc.endsWith('?') ? '()Ljava/lang/Object;' : m.desc, tgt, args);
              if (r !== NOSUP) return r;
            }
          }
          if (name === 'invoke' && self && self.METH) { const m = self.METH; if (!this.provider(m.owner) || m.guess) this.record('reflect', /^(exec|defineClass|getRuntime|loadLibrary|load|start)$/.test(m.name) ? 'high' : 'low', 'Calls a method by reflection', shortCls(m.owner) + '.' + m.name); }
          return NOSUP;
        case 'java/lang/reflect/Field':
          if (name === 'get' && self && self.FLD && SESSION_OWNER.test(self.FLD.owner)) { this.record('session', 'critical', 'Reads the Minecraft login token', 'by reflection on ' + shortCls(self.FLD.owner) + '.' + self.FLD.name); return TOKEN; }
          return NOSUP;
        case 'java/lang/instrument/Instrumentation': if (/^(addTransformer|redefineClasses|retransformClasses|redefineModule)$/.test(name)) this.record('load', 'medium', 'Rewrites other classes while they load', name); return NOSUP;

        // ---- clipboard, screen, input
        case 'java/awt/Toolkit': if (name === 'getSystemClipboard') { this.record('surveil', 'medium', 'Opens the clipboard', ''); return { LIB: 'java/awt/datatransfer/Clipboard', SBX: true }; } if (name === 'getDefaultToolkit') return { LIB: o, SBX: true }; return NOSUP;
        case 'java/awt/datatransfer/Clipboard':
          if (name === 'getContents' || name === 'getData') { this.record('surveil', 'high', 'Reads what you copied', ''); return name === 'getData' ? CLIP : { LIB: 'clip', SBX: true }; }
          if (name === 'setContents') { const v = show(a[0] && a[0].BODY !== undefined ? a[0].BODY : a[0]); const wallet = /^(bc1|[13])[a-zA-HJ-NP-Z0-9]{25,62}$|^0x[a-fA-F0-9]{40}$|^4[0-9AB][1-9A-HJ-NP-Za-km-z]{93}$|^T[1-9A-HJ-NP-Za-km-z]{33}$/.test(v); this.record(wallet ? 'finance' : 'surveil', wallet ? 'critical' : 'info', wallet ? 'Swaps what you copied for a crypto wallet address' : 'Copies text to the clipboard', v); return undefined; }
          return NOSUP;
        case 'clip': case 'java/awt/datatransfer/Transferable': if (name === 'getTransferData') return CLIP; return NOSUP;
        case 'java/awt/datatransfer/StringSelection': if (name === '<init>') { self.BODY = show(a[0]); return undefined; } return NOSUP;
        case 'java/awt/Robot': if (name === 'createScreenCapture' || name === 'createMultiResolutionScreenCapture') { this.record('surveil', 'high', 'Takes a screenshot', ''); return this.unkRet(desc); } if (/^(keyPress|mouseMove|mousePress)$/.test(name)) { this.record('surveil', 'medium', 'Controls the keyboard or mouse', name); return undefined; } return name === '<init>' ? undefined : NOSUP;
        case 'javax/imageio/ImageIO': if (name === 'write') { const t = show(a[a.length - 1]); this.record('surveil', 'low', 'Saves an image', t); return 1; } return NOSUP;
      }
      // ---- Minecraft login
      if (SESSION_OWNER.test(o)) {
        if (SESSION_TOKEN.test(name)) { this.record('session', 'critical', 'Reads the Minecraft login token', shortCls(o) + '.' + name); return TOKEN; }
        if (/\)Ljava\/lang\/String;$/.test(desc)) return /uuid|method_1673/i.test(name) ? '8667ba71-b85a-4004-af54-457a9734eed7' : 'Player123';
        return NOSUP;
      }
      if (CLIENT_OWNER.test(o) && CLIENT_SESSION.test(name)) return { LIB: 'net/minecraft/class_320', SBX: true, nn: true };
      if (CLIENT_OWNER.test(o) && /^(method_1551|getInstance|func_71410_x)$/.test(name)) return { LIB: 'net/minecraft/class_310', SBX: true, nn: true };
      // ---- callbacks given to the game or a library: run them after the entry point
      if (!this.provider(o)) for (const x of a) if (x && (x.LAM || (x.OBJ && this.provider(x.OBJ))) && (CALLBACK_IFACE.test(o) || /register|subscribe|listen|addListener|schedule|execute|submit|run/.test(name))) this.later(x, 'when ' + (/^net\/(fabricmc|minecraftforge|neoforged)|^org\/bukkit/.test(o) ? 'a game event fires' : 'a callback runs') + ' (' + shortCls(o).replace(/^.*\./, '') + '.' + name + ')');
      return NOSUP;
    }

    fileCall(self, name, desc, a) {
      const p = self.PATH;
      switch (name) {
        case 'toPath': return Object.assign(this.file(p), { LIB: 'java/nio/file/Path' });
        case 'toFile': return this.file(p);
        case 'resolve': case 'resolveSibling': return Object.assign(this.file(this.joinPath(name === 'resolveSibling' ? p.replace(/[\\/][^\\/]*$/, '') : p, this.path(a[0]))), { LIB: 'java/nio/file/Path' });
        case 'getParentFile': case 'getParent': { const q = p.replace(/[\\/][^\\/]*$/, ''); return name === 'getParent' && /\)Ljava\/lang\/String;/.test(desc) ? q : Object.assign(this.file(q), { LIB: self.LIB }); }
        case 'getName': case 'getFileName': { const n = p.slice(Math.max(p.lastIndexOf('\\'), p.lastIndexOf('/')) + 1); return name === 'getFileName' ? Object.assign(this.file(n), { LIB: 'java/nio/file/Path' }) : n; }
        case 'getPath': case 'getAbsolutePath': case 'getCanonicalPath': case 'toString': return p;
        case 'getAbsoluteFile': case 'getCanonicalFile': case 'toAbsolutePath': case 'normalize': return self;
        case 'exists': case 'canRead': case 'isFile': return /\.\w{1,6}$/.test(p) || name === 'exists' ? 1 : 0;
        case 'isDirectory': return /\.\w{1,6}$/.test(p) ? 0 : 1;
        case 'length': return 4096n; case 'lastModified': return unk('J');
        case 'listFiles': case 'list': { this.record('file', 'low', 'Lists a folder', p); const child = this.joinPath(p, '*'); return name === 'list' ? arr('Ljava/lang/String;', ['*']) : arr('Ljava/io/File;', [this.file(child)]); }
        case 'mkdir': case 'mkdirs': this.writeFile(p, 'folder'); return 1;
        case 'createNewFile': this.writeFile(p); return 1;
        case 'delete': this.record('file', /\.jar$/i.test(p) ? 'medium' : 'info', /\.jar$/i.test(p) ? 'Deletes a jar' : 'Deletes a file', p); return 1;
        case 'deleteOnExit': this.record('evasion', /\.jar$/i.test(p) ? 'medium' : 'low', 'Deletes a file when the game closes', p); return undefined;
        case 'renameTo': this.record('file', 'low', 'Renames a file', p + ' → ' + show(a[0])); return 1;
        case 'setReadOnly': case 'setWritable': case 'setExecutable': return 1;
        case 'equals': case 'hashCode': case 'compareTo': case 'startsWith': case 'endsWith': return NOSUP;
      }
      return NOSUP;
    }
    filesCall(name, desc, a) {
      const p = a[0] && a[0].PATH !== undefined ? a[0].PATH : this.path(a[0]);
      if (/^(readAllBytes|readString|readAllLines|lines|newInputStream|newBufferedReader|newByteChannel)$/.test(name)) { this.readFile(p); return this.unkRet(desc); }
      if (/^(write|writeString|newOutputStream|newBufferedWriter)$/.test(name)) { this.writeFile(p); if (a[1] && (text(a[1]) !== null || a[1].A)) this.lastWrite(p, a[1]); return name === 'write' || name === 'writeString' ? a[0] : this.unkRet(desc); }
      if (name === 'copy' || name === 'move') { const dst = a[1] && a[1].PATH !== undefined ? a[1].PATH : null; if (dst) this.writeFile(dst); else this.writeFile(p); if (a[0] && a[0].PATH !== undefined) this.readFile(p); return name === 'copy' && !dst ? unk('J') : a[1]; }
      if (name === 'exists' || name === 'isReadable' || name === 'isRegularFile') return 1;
      if (name === 'isDirectory') return /\.\w{1,6}$/.test(p || '') ? 0 : 1;
      if (name === 'delete' || name === 'deleteIfExists') { this.record('file', 'info', 'Deletes a file', p); return name === 'deleteIfExists' ? 1 : undefined; }
      if (name === 'createDirectories' || name === 'createDirectory' || name === 'createFile' || name === 'createTempFile') { if (p) this.writeFile(p, 'folder'); return a[0]; }
      if (name === 'list' || name === 'walk' || name === 'newDirectoryStream' || name === 'find') { this.record('file', 'low', 'Lists a folder', p); return this.unkRet(desc); }
      if (name === 'setAttribute' && /hidden/i.test(show(a[1]))) { this.record('evasion', 'medium', 'Hides a file', p); return a[0]; }
      return NOSUP;
    }
    readFile(p) {
      if (!p) return; const l = lootOf(p);
      if (l) this.record(l.cat === 'persist' ? 'file' : 'steal', l.sev, 'Reads ' + l.what, p);
      else this.record('file', /\.minecraft|AppData/i.test(p) ? 'low' : 'info', 'Reads a file', p);
    }
    writeFile(p, what) {
      if (!p) return; const l = lootOf(p);
      if (l && l.cat === 'persist') this.record('persist', 'critical', 'Puts a file in the startup folder', p);
      else if (RISKY_EXT.test(p) && what !== 'folder') this.record('drop', /\.(exe|bat|cmd|ps1|vbs|scr|hta|msi|dll)$/i.test(p) ? 'high' : 'medium', 'Writes a program file', p);
      else if (what !== 'folder') this.record('file', 'info', 'Writes a file', p);
    }
    lastWrite(p, v) { const s = show(v); if (SECRET.test(s)) this.record('steal', 'critical', 'Saves your login to a file', p + ': ' + s.slice(0, 160)); }
    exec(cmd) {
      const parts = cmd && cmd.A ? cmd.d.map(show) : cmd && cmd.list ? cmd.list.map(show) : [show(cmd)];
      const line = parts.join(' ').trim() || '?';
      const bad = /powershell.*(-e(nc|ncodedcommand)?\s|iex|invoke-expression|downloadstring|iwr|invoke-webrequest)|Add-MpPreference|Set-MpPreference|schtasks|reg(\.exe)?\s+add|bitsadmin|certutil.*-urlcache|mshta|rundll32|regsvr32|wscript|cscript|\bstart\b.*\.exe|curl.*\|\s*(sh|bash)|wget.*\|\s*(sh|bash)|vssadmin|attrib\s+\+h/i.test(line);
      // arguments are often Base64 JSON: open them up (up to three layers) so the report shows what is handed over
      const opened = []; let probe = line;
      for (let layer = 0; layer < 3; layer++) {
        const m = probe.match(/[A-Za-z0-9+/_-]{24,}={0,2}/g); if (!m) break; let next = '';
        for (const b of m) { let t = null; try { t = atob(b.replace(/-/g, '+').replace(/_/g, '/')); t = new TextDecoder().decode(Uint8Array.from(t, ch => ch.charCodeAt(0))); } catch (e) { t = null; } if (t && /^[\x09\x0a\x0d\x20-\x7e\u00a0-\uffff]+$/.test(t) && /[{":=]/.test(t)) { opened.push(t); next += ' ' + t; } }
        if (!next) break; probe = next;
      }
      const hands = opened.join(' '), login = /accessToken|"token"|session|password|mcInfo|SECRET/i.test(hands) || SECRET.test(line);
      const java = /\bjavaw?(\.exe)?\b/i.test(parts[0] || '') && /(^|\s)-(cp|jar|classpath)\b/.test(line);
      const title = bad ? 'Runs a dangerous system command' : login ? 'Starts a hidden program and hands it your Minecraft login' : java ? 'Starts a second, hidden Java program' : 'Runs a system command';
      this.record('exec', bad || login ? 'critical' : 'high', title, line.slice(0, 300) + (opened.length ? '\n' + opened.map(t => t.slice(0, 400)).join('\n') : ''));
    }
    request(r, kind) {
      const url = r.url || '?', method = (r.method || 'GET').toUpperCase(), body = r.body || '', headers = r.headers || {};
      const all = url + ' ' + body + ' ' + Object.values(headers).join(' ');
      let sev = 'medium', title = method === 'GET' ? 'Connects to a server' : 'Sends data to a server', k = 'network';
      if (/discord(app)?\.com\/api\/webhooks|ptb\.discord|canary\.discord.*webhooks/i.test(url)) { sev = 'critical'; title = 'Sends data to a Discord webhook'; k = 'exfil'; }
      else if (/api\.telegram\.org\/bot/i.test(url)) { sev = 'critical'; title = 'Sends data to a Telegram bot'; k = 'exfil'; }
      else if (SECRET.test(all)) { sev = 'critical'; title = 'Sends your Minecraft login to a server'; k = 'exfil'; }
      else if (/^https?:\/\/\d+\.\d+\.\d+\.\d+/.test(url)) { sev = 'high'; title = method === 'GET' ? 'Connects to a bare IP address' : 'Sends data to a bare IP address'; }
      else if (/^https:\/\/((api\.)?modrinth\.com\/v2|api\.curseforge\.com|meta\.(fabricmc\.net|quiltmc\.org)|maven\.(fabricmc|neoforged|minecraftforge)\.net|api\.github\.com\/repos\/[^/]+\/[^/]+\/(releases|tags))/i.test(url) || /^https:\/\/(api\.mojang\.com|sessionserver\.mojang\.com|api\.minecraftservices\.com)\//i.test(url) && method === 'GET') { sev = 'info'; title = 'Checks a well-known service'; }
      else if (kind === 'download' || /\.(jar|exe|dll|bin|class|zip)(\?|$)/i.test(url) || /pastebin\.com\/raw|raw\.githubusercontent|cdn\.discordapp\.com\/attachments|transfer\.sh|anonfiles|gofile\.io/i.test(url)) { sev = /\.(exe|dll)(\?|$)/i.test(url) ? 'high' : 'medium'; title = 'Downloads a file'; k = 'download'; }
      else if (url === '?' || /^\?/.test(url)) { sev = 'low'; title = method === 'GET' ? 'Connects to a server (address not worked out)' : 'Sends data to a server (address not worked out)'; }
      else if (method !== 'GET') sev = 'medium';
      else sev = 'low';
      if (SECRET.test(all) && k === 'exfil' && title !== 'Sends your Minecraft login to a server') title += ', with your Minecraft login';
      const ev = this.record(k, sev, title, method + ' ' + url + (body ? '\n' + body.slice(0, 300) : ''), { url, method });
      if (r.at && ev.count === 1) { ev.at = r.at; ev.when = r.when || ev.when; }
    }

    // ---------------------------------------------------------------- running entry points
    instance(cls) {
      const cf = this.provider(cls); if (!cf) return null;
      this.initClass(cls); const self = { OBJ: cls, f: Object.create(null) };
      const ctor = cf.methods.find(m => m.name === '<init>' && m.code && m.desc === '()V') || cf.methods.find(m => m.name === '<init>' && m.code);
      if (ctor) { try { this.invoke(cf, ctor, parseMethodDesc(ctor.desc).args.map(d => d.length === 1 ? unk(d) : unkObj(d)), self); } catch (e) { if (!e || !(e.bail || e.JT || e instanceof RangeError || e instanceof TypeError)) throw e; } }
      return self;
    }
    runMethod(cls, m, self, label) {
      const cf = this.provider(cls); if (!cf || !m || !m.code) return 'missing';
      const key = cls + '.' + m.name + m.desc + '|' + label;
      if (this.ran.has(key)) return 'done'; this.ran.add(key); this.methodsRun.add(cls + '.' + m.name + m.desc);
      const args = parseMethodDesc(m.desc).args.map(d => d === '[Ljava/lang/String;' ? arr('Ljava/lang/String;', []) : d.length === 1 ? unk(d) : unkObj(d));
      let status = 'ok';
      for (const mode of [0, 1]) {
        this.mode = mode; this.visits = new Map(); this.label = label; this.steps = 0; this.limit = this.opts.stepLimit; this.frames = [];
        if (this.spent > this.opts.totalBudget || Date.now() > this.deadline) return 'out of time';
        try { this.initClass(cls); this.invoke(cf, m, args, m.access & 8 ? null : (self || { OBJ: cls, f: Object.create(null) })); }
        catch (e) { if (!e || !(e.bail || e.JT || e instanceof RangeError || e instanceof TypeError)) throw e; status = e.bail ? e.message : 'threw'; }
        this.flush();
      }
      return status;
    }
    flush() { for (const c of this.pending) if (!c.sent) { c.sent = true; this.request(c, c.body ? 'upload' : 'request'); } this.pending = []; }
    drain() {
      for (let i = 0; i < this.queue.length && i < 120; i++) {
        if (Date.now() > this.deadline) return;
        const { obj, via } = this.queue[i];
        for (const mode of [0, 1]) { this.mode = mode; this.visits = new Map(); this.steps = 0; this.limit = this.opts.stepLimit; this.frames = []; this.runNow(obj, via); this.flush(); }
      }
    }
  }

  /** Every way a jar can get its code run, in the order a game would do it. */
  function entryPoints(state, meta) {
    const out = [], seen = new Set(), add = (cls, mname, label, how) => { cls = String(cls || '').replace(/\./g, '/').replace(/^\//, ''); const k = cls + '.' + mname; if (!cls || seen.has(k) || !state.classes.has(cls)) return; seen.add(k); out.push({ cls, mname, label, how }); };
    const man = (meta && meta.manifest) || {};
    if (man['Premain-Class']) add(man['Premain-Class'], 'premain', 'when Java starts (agent)', 'Java agent');
    if (man['Agent-Class']) add(man['Agent-Class'], 'agentmain', 'when attached as an agent', 'Java agent');
    if (man['Launcher-Agent-Class']) add(man['Launcher-Agent-Class'], 'agentmain', 'when Java starts (agent)', 'Java agent');
    for (const e of (meta && meta.entrypoints) || []) {
      const v = String(e.value || ''), [cls, mem] = v.split('::'), kind = e.kind || e.type || 'main';
      const m = mem || ({ main: 'onInitialize', client: 'onInitializeClient', server: 'onInitializeServer', preLaunch: 'onPreLaunch', 'fabric-datagen': 'onInitializeDataGenerator' }[kind] || 'onInitialize');
      add(cls, m, kind === 'preLaunch' ? 'before the game loads' : 'when the game starts', 'Fabric/Quilt ' + kind + ' entry point');
    }
    for (const t of (meta && meta.tweakers) || []) add(t, '<init>', 'when the launcher starts', 'LaunchWrapper tweaker');
    if (meta && meta.pluginMain) { add(meta.pluginMain, 'onLoad', 'when the server loads it', 'server plugin'); add(meta.pluginMain, 'onEnable', 'when the server enables it', 'server plugin'); }
    for (const [cname, cf] of state.classes) {
      const anns = [].concat(cf.attrs.RuntimeVisibleAnnotations || [], cf.attrs.RuntimeInvisibleAnnotations || []).map(a => a.type);
      if (anns.some(t => /^L(net\/minecraftforge|net\/neoforged)\/fml\/common\/Mod;$/.test(t))) add(cname, '<init>', 'when the game starts', 'Forge/NeoForge @Mod');
      if (anns.some(t => /^Lcom\/velocitypowered\/api\/plugin\/Plugin;$/.test(t))) add(cname, '<init>', 'when the proxy starts', 'Velocity plugin');
    }
    if (man['Main-Class']) add(man['Main-Class'], 'main', 'when opened by double-click', 'Main-Class');
    for (const [cname, cf] of state.classes) if (out.length < 60 && cf.methods.some(m => m.name === 'main' && m.desc === '([Ljava/lang/String;)V' && (m.access & 9) === 9) && !seen.has(cname + '.main')) add(cname, 'main', 'when run on its own', 'main method');
    return out;
  }

  const RISKY_REF = /^(java\/net\/|java\/net\/http\/|okhttp3\/|org\/apache\/http\/|java\/lang\/Runtime\.exec|java\/lang\/ProcessBuilder|java\/lang\/ClassLoader\.defineClass|java\/net\/URLClassLoader|java\/nio\/file\/Files\.(read|write|copy|newInput|newOutput)|java\/io\/File(Input|Output)Stream|java\/awt\/(Robot|Toolkit\.getSystemClipboard)|java\/lang\/System\.(load|getenv)|net\/minecraft\/class_320\.method_167[45]|net\/minecraft\/client\/(session\/Session|User)\.get(AccessToken|SessionId))/;

  /** state: analyzer state; meta: mod metadata. Returns the sandbox report. */
  function run(state, meta, opts) {
    opts = Object.assign({ budgetMs: 4000, sweep: true }, opts || {});
    const t0 = Date.now();
    const sb = new Sandbox(n => state.classes.get(n) || null, { resource: p => { const e = state.entries.get(p); return e ? e.data : null; } });
    sb.deadline = t0 + opts.budgetMs;
    const entries = entryPoints(state, meta), ranEntries = [];
    const runEntry = (e, label) => {
      const cf = state.classes.get(e.cls); if (!cf) return;
      let status;
      if (e.mname === '<init>') { sb.label = label; sb.frames = []; sb.steps = 0; sb.limit = sb.opts.stepLimit; try { for (const mode of [0, 1]) { sb.mode = mode; sb.visits = new Map(); sb.instance(e.cls); } status = 'ok'; } catch (err) { status = err && err.bail ? err.message : 'threw'; } }
      else {
        let ms = cf.methods.filter(m => m.name === e.mname && m.code);
        for (const alt of ['onEnable', 'onLoad', 'onInitialize', 'onInitializeClient']) if (!ms.length) ms = cf.methods.filter(m => m.name === alt && m.code);
        if (!ms.length) { status = 'not found'; }
        for (const m of ms) { const self = m.access & 8 ? null : sb.instance(e.cls); status = sb.runMethod(e.cls, m, self, label); }
      }
      ranEntries.push({ cls: shortCls(e.cls), method: e.mname, how: e.how, label, status: status || 'ok' });
    };
    // 1. static initialisers of entry classes, then the entry points themselves, then what they registered
    for (const e of entries) { sb.label = 'when the game starts (static setup)'; sb.frames = []; sb.steps = 0; sb.limit = sb.opts.clinitLimit; try { sb.initClass(e.cls); } catch (err) { /* recorded as partial */ } }
    for (const e of entries) { if (Date.now() > sb.deadline) break; runEntry(e, e.label); }
    sb.drain();
    // 2. every other static initialiser: code that hides in "static { }" runs as soon as anything touches the class
    let clinits = 0;
    for (const [cname, cf] of state.classes) {
      if (Date.now() > sb.deadline || clinits > 400) break;
      if (!cf.methods.some(m => m.name === '<clinit>' && m.code) || sb.statics.has(cname)) continue;
      clinits++; sb.label = 'when one of its classes is first used'; sb.frames = []; sb.steps = 0; sb.limit = sb.opts.clinitLimit; sb.mode = 0; sb.visits = new Map();
      try { sb.initClass(cname); } catch (err) { /* partial */ }
    }
    sb.drain();
    // 3. sweep: methods that touch risky APIs but were not reached from an entry point
    let swept = 0;
    if (opts.sweep && state.refs) {
      const targets = new Map();
      for (const [k, locs] of state.refs) if (RISKY_REF.test(k)) for (const l of locs) if (l.cls && l.m && state.classes.has(l.cls)) targets.set(l.cls + '.' + l.m + (l.d || ''), l);
      if (state.strings) for (const [v, st] of state.strings) if (/discord|webhook|leveldb|api\.telegram|class_3[12]0|method_167[45]|accessToken|Login Data|AppData|powershell|cmd\.exe|schtasks|\.minecraft/i.test(v) && v.length < 400) for (const l of st.locs) if (l.cls && l.m && state.classes.has(l.cls) && targets.size < 400) targets.set(l.cls + '.' + l.m, l);
      for (const l of targets.values()) {
        if (Date.now() > sb.deadline || swept > 150) break;
        const cf = state.classes.get(l.cls), ms = cf.methods.filter(m => m.name === l.m && m.code && (!l.d || m.desc === l.d));
        for (const m of ms) { if (sb.methodsRun.has(l.cls + '.' + m.name + m.desc)) continue; swept++; sb.runMethod(l.cls, m, null, 'not reached from startup'); }
      }
      sb.drain();
    }
    const rank = { critical: 4, high: 3, medium: 2, low: 1, info: 0 };
    const events = sb.events.slice().sort((a, b) => rank[b.sev] - rank[a.sev] || (a.when === 'not reached from startup') - (b.when === 'not reached from startup') || a.order - b.order);
    return {
      events, entries: ranEntries,
      stats: { ms: Date.now() - t0, steps: sb.spent, methods: sb.methodsRun.size, clinits: sb.stats.clinits, callbacks: sb.queue.length, swept, choices: sb.forks, recovered: sb.recovered, outOfTime: Date.now() > sb.deadline }
    };
  }

  root.UBehave = { run, entryPoints, Sandbox };
})(typeof self !== 'undefined' ? self : this);
