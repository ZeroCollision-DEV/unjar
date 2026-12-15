/* Unjar — detection rules, IOC extraction and scoring.
 * Rules look at four evidence sources gathered from the archive:
 *   strings  - constant-pool strings + deobfuscated strings (with class/method locations)
 *   refs     - invoked methods (owner.name), fields (owner.name), referenced classes
 *   entries  - archive members (name, detected type, entropy, size)
 *   meta     - manifest / loader metadata
 * Single API references are "leads"; verdicts come from signatures and from risky
 * behaviours appearing together (combo rules). */
(function (root) {
  'use strict';

  const SEV = { critical: 45, high: 22, medium: 9, low: 3, info: 0 };
  const CATS = {
    family: 'Known malware family', credential: 'Credential & token theft', exfil: 'Exfiltration & C2', exec: 'Code execution & loading',
    persist: 'Persistence & defence evasion', recon: 'Reconnaissance', surveil: 'Surveillance', finance: 'Crypto & finance',
    obf: 'Obfuscation & packing', integrity: 'Archive integrity', network: 'Network', mod: 'Mod behaviour'
  };

  // ---------- matcher helpers ----------
  const S = (...res) => ({ t: 's', res });              // any string matches any regex
  const SI = (...words) => ({ t: 's', res: words.map(w => new RegExp(w.replace(/[.*+?^${}()|[\]\\]/g, '\\$&'), 'i')) });
  const R = (...pats) => ({ t: 'r', pats });              // method refs  owner.name (owner may be '*' or end with '*')
  const F = (...pats) => ({ t: 'f', pats });              // field refs
  const C = (...pats) => ({ t: 'c', pats });              // class references
  const E = (...res) => ({ t: 'e', res });                // archive entries by name
  const X = fn => ({ t: 'x', fn });                       // custom

  // Minecraft session access across mapping sets (intermediary, yarn, mojmap, legacy MCP/SRG)
  const SESSION_TOKEN_REFS = [
    'net/minecraft/class_320.method_1674', 'net/minecraft/class_320.method_1675',
    'net/minecraft/client/session/Session.getAccessToken', 'net/minecraft/client/session/Session.getSessionId',
    'net/minecraft/client/util/Session.getAccessToken', 'net/minecraft/client/util/Session.getSessionId',
    'net/minecraft/client/User.getAccessToken', 'net/minecraft/client/User.getSessionId',
    'net/minecraft/util/Session.getToken', 'net/minecraft/util/Session.getSessionID', 'net/minecraft/util/Session.func_148254_d', 'net/minecraft/util/Session.func_111286_b',
    'bjf.d', 'bjf.a'
  ];
  const SESSION_FIELDS = ['net/minecraft/class_320.field_1983', 'net/minecraft/client/session/Session.accessToken', 'net/minecraft/client/User.accessToken', 'net/minecraft/util/Session.token', 'net/minecraft/util/Session.field_148258_c'];
  const SESSION_GETTERS = ['net/minecraft/class_310.method_1548', 'net/minecraft/client/MinecraftClient.getSession', 'net/minecraft/client/Minecraft.getUser', 'net/minecraft/client/Minecraft.getSession', 'net/minecraft/client/Minecraft.func_110432_I'];
  const SESSION_REFLECT = /^(method_1674|method_1675|field_1983|getAccessToken|accessToken|func_148254_d|func_111286_b|field_148258_c|getSessionID|getSessionId|method_1548|getSession|getUser|func_110432_I|field_1726)$/;

  const RULES = [
    // ===== credential theft =====
    { id: 'mc-session-token', sev: 'high', cat: 'credential', title: 'Reads the Minecraft session access token',
      desc: 'Calls the getter (or reads the field) that returns your logged-in access token. With this token anyone can join servers as you until it expires. Very few legitimate mods need it; alt managers and account switchers are the usual exceptions.',
      fp: 'Account managers and in-game alt switchers.',
      any: [R(...SESSION_TOKEN_REFS), F(...SESSION_FIELDS)] },
    { id: 'mc-session-reflect', sev: 'high', cat: 'credential', title: 'Looks up session/token members by name (reflection)',
      desc: 'Strings naming the session token getter or field (in intermediary, Yarn, Mojang or MCP names) next to reflection APIs. Stealers use this to stay compatible across mappings.',
      fp: 'Compatibility layers that reflect into Minecraft internals.',
      scope: 'method', all: [S(SESSION_REFLECT), R('java/lang/Class.getMethod', 'java/lang/Class.getMethods', 'java/lang/Class.getDeclaredMethods', 'java/lang/Class.getDeclaredFields', 'java/lang/Class.getDeclaredMethod', 'java/lang/Class.getDeclaredField', 'java/lang/Class.getField', 'java/lang/invoke/MethodHandles$Lookup.*')] },
    { id: 'mc-session-object', sev: 'low', cat: 'credential', title: 'Gets the Minecraft session object',
      desc: 'Fetches the Session/User object (username, UUID, token). Reading the username is common and harmless; the token getter is what matters.',
      fp: 'Mods that show or log the player name.', any: [R(...SESSION_GETTERS)] },
    { id: 'launcher-accounts', sev: 'high', cat: 'credential', title: 'Targets launcher account stores',
      desc: 'References files where launchers keep Microsoft/Minecraft account tokens (vanilla launcher, Lunar, Feather, Essential, Prism/PolyMC, TLauncher, Badlion...).',
      fp: 'Launchers and account-switcher mods.',
      any: [S(/launcher_accounts(_microsoft_store)?\.json/i, /launcher_profiles\.json/i, /lunarclient[\\/].*accounts\.json/i, /\.lunarclient/i, /feather[\\/]accounts\.json/i, /\.feather/i, /essential[\\/]microsoft_accounts\.json/i, /microsoft_accounts\.j/i, /prismlauncher[\\/]accounts\.json/i, /polymc[\\/]accounts\.json/i, /multimc[\\/]accounts\.json/i, /tlauncher.*(profiles|accounts)/i, /\.badlion/i, /labymod.*accounts/i, /salwyrr/i, /\.minecraft[\\/]essential/i)] },
    { id: 'discord-token', sev: 'critical', cat: 'credential', title: 'Discord token grabbing',
      desc: 'Reads Discord\'s local storage (leveldb) or contains the regular expressions used to find Discord tokens, including the encrypted "dQw4w9WgXcQ:" token prefix.',
      fp: 'None known for Minecraft mods.',
      any: [S(/discord(canary|ptb|development)?[\\/]+Local Storage[\\/]+leveldb/i, /\[\\w-\]\{24\}/, /\[\\w-\]\{26\}/, /dQw4w9WgXcQ:/, /mfa\\\.\[\\w-\]\{84\}/, /\[a-zA-Z0-9_-\]\{24\}\\\./, /\\\\leveldb/i)] },
    { id: 'browser-creds', sev: 'critical', cat: 'credential', title: 'Browser password / cookie theft',
      desc: 'References browser credential databases (Login Data, Cookies, Web Data, logins.json, key4.db) or the Chromium "Local State" master key. A Minecraft mod has no reason to touch these.',
      fp: 'None known for Minecraft mods.',
      any: [S(/^Login Data( For Account)?$/, /[\\/]Login Data/, /[\\/]Network[\\/]Cookies/i, /[\\/]Web Data/, /logins\.json/i, /key4\.db/i, /cookies\.sqlite/i, /encrypted_key/, /os_crypt/, /Google[\\/]+Chrome[\\/]+User Data/i, /BraveSoftware/i, /Opera Software/i, /Microsoft[\\/]+Edge[\\/]+User Data/i, /Yandex[\\/]+YandexBrowser/i, /Vivaldi[\\/]+User Data/i, /Mozilla[\\/]+Firefox[\\/]+Profiles/i, /CryptUnprotectData/)] },
    { id: 'app-creds', sev: 'high', cat: 'credential', title: 'Targets other applications\' credentials',
      desc: 'References credential stores of Telegram, Steam, FileZilla, VPNs, mail clients, SSH or Git.',
      fp: 'Rare.',
      any: [S(/Telegram Desktop[\\/]tdata/i, /[\\/]tdata/i, /loginusers\.vdf/i, /ssfn/i, /recentservers\.xml/i, /sitemanager\.xml/i, /NordVPN/i, /ProtonVPN/i, /OpenVPN Connect/i, /Thunderbird[\\/]Profiles/i, /\.ssh[\\/]id_(rsa|ed25519)/i, /\.git-credentials/i, /Git_Credentials/i, /Mullvad/i, /WinSCP/i, /Pidgin/i)] },
    { id: 'dpapi', sev: 'critical', cat: 'credential', title: 'Windows DPAPI decryption',
      desc: 'Calls CryptUnprotectData (usually through JNA) to decrypt browser master keys or saved passwords.',
      fp: 'None known for Minecraft mods.', any: [S(/CryptUnprotectData/, /Crypt32Util/), R('com/sun/jna/platform/win32/Crypt32Util.cryptUnprotectData', 'com/sun/jna/platform/win32/Crypt32.CryptUnprotectData')] },

    // ===== exfiltration / C2 =====
    { id: 'discord-webhook', sev: 'high', cat: 'exfil', title: 'Discord webhook',
      desc: 'Contains a Discord webhook URL. Stealers post stolen tokens and files to webhooks. Legitimate mods almost never ship one.',
      fp: 'Some server-side plugins post chat or console logs to Discord.',
      any: [S(/discord(app)?\.com\/api(\/v\d+)?\/webhooks/i, /discord(app)?\.com\/api\/v\d+\/webhooks/i)] },
    { id: 'telegram-bot', sev: 'high', cat: 'exfil', title: 'Telegram bot API',
      desc: 'Talks to the Telegram bot API (sendMessage / sendDocument), a common exfiltration channel.',
      fp: 'Server plugins with Telegram bridges.', any: [S(/api\.telegram\.org\/bot/i, /^\d{8,10}:[A-Za-z0-9_-]{35}$/)] },
    { id: 'other-webhooks', sev: 'high', cat: 'exfil', title: 'Other webhook / request-capture endpoints',
      desc: 'Slack or Guilded webhooks, or request-capture services (webhook.site, Pipedream, Beeceptor, RequestBin) often used to collect stolen data.',
      fp: 'Rare.', any: [S(/hooks\.slack\.com\/services\//i, /media\.guilded\.gg\/webhooks/i, /webhook\.site/i, /\.m\.pipedream\.net/i, /beeceptor\.com/i, /requestbin/i, /hookbin\.com/i, /webhook\.cool/i)] },
    { id: 'file-upload-hosts', sev: 'high', cat: 'exfil', title: 'Anonymous file-upload services',
      desc: 'References anonymous upload hosts (gofile, file.io, transfer.sh, catbox, anonfiles, tmpfiles...) used to move stolen archives off the machine.',
      fp: 'Screenshot/clip uploader mods.', any: [S(/gofile\.io/i, /file\.io/i, /transfer\.sh/i, /catbox\.moe/i, /anonfiles/i, /tmpfiles\.org/i, /uguu\.se/i, /pixeldrain\.com/i, /0x0\.st/i, /bashupload/i, /filebin\.net/i, /oshi\.at/i)] },
    { id: 'paste-sites', sev: 'medium', cat: 'exfil', title: 'Paste sites (dead-drop config)',
      desc: 'Reads from paste services. Loaders often keep their next-stage URL or C2 address in a paste so it can change without rebuilding the jar.',
      fp: 'Mods that load remote config or announcements from a paste.', any: [S(/pastebin\.com\/raw/i, /pastebin\.com/i, /hastebin/i, /paste\.ee/i, /rentry\.(co|org)/i, /ghostbin/i, /dpaste/i, /privatebin/i, /justpaste\.it/i, /controlc\.com/i)] },
    { id: 'tunnels-ddns', sev: 'high', cat: 'exfil', title: 'Tunnelling / dynamic-DNS hosts',
      desc: 'Points at ngrok, Cloudflare quick tunnels, serveo or dynamic-DNS providers. RAT panels are often hosted behind these.',
      fp: 'Rare in client mods.', any: [S(/ngrok(-free)?\.(io|app|dev)/i, /trycloudflare\.com/i, /serveo\.net/i, /localhost\.run/i, /duckdns\.org/i, /no-ip\.(org|com|biz)/i, /ddns\.net/i, /hopto\.org/i, /zapto\.org/i, /sytes\.net/i, /myftp\.(biz|org)/i, /portmap\.(io|host)/i, /loca\.lt/i, /\.ply\.gg/i)] },
    { id: 'raw-ip-url', sev: 'medium', cat: 'exfil', title: 'Connects to a raw IP address',
      desc: 'URLs pointing straight at an IP address instead of a domain name, typical of throwaway C2 servers.',
      fp: 'Mods that ship a hard-coded server address.', any: [S(/^(https?|wss?|tcp|ftp):\/\/(?!10\.|127\.|0\.0\.0\.0|192\.168\.|172\.(1[6-9]|2\d|3[01])\.)\d{1,3}(\.\d{1,3}){3}(:\d+)?/i)] },
    { id: 'url-shorteners', sev: 'medium', cat: 'exfil', title: 'URL shorteners',
      desc: 'Shortened links hide the real destination of a download or upload.',
      fp: 'Links in credits or about screens.', any: [S(/\b(bit\.ly|tinyurl\.com|is\.gd|cutt\.ly|t\.ly|rb\.gy|shorturl\.at|v\.gd|goo\.gl|ow\.ly|rebrand\.ly|tiny\.cc|s\.id)\//i)] },
    { id: 'ip-lookup', sev: 'medium', cat: 'recon', title: 'Public IP lookup',
      desc: 'Asks an external service for the machine\'s public IP or geolocation, usually to tag stolen data.',
      fp: 'Server-list or network-diagnostics mods.', any: [S(/api\.ipify\.org/i, /ipinfo\.io/i, /ip-api\.com/i, /checkip\.amazonaws\.com/i, /icanhazip\.com/i, /ifconfig\.(me|co)/i, /ipwho\.is/i, /myexternalip/i, /wtfismyip/i, /geolocation-db/i, /ident\.me/i)] },
    { id: 'etherhiding', sev: 'critical', cat: 'exfil', title: 'Blockchain-resolved C2 (EtherHiding)',
      desc: 'Calls eth_call on public Ethereum/Polygon RPC endpoints to read a C2 address out of a smart contract. SilentNet and WeedHack both do this. A normal mod never needs it.',
      fp: 'Crypto-price or NFT mods (rare).',
      any: [S(/0xce6d41de/i), X(ctx => {
        const rpc = ctx.strMatch(/(polygon\.drpc\.org|polygon-bor-rpc\.publicnode\.com|1rpc\.io\/matic|api\.zan\.top|rpc-mainnet\.matic|quiknode\.pro|eth\.llamarpc\.com|onfinality\.io|gateway\.fm|ethereum-rpc\.publicnode\.com|blxrbdn\.com|cloudflare-eth\.com|infura\.io|rpc\.ankr\.com|polygon-rpc\.com|matic-mainnet|alchemy\.com\/v2|bsc-dataseed|binance\.org)/i);
        const call = ctx.strMatch(/eth_call/);
        return rpc.length && call.length ? rpc.concat(call) : (call.length && ctx.strMatch(/"jsonrpc"|jsonrpc/).length ? call : []);
      })] },
    { id: 'doh', sev: 'medium', cat: 'exfil', title: 'DNS over HTTPS resolver',
      desc: 'Resolves host names through DNS-over-HTTPS instead of the system resolver, which hides lookups from local network monitoring.',
      fp: 'Privacy or networking mods.', any: [S(/cloudflare-dns\.com\/dns-query/i, /dns\.google\/(resolve|dns-query)/i, /dns-query\?dns=/i, /application\/dns-message/i, /doh\.opendns/i)] },
    { id: 'multipart-upload', sev: 'medium', cat: 'exfil', title: 'Builds multipart file uploads',
      desc: 'Hand-builds multipart/form-data bodies, the usual way stealers attach zipped loot to a webhook.',
      fp: 'Screenshot uploaders.', any: [S(/multipart\/form-data/i, /Content-Disposition: form-data/i)] },
    { id: 'trust-all-tls', sev: 'medium', cat: 'network', title: 'Disables TLS certificate checks',
      desc: 'Implements an X509TrustManager or HostnameVerifier that accepts everything. Seen in SilentNet\'s custom HTTP client.',
      fp: 'Badly written HTTP helpers.',
      all: [C('javax/net/ssl/X509TrustManager', 'javax/net/ssl/HostnameVerifier'), R('javax/net/ssl/SSLContext.init', 'javax/net/ssl/HttpsURLConnection.setDefaultSSLSocketFactory', 'javax/net/ssl/HttpsURLConnection.setDefaultHostnameVerifier')] },
    { id: 'raw-socket', sev: 'low', cat: 'network', title: 'Raw TCP/UDP sockets',
      desc: 'Opens sockets directly (not through Minecraft\'s networking). Remote shells and RAT clients use raw sockets.',
      fp: 'Voice chat, LAN discovery, custom server protocols.',
      any: [R('java/net/Socket.<init>', 'java/net/ServerSocket.<init>', 'java/net/DatagramSocket.<init>', 'java/nio/channels/SocketChannel.open', 'java/nio/channels/ServerSocketChannel.open', 'javax/net/ssl/SSLSocketFactory.createSocket')] },
    { id: 'http-client', sev: 'info', cat: 'network', title: 'Makes HTTP requests',
      desc: 'Uses HttpURLConnection, java.net.http, OkHttp or Apache HttpClient. Very common (update checkers, APIs). It only matters together with other findings.',
      fp: 'Update checkers, API integrations.',
      any: [R('java/net/http/HttpClient.send', 'java/net/http/HttpClient.sendAsync', 'java/net/http/HttpClient.newHttpClient', 'java/net/HttpURLConnection.*', 'javax/net/ssl/HttpsURLConnection.*', 'okhttp3/OkHttpClient.newCall', 'org/apache/http/impl/client/HttpClients.createDefault', 'org/apache/hc/client5/*'), C('java/net/HttpURLConnection', 'javax/net/ssl/HttpsURLConnection', 'okhttp3/OkHttpClient', 'org/apache/http/client/HttpClient')] },
    { id: 'http-url-open', sev: 'info', cat: 'network', title: 'Opens web URLs',
      desc: 'Opens a stream to an http(s) URL hard-coded in the same class (URL.openStream / openConnection).',
      fp: 'Update checkers, API integrations.', scope: 'class', all: [R('java/net/URL.openConnection', 'java/net/URL.openStream'), S(/^https?:\/\/[^\s]{4,}/i)] },
    { id: 'websocket', sev: 'low', cat: 'network', title: 'WebSocket client',
      desc: 'Opens a WebSocket, often used for a live command channel to a RAT panel.',
      fp: 'Overlay, voice or integration mods.', any: [R('java/net/http/HttpClient.newWebSocketBuilder', 'java/net/http/WebSocket$Builder.buildAsync'), C('org/java_websocket/client/WebSocketClient', 'okhttp3/WebSocket'), S(/^wss?:\/\//i)] },

    // ===== execution / loading =====
    { id: 'process-exec', sev: 'medium', cat: 'exec', title: 'Runs system commands',
      desc: 'Starts external processes with Runtime.exec or ProcessBuilder. Minecraft itself opens links for mods, so a mod rarely needs this.',
      fp: 'Mods that open folders/links on Linux, or launch helper tools.',
      any: [R('java/lang/Runtime.exec', 'java/lang/ProcessBuilder.<init>', 'java/lang/ProcessBuilder.start', 'java/lang/ProcessBuilder.command')] },
    { id: 'shell-strings', sev: 'critical', cat: 'exec', title: 'Contains system commands malware often uses',
      desc: 'Contains command lines for PowerShell, cmd, mshta, rundll32, regsvr32, certutil, bitsadmin, wscript or curl/wget downloads.',
      fp: 'Rare.',
      any: [S(/powershell(\.exe)?(\s|$)/i, /-EncodedCommand/i, /\s-enc\s/i, /Invoke-WebRequest|Invoke-Expression|\biex\b|DownloadString|DownloadFile|Start-BitsTransfer/i, /cmd(\.exe)?\s+\/[ck]\s/i, /^cmd\.exe$/i, /mshta(\.exe)?/i, /rundll32(\.exe)?/i, /regsvr32(\.exe)?/i, /certutil(\.exe)?\s.*-urlcache/i, /bitsadmin/i, /wscript(\.exe)?|cscript(\.exe)?/i, /(curl|wget)\s+(-[a-zA-Z]+\s+)*https?:/i, /\/bin\/(ba)?sh\s+-c/i, /chmod \+x/i, /osascript/i)] },
    { id: 'dynamic-classload', sev: 'medium', cat: 'exec', title: 'Loads classes at runtime',
      desc: 'Defines or loads classes that are not part of the jar (URLClassLoader, defineClass, Lookup.defineClass, Unsafe). Loaders use this to fetch the real payload after you install the mod.',
      fp: 'Mod loaders, library loaders, scripting frameworks.',
      any: [R('java/net/URLClassLoader.<init>', 'java/net/URLClassLoader.newInstance', 'java/lang/ClassLoader.defineClass', 'java/security/SecureClassLoader.defineClass', 'java/lang/invoke/MethodHandles$Lookup.defineClass', 'java/lang/invoke/MethodHandles$Lookup.defineHiddenClass', 'sun/misc/Unsafe.defineClass', 'sun/misc/Unsafe.defineAnonymousClass', 'jdk/internal/misc/Unsafe.defineClass'), S(/^defineClass$/, /^defineClass0$/)] },
    { id: 'remote-classload', sev: 'critical', cat: 'exec', title: 'Downloads and runs code',
      desc: 'Both downloads data over the network and defines or loads classes, the signature of a stage-0 loader (fractureiser, Stargazers, WeedHack).',
      fp: 'Library downloaders that load dependencies at runtime.',
      scope: 'class', combo: ['dynamic-classload', ['http-client', 'http-url-open', 'raw-socket', 'raw-ip-url']] },
    { id: 'download-exec', sev: 'critical', cat: 'exec', title: 'Downloads a file then executes it',
      desc: 'Downloads data and starts a process. Typical dropper behaviour.',
      fp: 'Auto-updaters that relaunch the game.', scope: 'class', combo: ['process-exec', ['http-client', 'http-url-open', 'raw-ip-url', 'file-upload-hosts', 'paste-sites'], { any: [S(/\.(exe|bat|cmd|ps1|vbs|scr|msi|jar)$/i, /^(java|javaw)(\.exe)?$/i, /powershell|cmd\.exe|\/bin\/(ba)?sh/i), R('java/nio/file/Files.copy', 'java/io/FileOutputStream.<init>', 'java/nio/file/Files.write', 'java/nio/channels/FileChannel.transferFrom')] }] },
    { id: 'java-agent', sev: 'high', cat: 'exec', title: 'Java agent / instrumentation',
      desc: 'Declares a Premain-Class/Agent-Class or uses java.lang.instrument to modify classes of the running JVM.',
      fp: 'Profilers and some performance tools.',
      any: [C('java/lang/instrument/Instrumentation', 'java/lang/instrument/ClassFileTransformer'), X(ctx => ['Premain-Class', 'Agent-Class', 'Launcher-Agent-Class'].filter(k => ctx.manifest[k]).map(k => ({ value: k + ': ' + ctx.manifest[k] })))] },
    { id: 'native-load', sev: 'medium', cat: 'exec', title: 'Loads native libraries',
      desc: 'Calls System.load/loadLibrary. Native code runs outside the JVM sandbox and cannot be decompiled here.',
      fp: 'Performance mods (Sodium natives, Discord RPC, audio libraries).',
      any: [R('java/lang/System.load', 'java/lang/System.loadLibrary', 'java/lang/Runtime.load', 'java/lang/Runtime.loadLibrary')] },
    { id: 'jna', sev: 'medium', cat: 'exec', title: 'Calls the operating system directly (JNA)',
      desc: 'Uses JNA to call Windows/Linux APIs directly. SilentNet\'s DoomsDay protector and several stealers use it for DPAPI and anti-debug checks.',
      fp: 'Discord rich presence, window-management mods.', any: [C('com/sun/jna/Native', 'com/sun/jna/Library', 'com/sun/jna/Pointer'), R('com/sun/jna/Native.load', 'com/sun/jna/Native.loadLibrary')] },
    { id: 'native-binaries', sev: 'high', cat: 'exec', title: 'Ships executables or native libraries',
      desc: 'The archive contains Windows PE, ELF or Mach-O binaries (possibly under a misleading extension).',
      fp: 'Mods bundling natives (LWJGL extras, Discord RPC).',
      any: [X(ctx => ctx.entries.filter(e => e.type === 'pe' || e.type === 'elf' || e.type === 'macho').map(e => ({ value: e.name + ' (' + e.type.toUpperCase() + (e.disguised ? ', disguised as ' + e.ext : '') + ')' })))] },
    { id: 'disguised-files', sev: 'high', cat: 'obf', title: 'Files disguised with a wrong extension',
      desc: 'An archive member\'s content does not match its extension (for example a class file or jar named .png/.dat).',
      fp: 'Rare.', any: [X(ctx => ctx.entries.filter(e => e.disguised && e.type !== 'pe' && e.type !== 'elf' && e.type !== 'macho').map(e => ({ value: e.name + ' looks like ' + e.type })))] },
    { id: 'script-engine', sev: 'medium', cat: 'exec', title: 'Script engine',
      desc: 'Evaluates JavaScript/Groovy/Python at runtime, which lets downloaded scripts run arbitrary code.',
      fp: 'Scripting / automation mods (KubeJS, etc.).', any: [C('javax/script/ScriptEngineManager', 'org/openjdk/nashorn/api/scripting/NashornScriptEngineFactory', 'jdk/nashorn/api/scripting/NashornScriptEngineFactory', 'org/graalvm/polyglot/Context', 'groovy/lang/GroovyShell', 'org/python/util/PythonInterpreter', 'org/mozilla/javascript/Context')] },
    { id: 'deserialization', sev: 'medium', cat: 'exec', title: 'Java deserialization',
      desc: 'Reads Java-serialized objects. Deserializing untrusted network data was the root of the BleedingPipe exploit.',
      fp: 'Mods using legacy serialization for local data.', any: [R('java/io/ObjectInputStream.readObject', 'java/io/ObjectInputStream.readUnshared')] },
    { id: 'jndi', sev: 'high', cat: 'exec', title: 'JNDI / RMI lookups',
      desc: 'Uses JNDI or RMI lookups (ldap://, rmi://), the mechanism behind Log4Shell-style remote code loading.',
      fp: 'Rare.', any: [R('javax/naming/InitialContext.lookup', 'javax/naming/Context.lookup', 'java/rmi/registry/LocateRegistry.getRegistry', 'java/rmi/Naming.lookup'), S(/^(ldap|ldaps|rmi|dns|iiop):\/\//i, /\$\{jndi:/i)] },
    { id: 'unsafe', sev: 'info', cat: 'exec', title: 'sun.misc.Unsafe',
      desc: 'Uses Unsafe for raw memory access or to bypass access checks.',
      fp: 'Performance and library code.', any: [F('sun/misc/Unsafe.theUnsafe'), S(/^theUnsafe$/)] },
    { id: 'reflection-hidden', sev: 'low', cat: 'obf', title: 'Reflection on computed names',
      desc: 'Resolves classes or methods by name at runtime (Class.forName, getDeclaredMethod, setAccessible). This hides what is called from static analysis.',
      fp: 'Very common in compatibility code.', any: [R('java/lang/Class.forName'), R('java/lang/reflect/AccessibleObject.setAccessible', 'java/lang/reflect/Method.setAccessible', 'java/lang/reflect/Field.setAccessible')] },
    { id: 'jar-infection', sev: 'critical', cat: 'exec', title: 'Modifies other jar files',
      desc: 'Opens jars for writing and walks mod folders. fractureiser spread by injecting itself into every jar it found.',
      fp: 'Mod-pack updaters (rare).',
      all: [C('java/util/jar/JarOutputStream', 'java/util/zip/ZipOutputStream'), S(/\.jar$/i, /[\\/]mods[\\/]?$/i, /^mods$/), R('java/nio/file/Files.walk', 'java/nio/file/Files.walkFileTree', 'java/io/File.listFiles')] },
    { id: 'self-delete', sev: 'low', cat: 'persist', title: 'Deletes files on exit / self-removal',
      desc: 'Schedules files for deletion when the JVM exits or deletes its own jar to remove traces.',
      fp: 'Temp-file cleanup.', any: [R('java/io/File.deleteOnExit'), X(ctx => ctx.strMatch(/getProtectionDomain|getCodeSource/).length && ctx.refHas('java/io/File.delete') ? ctx.strMatch(/getProtectionDomain|getCodeSource/) : [])] },

    // ===== persistence / evasion =====
    { id: 'autorun', sev: 'critical', cat: 'persist', title: 'Startup persistence',
      desc: 'Writes to Windows Run keys or the Startup folder, creates scheduled tasks, LaunchAgents, systemd units, cron jobs or shell rc files so it runs again after reboot.',
      fp: 'None known for Minecraft mods.',
      any: [S(/CurrentVersion\\+Run/i, /Start Menu\\+Programs\\+Startup/i, /\\Startup\\?$/i, /Programs\/Startup/i, /schtasks/i, /\breg(\.exe)?\s+add\b/i, /(?<!\/System\/)Library\/LaunchAgents\/?(?!\s+does not)|~\/Library\/LaunchAgents/i, /systemd[\\/](system|user)/i, /\.config\/systemd/i, /\bcrontab\b/, /(^|[\\/~\s"'])\.(bashrc|zshrc|bash_profile|zprofile|profile)(?![\w.])/i, /AutoStartMini/i, /\\Microsoft\\Windows\\Start Menu/i, /HKEY_CURRENT_USER|HKCU\\/i, /New-ScheduledTask|Register-ScheduledTask/i)] },
    { id: 'defender-tamper', sev: 'critical', cat: 'persist', title: 'Tampers with antivirus',
      desc: 'Adds Windows Defender exclusions or disables real-time protection.',
      fp: 'None.', any: [S(/Add-MpPreference/i, /Set-MpPreference/i, /ExclusionPath/i, /DisableRealtimeMonitoring/i, /Windows Defender/i, /MsMpEng/i, /WinDefend/i)] },
    { id: 'uac-bypass', sev: 'critical', cat: 'persist', title: 'UAC bypass / elevation tricks',
      desc: 'References known UAC-bypass techniques (CMSTP .inf, fodhelper, ComputerDefaults, eventvwr) or "runas" elevation.',
      fp: 'None.', any: [S(/cmstp/i, /fodhelper/i, /ComputerDefaults/i, /eventvwr/i, /ms-settings\\shell\\open\\command/i, /\.xdmf/i, /-Verb\s+RunAs/i)] },
    { id: 'anti-vm', sev: 'medium', cat: 'persist', title: 'Anti-VM / anti-analysis checks',
      desc: 'Looks for virtual machines, sandboxes or analysis tools (VirtualBox, VMware, QEMU, Wireshark, debuggers) and behaves differently when found.',
      fp: 'Anti-cheat code (rare in mods).',
      any: [S(/^vmware$|vmtoolsd|VBoxService|VBoxTray|vboxguest|virtualbox|qemu|^kvm$|^xen$|hyperv|\bparallels\b|prl_tools|SharedIntApp|vmusrvc|vmsrvc|sandboxie|SbieDll|WDAGUtilityAccount/i, /wireshark|HTTPDebugger|tcpview|procmon|processhacker|x64dbg|ollydbg|ida64|fiddler|charles/i, /^tasklist(\.exe)?$/i, /-agentlib:jdwp/i, /OutputDebugString/), R('java/lang/management/RuntimeMXBean.getInputArguments')] },
    { id: 'hide-files', sev: 'medium', cat: 'persist', title: 'Hides files',
      desc: 'Sets the hidden attribute or writes into fake system folders.',
      fp: 'Rare.', any: [S(/attrib\s+\+[hs]/i, /dos:hidden/i, /NtProfileIndex|IManagementEngine|SecurityUpdates|microsoft-vm-core/i), R('java/nio/file/attribute/DosFileAttributeView.setHidden')] },
    { id: 'kill-process', sev: 'medium', cat: 'persist', title: 'Kills processes',
      desc: 'Terminates other programs (for example the browser or Discord so their databases unlock).',
      fp: 'Rare.', any: [S(/taskkill/i, /^pkill$|killall/i), R('java/lang/ProcessHandle.destroy', 'java/lang/ProcessHandle.destroyForcibly')] },

    // ===== recon =====
    { id: 'sys-recon', sev: 'low', cat: 'recon', title: 'Collects system information',
      desc: 'Reads user name, computer name, OS details or environment paths (APPDATA, LOCALAPPDATA, USERPROFILE). Harmless on its own; stealers combine it with exfiltration.',
      fp: 'Crash reporters, diagnostics.',
      any: [S(/^(COMPUTERNAME|USERNAME|USERPROFILE|LOCALAPPDATA|APPDATA|PROCESSOR_IDENTIFIER|USERDOMAIN)$/, /^user\.name$/), R('java/net/InetAddress.getLocalHost', 'java/net/NetworkInterface.getHardwareAddress')] },
    { id: 'env-access', sev: 'info', cat: 'recon', title: 'Reads environment variables',
      desc: 'Calls System.getenv. Normal for many programs; listed so you can see which variables are read.',
      fp: 'Very common.', any: [R('java/lang/System.getenv')] },
    { id: 'hwid', sev: 'low', cat: 'recon', title: 'Hardware ID fingerprinting',
      desc: 'Builds a hardware ID from WMIC/serial numbers/MAC addresses. Used by paid clients for licensing, and by RATs to track victims.',
      fp: 'Paid clients (license checks).', any: [S(/wmic\s+(csproduct|bios|diskdrive|baseboard|cpu)/i, /Win32_(ComputerSystemProduct|BIOS|BaseBoard|DiskDrive)/i, /MachineGuid/i, /SerialNumber/i), R('java/net/NetworkInterface.getHardwareAddress')] },
    { id: 'file-harvest', sev: 'medium', cat: 'recon', title: 'Searches user folders for files',
      desc: 'Walks Desktop/Documents/Downloads looking for files by keyword (seed phrases, passwords, backups).',
      fp: 'File-browser mods.',
      scope: 'class', all: [S(/^(?!.*:\/\/)(?!.*\.(png|json|txt|html?)$).*[\\/](Desktop|Documents|Downloads|OneDrive)([\\/]|$)/i, /^(Desktop|Documents|Downloads|OneDrive)$/), R('java/nio/file/Files.walk', 'java/nio/file/Files.walkFileTree', 'java/io/File.listFiles', 'java/nio/file/Files.newDirectoryStream')] },
    { id: 'zip-loot', sev: 'medium', cat: 'exfil', title: 'Zips files for upload',
      desc: 'Builds zip archives in memory or temp folders together with network code. Stealers zip their loot before sending it.',
      fp: 'Backup / world-export mods.', combo: [{ any: [C('java/util/zip/ZipOutputStream')] }, ['http-client', 'discord-webhook', 'telegram-bot', 'file-upload-hosts']] },

    // ===== surveillance =====
    { id: 'screenshot-desktop', sev: 'high', cat: 'surveil', title: 'Captures the desktop',
      desc: 'Uses java.awt.Robot.createScreenCapture to screenshot your whole screen (not Minecraft\'s own screenshot system).',
      fp: 'Streaming / overlay tools (rare).', any: [R('java/awt/Robot.createScreenCapture', 'java/awt/Robot.createMultiResolutionScreenCapture')] },
    { id: 'clipboard', sev: 'low', cat: 'surveil', title: 'Reads the system clipboard',
      desc: 'Reads clipboard contents. Clippers watch for crypto addresses and swap them for the attacker\'s.',
      fp: 'Chat/sign editing mods that support paste.', any: [R('java/awt/Toolkit.getSystemClipboard', 'java/awt/datatransfer/Clipboard.getContents', 'java/awt/datatransfer/Clipboard.getData')] },
    { id: 'clipper', sev: 'critical', cat: 'finance', title: 'Crypto clipboard hijacker',
      desc: 'Reads the clipboard and contains wallet-address patterns: the signature of a clipper that replaces your wallet address with the attacker\'s.',
      fp: 'None.', combo: ['clipboard', ['crypto-address-regex', 'crypto-wallets']] },
    { id: 'keylogger', sev: 'high', cat: 'surveil', title: 'Global keyboard hooks',
      desc: 'Hooks keyboard input outside the game (JNativeHook, SetWindowsHookEx, GetAsyncKeyState).',
      fp: 'Hotkey/overlay tools.', any: [C('com/github/kwhat/jnativehook/GlobalScreen', 'org/jnativehook/GlobalScreen'), S(/SetWindowsHookEx/i, /GetAsyncKeyState/i, /WH_KEYBOARD_LL/i)] },
    { id: 'webcam-mic', sev: 'critical', cat: 'surveil', title: 'Webcam / microphone capture',
      desc: 'Accesses the webcam (sarxos webcam-capture, OpenCV) or records audio outside of voice chat.',
      fp: 'Voice-chat mods use microphones legitimately.', any: [C('com/github/sarxos/webcam/Webcam', 'org/opencv/videoio/VideoCapture', 'org/bytedeco/javacv/FrameGrabber'), S(/webcam-capture/i)] },
    { id: 'remote-desktop', sev: 'high', cat: 'surveil', title: 'Remote control primitives',
      desc: 'Simulates mouse/keyboard input with java.awt.Robot, the core of a remote-desktop RAT.',
      fp: 'Automation tools.', all: [R('java/awt/Robot.mouseMove', 'java/awt/Robot.keyPress', 'java/awt/Robot.mousePress')] },

    // ===== crypto =====
    { id: 'crypto-wallets', sev: 'critical', cat: 'finance', title: 'Targets cryptocurrency wallets',
      desc: 'References desktop wallets (Exodus, Atomic, Electrum, Armory, Coinomi, Guarda...) or browser-extension wallets by extension ID (MetaMask, Phantom, Trust...).',
      fp: 'None known for Minecraft mods.',
      any: [S(/exodus(\.wallet)?/i, /atomic[\\/]Local Storage/i, /Electrum[\\/]wallets/i, /wallet\.dat/i, /Ethereum[\\/]keystore/i, /Armory/i, /Coinomi/i, /Guarda/i, /Zcash/i, /Jaxx/i, /Bytecoin/i, /nkbihfbeogaeaoehlefnkodbefgpgknn/, /bfnaelmomeimhlpmgjnjophhpkkoljpa/, /egjidjbpglichdcondbcbdnbeeppgdph/, /hnfanknocfeofbddgcijnmhnfnkdnaad/, /fhbohimaelbohpjbbldcngcnapndodjp/, /ibnejdfjmmkpcnlpebklmnkoeoihofec/, /aholpfdialjgjfhomihkjbmgjidlcdno/, /app\.asar/i, /seed phrase|mnemonic/i)] },
    { id: 'crypto-address-regex', sev: 'medium', cat: 'finance', title: 'Wallet-address patterns',
      desc: 'Contains regular expressions or literals for Bitcoin, Ethereum, Monero, Litecoin or Solana addresses.',
      fp: 'Rare.', any: [S(/\(bc1\|\[13\]\)/, /\^\(bc1/, /0x\[a-fA-F0-9\]\{40\}/, /\[48\]\[0-9AB\]/, /^(bc1|[13])[a-km-zA-HJ-NP-Z1-9]{25,39}$/, /^0x[a-fA-F0-9]{40}$/, /^4[0-9AB][1-9A-HJ-NP-Za-km-z]{93}$/)] },
    { id: 'miner', sev: 'critical', cat: 'finance', title: 'Cryptocurrency miner',
      desc: 'Contains mining-pool URLs or miner arguments (stratum, xmrig, --donate-level).',
      fp: 'None.', any: [S(/stratum\+(tcp|ssl):\/\//i, /xmrig/i, /--donate-level/i, /minexmr|nanopool|supportxmr|hashvault|moneroocean|2miners|f2pool/i, /randomx/i, /cryptonight/i)] },
    { id: 'injection-discord-exodus', sev: 'critical', cat: 'credential', title: 'Desktop app injection',
      desc: 'Patches Discord\'s desktop core or Exodus\' app.asar so the stealer keeps running inside those apps.',
      fp: 'None.', any: [S(/discord_desktop_core/i, /app\.asar/i, /module\.exports\s*=\s*require/i, /%WEBHOOK%|%WEBHOOK_URL%/i)] },

    // ===== obfuscation / packing =====
    { id: 'obf-names', sev: 'medium', cat: 'obf', title: 'Obfuscated class / member names',
      desc: 'Many classes or members use meaningless names (single letters, I/l mixes, unicode or Java keywords). Real mods are rarely obfuscated; malware nearly always is.',
      fp: 'Paid clients and some closed-source mods are obfuscated.', any: [X(ctx => ctx.obf.nameScore >= 0.45 ? [{ value: Math.round(ctx.obf.nameScore * 100) + '% of names look obfuscated (' + ctx.obf.examples.slice(0, 6).join(', ') + ')' }] : [])] },
    { id: 'obf-strings', sev: 'medium', cat: 'obf', title: 'Encrypted strings',
      desc: 'String constants are encrypted and decrypted at runtime. Unjar emulated the decryptors; recovered strings are marked "decrypted" everywhere in the report.',
      fp: 'Paid clients protect their strings too.', any: [X(ctx => { const real = ctx.decrypted.filter(d => /^emulated|\[\] string/.test(d.how || '')); return real.length >= 2 ? [{ value: real.length + ' string(s) recovered by the emulator, e.g. ' + real.slice(0, 3).map(d => JSON.stringify(d.value.slice(0, 60))).join(', ') }] : []; }), X(ctx => ctx.obf.decryptorCandidates.length >= 3 ? [{ value: ctx.obf.decryptorCandidates.length + ' call sites to suspected decryptor methods' }] : [])] },
    { id: 'obfuscator-signature', sev: 'medium', cat: 'obf', title: 'Known obfuscator fingerprint',
      desc: 'Matches the fingerprint of a commercial or free obfuscator.',
      fp: 'Legitimate paid software is also obfuscated.', any: [X(ctx => ctx.obf.obfuscators.map(o => ({ value: o })))] },
    { id: 'invokedynamic-heavy', sev: 'low', cat: 'obf', title: 'Invokedynamic call hiding',
      desc: 'Uses custom invokedynamic bootstrap methods to hide which methods are called. A common feature of obfuscators.',
      fp: 'None for normal javac output (lambdas and string concat are excluded).', any: [X(ctx => ctx.obf.customIndy ? [{ value: ctx.obf.customIndy + ' custom invokedynamic call sites' }] : [])] },
    { id: 'high-entropy-blobs', sev: 'medium', cat: 'obf', title: 'Encrypted / packed payload blobs',
      desc: 'Non-media resources with near-random content (entropy above 7.6 bits/byte). Often an encrypted second stage.',
      fp: 'Compressed assets (.ogg, .png and .zip are excluded).', any: [X(ctx => ctx.entries.filter(e => e.entropy > 7.6 && e.size > 4096 && !/\.(png|jpe?g|ogg|mp3|wav|zip|jar|gz|xz|bz2|7z|webp|ttf|otf|woff2?|nbt|mca|lzma|zst|br|bin\.gz|class|so|dll|dylib|jnilib)$/i.test(e.name)).slice(0, 20).map(e => ({ value: e.name + ' — ' + e.entropy.toFixed(2) + ' bits/byte, ' + e.size + ' bytes' })))] },
    { id: 'embedded-payload-b64', sev: 'critical', cat: 'obf', title: 'Embedded encoded executable / class',
      desc: 'A Base64 or hex string decodes to a class file, jar, PE executable or ELF binary.',
      fp: 'None.', any: [X(ctx => ctx.encodedPayloads.map(p => ({ value: p.kind + ' hidden in a ' + p.enc + ' string (' + p.len + ' bytes)', locs: p.locs })))] },
    { id: 'unicode-tricks', sev: 'medium', cat: 'obf', title: 'Invisible / direction-override characters',
      desc: 'Names or strings contain right-to-left overrides or zero-width characters that make code display differently from how it runs.',
      fp: 'Localisation strings (RTL languages).', any: [X(ctx => ctx.obf.unicodeTricks.slice(0, 10).map(v => ({ value: v })))] },
    { id: 'bad-classfiles', sev: 'medium', cat: 'integrity', title: 'Malformed or anti-decompiler class files',
      desc: 'Some class files fail to parse, have trailing garbage, invalid opcodes or bad constant pools. Usually an anti-analysis trick.',
      fp: 'Corrupted downloads.', any: [X(ctx => ctx.badClasses.slice(0, 15).map(b => ({ value: b })))] },
    { id: 'zip-anomalies', sev: 'medium', cat: 'integrity', title: 'Archive structure anomalies',
      desc: 'Duplicate entries, name mismatches between headers, prepended data or a damaged central directory. These tricks hide content from some scanners.',
      fp: 'Some build tools produce duplicate META-INF entries.', any: [X(ctx => ctx.zipAnomalies.slice(0, 15).map(a => ({ value: a })))] },
    { id: 'class-outside-pkg', sev: 'low', cat: 'integrity', title: 'Class files in unusual places',
      desc: 'Class files stored under assets/, META-INF/ or with wrong names, a trick to smuggle code past reviewers.',
      fp: 'Multi-release jars (META-INF/versions/) are excluded.', any: [X(ctx => ctx.entries.filter(e => e.type === 'class' && /^(assets|data|META-INF)\//.test(e.name) && !/^META-INF\/versions\//.test(e.name)).slice(0, 10).map(e => ({ value: e.name })))] },
    { id: 'nested-jars', sev: 'info', cat: 'integrity', title: 'Bundled (jar-in-jar) libraries',
      desc: 'Contains nested jars. Unjar scans each nested jar too; their findings are listed under "Nested archives".',
      fp: 'Normal for Fabric (JiJ) and Forge (jarjar).', any: [X(ctx => ctx.entries.filter(e => e.type === 'zip').slice(0, 30).map(e => ({ value: e.name + (e.declared ? '' : '  (not declared in metadata)') })))] },
    { id: 'undeclared-jars', sev: 'medium', cat: 'integrity', title: 'Nested jars not declared in mod metadata',
      desc: 'Jars inside the mod that fabric.mod.json / jarjar metadata does not list. The loader will not load them, so the mod\'s own code must, which is unusual.',
      fp: 'Shaded resources.', any: [X(ctx => ctx.meta.loader === 'fabric' || ctx.meta.loader === 'quilt' ? ctx.entries.filter(e => e.type === 'zip' && !e.declared).slice(0, 10).map(e => ({ value: e.name })) : [])] },
    { id: 'suspicious-names', sev: 'medium', cat: 'mod', title: 'Suspicious naming',
      desc: 'Packages, classes or strings named like malware components (stealer, grabber, rat, logger, injector, payload, webhook...).',
      fp: 'Anti-cheat or security mods may use these words.', any: [X(ctx => ctx.classNames.filter(n => /(^|[\/$._])(steal(er)?|grabber|ratclient|rat\/|token(grab|log)|logger\/(token|cookie)|dropper|keylog|cookie(s)?grab|passgrab|webhook(sender)?|exfil|tokenstealer|discordgrab)([\/$._A-Z]|$)/i.test(n)).slice(0, 10).map(n => ({ value: n.replace(/\//g, '.') })))] },
    { id: 'main-class', sev: 'low', cat: 'mod', title: 'Runnable outside the game (Main-Class)',
      desc: 'The jar declares a Main-Class, so double-clicking it runs code directly. SilentNet samples run both as a Fabric mod and on double-click.',
      fp: 'Installers (Fabric installer, OptiFine) and library jars.', any: [X(ctx => ctx.manifest['Main-Class'] && ctx.meta.loader ? [{ value: 'Main-Class: ' + ctx.manifest['Main-Class'] }] : [])] },
    { id: 'fake-loader-package', sev: 'high', cat: 'mod', title: 'Look-alike of the Fabric package',
      desc: 'Classes sit in "net.fabric". The real Fabric package is "net.fabricmc"; the shorter name exists only to look right at a glance. SilentNet hides here.',
      fp: 'Practically none.', any: [X(ctx => ctx.classNames.filter(n => n.startsWith('net/fabric/')).slice(0, 12).map(n => ({ value: n.replace(/\//g, '.'), locs: [{ cls: n }] })))] },
    { id: 'fake-loader-namespace', sev: 'high', cat: 'mod', title: 'Impersonates a loader or Minecraft package',
      desc: 'The jar ships its own classes inside namespaces that belong to Minecraft, Fabric, Forge or Java (net.minecraft, net.fabric, net.fabricmc, net.minecraftforge, java.*), or a look-alike such as "net.fabric".',
      fp: 'Some mods legitimately include net.fabricmc API modules (Fabric API itself).', any: [X(ctx => {
        const own = ctx.classNames;
        const out = [];
        const fake = own.filter(n => n.startsWith('net/fabric/') || n.startsWith('net/java/') || n.startsWith('java/') || n.startsWith('javax/') || n.startsWith('sun/'));
        if (fake.length && !own.some(n => n.startsWith('net/fabric/'))) out.push({ value: fake.length + ' class(es) such as ' + fake[0].replace(/\//g, '.') });
        if (!ctx.meta.isMinecraftItself && !ctx.meta.isLoaderItself) {
          const mc = own.filter(n => n.startsWith('net/minecraft/') && !/\/mixin|\$\$|accessor/i.test(n));
          if (mc.length && !own.some(n => /^net\/minecraft\/(client\/)?main\/Main$/.test(n))) out.push({ value: mc.length + ' class(es) placed inside net.minecraft (e.g. ' + mc[0].replace(/\//g, '.') + ')' });
        }
        return out;
      })] },
    { id: 'added-after-signing', sev: 'critical', cat: 'integrity', title: 'Code added to a signed jar',
      desc: 'The original author signed this jar, and the signature lists every file that was in it. These classes are not on that list, so someone put them in afterwards. This is how malware is hidden inside a copy of a real mod.',
      fp: 'A jar that was patched by hand and kept its old signature files.', any: [X(ctx => ctx.unsigned && ctx.unsigned.classes.length ? [{ value: ctx.unsigned.classes.length + ' class(es) missing from ' + ctx.unsigned.by + ', which lists ' + ctx.unsigned.covered + ' files' }, ...ctx.unsigned.classes.slice(0, 12).map(n => ({ value: n.replace(/\.class$/i, '').replace(/\//g, '.'), locs: [{ cls: n.replace(/\.class$/i, '') }] }))] : [])] },
    { id: 'spelled-strings', sev: 'high', cat: 'obf', title: 'Text assembled one character at a time',
      desc: 'Strings are built character by character from calculated numbers, so that searching the file for an address or a command finds nothing. No compiler or normal obfuscator used by mod authors writes code like this.',
      fp: 'Rare.', any: [X(ctx => { const d = ctx.decrypted.filter(x => /^spelled out/.test(x.how || '') && x.value.length > 5); return d.length >= 4 ? d.slice(0, 15).map(x => ({ value: x.value, locs: [{ cls: x.cls, m: String(x.m || '').split('(')[0] }], decrypted: true, how: x.how })) : []; })] },
    { id: 'entrypoint-network', sev: 'medium', cat: 'mod', title: 'Network activity in a mod entrypoint',
      desc: 'Code reachable from the mod\'s initializer or static initializers opens network connections immediately when the game starts.',
      fp: 'Update checkers.', any: [X(ctx => ctx.entrypointNetwork.slice(0, 8).map(v => ({ value: v })))] },
    { id: 'impersonation', sev: 'high', cat: 'mod', title: 'Possible impersonation of a popular mod',
      desc: 'The metadata claims to be a well-known mod, but this exact file is not a published release on Modrinth. Malware is often repacked into copies of popular mods.',
      fp: 'Dev builds, CurseForge-only releases or old versions.', any: [X(ctx => ctx.impersonation ? [{ value: ctx.impersonation }] : [])] },
    { id: 'mixin-sensitive', sev: 'low', cat: 'mod', title: 'Mixins into sensitive game classes',
      desc: 'Injects into the session, login, network connection or chat classes. Usually fine (most client mods touch these), but worth a look when other findings exist.',
      fp: 'Very common.', any: [X(ctx => ctx.mixinSensitive.slice(0, 10).map(v => ({ value: v })))] },
    { id: 'trojanized-mod', sev: 'critical', cat: 'mod', title: 'Trojanised copy of a real mod',
      desc: 'Code was hidden in this file (added after signing, placed in a look-alike loader package, or with its text spelled out in numbers), and that jar also starts programs, switches off certificate checks or reads your session. A real mod has no reason to do both.',
      fp: 'Practically none.', combo: [['added-after-signing', 'spelled-strings', 'fake-loader-package'], ['process-exec', 'trust-all-tls', 'mc-session-token', 'mc-session-reflect', 'etherhiding', 'remote-classload', 'shell-strings']] },
    { id: 'credential-exfil-chain', sev: 'critical', cat: 'exfil', title: 'Steals logins and sends them out',
      desc: 'Combines credential/token access with an exfiltration channel. This is the core behaviour of a stealer.',
      fp: 'Practically none.', combo: [['mc-session-token', 'mc-session-reflect', 'discord-token', 'browser-creds', 'launcher-accounts', 'crypto-wallets', 'app-creds'], ['discord-webhook', 'telegram-bot', 'other-webhooks', 'file-upload-hosts', 'raw-ip-url', 'etherhiding', 'tunnels-ddns', 'multipart-upload', 'http-client', 'http-url-open', 'raw-socket']] }
  ];

  // ---------- IOC extraction ----------
  const URL_RE = /\b((?:https?|wss?|ftp|tcp|stratum\+tcp):\/\/[^\s"'<>`{}|\\^]{3,300})/gi;
  const IPV4_RE = /\b((?:25[0-5]|2[0-4]\d|1?\d?\d)(?:\.(?:25[0-5]|2[0-4]\d|1?\d?\d)){3})(?::(\d{2,5}))?\b/g;
  const DOMAIN_RE = /\b((?:[a-z0-9](?:[a-z0-9-]{0,61}[a-z0-9])?\.)+(?:com|net|org|io|gg|dev|app|me|ru|cy|st|xyz|top|shop|online|site|fun|gay|pw|cc|tk|ml|ga|cf|gq|info|biz|co|us|uk|de|fr|nl|pl|cn|su|to|ly|sh|link|live|tech|space|store|club|pro|win|lol|cloud|host|world|one|vip|icu|cyou|sbs|rest|bar|monster|click|zip|mov|is|ws|ai|pages\.dev|workers\.dev|netlify\.app|vercel\.app|onrender\.com|herokuapp\.com|glitch\.me|repl\.co|replit\.dev))\b/gi;
  const DISCORD_WEBHOOK_RE = /https?:\/\/(?:(?:ptb|canary|www)\.)?discord(?:app)?\.com\/api(?:\/v\d+)?\/webhooks\/(\d{15,21})\/([A-Za-z0-9_-]{60,80})/g;
  const TELEGRAM_TOKEN_RE = /\b(\d{8,10}:[A-Za-z0-9_-]{35})\b/g;
  const SLACK_RE = /https:\/\/hooks\.slack\.com\/services\/T[A-Z0-9]+\/B[A-Z0-9]+\/[A-Za-z0-9]+/g;
  const GUILDED_RE = /https:\/\/media\.guilded\.gg\/webhooks\/[0-9a-f-]{36}\/[A-Za-z0-9_-]+/g;
  const BENIGN_DOMAINS = /(^|\.)(minecraft\.net|mojang\.com|minecraftservices\.com|fabricmc\.net|quiltmc\.org|minecraftforge\.net|neoforged\.net|modrinth\.com|curseforge\.com|github\.com|githubusercontent\.com|githubassets\.com|gitlab\.com|apache\.org|w3\.org|oracle\.com|java\.com|openjdk\.org|google\.com|googleapis\.com|gstatic\.com|youtube\.com|twitter\.com|x\.com|patreon\.com|ko-fi\.com|paypal\.com|jitpack\.io|maven\.org|sonatype\.org|spongepowered\.org|xmlpull\.org|json\.org|slf4j\.org|logging\.apache|mozilla\.org|wikipedia\.org|discord\.gg|discord\.com|crowdin\.com|shedaniel\.me|terraformersmc\.com|lwjgl\.org|creativecommons\.org|gnu\.org|opensource\.org|schema\.org|example\.com|localhost|xmlsoap\.org|purl\.org|adobe\.com|microsoft\.com|live\.com|xboxlive\.com|azure\.com|amazonaws\.com|cloudflare\.com|jetbrains\.com|kotlinlang\.org|eclipse\.org|sun\.com|ietf\.org|unicode\.org|iana\.org|feedthebeast\.com|ftb\.team|blamejared\.com|architectury\.dev|mcmod\.cn|planetminecraft\.com|minecraft\.wiki|fandom\.com)$/i;
  const FILE_EXT_TLD = /\.(png|jpg|json|class|java|txt|toml|properties|xml|yml|yaml|cfg|mcmeta|ogg|nbt|zip|jar|js|html|css|md|lang|ttf|exe|dll|so|log|bat|vbs|ps1|sh|py|kt)$/i;

  function extractIOCs(strings) {
    const urls = new Map(), ips = new Map(), domains = new Map(), webhooks = [], telegram = [], emails = new Map(), wallets = new Map();
    const addLoc = (map, key, s, extra) => { if (!map.has(key)) map.set(key, Object.assign({ value: key, locs: [], decrypted: false }, extra || {})); const e = map.get(key); for (const l of s.locs) if (e.locs.length < 8) e.locs.push(l); if (s.decrypted) e.decrypted = true; };
    const seenHook = new Set();
    for (const s of strings) {
      const v = s.value;
      if (v.length > 20000) continue;
      let m;
      URL_RE.lastIndex = 0;
      while ((m = URL_RE.exec(v))) { const u = m[1].replace(/[),.;]+$/, ''); addLoc(urls, u, s); }
      IPV4_RE.lastIndex = 0;
      while ((m = IPV4_RE.exec(v))) {
        const ip = m[1]; if (/^(0\.|127\.|255\.|1\.0\.0\.|0\.0\.0\.0)/.test(ip) && ip !== '1.1.1.1') continue;
        if (/^\d+\.\d+\.\d+\.\d+$/.test(v) || /:\/\//.test(v) || m[2] || /[a-z]/i.test(v.slice(Math.max(0, m.index - 1), m.index))) {
          const parts = ip.split('.').map(Number); if (parts[0] === 0 || (parts.every(p => p < 10) && !/:\/\//.test(v))) continue; // version numbers like 1.2.3.4
          addLoc(ips, ip + (m[2] ? ':' + m[2] : ''), s, { private: /^(10\.|192\.168\.|172\.(1[6-9]|2\d|3[01])\.)/.test(ip) });
        }
      }
      DOMAIN_RE.lastIndex = 0;
      while ((m = DOMAIN_RE.exec(v))) {
        const d = m[1].toLowerCase();
        if (FILE_EXT_TLD.test(d) || /^[a-z]+\.(io|me|co|is|to)$/.test(d) && !/:\/\//.test(v) && v.length > d.length + 8 && /^[a-z]/.test(v) && !/\./.test(v.replace(d, ''))) { /* likely package fragment */ }
        if (/^(java|javax|net|com|org|io|dev|me|sun|jdk)\.[a-z]/.test(d) && !/:\/\//.test(v) && /^[\w.$]+$/.test(v)) continue; // package names
        if (FILE_EXT_TLD.test(d)) continue;
        addLoc(domains, d, s, { benign: BENIGN_DOMAINS.test(d) });
      }
      DISCORD_WEBHOOK_RE.lastIndex = 0;
      while ((m = DISCORD_WEBHOOK_RE.exec(v))) { if (seenHook.has(m[0])) continue; seenHook.add(m[0]); webhooks.push({ type: 'discord', url: m[0], id: m[1], token: m[2], locs: s.locs.slice(0, 5), decrypted: s.decrypted, assembled: s.how === 'assembled' }); }
      if (/discord(app)?\.com\/api(\/v\d+)?\/webhooks\/?$/i.test(v) && !seenHook.has(v)) { seenHook.add(v); webhooks.push({ type: 'discord-partial', url: v, locs: s.locs.slice(0, 5), decrypted: s.decrypted, note: 'Webhook base URL; the ID/token are appended at runtime (look for nearby strings or concatenations).' }); }
      SLACK_RE.lastIndex = 0; while ((m = SLACK_RE.exec(v))) webhooks.push({ type: 'slack', url: m[0], locs: s.locs.slice(0, 5), decrypted: s.decrypted });
      GUILDED_RE.lastIndex = 0; while ((m = GUILDED_RE.exec(v))) webhooks.push({ type: 'guilded', url: m[0], locs: s.locs.slice(0, 5), decrypted: s.decrypted });
      TELEGRAM_TOKEN_RE.lastIndex = 0; while ((m = TELEGRAM_TOKEN_RE.exec(v))) telegram.push({ type: 'telegram', token: m[1], url: 'https://api.telegram.org/bot' + m[1] + '/', locs: s.locs.slice(0, 5), decrypted: s.decrypted });
      const em = v.match(/\b[A-Za-z0-9._%+-]{2,40}@[A-Za-z0-9.-]+\.[A-Za-z]{2,10}\b/); if (em && !/@(Override|Deprecated|Nullable|NotNull|Inject|Mixin|Redirect|At)\b/.test(v)) addLoc(emails, em[0], s);
      const w = v.match(/^(bc1[a-z0-9]{25,60}|[13][a-km-zA-HJ-NP-Z1-9]{25,34}|0x[a-fA-F0-9]{40}|4[0-9AB][1-9A-HJ-NP-Za-km-z]{93}|T[1-9A-HJ-NP-Za-km-z]{33})$/); if (w) addLoc(wallets, w[0], s);
    }
    // partial webhooks get completed when a nearby string looks like "<id>/<token>"
    for (const s of strings) { const m = /^\/?(\d{17,20})\/([A-Za-z0-9_-]{60,80})$/.exec(s.value); if (m) webhooks.push({ type: 'discord', url: 'https://discord.com/api/webhooks/' + m[1] + '/' + m[2], id: m[1], token: m[2], locs: s.locs.slice(0, 5), decrypted: s.decrypted, assembled: true }); }
    const arr = m => Array.from(m.values());
    const hasFull = webhooks.some(w => w.type === 'discord');
    const seenT = new Set();
    const hooks = webhooks.filter(w => !(hasFull && w.type === 'discord-partial')).concat(telegram.filter(t => !seenT.has(t.token) && seenT.add(t.token)));
    const seenU = new Set();
    return { urls: arr(urls), ips: arr(ips), domains: arr(domains), webhooks: hooks.filter(w => !seenU.has(w.url) && seenU.add(w.url)), emails: arr(emails), wallets: arr(wallets) };
  }

  // ---------- evaluation ----------
  const FIRST_PARTY = { id: 'token-first-party', sev: 'high', cat: 'credential', title: 'Sends your session token to Minecraft\'s own services',
    desc: 'Every class that reads the token only contains addresses on Mojang or Microsoft servers. Skin changers and account screens work this way. A hidden second address is still possible, so check the code if you do not know the mod.',
    fp: 'Skin uploaders, profile editors and account screens.' };
  const MOJANG_HOST = /^https:\/\/([\w-]+\.)*(minecraftservices\.com|mojang\.com|minecraft\.net)(?=[\/:?#]|$)/i;
  /* True only when the token is read directly (no reflection), the only channel is plain HTTP, and each class
   * reading it has at least one URL, all of them Mojang's, and no decrypted strings. */
  function firstPartyTokenUse(ctx, res, ruleCls) {
    const other = ['mc-session-reflect', 'discord-token', 'browser-creds', 'launcher-accounts', 'crypto-wallets', 'app-creds',
      'discord-webhook', 'telegram-bot', 'other-webhooks', 'file-upload-hosts', 'raw-ip-url', 'etherhiding', 'tunnels-ddns', 'raw-socket'];
    if (other.some(id => res.has(id)) || ctx.decrypted && ctx.decrypted.length) return false;
    const readers = ruleCls.get('mc-session-token'); if (!readers || !readers.size) return false;
    const seen = new Set();
    for (const s of ctx.strings) {
      const here = s.locs.filter(l => readers.has(l.cls)); if (!here.length) continue;
      if (s.decrypted) return false;
      if (!/:\/\//.test(s.value)) continue;
      if (!MOJANG_HOST.test(s.value)) return false;
      here.forEach(l => seen.add(l.cls));
    }
    return seen.size === readers.size;
  }

  function evaluate(ctx) {
    // ctx: { strings: [{value, locs, decrypted}], refs: Map, fields: Map, classRefs: Map, entries, manifest, meta, obf, decrypted, ... }
    const res = new Map();
    const strMatch = (re, limit, cls) => {
      const out = [];
      for (const s of ctx.strings) {
        if (s.value.length > 5000) continue;
        if (re.test(s.value)) {
          if (cls) for (const l of s.locs) if (l.cls) cls.add(cls.key ? cls.key(l) : l.cls);
          if (out.length < (limit || 12)) out.push({ value: s.value, locs: s.locs.slice(0, 4), decrypted: s.decrypted, how: s.how });
          else if (!cls) break;
        }
      }
      return out;
    };
    ctx.strMatch = strMatch;
    ctx.refHas = p => ctx.refs.has(p);
    const refMatch = (map, pats, cls) => {
      const out = [];
      const push = (k, locs) => { if (cls) for (const l of locs) if (l.cls) cls.add(cls.key ? cls.key(l) : l.cls); out.push({ value: k.replace(/\//g, '.'), locs: locs.slice(0, 4), ref: true, all: locs }); };
      for (const p of pats) {
        if (p.endsWith('*')) { const pre = p.slice(0, -1); for (const [k, locs] of map) if (k.startsWith(pre)) push(k, locs); }
        else if (p.startsWith('*.')) { const suf = p.slice(1); for (const [k, locs] of map) if (k.endsWith(suf)) push(k, locs); }
        else if (map.has(p)) push(p, map.get(p));
      }
      return out;
    };
    const runMatcher = (mt, cls) => {
      switch (mt.t) {
        case 's': { const out = []; for (const re of mt.res) { out.push(...strMatch(re, 6, cls)); if (out.length > 12 && !cls) break; } return dedupe(out); }
        case 'r': return refMatch(ctx.refs, mt.pats, cls);
        case 'f': return refMatch(ctx.fields, mt.pats, cls);
        case 'c': return refMatch(ctx.classRefs, mt.pats, cls);
        case 'e': return ctx.entries.filter(e => mt.res.some(re => re.test(e.name))).slice(0, 10).map(e => ({ value: e.name }));
        case 'x': try { const o = mt.fn(ctx) || []; if (cls) for (const e of o) for (const l of e.locs || []) if (l.cls) cls.add(cls.key ? cls.key(l) : l.cls); return o; } catch (e) { return []; }
      }
      return [];
    };
    const ruleCls = new Map(); let firstParty = false;
    const inter = sets => { if (!sets.length) return new Set(); let a = new Set(sets[0]); for (const s of sets.slice(1)) a = new Set([...a].filter(x => s.has(x))); return a; };
    const keepIn = (ev, cs) => ev.filter(e => !e.locs && !e.all || (e.all || e.locs || []).some(l => cs.has(l.cls))).map(e => e.all ? Object.assign({}, e, { locs: e.all.filter(l => cs.has(l.cls)).slice(0, 4) }) : e);
    const sameClassNote = cs => ({ value: 'together in ' + [...cs].slice(0, 3).map(c => c.replace(/\//g, '.')).join(', ') + (cs.size > 3 ? ' (+' + (cs.size - 3) + ' more)' : ''), locs: [...cs].slice(0, 4).map(c => ({ cls: c })) });
    for (const rule of RULES) {
      if (rule.combo) continue;
      let ev = []; const cls = new Set();
      if (rule.any) for (const mt of rule.any) ev.push(...runMatcher(mt, cls));
      if (rule.all) {
        const keyFn = rule.scope === 'method' ? (l => l.cls + '#' + l.m) : null;
        const sets = rule.all.map(() => { const st = new Set(); if (keyFn) st.key = keyFn; return st; });
        const parts = rule.all.map((mt, i) => runMatcher(mt, sets[i]));
        if (!parts.every(p => p.length)) ev = [];
        else if (rule.scope) {
          const csK = inter(sets);
          const cs = keyFn ? new Set([...csK].map(k => k.split('#')[0])) : csK;
          const keep = keyFn ? (ev => ev.filter(e => !e.locs && !e.all || (e.all || e.locs || []).some(l => csK.has(keyFn(l)))).map(e => e.all ? Object.assign({}, e, { locs: e.all.filter(l => csK.has(keyFn(l))).slice(0, 4) }) : e)) : (ev => keepIn(ev, cs));
          if (!cs.size) ev = []; else { ev = keep(parts.flat()); ev.unshift(keyFn ? { value: 'together in ' + [...csK].slice(0, 3).map(k => k.replace(/\//g, '.').replace('#', '.') + '()').join(', '), locs: [...csK].slice(0, 4).map(k => ({ cls: k.split('#')[0], m: k.split('#')[1] })) } : sameClassNote(cs)); cls.clear(); cs.forEach(c => cls.add(c)); }
        } else { ev = parts.flat(); sets.forEach(s => s.forEach(c => cls.add(c))); }
      }
      if (ev.length) { res.set(rule.id, dedupe(ev).slice(0, 25).map(e => { const o = Object.assign({}, e); delete o.all; return o; })); ruleCls.set(rule.id, cls); }
    }
    for (const rule of RULES) {
      if (!rule.combo) continue;
      const groups = rule.combo.map(g => typeof g === 'string' ? [g] : g);
      let ok = true; const ev = []; const sets = [];
      for (const g of groups) {
        if (Array.isArray(g)) {
          const hit = g.filter(id => res.has(id)); if (!hit.length) { ok = false; break; }
          const cs = new Set(); hit.forEach(id => (ruleCls.get(id) || []).forEach(c => cs.add(c))); sets.push(cs);
          ev.push({ value: 'matched: ' + hit.map(id => RULES.find(r => r.id === id).title).join(' + '), combo: hit });
        } else if (g.any) {
          const cs = new Set(); const e = g.any.flatMap(mt => runMatcher(mt, cs)); if (!e.length) { ok = false; break; } sets.push(cs);
          ev.push(...e.slice(0, 3).map(x => { const o = Object.assign({}, x); delete o.all; return o; }));
        }
      }
      if (ok && rule.scope === 'class') { const cs = inter(sets); if (!cs.size) ok = false; else { ev.unshift(sameClassNote(cs)); ruleCls.set(rule.id, cs); } }
      if (ok) res.set(rule.id, ev);
    }
    // The generic credential/exfil chain should not fire on "session object + http client" alone.
    if (res.has('credential-exfil-chain')) {
      const strongCred = ['mc-session-token', 'mc-session-reflect', 'discord-token', 'browser-creds', 'crypto-wallets', 'app-creds', 'launcher-accounts'].some(id => res.has(id));
      if (!strongCred) res.delete('credential-exfil-chain');
      else if (firstPartyTokenUse(ctx, res, ruleCls)) firstParty = true;
    }
    // A lone "cmd.exe" constant (commons-io has one) is a lead; with arguments or a second tool it is a command line.
    const shell = res.get('shell-strings'), loneShell = shell && shell.every(e => /^cmd\.exe$/i.test(e.value));
    const findings = [];
    for (const [id, ev] of res) {
      let r = RULES.find(x => x.id === id);
      if (id === 'credential-exfil-chain' && firstParty) r = FIRST_PARTY;
      if (id === 'shell-strings' && loneShell) r = Object.assign({}, r, { sev: 'high', title: 'Refers to the Windows command prompt', desc: 'Contains the name cmd.exe on its own, without a command line.' });
      findings.push({ id: r.id, sev: r.sev, cat: r.cat, catName: CATS[r.cat], title: r.title, desc: r.desc, fp: r.fp, evidence: ev, decrypted: ev.some(e => e.decrypted) });
    }
    const order = { critical: 0, high: 1, medium: 2, low: 3, info: 4 };
    findings.sort((a, b) => order[a.sev] - order[b.sev] || a.title.localeCompare(b.title));
    return findings;
  }
  function dedupe(ev) { const seen = new Set(); return ev.filter(e => { const k = e.value; if (seen.has(k)) return false; seen.add(k); return true; }); }

  /* Trust earned by an exact Modrinth match. Accounts do get hijacked, so the full discount needs an
   * established project and a release old enough to have been noticed, and hard evidence cancels it. */
  const TRUST_DOWNLOADS = 100000, TRUST_AGE_H = 72;
  function trustOf(m, findings, families, webhooks, now) {
    if (!m || !m.found) return null;
    if (findings.some(f => f.sev === 'critical') || families.some(f => !f.partial || f.score * 2 >= f.threshold) || webhooks) return { level: 'none', why: 'critical evidence was found' };
    const ageH = ((now || Date.now()) - Date.parse(m.published)) / 36e5;
    const listed = m.status === 'approved' || m.status === 'archived';
    if (listed && m.downloads >= TRUST_DOWNLOADS && ageH >= TRUST_AGE_H) return { level: 'full', high: 0.5, rest: 0.35 };
    return { level: 'partial', high: 1, rest: 0.75, why: !listed ? 'the project is not publicly listed' : !(ageH >= TRUST_AGE_H) ? 'the release is less than three days old' : 'the project has few downloads' };
  }

  /* ---------- scoring ----------
   * Each finding adds points: its severity, times how sure we are it is the mod's own doing.
   *  - Seen running in the sandbox from startup: counts fully, and more.
   *  - Only inside a well-known library the jar bundles (Netty, JNA, OSHI...): counts a quarter.
   *  - Trust from an exact Modrinth match lowers everything but critical findings.
   * Points per category have diminishing returns so twenty weak hints never equal one proof.
   * The verdict needs proof for "malicious": a known family, a decisive finding, or something
   * the sandbox watched happen. The score then sits inside the verdict's band by strength,
   * so two malicious files no longer both read "85". */
  const LIB_PREFIXES = ['com/sun/jna/', 'oshi/', 'io/netty/', 'org/apache/', 'com/google/', 'org/slf4j/', 'org/bouncycastle/', 'kotlin/', 'kotlinx/', 'okhttp3/', 'okio/', 'org/jetbrains/', 'com/fasterxml/', 'org/yaml/', 'org/json/', 'it/unimi/', 'org/lwjgl/', 'org/joml/', 'net/fabricmc/loader/', 'net/fabricmc/fabric/', 'net/fabricmc/api/', 'org/spongepowered/', 'com/llamalad7/', 'org/objectweb/asm/', 'com/mojang/', 'com/ibm/icu/', 'net/jpountz/', 'com/github/benmanes/', 'org/xerial/', 'org/sqlite/', 'com/zaxxer/', 'org/mariadb/', 'com/mysql/', 'org/postgresql/', 'org/h2/', 'com/microsoft/aad/', 'com/nimbusds/', 'org/tukaani/', 'com/github/luben/', 'org/brotli/', 'net/kyori/', 'org/checkerframework/', 'jakarta/', 'javax/annotation/', 'org/eclipse/', 'com/squareup/', 'dev/architectury/', 'me/shedaniel/', 'com/terraformersmc/', 'joptsimple/', 'com/jcraft/', 'com/electronwill/', 'org/tomlj/', 'com/moandjiezana/', 'io/github/classgraph/', 'org/reflections/', 'javassist/', 'net/bytebuddy/', 'org/javassist/', 'org/lz4/', 'com/ibm/', 'org/codehaus/', 'org/mozilla/', 'org/graalvm/', 'com/oracle/', 'org/openjdk/', 'org/antlr/', 'gnu/trove/', 'org/joda/', 'org/hamcrest/', 'org/junit/', 'net/java/games/', 'paulscode/', 'com/typesafe/', 'org/msgpack/', 'com/esotericsoftware/', 'org/luaj/', 'party/iroiro/', 'io/sentry/', 'com/github/oshi/', 'club/minnced/discord/rpc/', 'de/jcm/discordgamesdk/', 'com/jagrosh/discordipc/'];
  const libOf = c => { if (!c) return null; for (const p of LIB_PREFIXES) if (c.startsWith(p)) return p; return null; };
  /** Share of a finding's evidence that sits inside bundled well-known libraries. A prefix only counts
   *  when the jar really carries that library (enough classes), so a lone com/google/Evil does not hide. */
  function libraryShare(f, libCount) {
    if (f.cat === 'family' || f.cat === 'integrity') return 0;
    let inLib = 0, total = 0; const names = new Set();
    for (const e of f.evidence || []) for (const l of e.locs || []) if (l.cls) { total++; const p = libOf(l.cls); if (p && (libCount[p] || 0) >= 12) { inLib++; names.add(p.replace(/\/$/, '').replace(/\//g, '.')); } }
    return total ? { share: inLib / total, names: [...names] } : 0;
  }
  const DECISIVE = ['credential-exfil-chain', 'remote-classload', 'discord-token', 'browser-creds', 'crypto-wallets', 'clipper', 'miner', 'etherhiding', 'trojanized-mod', 'defender-tamper', 'autorun', 'embedded-payload-b64', 'injection-discord-exodus', 'jar-infection', 'run-exfil', 'run-steal', 'run-session-send', 'run-persist', 'run-load-remote', 'run-exec-bad', 'run-handoff'];

  /** Turns what the sandbox saw into findings. Only things that happened from startup, or that
   *  produced a concrete stolen-data target, count; the rest stays in the behaviour timeline. */
  function behaviourFindings(b) {
    if (!b || !b.events) return [];
    const out = new Map();
    const CAT = { exfil: 'exfil', steal: 'credential', session: 'credential', exec: 'exec', load: 'exec', persist: 'persist', drop: 'exec', network: 'network', download: 'exec', surveil: 'surveil', finance: 'finance', recon: 'recon', native: 'exec', evasion: 'persist', file: 'recon', reflect: 'obf', thread: 'mod' };
    for (const e of b.events) {
      const startup = e.when !== 'not reached from startup', concrete = e.detail && !/^\?$|^(GET|POST|PUT) \?/.test(e.detail);
      if (e.sev === 'info' || e.sev === 'low') continue;
      if (!startup && !(e.sev === 'critical' && concrete)) continue;
      const lazy = e.when === 'when one of its classes is first used';
      if (e.kind === 'network' && !concrete) continue;
      let id = 'run-' + e.kind;
      if (e.kind === 'exfil' && /Minecraft login/.test(e.title) && !/webhook|Telegram/i.test(e.title)) id = 'run-session-send';
      if (e.kind === 'load' && /internet/.test(e.title)) id = 'run-load-remote';
      if (e.kind === 'exec' && /dangerous/.test(e.title)) id = 'run-exec-bad';
      if (e.kind === 'exec' && /hands it your Minecraft login/.test(e.title)) id = 'run-handoff';
      let sev = e.sev;
      if (!startup) sev = 'high';                                    // real values, but nothing showed it runs on its own
      else if (lazy && sev !== 'critical') sev = sev === 'high' ? 'medium' : 'low';
      if (e.kind === 'session' && sev === 'critical') sev = 'high';   // reading the token alone is what many legit account mods do
      const key = id + '|' + e.title;
      let f = out.get(key);
      if (!f) {
        f = { id, run: true, sev, cat: CAT[e.kind] || 'mod', catName: CATS[CAT[e.kind] || 'mod'], title: (startup ? 'Seen running: ' : 'Sandbox found code that ') + (startup ? e.title.charAt(0).toLowerCase() + e.title.slice(1) : e.title.charAt(0).toLowerCase() + e.title.slice(1)),
          desc: startup ? 'Unjar started the mod in its sandbox (a pretend computer, nothing real is touched) and watched this happen ' + e.when + '.' : 'The sandbox ran this method directly. Nothing at startup was seen calling it, so it may wait for a command or a condition the sandbox could not meet.',
          fp: 'The sandbox guesses at values it cannot know, so a branch may run that would not run for real. Read the code at the location shown.', evidence: [] };
        out.set(key, f);
      }
      if (f.evidence.length < 8) f.evidence.push({ value: e.detail || e.title, locs: e.at ? [{ cls: e.at.cls, m: e.at.m }] : [], how: 'sandbox' });
    }
    return Array.from(out.values());
  }

  function score(findings, families, trust, extra) {
    const base = rawScore(findings, families, null, extra);
    if (!trust || trust.level === 'none') return Object.assign(base, trust ? { trust } : {});
    const out = rawScore(findings, families, trust, extra);
    out.base = base.score; out.trust = trust;
    out.parts.push({ label: 'Verified Modrinth release', points: out.score - base.score });
    return out;
  }
  function rawScore(findings, families, trust, extra) {
    extra = extra || {};
    const libCount = {};
    for (const c of extra.classNames || []) { const p = libOf(c); if (p) libCount[p] = (libCount[p] || 0) + 1; }
    let sum = 0;
    const perCat = {}, weights = [];
    const ordered = findings.slice().sort((a, b) => SEV[b.sev] - SEV[a.sev]);
    for (const f of ordered) {
      let w = SEV[f.sev];
      const lib = libraryShare(f, libCount);
      if (lib && lib.share > 0) { w *= 1 - 0.75 * lib.share; f.library = lib.share >= 0.99 ? lib.names : null; }
      if (f.run) w *= 1.25;
      if (f.cat === 'family') w *= 4; // a signature match is the strongest evidence there is
      perCat[f.cat] = (perCat[f.cat] || 0) + 1;
      w = w / Math.sqrt(perCat[f.cat]);
      if (trust && f.sev !== 'critical') w *= f.sev === 'high' ? trust.high : trust.rest;
      weights.push({ f, w }); sum += w;
    }
    const fam = families.filter(f => !f.partial), sureFam = fam.some(f => f.confidence === 'confirmed' || f.confidence === 'high');
    const crit = findings.filter(f => f.sev === 'critical' && !f.library);
    const decisive = crit.filter(c => DECISIVE.includes(c.id));
    const risk = 100 * (1 - Math.exp(-sum / 55));
    let verdict;
    if (fam.length || decisive.length) verdict = 'malicious';
    else if (risk >= 45 || crit.length) verdict = 'suspicious';
    else if (risk >= 22) verdict = 'review';
    else verdict = 'clean';
    // place the score inside its verdict's band by strength of evidence
    const strength = 1 - Math.exp(-(sum + (fam.length ? (sureFam ? 160 : 90) : 0) + decisive.length * 25) / 140);
    let s;
    if (verdict === 'malicious') s = 80 + 20 * strength;
    else if (verdict === 'suspicious') s = Math.min(79, Math.max(45, risk, crit.length ? 50 + 6 * crit.length : 0));
    else s = risk;
    s = Math.round(Math.min(s, 100));
    // what made the score: each category's share, in points
    const byCat = new Map();
    for (const { f, w } of weights) { const k = f.cat; const e = byCat.get(k) || { label: CATS[k] || k, w: 0, n: 0, run: 0 }; e.w += w; e.n++; if (f.run) e.run++; byCat.set(k, e); }
    const totalW = sum || 1, parts = [];
    for (const e of [...byCat.values()].sort((a, b) => b.w - a.w)) parts.push({ label: e.label, points: Math.round(s * e.w / totalW), findings: e.n, seen: e.run });
    if (fam.length && !parts.some(p => p.label === CATS.family)) parts.unshift({ label: CATS.family, points: s, findings: fam.length });
    // how sure we are of the number
    const b = extra.behaviour, ranStartup = b && b.entries && b.entries.some(e => e.status === 'ok');
    const seen = findings.some(f => f.run && f.sev !== 'medium');
    const obf = extra.obf || {}, heavyObf = (obf.nameScore || 0) > 0.5 || (obf.obfuscators || []).length > 0;
    let confidence = 'medium', why = 'Based on what the code contains.';
    if (sureFam) { confidence = 'high'; why = 'Matches a known malware family.'; }
    else if (seen) { confidence = 'high'; why = 'The sandbox watched the risky behaviour happen.'; }
    else if (verdict === 'clean' && !heavyObf && ranStartup) { confidence = 'high'; why = 'Readable code, and its startup ran cleanly in the sandbox.'; }
    else if (heavyObf && (obf.decryptorCandidates || []).length) { confidence = 'low'; why = 'The code is obfuscated and some of it could not be decoded.'; }
    else if (heavyObf) { confidence = 'medium'; why = 'The code is obfuscated; the decoded parts were checked.'; }
    return { score: s, verdict, parts, confidence, confidenceWhy: why, risk: Math.round(risk) };
  }

  root.URules = { RULES, CATS, SEV, evaluate, score, trustOf, extractIOCs, behaviourFindings, libOf };
})(typeof self !== 'undefined' ? self : this);
