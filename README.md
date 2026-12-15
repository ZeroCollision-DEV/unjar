# Unjar

Static analyzer for Minecraft mods. Unjar decompiles a `.jar`, decrypts obfuscated strings, undoes common obfuscation, extracts webhooks and network indicators, and checks the code against behaviour rules and known malware families. It covers every release from **1.21 to 26.3** and runs entirely in the browser, so files are never uploaded.

## Features

- **Decompiler.** Rebuilds bytecode into Java: loops, for-each, switch (including on strings), try/catch/finally, try-with-resources, ternaries, lambdas, records, enums, nested and anonymous classes. Each class also has bytecode, constant-pool and hex views.
- **Deobfuscator.** Cleans obfuscated classes before decompiling them (see below). In the code viewer you can switch it off to compare with the original.
- **String decryption.** A sandboxed bytecode emulator runs decryptor methods and `<clinit>` string tables, which covers XOR, Base64, AES, DES, char/byte arrays and stack-trace keys.
- **Sandbox run.** Starts the mod the way the game would (static setup, loader entry points, plugin `onEnable`, `main`, Java agents, then the callbacks and threads they start) inside Unjar's own bytecode interpreter, against a pretend computer. Files, connections, programs, the clipboard and class loaders are stand-ins that only record the request, so nothing real happens. The report shows a timeline of what the mod tried, such as reading Discord tokens or posting the Minecraft login to a webhook.
- **Scoring you can read.** Each score comes with the categories that made it up and a confidence level. Things the sandbox watched happen count more; findings that sit only inside well-known bundled libraries count less.
- **Downloads.** One click gives the deobfuscated source as a Gradle project for the mod's loader, with resources, the report, recovered strings and the renaming table. Plain decompiled source, a cleaned `.jar` for other tools, the strings and a Tiny v2 file are also available on their own.
- **Webhook detector.** Finds Discord, Slack, Guilded and Telegram endpoints, including ones assembled at runtime. Each can be copied, checked for liveness, or (Discord) deleted after a confirmation step.
- **Malware families.** SilentNet, WeedHack/Majanito, PussyRAT/MaksStealer, the Stargazers loader and fractureiser. Each match has a confidence level and links to the research.
- **86 behaviour rules.** Combination rules require the evidence to be in the same class or method.
- **Trojanised copies of real mods.** If a jar was signed by its author, Unjar compares the signed file list with what is in the jar and reports classes that were added later.
- **Mappings.** Intermediary names are mapped to Yarn automatically from a built-in dictionary. You can also download exact Yarn builds, or load Tiny v1/v2, ProGuard, TSRG/TSRG2, SRG or CSRG files.
- **Metadata and compatibility.** Reads Fabric, Quilt, Forge, NeoForge, Bukkit/Paper, Velocity and BungeeCord metadata, and builds a compatibility matrix for 1.21 → 26.3 that accounts for Java 21/25 and obfuscated/unobfuscated releases.
- **Other report views:** mixin map, capability matrix, entropy barcode, package treemap, nested-jar recursion, jar diff, and Modrinth hash verification.
- **Reports and tools:** JSON, Markdown and IOC reports, a command palette (`Ctrl K`), scan history (IndexedDB), custom regex rules, and light and dark themes.

## Deobfuscation

| Technique | What Unjar does | Seen in |
| --- | --- | --- |
| Encrypted strings and string tables | Runs the decryptor in the emulator and puts the text back | Zelix KlassMaster, Allatori, Skidfuscator, qProtect, Branchlock, Grunt |
| Text spelled out one character at a time | Joins `StringBuilder` and `char[]` sequences of calculated characters back into the string | SilentNet |
| `invokedynamic` call hiding | Resolves each call site to the method or field it really uses | Zelix KlassMaster, qProtect |
| Control-flow flattening | Follows the dispatcher and restores the original order | Grunt, qProtect |
| Opaque predicates, jumps through exceptions | Removes branches that can never be taken and turns exception jumps into plain ones | Skidfuscator, Zelix KlassMaster, Branchlock |
| Key parameters and method salts | Solves the key passed between methods | Branchlock |
| Scrambled numbers, proxy methods, junk handlers | Folds, inlines and drops them | Skidfuscator, Grunt, qProtect, Zelix KlassMaster |
| Destroyed names | Gives classes, methods and fields consistent descriptive names | All of the above |

Two limits:

- It was tested on programs protected with reimplementations of the published techniques, not with the commercial tools themselves. Those tools change between versions, so results on a real client vary.
- Original names are deleted by obfuscators, not hidden. The new names are descriptions, not the author's names. Code moved into native libraries (JNIC, native-obfuscator) can't be recovered.

Control flow that can't be expressed in Java is printed as a `goto` with a comment instead of being guessed at.

## Deploy to GitHub Pages

1. Create a repository (for example `unjar`) and push the contents of this folder to its root. Keep `.nojekyll` so Pages serves every file as-is.
2. In the repository, open **Settings → Pages**. Under **Build and deployment**, choose **Deploy from a branch**, select `main` and `/ (root)`, and save.
3. The site appears at `https://<your-username>.github.io/unjar/` within a minute or two.

To publish at `https://<your-username>.github.io/` instead, name the repository `<your-username>.github.io`.

There is no build step: every file is static. All paths are relative, so the site also works from any subfolder.

## Run locally

Web Workers need the page to be served over HTTP:

```
python -m http.server 8000
```

Then open http://localhost:8000.

## Project layout

```
index.html            page shell, CSP
css/style.css         all styles (dark + light)
assets/               fonts (IBM Plex and our own pixel font), landscapes, block icons, favicon
  samples/            harmless fake stealer for the "Scan a sample" button
data/yarn-names.json  intermediary → Yarn names (lazy-loaded, 2.2 MB)
js/
  zip.js              zip reader/writer (ZIP64, anomalies, bomb guard)
  classfile.js        class-file parser + disassembler
  emulator.js         sandboxed JVM interpreter for string decryption
  jlib.js             Java library methods the interpreter needs
  crypto.js           AES, DES, SHA-2 and friends for decryptors
  deobf.js            bytecode deobfuscator
  renamer.js          readable names for obfuscated classes
  decompiler.js       bytecode → Java
  hash.js             MD5 / SHA / CurseForge fingerprint / entropy
  families.js         malware family signatures
  rules.js            behaviour rules, IOC + webhook extraction, scoring
  metadata.js         mod metadata + version ranges
  mappings.js         Tiny / ProGuard / TSRG / SRG parsing, Yarn download
  analyzer.js         analysis pipeline
  exporter.js         source, jar, strings and name-map downloads
  worker.js           Web Worker entry
  app.js              UI: routing, report views, pages
  ui/                 DOM helpers, highlighter, visualisations, code explorer
```

## Network requests

The page makes only these requests, and each one can be switched off:

- `api.modrinth.com`: the file's SHA-1, to check whether it is an official release. Controlled by the "Verify against Modrinth" setting.
- `meta.fabricmc.net`, `maven.fabricmc.net`: Yarn mappings, only when you pick a Yarn version in the code viewer.
- `discord.com`, `api.telegram.org`: webhook and bot checks, only when you press those buttons.

## Sources for the family signatures

- SilentNet: [Malwation](https://www.malwation.com/blog/inside-silentnet-analysis-of-a-java-based-infostealer-with-blockchain-based-c2), [Cyberint](https://cyberint.com/blog/dark-web/silentnet-malware-a-fake-minecraft-mod-opens-the-door-to-data-theft/), [SonicWall](https://www.sonicwall.com/blog/fake-minecraft-mod-uses-the-polygon-blockchain-to-deliver-a-python-infostealer), [Broadcom](https://www.broadcom.com/support/security-center/protection-bulletin/silentnet-a-rat-stealer-masquerading-as-a-minecraft-hack-client), [fake Grim client analysis](https://github.com/Broshan1337/fake-grim-client-silentnet-analysis)
- WeedHack: [0xresetti](https://0xresetti.github.io/weedhack.html), [McAfee](https://www.mcafee.com/blogs/other-blogs/mcafee-labs/weedhack-minecraft-malware-as-a-service-campaign-research/), [BleepingComputer](https://www.bleepingcomputer.com/news/security/over-116-000-minecraft-systems-infected-in-weedhack-malware-campaign/)
- PussyRAT: [DFIR write-up](https://github.com/dbissell6/DFIR/blob/main/Rev+Pwn/Real_Malware/PussyRAT.md), [thereallo](https://thereallo.dev/blog/this-minecraft-dupe-mod-is-a-rat)
- Stargazers: [Check Point Research](https://research.checkpoint.com/2025/minecraft-mod-malware-stargazers/), [The Hacker News](https://thehackernews.com/2025/06/1500-minecraft-players-infected-by-java.html)
- fractureiser: [investigation repo](https://github.com/fractureiser-investigation/fractureiser), [Bitdefender](https://www.bitdefender.com/blog/labs/infected-minecraft-mods-lead-to-multi-stage-multi-platform-infostealer-malware)

## Scoring

Findings add weight by severity: 0–21 is clean, 22–44 is worth a look, and 45 or more is suspicious. Known families and stealer behaviour are always malicious. An exact Modrinth match lowers the score; the full reduction needs a listed project with 100,000+ downloads and a release at least three days old. A critical finding, a family match or a webhook cancels it.

## Disclaimer

Static analysis can miss malware. Code downloaded at runtime, native libraries, and code written to look harmless can all get through. A clean result means "nothing found", not "safe".

The built-in mapping dictionary is derived from [Yarn](https://github.com/FabricMC/yarn) (CC0). Text is set in IBM Plex (SIL Open Font License); the pixel font, jar drawings, landscapes and block icons were made for Unjar. Unjar is not an official Minecraft product and is not affiliated with Mojang or Microsoft.
