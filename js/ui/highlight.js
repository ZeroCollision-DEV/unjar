/* Unjar — syntax highlighting (Java, bytecode listings, JSON/TOML/properties). Output: array of HTML lines. */
(function (root) {
  'use strict';
  const esc = s => s.replace(/[&<>]/g, c => c === '&' ? '&amp;' : c === '<' ? '&lt;' : '&gt;');
  const JAVA_KW = new Set('abstract assert boolean break byte case catch char class const continue default do double else enum extends final finally float for goto if implements import instanceof int interface long native new package private protected public return short static strictfp super switch synchronized this throw throws transient try void volatile while var record yield sealed permits non-sealed true false null'.split(' '));
  const IOC = /(https?|wss?|ftp):\/\/|discord(app)?\.com\/api|api\.telegram\.org|\b\d{1,3}(\.\d{1,3}){3}\b|\\AppData|%APPDATA%|powershell|cmd(\.exe)?\s|leveldb|Login Data|webhook/i;
  const DEC_COMMENT = /^\/\/ (emulated|Base64|byte\[\]|char\[\]|hex|assembled|decrypted|<clinit>|folded|XOR|reversed|static table)/;

  function java(text) {
    const out = []; let line = ''; let inBlock = false;
    const lines = text.split('\n');
    for (const src of lines) {
      line = ''; let i = 0; const n = src.length;
      while (i < n) {
        if (inBlock) {
          const e = src.indexOf('*/', i);
          if (e < 0) { line += '<span class="tk-com">' + esc(src.slice(i)) + '</span>'; i = n; break; }
          line += '<span class="tk-com">' + esc(src.slice(i, e + 2)) + '</span>'; i = e + 2; inBlock = false; continue;
        }
        const c = src[i];
        if (c === '/' && src[i + 1] === '/') { const rest = src.slice(i); line += '<span class="tk-com' + (DEC_COMMENT.test(rest) ? ' tk-dec' : '') + '">' + esc(rest) + '</span>'; break; }
        if (c === '/' && src[i + 1] === '*') { inBlock = true; continue; }
        if (c === '"' || c === "'") {
          let j = i + 1; while (j < n && src[j] !== c) { if (src[j] === '\\') j++; j++; }
          const s = src.slice(i, j + 1);
          line += '<span class="tk-str' + (c === '"' && IOC.test(s) ? ' ioc' : '') + '">' + esc(s) + '</span>'; i = j + 1; continue;
        }
        if (c === '@' && /[A-Za-z]/.test(src[i + 1] || '')) { let j = i + 1; while (j < n && /[\w.]/.test(src[j])) j++; line += '<span class="tk-ann">' + esc(src.slice(i, j)) + '</span>'; i = j; continue; }
        if (/[0-9]/.test(c) && !/[\w$]/.test(src[i - 1] || '')) { const m = /^(0x[0-9a-fA-F_]+|0b[01_]+|\d[\d_]*(\.\d+)?([eE][+-]?\d+)?)[lLfFdD]?/.exec(src.slice(i)); if (m) { line += '<span class="tk-num">' + m[0] + '</span>'; i += m[0].length; continue; } }
        if (/[A-Za-z_$]/.test(c)) {
          let j = i; while (j < n && /[\w$]/.test(src[j])) j++;
          const w = src.slice(i, j);
          let cls = null;
          if (JAVA_KW.has(w)) cls = 'tk-kw';
          else if (/^[A-Z]/.test(w) && /[a-z]/.test(w) && w !== w.toUpperCase()) cls = 'tk-type';
          else if (src[j] === '(') cls = 'tk-fn';
          else if (/^[a-zA-Z_]\w*$/.test(w) && src[j] === ':' && src[j + 1] !== ':' && /^\s*$/.test(src.slice(0, i))) cls = 'tk-lab';
          line += cls ? '<span class="' + cls + '">' + esc(w) + '</span>' : esc(w); i = j; continue;
        }
        if (/[=+\-*/%<>!&|^~?:]/.test(c)) { let j = i; while (j < n && /[=+\-*/%<>!&|^~?:]/.test(src[j]) && !(src[j] === '/' && (src[j + 1] === '/' || src[j + 1] === '*'))) j++; line += '<span class="tk-op">' + esc(src.slice(i, j)) + '</span>'; i = j; continue; }
        line += esc(c); i++;
      }
      out.push(line);
    }
    return out;
  }

  const BC_RE = /("(?:[^"\\]|\\.)*")|(\/\/.*$)|(#\d+)|^(\s*)(L?\d+:)|\b(invoke(?:virtual|static|special|interface|dynamic)|getstatic|putstatic|getfield|putfield|new|checkcast|instanceof|ldc2?_w?|athrow|return|[ailfd]return|goto(?:_w)?|if[a-z_]+|tableswitch|lookupswitch|monitor(?:enter|exit))\b/g;
  function bytecode(text) {
    return text.split('\n').map(src => {
      if (/^\s*\/\//.test(src)) return '<span class="tk-com">' + esc(src) + '</span>';
      let out = '', last = 0, m; BC_RE.lastIndex = 0;
      while ((m = BC_RE.exec(src))) {
        out += esc(src.slice(last, m.index));
        if (m[1]) out += '<span class="tk-str">' + esc(m[1]) + '</span>';
        else if (m[2]) out += '<span class="tk-com">' + esc(m[2]) + '</span>';
        else if (m[3]) out += '<span class="tk-num">' + m[3] + '</span>';
        else if (m[5]) out += esc(m[4]) + '<span class="tk-num">' + m[5] + '</span>';
        else if (m[6]) out += '<span class="tk-kw">' + m[6] + '</span>';
        last = BC_RE.lastIndex;
        if (m[0] === '') BC_RE.lastIndex++;
      }
      return out + esc(src.slice(last));
    });
  }

  function json(text) {
    return text.split('\n').map(src => esc(src)
      .replace(/("(?:[^"\\]|\\.)*")(\s*:)/g, '<span class="tk-key">$1</span>$2')
      .replace(/:\s*("(?:[^"\\]|\\.)*")/g, (m, s) => m.replace(s, '<span class="tk-str">' + s + '</span>'))
      .replace(/^(\s*)("(?:[^"\\]|\\.)*")(,?)$/, '$1<span class="tk-str">$2</span>$3')
      .replace(/\b(true|false|null)\b/g, '<span class="tk-kw">$1</span>')
      .replace(/([:\[,]\s*)(-?\d+(\.\d+)?)/g, '$1<span class="tk-num">$2</span>'));
  }
  function conf(text) {
    return text.split('\n').map(src => {
      if (/^\s*[#;!]/.test(src) || /^\s*\/\//.test(src)) return '<span class="tk-com">' + esc(src) + '</span>';
      if (/^\s*\[\[?.*\]\]?\s*$/.test(src)) return '<span class="tk-kw">' + esc(src) + '</span>';
      const m = /^(\s*[\w.\-"' ]+?)(\s*[=:]\s*)(.*)$/.exec(src);
      if (m) return '<span class="tk-key">' + esc(m[1]) + '</span>' + esc(m[2]) + '<span class="tk-str">' + esc(m[3]) + '</span>';
      return esc(src);
    });
  }
  function plain(text) { return text.split('\n').map(esc); }
  function forName(name, text) {
    if (/\.java$/.test(name)) return java(text);
    if (/\.(json|mcmeta|json5)$/i.test(name)) return json(text);
    if (/\.(toml|properties|cfg|ini|ya?ml|mf|accesswidener|aw|classtweaker|lang)$/i.test(name) || /MANIFEST\.MF$/.test(name)) return conf(text);
    return plain(text);
  }
  root.UHL = { java, bytecode, json, conf, plain, forName, esc };
})(window);
