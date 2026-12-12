/* Unjar — small DOM toolkit, icons, toasts, modals. */
(function (root) {
  'use strict';
  const esc = s => String(s == null ? '' : s).replace(/[&<>"']/g, c => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;', "'": '&#39;' }[c]));

  /** h('div.cls#id', {attrs, on:{click}}, ...children) */
  function h(sel, props, ...kids) {
    if (props == null || typeof props !== 'object' || props instanceof Node || Array.isArray(props)) { kids.unshift(props); props = {}; }
    const m = /^([a-z0-9]+)?((?:[.#][\w-]+)*)$/i.exec(sel) || [];
    const el = document.createElement(m[1] || 'div');
    (m[2] || '').replace(/([.#])([\w-]+)/g, (_, t, v) => { if (t === '.') el.classList.add(v); else el.id = v; });
    for (const [k, v] of Object.entries(props)) {
      if (v == null || v === false) continue;
      if (k === 'on') for (const [ev, fn] of Object.entries(v)) el.addEventListener(ev, fn);
      else if (k === 'html') el.innerHTML = v;
      else if (k === 'text') el.textContent = v;
      else if (k === 'class') el.className += ' ' + v;
      else if (k === 'style' && typeof v === 'object') Object.assign(el.style, v);
      else if (k in el && typeof v !== 'string') el[k] = v;
      else el.setAttribute(k, v === true ? '' : v);
    }
    append(el, kids);
    return el;
  }
  function append(el, kids) {
    for (const k of kids.flat(Infinity)) {
      if (k == null || k === false) continue;
      el.appendChild(k instanceof Node ? k : document.createTextNode(String(k)));
    }
    return el;
  }
  const raw = html => { const t = document.createElement('template'); t.innerHTML = html.trim(); return t.content.firstChild; };
  const $ = (s, r) => (r || document).querySelector(s);
  const $$ = (s, r) => Array.from((r || document).querySelectorAll(s));
  const clear = el => { while (el.firstChild) el.removeChild(el.firstChild); return el; };

  const fmtBytes = n => { if (n == null) return '—'; if (n < 1024) return n + ' B'; const u = ['KB', 'MB', 'GB']; let i = -1; do { n /= 1024; i++; } while (n >= 1024 && i < 2); return (n < 10 ? n.toFixed(1) : Math.round(n)) + ' ' + u[i]; };
  const fmtNum = n => n == null ? '—' : Number(n).toLocaleString('en-US');
  const dots = n => String(n || '').replace(/\//g, '.');
  const simple = n => { n = String(n || ''); const i = n.lastIndexOf('/'); return i < 0 ? n : n.slice(i + 1); };
  const ago = t => { const s = (Date.now() - t) / 1000; if (s < 60) return 'just now'; if (s < 3600) return Math.floor(s / 60) + ' min ago'; if (s < 86400) return Math.floor(s / 3600) + ' h ago'; return Math.floor(s / 86400) + ' d ago'; };

  // ---- icons: 16px, 1.5 stroke, square caps ----
  const P = d => '<svg width="16" height="16" viewBox="0 0 16 16" fill="none" stroke="currentColor" stroke-width="1.4" stroke-linecap="square" stroke-linejoin="miter" aria-hidden="true">' + d + '</svg>';
  const I = {
    logo: '<svg width="20" height="20" viewBox="0 0 20 20" fill="none" aria-hidden="true"><path d="M5 2.5h10M6 2.5v2.2c0 .6-.4 1-.8 1.3C4 6.8 3.5 8 3.5 9.4v6.1c0 1.1.9 2 2 2h9c1.1 0 2-.9 2-2V9.4c0-1.4-.5-2.6-1.7-3.4-.4-.3-.8-.7-.8-1.3V2.5" stroke="currentColor" stroke-width="1.5"/><path d="M7 10.5l-1.6 1.6L7 13.7M13 10.5l1.6 1.6L13 13.7M11 9.8l-2 4.6" stroke="currentColor" stroke-width="1.3"/></svg>',
    upload: P('<path d="M8 11V2.5M4.5 6L8 2.5 11.5 6M2.5 10.5v3h11v-3"/>'),
    file: P('<path d="M3.5 1.5h6l3 3v10h-9z M9.5 1.5v3h3"/>'),
    folder: P('<path d="M1.5 3.5h5l1.5 1.5h6.5v8.5h-13z"/>'),
    cls: P('<rect x="2.5" y="2.5" width="11" height="11"/><path d="M10 6.2c-.4-.5-1-.8-1.8-.8-1.4 0-2.3 1.1-2.3 2.6s.9 2.6 2.3 2.6c.8 0 1.4-.3 1.8-.8"/>'),
    img: P('<rect x="1.5" y="2.5" width="13" height="11"/><path d="M1.5 11l4-4 3 3 2-2 4 4"/>'),
    jar: P('<path d="M5 1.5h6M5.5 1.5v2L3.5 6v8.5h9V6l-2-2.5v-2"/>'),
    copy: P('<rect x="5.5" y="5.5" width="8" height="8"/><path d="M10.5 5.5v-3h-8v8h3"/>'),
    check: P('<path d="M3 8.5l3 3 7-7"/>'),
    x: P('<path d="M4 4l8 8M12 4l-8 8"/>'),
    chev: P('<path d="M6 3.5L10.5 8 6 12.5"/>'),
    down: P('<path d="M8 2.5v9M4 8l4 4 4-4M2.5 14.5h11"/>'),
    search: P('<circle cx="7" cy="7" r="4.5"/><path d="M10.5 10.5l3.5 3.5"/>'),
    shield: P('<path d="M8 1.5l5.5 2v4.2c0 3.2-2.3 5.7-5.5 6.8-3.2-1.1-5.5-3.6-5.5-6.8V3.5z"/>'),
    lock: P('<rect x="3" y="7" width="10" height="7.5"/><path d="M5 7V5a3 3 0 016 0v2"/>'),
    sun: P('<circle cx="8" cy="8" r="3"/><path d="M8 1v1.5M8 13.5V15M1 8h1.5M13.5 8H15M3 3l1 1M12 12l1 1M3 13l1-1M12 4l1-1"/>'),
    moon: P('<path d="M13.5 10A6 6 0 016 2.5a6 6 0 107.5 7.5z"/>'),
    gear: P('<circle cx="8" cy="8" r="2.2"/><path d="M8 1.5v2M8 12.5v2M1.5 8h2M12.5 8h2M3.4 3.4l1.4 1.4M11.2 11.2l1.4 1.4M3.4 12.6l1.4-1.4M11.2 4.8l1.4-1.4"/>'),
    ext: P('<path d="M9 2.5h4.5V7M13.5 2.5L7 9M11.5 9.5v4h-9v-9h4"/>'),
    trash: P('<path d="M2.5 4h11M6 4V2.5h4V4M4 4l.7 10h6.6L12 4"/>'),
    pulse: P('<path d="M1 8h3l2-5 4 10 2-5h3"/>'),
    hook: P('<path d="M5.5 2.5v6a2.5 2.5 0 005 0V7M10.5 7l-1.8 1.8M10.5 7l1.8 1.8"/><circle cx="5.5" cy="2.5" r="1"/>'),
    net: P('<circle cx="8" cy="8" r="6.5"/><path d="M1.5 8h13M8 1.5c2 2 2.8 4.2 2.8 6.5S10 12.5 8 14.5C6 12.5 5.2 10.3 5.2 8S6 3.5 8 1.5z"/>'),
    code: P('<path d="M5 4L1.5 8 5 12M11 4l3.5 4L11 12M9.5 2.5l-3 11"/>'),
    layers: P('<path d="M8 1.5l6.5 3.5L8 8.5 1.5 5zM1.5 8.5L8 12l6.5-3.5M1.5 11.5L8 15l6.5-3.5"/>'),
    key: P('<circle cx="5" cy="11" r="3"/><path d="M7.2 8.8L14 2M11 5l2 2M12.5 3.5l1.5 1.5"/>'),
    cpu: P('<rect x="4" y="4" width="8" height="8"/><path d="M6 1.5V4M10 1.5V4M6 12v2.5M10 12v2.5M1.5 6H4M1.5 10H4M12 6h2.5M12 10h2.5"/>'),
    diff: P('<path d="M4.5 1.5v13M11.5 1.5v13M2 5h5M9 11h5M12.5 9.5v3"/>'),
    history: P('<path d="M2.5 8a5.5 5.5 0 105.5-5.5c-2 0-3.8 1.1-4.8 2.8M2.5 2.5v3h3M8 5v3.5l2.5 1.5"/>'),
    eye: P('<path d="M1 8s2.5-5 7-5 7 5 7 5-2.5 5-7 5-7-5-7-5z"/><circle cx="8" cy="8" r="2"/>'),
    book: P('<path d="M2 2.5h5a1.5 1.5 0 011 1.5v10a1.5 1.5 0 00-1-1H2zM14 2.5H9a1.5 1.5 0 00-1 1.5v10a1.5 1.5 0 011-1h5z"/>'),
    bolt: P('<path d="M9 1.5L3.5 9H8l-1 5.5L12.5 7H8z"/>'),
    grid: P('<rect x="2" y="2" width="5" height="5"/><rect x="9" y="2" width="5" height="5"/><rect x="2" y="9" width="5" height="5"/><rect x="9" y="9" width="5" height="5"/>'),
    alert: P('<path d="M8 1.5l7 12.5H1zM8 6v4M8 11.5v1"/>'),
    list: P('<path d="M5 4h9M5 8h9M5 12h9M2 4h.5M2 8h.5M2 12h.5"/>'),
    branch: P('<circle cx="4" cy="3.5" r="1.5"/><circle cx="4" cy="12.5" r="1.5"/><circle cx="12" cy="6" r="1.5"/><path d="M4 5v6M12 7.5c0 2.5-3 3-6.5 3.5"/>'),
    map: P('<path d="M1.5 3.5l4-2 5 2 4-2v11l-4 2-5-2-4 2zM5.5 1.5v11M10.5 3.5v11"/>'),
    tg: P('<path d="M14.5 2L1.5 7.2l4 1.5L12 4.5 7 9.5l.3 4 2.2-2.7 3 2.2z"/>'),
    discord: P('<path d="M4.5 4C6.8 3 9.2 3 11.5 4c1.4 2 2 4 2 6.5-1 .8-2 1.3-3 1.5l-.8-1.4M4.5 4c-1.4 2-2 4-2 6.5 1 .8 2 1.3 3 1.5l.8-1.4M5 10.4c2 .9 4 .9 6 0"/><circle cx="6.2" cy="8" r=".7"/><circle cx="9.8" cy="8" r=".7"/>')
  };
  const icon = (name, cls) => { const s = raw(I[name] || I.file); if (cls) s.classList.add(cls); return s; };

  // ---- toasts ----
  function toast(msg, err) {
    let box = $('.toasts'); if (!box) { box = h('div.toasts'); document.body.appendChild(box); }
    const t = h('div.toast' + (err ? '.err' : ''), msg); box.appendChild(t);
    setTimeout(() => { t.style.opacity = '0'; t.style.transition = 'opacity .3s'; setTimeout(() => t.remove(), 300); }, err ? 4200 : 1800);
  }
  async function copy(text, btn) {
    try { await navigator.clipboard.writeText(text); }
    catch (e) { const ta = h('textarea', { style: { position: 'fixed', opacity: '0' } }); ta.value = text; document.body.appendChild(ta); ta.select(); document.execCommand('copy'); ta.remove(); }
    if (btn) { btn.classList.add('ok-flash'); const lbl = btn.querySelector('.lbl'); const old = lbl && lbl.textContent; if (lbl) lbl.textContent = 'Copied'; setTimeout(() => { btn.classList.remove('ok-flash'); if (lbl) lbl.textContent = old; }, 1300); }
    else toast('Copied to clipboard');
  }
  const copyBtn = (text, label, cls) => { const b = h('button.btn' + (cls || '.xs'), { title: 'Copy', on: { click: e => { e.stopPropagation(); copy(typeof text === 'function' ? text() : text, b); } } }, icon('copy'), label ? h('span.lbl', label) : null); return b; };

  // ---- modal ----
  function modal({ title, body, actions, wide, onClose }) {
    const close = () => { scrim.remove(); document.removeEventListener('keydown', onKey); onClose && onClose(); };
    const onKey = e => { if (e.key === 'Escape') close(); };
    const footer = h('div.m-f', (actions || [{ label: 'Close' }]).map(a => h('button.btn' + (a.cls || ''), { on: { click: async () => { if (a.run) { const r = await a.run(); if (r === false) return; } close(); } } }, a.label)));
    const m = h('div.modal' + (wide ? '.wide' : ''), { role: 'dialog', 'aria-modal': 'true' }, h('div.m-h', h('h3', title)), h('div.m-b', body), footer);
    const scrim = h('div.scrim', { on: { mousedown: e => { if (e.target === scrim) close(); } } }, m);
    document.body.appendChild(scrim); document.addEventListener('keydown', onKey);
    const f = m.querySelector('input,textarea,select,.btn.pri,.btn.danger'); if (f) setTimeout(() => f.focus(), 30);
    return { close, el: m };
  }
  const confirmModal = (title, body, okLabel, danger) => new Promise(res => {
    let ok = false;
    modal({ title, body, onClose: () => res(ok), actions: [{ label: 'Cancel' }, { label: okLabel || 'Confirm', cls: danger ? '.danger' : '.pri', run: () => { ok = true; } }] });
  });

  function download(name, data, type) {
    const blob = data instanceof Blob ? data : new Blob([data], { type: type || 'application/octet-stream' });
    const a = h('a', { href: URL.createObjectURL(blob), download: name }); document.body.appendChild(a); a.click(); setTimeout(() => { URL.revokeObjectURL(a.href); a.remove(); }, 1000);
  }

  root.UI = { h, append, raw, $, $$, clear, esc, fmtBytes, fmtNum, dots, simple, ago, icon, I, toast, copy, copyBtn, modal, confirmModal, download };
})(window);
