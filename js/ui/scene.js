/* Unjar — the landscape behind the home page and the scanning screen. All pictures were rendered for this site.
 * Other pages show no picture: a plain stone backdrop keeps them quiet. */
(function (root) {
  'use strict';
  const NS = 'http://www.w3.org/2000/svg';
  const SCENES = { day: 'Lake, morning', sunset: 'Lake, evening', meadow: 'Blossom meadow', night: 'Glowcap woods', desert: 'Amber desert', cave: 'Crystal cave' };
  let el = null, pics = null, cur = null, mode = null;

  /** A stepped edge, so the picture ends like ground made of blocks. */
  function edge() {
    const u = 16, n = 240, svg = document.createElementNS(NS, 'svg'); let d = '', y = 1, seed = 7;
    for (let i = 0; i < n; i++) { seed = (seed * 1103515245 + 12345) & 0x7fffffff; if (i % 2 === 0) y = Math.max(0, Math.min(2, y + (seed >> 16) % 3 - 1)); d += 'M' + i * u + ' ' + y * u + 'h' + u + 'V48h-' + u + 'z'; }
    svg.setAttribute('class', 'edge'); svg.setAttribute('width', n * u); svg.setAttribute('height', 48); svg.setAttribute('shape-rendering', 'crispEdges'); svg.setAttribute('aria-hidden', 'true');
    const p = document.createElementNS(NS, 'path'); p.setAttribute('d', d); svg.append(p); return svg;
  }
  function mount() {
    el = document.createElement('div'); el.className = 'scene'; el.setAttribute('aria-hidden', 'true');
    pics = document.createElement('div'); pics.className = 'pics';
    el.append(pics, edge()); document.body.prepend(el);
  }
  /** mode: hero (first screen of the home page), full (scanning) or none (every other page) */
  function set(name, m) {
    if (!el) mount();
    mode = m || 'none'; document.body.dataset.scene = mode;
    if (mode === 'none') return;
    if (!SCENES[name]) name = 'sunset';
    if (name !== cur) {
      cur = name; const small = innerWidth <= 900 && devicePixelRatio < 2.5; const img = new Image(); img.alt = ''; img.decoding = 'async'; img.src = 'assets/scenes/' + name + (small ? '-s' : '') + '.webp';
      const old = Array.from(pics.children); pics.append(img);
      const show = () => { img.classList.add('on'); setTimeout(() => old.forEach(o => o.remove()), 700); }; img.decode().then(show, show);
    }
  }
  /** The home page follows the time of day. */
  function home(theme) {
    const t = new Date().getHours();
    if (theme === 'light') return t >= 6 && t < 12 ? 'day' : 'meadow';
    return t >= 6 && t < 11 ? 'day' : t >= 11 && t < 16 ? 'meadow' : t >= 16 && t < 21 ? 'sunset' : 'night';
  }
  root.UScene = { SCENES, set, home };
})(window);
