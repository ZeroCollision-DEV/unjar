/* Unjar — the landscapes behind each page. All pictures were rendered for this site. */
(function (root) {
  'use strict';
  const NS = 'http://www.w3.org/2000/svg';
  const SCENES = { day: 'Lake, morning', sunset: 'Lake, evening', meadow: 'Blossom meadow', night: 'Glowcap woods', desert: 'Amber desert', cave: 'Crystal cave' };
  const DRIFT = { day: ['petal', ['#f6c3dc', '#fbd6e8']], meadow: ['petal', ['#f6c3dc', '#efadcd']], sunset: ['petal', ['#ffd9a0', '#f7b27a']], desert: ['petal', ['#f3dfb0']], night: ['fly', ['#9df3de', '#ffe08a']], cave: ['fly', ['#cbb2f5', '#ffd27a']] };
  const still = matchMedia('(prefers-reduced-motion: reduce)');
  let el = null, pics = null, canvas = null, cur = null, mode = null, raf = 0, bits = [], kind = null;

  /** A stepped edge, so the picture ends like ground made of blocks. */
  function edge() {
    const u = 16, n = 240, svg = document.createElementNS(NS, 'svg'); let d = '', y = 1, seed = 7;
    for (let i = 0; i < n; i++) { seed = (seed * 1103515245 + 12345) & 0x7fffffff; if (i % 2 === 0) y = Math.max(0, Math.min(2, y + (seed >> 16) % 3 - 1)); d += 'M' + i * u + ' ' + y * u + 'h' + u + 'V48h-' + u + 'z'; }
    svg.setAttribute('class', 'edge'); svg.setAttribute('width', n * u); svg.setAttribute('height', 48); svg.setAttribute('shape-rendering', 'crispEdges'); svg.setAttribute('aria-hidden', 'true');
    const p = document.createElementNS(NS, 'path'); p.setAttribute('d', d); svg.append(p); return svg;
  }
  function mount() {
    el = document.createElement('div'); el.className = 'scene'; el.setAttribute('aria-hidden', 'true');
    pics = document.createElement('div'); pics.className = 'pics'; canvas = document.createElement('canvas');
    el.append(pics, canvas, edge()); document.body.prepend(el);
    addEventListener('scroll', () => { if (mode === 'hero' && !still.matches && scrollY < innerHeight) pics.style.transform = 'translateY(' + Math.round(scrollY * 0.25) + 'px)'; }, { passive: true });
    addEventListener('resize', size); document.addEventListener('visibilitychange', run);
  }
  function size() { if (canvas && mode !== 'strip') { canvas.width = Math.ceil(el.clientWidth / 2); canvas.height = Math.ceil(el.clientHeight / 2); } }
  function spawn(first) {
    const c = DRIFT[cur][1];
    return { x: Math.random() * canvas.width, y: first ? Math.random() * canvas.height : kind === 'fly' ? canvas.height * (0.4 + Math.random() * 0.6) : -4, v: 0.1 + Math.random() * 0.16, p: Math.random() * 7, s: Math.random() < 0.3 ? 3 : 2, c: c[Math.floor(Math.random() * c.length)] };
  }
  function tick(t) {
    raf = requestAnimationFrame(tick); const g = canvas.getContext('2d'); g.clearRect(0, 0, canvas.width, canvas.height);
    bits.forEach((b, i) => {
      if (kind === 'fly') { b.x += Math.cos(t / 1900 + b.p) * 0.14; b.y += Math.sin(t / 1500 + b.p * 2) * 0.1 - 0.02; g.globalAlpha = Math.max(0, Math.sin(t / 900 + b.p * 3)) * 0.9; }
      else { b.y += b.v; b.x += 0.1 + Math.sin(t / 1300 + b.p) * 0.12; g.globalAlpha = 0.85; }
      g.fillStyle = b.c; g.fillRect(Math.round(b.x), Math.round(b.y), b.s, kind === 'fly' ? b.s : 2);
      if (b.y > canvas.height || b.y < -6 || b.x > canvas.width + 6) bits[i] = spawn(false);
    });
  }
  function run() {
    cancelAnimationFrame(raf); raf = 0;
    if (mode === 'strip' || still.matches || document.hidden) { canvas.getContext('2d').clearRect(0, 0, canvas.width, canvas.height); return; }
    raf = requestAnimationFrame(tick);
  }
  /** mode: hero (first screen of the home page), full (scanning) or strip (top of every other page) */
  function set(name, m) {
    if (!SCENES[name]) name = 'sunset';
    if (!el) mount();
    if (m !== mode) { mode = m; document.body.dataset.scene = m; pics.style.transform = ''; size(); }
    if (name !== cur) {
      cur = name; const small = innerWidth <= 900 && devicePixelRatio < 2.5; const img = new Image(); img.alt = ''; img.decoding = 'async'; img.className = 'p-' + name; img.src = 'assets/scenes/' + name + (small ? '-s' : '') + '.webp';
      const old = Array.from(pics.children); pics.append(img);
      const show = () => { img.classList.add('on'); setTimeout(() => old.forEach(o => o.remove()), 700); }; img.decode().then(show, show);
      bits = [];
    }
    kind = DRIFT[cur][0]; if (!bits.length && mode !== 'strip') bits = Array.from({ length: innerWidth < 760 ? 12 : 26 }, () => spawn(true));
    run();
  }
  /** The home page follows the clock unless a scene was picked. */
  function home(pick, theme) {
    if (SCENES[pick]) return pick; const t = new Date().getHours();
    if (theme === 'light') return t >= 6 && t < 12 ? 'day' : 'meadow';
    return t >= 6 && t < 11 ? 'day' : t >= 11 && t < 16 ? 'meadow' : t >= 16 && t < 21 ? 'sunset' : 'night';
  }
  root.UScene = { SCENES, set, home };
})(window);
