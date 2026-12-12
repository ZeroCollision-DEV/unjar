/* Unjar — motion helpers: count-ups, scroll reveals, staggered entry, crop marks,
 * sliding indicators and the verdict gauge. All honour prefers-reduced-motion. */
(function (root) {
  'use strict';
  const { h } = root.UI;
  const reduced = () => window.matchMedia('(prefers-reduced-motion: reduce)').matches;
  const ease = t => 1 - Math.pow(1 - t, 3);

  /** Animate a number from 0 to `to` inside `el`. fmt formats the value. */
  function countUp(el, to, opts) {
    opts = opts || {};
    const fmt = opts.fmt || (n => Math.round(n).toLocaleString('en-US'));
    const dur = opts.dur || 900;
    if (reduced() || !isFinite(to)) { el.textContent = fmt(to); return; }
    const t0 = performance.now() + (opts.delay || 0);
    el.textContent = fmt(0);
    const tick = now => {
      const p = Math.min(1, Math.max(0, (now - t0) / dur));
      el.textContent = fmt(to * ease(p));
      if (p < 1) requestAnimationFrame(tick);
    };
    requestAnimationFrame(tick);
  }

  /** Elements with .rv fade up when they enter the viewport. Count-ups wait for visibility too. */
  let io = null;
  function observe(scope) {
    if (!('IntersectionObserver' in window) || reduced()) { (scope || document).querySelectorAll('.rv').forEach(e => e.classList.add('seen')); fireCounts(scope); return; }
    if (!io) io = new IntersectionObserver(entries => {
      for (const en of entries) if (en.isIntersecting) {
        en.target.classList.add('seen'); io.unobserve(en.target);
        en.target.querySelectorAll('[data-count]').forEach(startCount);
        if (en.target.dataset.count != null) startCount(en.target);
      }
    }, { rootMargin: '0px 0px -8% 0px', threshold: 0.05 });
    (scope || document).querySelectorAll('.rv:not(.seen)').forEach(e => io.observe(e));
  }
  function startCount(el) { if (el._counted) return; el._counted = true; const to = parseFloat(el.dataset.count); countUp(el, to, { dur: +el.dataset.dur || 1100, delay: +el.dataset.delay || 0 }); }
  function fireCounts(scope) { (scope || document).querySelectorAll('[data-count]').forEach(startCount); }

  /** Give children an index so CSS can stagger their entry. */
  function stagger(container, max) {
    const kids = Array.from(container.children);
    kids.forEach((k, i) => k.style.setProperty('--i', Math.min(i, max || 14)));
    return container;
  }

  /** Printer's crop marks around an element (four corner ticks). */
  function crop(el) {
    el.classList.add('crop');
    for (const c of ['tl', 'tr', 'bl', 'br']) el.appendChild(h('i.ck.' + c, { 'aria-hidden': 'true' }));
    return el;
  }

  /** Sliding underline that follows the active item of a horizontal list. */
  function indicator(container, activeSel) {
    let bar = container.querySelector(':scope > .ind');
    if (!bar) { bar = h('span.ind', { 'aria-hidden': 'true' }); container.appendChild(bar); }
    const place = instant => {
      const on = container.querySelector(activeSel);
      if (!on) { bar.style.opacity = '0'; return; }
      if (instant) bar.style.transition = 'none';
      bar.style.opacity = '1';
      bar.style.width = on.offsetWidth + 'px';
      bar.style.transform = 'translateX(' + on.offsetLeft + 'px)';
      if (instant) { void bar.offsetWidth; bar.style.transition = ''; }
    };
    return { place, bar };
  }

  /** Verdict gauge: a 0–100 ruler with zone bands and a needle that travels to the score. */
  function gauge(score, verdict) {
    const ticks = h('div.g-ticks');
    for (let i = 0; i <= 100; i += 2) ticks.appendChild(h('i' + (i % 10 === 0 ? '.maj' : ''), { style: { left: i + '%' } }));
    const zones = h('div.g-zones', h('i.z-ok', { style: { left: '0%', width: '22%' } }), h('i.z-rv', { style: { left: '22%', width: '23%' } }), h('i.z-sus', { style: { left: '45%', width: '35%' } }), h('i.z-mal', { style: { left: '80%', width: '20%' } }));
    const labels = h('div.g-labels', [[0, 'Clean'], [22, 'Review'], [45, 'Suspicious'], [80, 'Malicious']].map(([p, l]) => h('span', { style: { left: p + '%' } }, l)));
    const nums = h('div.g-nums', [0, 25, 50, 75, 100].map(n => h('span', { style: { left: n + '%' } }, n)));
    const needle = h('div.g-needle.v-' + verdict, h('b'));
    const g = h('div.gauge', nums, ticks, zones, labels, needle);
    const go = () => { needle.style.left = score + '%'; };
    if (reduced()) go(); else { needle.style.left = '0%'; requestAnimationFrame(() => requestAnimationFrame(() => setTimeout(go, 120))); }
    return g;
  }

  root.UMotion = { countUp, observe, stagger, crop, indicator, gauge, reduced, fireCounts };
})(window);
