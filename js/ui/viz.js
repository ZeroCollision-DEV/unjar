/* Unjar — small visualisations: squarified treemap, entropy barcode, meter. */
(function (root) {
  'use strict';
  const { h } = root.UI;

  // Squarified treemap (Bruls et al.). items: [{value, ...}] → [{x,y,w,h,item}]
  function squarify(items, x, y, w, hgt) {
    const out = [];
    const total = items.reduce((a, b) => a + b.value, 0);
    if (!total || w <= 0 || hgt <= 0) return out;
    const scale = (w * hgt) / total;
    const data = items.map(it => ({ it, a: it.value * scale })).sort((p, q) => q.a - p.a);
    let rect = { x, y, w, h: hgt };
    const worst = (row, len) => { const s = row.reduce((a, b) => a + b.a, 0); const mx = Math.max(...row.map(r => r.a)), mn = Math.min(...row.map(r => r.a)); return Math.max(len * len * mx / (s * s), (s * s) / (len * len * mn)); };
    const layout = row => {
      const s = row.reduce((a, b) => a + b.a, 0);
      if (rect.w >= rect.h) { const cw = s / rect.h; let cy = rect.y; for (const r of row) { const ch = r.a / cw; out.push({ x: rect.x, y: cy, w: cw, h: ch, item: r.it }); cy += ch; } rect = { x: rect.x + cw, y: rect.y, w: rect.w - cw, h: rect.h }; }
      else { const ch = s / rect.w; let cx = rect.x; for (const r of row) { const cw = r.a / ch; out.push({ x: cx, y: rect.y, w: cw, h: ch, item: r.it }); cx += cw; } rect = { x: rect.x, y: rect.y + ch, w: rect.w, h: rect.h - ch }; }
    };
    let row = [];
    for (const d of data) {
      const len = Math.min(rect.w, rect.h);
      if (!row.length || worst(row.concat(d), len) <= worst(row, len)) row.push(d);
      else { layout(row); row = [d]; }
    }
    if (row.length) layout(row);
    return out;
  }

  function treemap(container, items, onClick, tip) {
    const draw = () => {
      container.innerHTML = '';
      const W = container.clientWidth, H = container.clientHeight;
      for (const r of squarify(items.filter(i => i.value > 0), 0, 0, W, H)) {
        const el = h('div.tm' + (r.item.risk ? '.r' + r.item.risk : ''), { title: tip ? tip(r.item) : r.item.label, style: { left: r.x + 'px', top: r.y + 'px', width: Math.max(0, r.w) + 'px', height: Math.max(0, r.h) + 'px' }, on: { click: () => onClick && onClick(r.item) } });
        if (r.w > 46 && r.h > 18) el.textContent = r.item.label;
        container.appendChild(el);
      }
    };
    draw();
    const ro = new ResizeObserver(() => draw()); ro.observe(container);
    return () => ro.disconnect();
  }

  function entropyColor(e, type) {
    if (type === 'pe' || type === 'elf' || type === 'macho') return 'var(--crit)';
    if (e > 7.6) return 'var(--high)';
    if (e > 7.0) return 'var(--med)';
    return 'color-mix(in srgb, var(--fg-3) ' + Math.round(30 + e * 8) + '%, transparent)';
  }
  function barcode(entries, onClick) {
    const box = h('div.barcode');
    const max = entries.length > 1600 ? Math.ceil(entries.length / 1600) : 1;
    for (let i = 0; i < entries.length; i += max) {
      const e = entries[i];
      box.appendChild(h('i', { title: e.name + '\n' + e.type + ' · ' + e.entropy.toFixed(2) + ' bits/byte · ' + root.UI.fmtBytes(e.size), style: { height: Math.max(6, (e.entropy / 8) * 100) + '%', background: entropyColor(e.entropy, e.type) }, on: { click: () => onClick && onClick(e) } }));
    }
    return box;
  }

  function meter(score, verdictCls) {
    const m = h('div.meter');
    const on = Math.round(score / 2.5);
    const col = i => i < 9 ? 'var(--ok)' : i < 18 ? 'var(--med)' : i < 28 ? 'var(--high)' : 'var(--crit)';
    for (let i = 0; i < 40; i++) m.appendChild(h('i', { style: i < on ? { background: col(i) } : {} }));
    return m;
  }

  root.UViz = { squarify, treemap, barcode, meter, entropyColor };
})(window);
