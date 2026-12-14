/* Unjar — the jars. Pixel drawings built from small character maps, so there are no image files.
 * jar(content, opts) returns an SVG element. content is a key of SPRITES or null. */
(function (root) {
  'use strict';
  const COLORS = { k: '#1b2a24', d: '#4d5f59', s: '#8fa19a', w: '#ffffff', r: '#d13b2e', R: '#8f2219', g: '#2f7d43', l: '#6cbf4b', y: '#f2b632', o: '#d9822b', b: '#7a4f32', B: '#a9764c', p: '#e79aa6', c: '#3f9fb5', v: '#6a5a8c' };
  // 12 wide at most, drawn standing on the floor of the jar
  const SPRITES = {
    spider: ['.....dd.....', '.....dd.....', 'k..k.dd.k..k', '.k..kkkk..k.', '..kkkkkkkk..', 'k.krrkkrrk.k', '.kkrkkkkrkk.', '..kkkkkkkk..', '.k.kkkkkk.k.', 'k..k....k..k'],
    weed: ['.....ll.....', '.ll..lg..ll.', '.lgl.lg.lgl.', '..lglggglg..', 'll.gggggg.ll', '.lggrggrggl.', '..gkrggrkg..', '...gggggg...', '..bbggggbb..', '.bbbbbbbbbb.'],
    rat: ['............', '.ss....ss...', 'spps..spps..', 'spssssssps..', '.ssssssss...', '.skrsskrs..d', '.ssssssss..d', '..sswwss..d.', '..sspps..dd.', '..ssssssdd..', '.pp.ss.pp...'],
    star: ['.....yy.....', '.....yy.....', '....yyyy....', 'yyyyyyyyyyyy', '.yywwwwwwyy.', '..ywwkkwwy..', '..ywwkkwwy..', '..yywwwwyy..', '.yyyyyyyyyy.', '.yyy....yyy.', '.y........y.'],
    worm: ['..BBBB......', '.BwBwBB.....', '.BkBkBB.....', '.BBBBBB.....', '..rrBBb.....', '...BBBb.....', '...bBBBbBBb.', '....BBBbBBBb', '.....bBbBBBb'],
    beetle: ['..k......k..', '.kk......kk.', '.k.k....k.k.', '..kkkkkkkk..', '..kyykkyyk..', 'k.kkkkkkkk.k', '.krrrkkrrrk.', 'k.krrkkrrk.k', '.krrrkkrrrk.', 'k.kkkkkkkk.k'],
    mushroom: ['....oooo....', '..oowwoooo..', '.ooowwoooww.', '.ooooooooww.', 'owwooowwoooo', 'owwooowwoooo', '...wwwwww...', '...wkwwkw...', '...wwwwww...', '....wwww....'],
    egg: ['....wwww....', '...wwyyww...', '..wwwyywww..', '..wwwwwwww..', '.wyywwwwyyw.', '.wyywwwwyyw.', '.wwwwyywwww.', '.swwwyywwws.', '..swwwwwws..', '...ssssss...'],
    sprout: ['..lll....ll.', '.lllll..llll', '.llggl.llggl', '..lgggllgg..', '....ggggg...', '.....gg.....', '.....gg.....', '.....gg.....', '..bBbggbBb..', '.bBbbbbbbBb.']
  };
  const BY_VERDICT = { malicious: 'beetle', suspicious: 'mushroom', review: 'egg', clean: 'sprout' };
  const BY_FAMILY = { silentnet: 'spider', weedhack: 'weed', pussyrat: 'rat', stargazers: 'star', fractureiser: 'worm' };
  const NS = 'http://www.w3.org/2000/svg';
  const el = (n, a, kids) => { const e = document.createElementNS(NS, n); for (const k in a) e.setAttribute(k, a[k]); (kids || []).forEach(c => e.appendChild(c)); return e; };
  const rect = (x, y, w, hgt, fill) => el('rect', { x, y, width: w, height: hgt, [/^#|^rgba/.test(fill) ? 'fill' : 'class']: fill });
  function sprite(name, x, floor) {
    const map = SPRITES[name], g = el('g', { class: 'in' }); if (!map) return g;
    map.forEach((row, j) => { for (let i = 0; i < row.length;) { const c = row[i]; let n = 1; while (row[i + n] === c) n++; if (c !== '.') g.appendChild(rect(x + i, floor - map.length + j, n, 1, COLORS[c])); i += n; } });
    return g;
  }
  /** opts: {size: px per pixel, fill: true to add a fillable honey level} */
  function jar(content, opts) {
    opts = opts || {}; const u = opts.size || 4;
    const glass = [rect(3, 8, 14, 15, 'j-in'), rect(2, 8, 16, 14, 'j-in'), rect(4, 6, 12, 2, 'j-in')];
    const level = opts.fill ? el('g', { class: 'j-level' }, [rect(2, 9, 16, 13, '#f2b632'), rect(3, 22, 14, 1, '#f2b632')]) : null;
    const edge = [rect(3, 6, 1, 1, 'j-ed'), rect(16, 6, 1, 1, 'j-ed'), rect(2, 7, 2, 1, 'j-ed'), rect(16, 7, 2, 1, 'j-ed'), rect(1, 8, 1, 14, 'j-ed'), rect(18, 8, 1, 14, 'j-ed'), rect(2, 22, 1, 1, 'j-ed'), rect(17, 22, 1, 1, 'j-ed'), rect(3, 23, 14, 1, 'j-ed')];
    const shine = [rect(3, 10, 1, 6, 'j-sh'), rect(3, 17, 1, 2, 'j-sh')];
    const lid = el('g', { class: 'j-lid' }, [rect(2, 2, 16, 4, '#e0a021'), rect(2, 2, 16, 1, '#ffd766'), rect(2, 5, 16, 1, '#a86d12')].concat([4, 7, 10, 13, 16].map(x => rect(x, 3, 1, 2, '#b97c18'))));
    const s = el('svg', { viewBox: '0 0 20 24', width: 20 * u, height: 24 * u, 'shape-rendering': 'crispEdges', 'aria-hidden': 'true', class: 'jar' }, glass.concat(level || [], sprite(content, 4, 22), shine, edge, lid));
    if (level) { s.level = p => { level.style.clipPath = 'inset(' + (100 - Math.round(p / 100 * 14) / 14 * 100) + '% 0 0 0)'; }; s.level(0); }
    return s;
  }
  root.UJar = { jar, forVerdict: (v, o) => jar(BY_VERDICT[v], o), forFamily: (id, o) => jar(BY_FAMILY[id] || 'beetle', o), forReport(r, o) { const f = r.families.find(x => !x.partial); return f ? this.forFamily(f.id, o) : this.forVerdict(r.verdict.verdict, o); } };
})(window);
