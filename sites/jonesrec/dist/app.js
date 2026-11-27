'use strict';
(() => {
  const main = document.querySelector('main');
  const dialog = document.querySelector('#dialog');
  const esc = (x) =>
    String(x ?? '').replace(
      /[&<>"']/g,
      (c) => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;', "'": '&#39;' })[c],
    );
  const shapes = {
    terminal: '<path d="m4 7 5 5-5 5m8 0h7"/>',
    layers: '<path d="m12 3 9 5-9 5-9-5 9-5Zm-9 9 9 5 9-5m-18 4 9 5 9-5"/>',
    expand: '<path d="M8 3H3v5m13-5h5v5M3 16v5h5m13-5v5h-5"/>',
    plus: '<path d="M5 12h14M12 5v14"/>',
    minus: '<path d="M5 12h14"/>',
    book: '<path d="M3 5.5c4-1.5 6-1 9 1 3-2 5-2.5 9-1v13c-4-1.5-6-1-9 1-3-2-5-2.5-9-1zM12 6.5v13"/>',
    copy: '<rect x="8" y="8" width="12" height="13" rx="2"/><path d="M16 8V4a1 1 0 0 0-1-1H4a1 1 0 0 0-1 1v11a1 1 0 0 0 1 1h4"/>',
    code: '<path d="m8 7-5 5 5 5m8-10 5 5-5 5m-3-14-2 18"/>',
    check: '<path d="m4 12 5 5L20 6"/>',
    close: '<path d="m6 6 12 12M18 6 6 18"/>',
    search: '<circle cx="10.5" cy="10.5" r="6.5"/><path d="m16 16 5 5"/>',
    download: '<path d="M12 3v12m-5-5 5 5 5-5M4 16v4h16v-4"/>',
    wave: '<path d="M2 14c3 0 3-7 6-7s3 12 6 12 3-11 8-11"/>',
    grid: '<path d="m2 8 7-4 7 4-7 4-7-4Zm0 0v8l7 4 7-4V8m-7 4v8m7-15 6 3v8l-5 3"/>',
    file: '<path d="M5 3h9l5 5v13H5zM14 3v6h5M8 13h8m-8 4h6"/>',
    chevron: '<path d="m9 5 7 7-7 7"/>',
    output: '<path d="M3 5v9h15m-4-4 4 4-4 4"/>',
  };
  function icon(name) {
    return (
      '<svg class="icon" aria-hidden="true" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.65" stroke-linecap="round" stroke-linejoin="round">' +
      (shapes[name] || shapes.file) +
      '</svg>'
    );
  }
  function highlight(code) {
    const tokens =
      /(#[^\n]*|"(?:\\.|[^"\\\n])*"|'(?:\\.|[^'\\\n])*'|\b(?:from|import|as|for|in|return|def|True|False|None|with|if|else)\b|\b\d+(?:\.\d+)?\b|\b[A-Za-z_]\w*(?=\())/g;
    let html = '',
      end = 0;
    for (const m of String(code).matchAll(tokens)) {
      const t = m[0],
        kind = t.startsWith('#')
          ? 'comment'
          : /^['"]/.test(t)
            ? 'str'
            : /^\d/.test(t)
              ? 'num'
              : /^(from|import|as|for|in|return|def|True|False|None|with|if|else)$/.test(t)
                ? 'kw'
                : 'func';
      html += esc(code.slice(end, m.index)) + '<span class="' + kind + '">' + esc(t) + '</span>';
      end = m.index + t.length;
    }
    return html + esc(code.slice(end));
  }
  async function copy(button, value) {
    try {
      if (navigator.clipboard?.writeText) await navigator.clipboard.writeText(value);
      else {
        const t = document.createElement('textarea');
        t.value = value;
        (dialog.open ? dialog : document.body).append(t);
        t.select();
        const ok = document.execCommand('copy');
        t.remove();
        if (!ok) throw new Error();
      }
      const old = button.innerHTML;
      button.innerHTML = icon('check') + ' Copied';
      document.querySelector('#notice').textContent = 'Code copied';
      setTimeout(() => {
        if (button.isConnected) button.innerHTML = old;
      }, 1400);
    } catch {
      document.querySelector('#notice').textContent =
        'Copy unavailable. Select the code and copy it manually.';
      const pre = button.closest('.codewrap')?.querySelector('pre');
      if (pre) {
        const range = document.createRange();
        range.selectNodeContents(pre);
        getSelection().removeAllRanges();
        getSelection().addRange(range);
      }
    }
  }
  window.JR = { icon, highlight, copy };
  const codes = new Map();
  function codeblock(code, label = 'SageMath') {
    const key = String(codes.size);
    codes.set(key, code);
    return (
      '<div class="codewrap"><div class="codetop"><span>' +
      esc(label) +
      '</span><button type="button" class="copy" data-copy="' +
      key +
      '">' +
      icon('copy') +
      ' Copy</button></div><pre class="codeblock"><code>' +
      highlight(code) +
      '</code></pre></div>'
    );
  }
  function math(s) {
    return esc(s)
      .replace(/\^\(?(-?\d+)\)?/g, '<sup>$1</sup>')
      .replace(/\*/g, ' ')
      .replace(/-/g, '−');
  }
  function knotnum(id) {
    const [a, b] = id.split('_');
    return a + '<sub>' + b + '</sub>';
  }
  const state = {
    knot: '3_1',
    view: 'ribbon',
    tab: 'jones',
    jones: 2,
    habiro: 2,
    op: 'residual',
    zoom: 1,
  };
  const modes = { ribbon: 'Spatial', standard: 'Standard', plat: 'Plat' };
  const tabs = { jones: 'Jones', habiro: 'Habiro', operator: 'Operator', plot: 'Plot' };
  let data = {},
    catalog = [],
    lastSection = null,
    lastNotebook = null;
  const buttons = (choices, selected, attr) =>
    Object.entries(choices)
      .map(
        ([id, title]) =>
          '<button type="button" data-' +
          attr +
          '="' +
          id +
          '" aria-pressed="' +
          (selected === id) +
          '">' +
          esc(title) +
          '</button>',
      )
      .join('');
  function plotHTML() {
    const id = state.knot,
      v = data[id],
      view = state.view,
      z = state.zoom;
    return (
      '<div class="plot" style="--zoom:' +
      z +
      '"><img class="knotart" alt="' +
      esc(
        v.name +
          ' — ' +
          (view === 'ribbon' ? 'shaded knot illustration' : modes[view] + ' diagram from JonesRec'),
      ) +
      '" src="assets/knots/' +
      id +
      '-' +
      view +
      (view === 'ribbon' ? '.webp' : '.svg') +
      '"><div class="plotlabel"><div class="knum">' +
      knotnum(id) +
      '</div><small>' +
      esc(v.name) +
      '</small></div><svg class="axis" aria-hidden="true" viewBox="0 0 40 40" fill="none" stroke="currentColor" stroke-width="1.3"><path d="M8 32h23M8 32V8m0 24 12-12"/><path d="m27 29 4 3-4 3M5 12l3-4 3 4"/></svg><div class="zoom"><button aria-label="Zoom out" data-zoom="-1" ' +
      (z <= 0.75 ? 'disabled' : '') +
      '>' +
      icon('minus') +
      '</button><output>' +
      Math.round(z * 100) +
      '%</output><button aria-label="Zoom in" data-zoom="1" ' +
      (z >= 1.75 ? 'disabled' : '') +
      '>' +
      icon('plus') +
      '</button></div></div><div class="plotfoot"><div class="switch" role="group" aria-label="Knot presentation">' +
      buttons(modes, view, 'view') +
      '</div><span class="crossings">' +
      v.crossings +
      ' crossings</span></div>'
    );
  }
  function inspector() {
    const v = data[state.knot],
      tab = state.tab,
      o = v.operator;
    let title,
      control = '',
      sample,
      out,
      formula = false,
      outLabel = 'Exact output';
    if (tab === 'jones' || tab === 'habiro') {
      const arr = v[tab],
        n = state[tab],
        a = arr.find((x) => x.index === n) || arr[0];
      title = tab === 'jones' ? 'Colored Jones polynomial' : 'Habiro coefficient';
      const variable = tab === 'jones' ? 'n' : 'k';
      control =
        '<div class="stepper"><span>' +
        (tab === 'jones' ? 'Color ' : 'Index ') +
        '<i>' +
        variable +
        '</i></span><div class="stepbuttons"><button aria-label="Decrease ' +
        variable +
        '" data-step="-1" ' +
        (n <= arr[0].index ? 'disabled' : '') +
        '>−</button><output>' +
        a.index +
        '</output><button aria-label="Increase ' +
        variable +
        '" data-step="1" ' +
        (n >= arr[arr.length - 1].index ? 'disabled' : '') +
        '>+</button></div></div>';
      sample = a.code;
      out = a.text;
      formula = true;
    } else if (tab === 'operator') {
      title = 'Jones operator';
      const opts = [
        ['residual', 'Check four residuals'],
        ['summary', 'Summary'],
        ...o.coefficients.map((c) => ['c' + c.degree, 'Coefficient of E^' + c.degree]),
        ['full', 'Full operator'],
      ];
      control =
        '<select aria-label="Operator output" class="opselect" id="op-choice">' +
        opts
          .map(
            ([id, t]) =>
              '<option value="' +
              id +
              '" ' +
              (state.op === id ? 'selected' : '') +
              '>' +
              esc(t) +
              '</option>',
          )
          .join('') +
        '</select>';
      if (state.op === 'full') {
        sample = o.fullCode;
        out = o.fullText;
      } else if (state.op === 'summary') {
        sample = o.code;
        out = o.text;
      } else if (state.op.startsWith('c')) {
        const c = o.coefficients[Number(state.op.slice(1))];
        sample = c.code;
        out = c.text;
        formula = true;
      } else {
        sample = o.residualCode;
        out = o.residualText;
      }
    } else {
      title = 'Knot presentation';
      let mode = state.view === 'plat' ? 'plat' : 'standard';
      sample =
        mode === 'standard'
          ? v.plotCode
          : "from jonesrec import Knot\n\nK = Knot('" + v.id + "')\nK.plot('plat')";
      out = mode === 'standard' ? 'Standard planar diagram' : 'Plat diagram';
      outLabel = 'Sage diagram';
    }
    return (
      '<div class="panelhead"><h2>' +
      icon('code') +
      'Code inspector</h2><span class="sage">SageMath</span></div><div class="insidetabs" role="group" aria-label="Sage example">' +
      buttons(tabs, tab, 'tab') +
      '</div><div class="subrow"><h3>' +
      title +
      '</h3>' +
      control +
      '</div>' +
      codeblock(sample) +
      '<div class="result"><div class="eyebrow">' +
      icon('output') +
      outLabel +
      '</div>' +
      (tab === 'plot'
        ? '<img class="outputplot" src="assets/knots/' +
          v.id +
          '-' +
          (state.view === 'plat' ? 'plat' : 'standard') +
          '.svg" alt="' +
          esc(out) +
          '">'
        : formula
          ? '<div class="resultmath">' + math(out) + '</div>'
          : '<pre class="resultpre">' + esc(out) + '</pre>') +
      '</div>'
    );
  }
  function featured() {
    const picks = [
      ['api_walkthrough', 'book', 'Public API'],
      ['guess_operators', 'wave', 'Recurrences'],
      ['tangle_enhancement', 'grid', 'Tangles'],
    ];
    const matches = picks
      .map(([needle, glyph, topic]) => [
        catalog.find((n) => (n.source || n.filename || '').includes(needle)),
        glyph,
        topic,
      ])
      .filter((x) => x[0]);
    return matches.length
      ? '<section class="libraryblock"><div class="secthead"><h2>Notebook library</h2><a href="#notebooks">View all notebooks</a></div><div class="tiles">' +
          matches
            .map(
              ([n, g, t]) =>
                '<a class="tile" href="#notebooks/' +
                encodeURIComponent(n.id) +
                '"><span class="tilepic">' +
                icon(g) +
                '</span><span><strong>' +
                esc(n.title) +
                '</strong><small>' +
                esc(t) +
                ' · ' +
                n.cells.length +
                ' code cells</small></span></a>',
            )
            .join('') +
          '</div></section>'
      : '<section class="libraryblock"><a href="#notebooks">Open notebook library</a></section>';
  }
  function explorer() {
    const options = Object.entries(data)
      .map(
        ([id, v]) =>
          '<option value="' +
          id +
          '" ' +
          (state.knot === id ? 'selected' : '') +
          '>' +
          esc(
            id.split('_')[0] +
              Array.from(id.split('_')[1], (d) => '₀₁₂₃₄₅₆₇₈₉'[Number(d)]).join('') +
              ' · ' +
              v.name,
          ) +
          '</option>',
      )
      .join('');
    main.innerHTML =
      '<section class="heading"><div><h1 class="title">Knot explorer</h1><p class="subtitle">Explore knot diagrams and exact invariants with the JonesRec SageMath interface.</p></div><label class="knotpick">Select knot<select id="knot-choice">' +
      options +
      '</select></label></section><div class="workgrid"><section class="panel plotpanel"><div class="panelhead"><h2>' +
      icon('layers') +
      'Diagram viewer</h2><button class="iconbtn plain" data-expand aria-label="Enlarge diagram">' +
      icon('expand') +
      '</button></div><div class="plotbody">' +
      plotHTML() +
      '</div></section><section class="panel codepanel" id="inspector">' +
      inspector() +
      '</section></div>' +
      featured();
  }
  function guide() {
    const refs = [
      [
        'Knot presentations',
        'Use the stored Jones plat or the standard planar diagram.',
        "from jonesrec import Knot\n\nK = Knot('4_1')\nK.plot('plat')",
      ],
      [
        'Exact sequences',
        'J starts at color 1 and C starts at index 0. The upper bound of values is exclusive.',
        "from jonesrec import Knot\n\nK = Knot('3_1')\nK.J().values(1, 5)\nK.C().values(0, 4)",
      ],
      [
        'Stored operators',
        'E shifts the sequence index forwards. Q multiplies its nth term by qⁿ, with EQ = qQE.',
        "from jonesrec import Knot\n\nK = Knot('6_1')\nL = K.operator('A')\nL.order()\nL(K.J()).values(1, 5)",
      ],
      [
        'Guessing a recurrence',
        'Run the modular guesser on the selected sequence and inspect its search metadata.',
        "from jonesrec import Knot\n\nK = Knot('4_1')\nL = K.J().guess()\nL.metadata['search']",
      ],
    ];
    main.innerHTML =
      '<div class="heading"><div><h1 class="title">API reference</h1><p class="subtitle">Public SageMath calls used throughout the notebooks.</p></div></div><section class="guidelist entrybody">' +
      refs
        .map(
          ([t, d, c]) =>
            '<article class="panel guideitem"><h2>' +
            esc(t) +
            '</h2><p>' +
            esc(d) +
            '</p>' +
            codeblock(c) +
            '</article>',
        )
        .join('') +
      '</section>';
  }
  function mountPlot(root) {
    if (state.view === 'ribbon') {
      const el = root.querySelector('.plot');
      if (el) window.JROrbit?.mount(el, state.knot);
    }
  }
  function openDialog(title, content, diagram = false) {
    dialog.classList.toggle('diagramdialog', diagram);
    document.querySelector('#dialog-body').innerHTML =
      '<div class="dialogtop"><h2 id="dialog-title">' +
      esc(title) +
      '</h2><button class="iconbtn" data-close aria-label="Close dialog">' +
      icon('close') +
      '</button></div>' +
      content;
    dialog.setAttribute('aria-labelledby', 'dialog-title');
    if (!dialog.open) dialog.showModal();
    if (diagram) mountPlot(dialog);
  }
  function setup() {
    openDialog(
      'Local setup',
      '<div class="dialogcontent"><p>From a JonesRec checkout, install JonesRec and the adjacent Hologuess checkout into the SageMath environment you use for Jupyter.</p>' +
        codeblock('sage -pip install -e ../Hologuess -e .\nsage -n jupyter', 'Shell') +
        '<p>Choose the SageMath kernel when opening a downloaded notebook. Named knots and stored operators use the data in your JonesRec checkout.</p><a class="normal-btn" href="#notebooks" data-dialog-link>Browse notebooks</a></div>',
    );
  }
  function updateWorkspace(redrawPlot = true) {
    const active = document.activeElement;
    const props = ['data-step', 'data-tab', 'data-view', 'data-zoom', 'data-expand'];
    let restore = props.find((a) => active?.hasAttribute(a)),
      val = restore ? active.getAttribute(restore) : null,
      aid = active?.id;
    codes.clear();
    if (redrawPlot) {
      document.querySelector('.plotbody').innerHTML = plotHTML();
      mountPlot(main);
    }
    document.querySelector('#inspector').innerHTML = inspector();
    if (dialog.open && dialog.classList.contains('diagramdialog'))
      openDialog(data[state.knot].name, plotHTML(), true);
    const base = dialog.open ? dialog : main;
    const target = restore
      ? base.querySelector('[' + restore + '="' + CSS.escape(val) + '"]')
      : aid
        ? document.getElementById(aid)
        : null;
    if (target && !target.disabled) target.focus({ preventScroll: true });
    else if (restore && target?.disabled)
      base.querySelector('[' + restore + ']:not(:disabled)')?.focus({ preventScroll: true });
  }
  document.addEventListener('click', (e) => {
    const b = e.target.closest('button,a');
    if (!b) return;
    if (b.matches('.skip')) {
      e.preventDefault();
      main.focus();
      return;
    }
    if (b.id === 'setup') setup();
    else if (b.hasAttribute('data-copy')) copy(b, codes.get(b.dataset.copy));
    else if (b.hasAttribute('data-close') || b.hasAttribute('data-dialog-link')) dialog.close();
    else if (b.hasAttribute('data-expand')) openDialog(data[state.knot].name, plotHTML(), true);
    else if (b.dataset.tab) {
      state.tab = b.dataset.tab;
      const useStandard = state.tab === 'plot' && state.view === 'ribbon';
      if (useStandard) state.view = 'standard';
      updateWorkspace(useStandard);
    } else if (b.dataset.view) {
      state.view = b.dataset.view;
      state.zoom = 1;
      if (state.tab === 'plot' && state.view === 'ribbon') state.tab = 'jones';
      updateWorkspace();
    } else if (b.dataset.zoom) {
      state.zoom = Math.max(0.75, Math.min(1.75, state.zoom + Number(b.dataset.zoom) * 0.25));
      document.querySelectorAll('.plot').forEach((p) => {
        p.style.setProperty('--zoom', state.zoom);
        p.querySelector('.zoom output').textContent = Math.round(state.zoom * 100) + '%';
        p.querySelector('[data-zoom="-1"]').disabled = state.zoom <= 0.75;
        p.querySelector('[data-zoom="1"]').disabled = state.zoom >= 1.75;
      });
    } else if (b.dataset.step) {
      state[state.tab] += Number(b.dataset.step);
      updateWorkspace(false);
    }
  });
  document.addEventListener('change', (e) => {
    if (e.target.id === 'knot-choice') {
      state.knot = e.target.value;
      state.op = 'residual';
      state.zoom = 1;
      history.replaceState(null, '', '#explorer/' + state.knot);
      updateWorkspace();
    } else if (e.target.id === 'op-choice') {
      state.op = e.target.value;
      updateWorkspace(false);
    }
  });
  dialog.addEventListener('click', (e) => {
    if (e.target === dialog) dialog.close();
  });
  function route() {
    if (dialog.open) dialog.close();
    const args = location.hash
      .replace(/^#\/?/, '')
      .split('/')
      .map((s) => {
        try {
          return decodeURIComponent(s);
        } catch {
          return '';
        }
      });
    let [section, id, cell, mode] = args;
    if (!['explorer', 'api', 'notebooks'].includes(section)) section = 'explorer';
    const same = section === 'notebooks' && lastSection === section && id === lastNotebook;
    codes.clear();
    document.querySelectorAll('[data-nav]').forEach((a) => {
      if (a.dataset.nav === section) a.setAttribute('aria-current', 'page');
      else a.removeAttribute('aria-current');
    });
    if (section === 'explorer') {
      if (Object.hasOwn(data, id)) state.knot = id;
      explorer();
      mountPlot(main);
    } else if (section === 'api') guide();
    else if (catalog.length && window.JRBooks) window.JRBooks.render(main, catalog, id, cell, mode);
    else
      main.innerHTML =
        '<div class="heading"><h1>Notebook library</h1></div><p class="entrybody">The notebooks could not be loaded. <button class="normal-btn" onclick="location.reload()">Reload</button></p>';
    document.title =
      (section === 'explorer'
        ? 'Knot explorer'
        : section === 'api'
          ? 'API reference'
          : catalog.find((n) => n.id === id)?.title || 'Notebook library') + ' · JonesRec';
    if (lastSection !== null && !same) {
      window.scrollTo(0, 0);
      main.focus({ preventScroll: true });
    }
    lastSection = section;
    lastNotebook = id;
  }
  async function load(path) {
    if (location.protocol === 'file:' && Object.hasOwn(window.JROfflineAssets || {}, path))
      return window.JROfflineAssets[path];
    const r = await fetch(path);
    if (!r.ok) throw new Error(path);
    return r.json();
  }
  window.JRAssetJSON = load;
  document.querySelector('[data-icon="terminal"]').innerHTML = icon('terminal');
  Promise.all([load('assets/data/knots.json'), load('assets/notebooks/catalog.json').catch(() => [])])
    .then(([knots, books]) => {
      data = knots;
      catalog = books;
      route();
      window.addEventListener('hashchange', route);
    })
    .catch(() => {
      main.innerHTML =
        '<div class="heading"><h1>Knot explorer</h1></div><p class="entrybody">The knot data could not be loaded. <button class="normal-btn" onclick="location.reload()">Reload</button></p>';
    });
})();
