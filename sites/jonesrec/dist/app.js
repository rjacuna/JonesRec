'use strict';
(() => {
  const main = document.querySelector('main');
  const commonNames = {
    '0_1': 'Unknot',
    '3_1': 'Trefoil',
    '4_1': 'Figure-eight knot',
    '5_1': 'Cinquefoil',
    '5_2': 'Three-twist knot',
    '6_1': 'Stevedore knot',
    '7_1': 'Septafoil',
  };
  const labels = {
    jones: 'Jones function',
    ahat: 'Â', epsa: 'ε*(Â)', apoly: 'A-polynomial',
    habiro: 'Habiro coefficients', hhat: 'Ĥ', epsh: 'ε*(Ĥ)',
    lebox: 'Lê’s box', slides: 'Slide relations',
  };
  const seifertInputs = { '0_1': '()', '10_136': '-1 -1 -2 3 -2 1 -2 -2 3 2 2' };
  const mathTabs = {
    ahat: '\\widehat{A}', epsa: '\\varepsilon^*(\\widehat{A})',
    hhat: '\\widehat{H}', epsh: '\\varepsilon^*(\\widehat{H})',
  };
  const leTabs = new Set(['lebox','slides']);
  const classicalTabs = {apoly:'A', epsa:'epsA', epsh:'epsH'};
  const table = window.JRTable || [];
  const knots = new Map(table.map((k) => [k.id, k]));
  const scripts = new Map();
  let revision = 0,
    page = '',
    activeKnot = '',
    activeTab = '',
    cleanup = null;
  let rememberedScroll = 0,
    rememberedId = '';
  const esc = (value) =>
    String(value ?? '').replace(
      /[&<>"']/g,
      (c) => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;', "'": '&#39;' })[c],
    );
  function notation(id) {
    const [crossing, index] = id.split('_');
    return '<span class="mathid">' + esc(crossing) + '<sub>' + esc(index) + '</sub></span>';
  }
  function link(id, tab = 'jones', choice = 'values') {
    return (
      '#record/' +
      encodeURIComponent(id) +
      (tab === 'jones' && choice === 'values' ? '' : '/' + tab) +
      (choice === 'annihilator' ? '/annihilator' : '')
    );
  }
  function script(path) {
    if (!scripts.has(path)) {
      scripts.set(
        path,
        new Promise((resolve, reject) => {
          const el = document.createElement('script');
          el.onload = () => {
            el.remove();
            resolve();
          };
          el.onerror = () => {
            el.remove();
            scripts.delete(path);
            reject(Error('Could not load ' + path));
          };
          el.src = JRDownloads.url(path);
          document.head.append(el);
        }),
      );
    }
    return scripts.get(path);
  }
  function leavePanel() {
    if (cleanup) cleanup();
    cleanup = null;
  }
  function actionsEscape(error) {
    return '<p class="empty" role="status">' + esc(error.message) + '</p>';
  }
  function positionTable(group, fromRecord) {
    requestAnimationFrame(() => {
      if (page !== 'table') return;
      if (fromRecord && rememberedId && (!group || rememberedId.split('_')[0] === group)) {
        const last = main.querySelector('[data-knot="' + rememberedId + '"]');
        last?.focus({ preventScroll: true });
        window.scrollTo(0, rememberedScroll);
        return;
      }
      const knot = group ? table.find((k) => k.crossings === Number(group)) : null;
      if (knot) main.querySelector('[data-knot="' + knot.id + '"]')?.scrollIntoView({ block: 'start' });
      else window.scrollTo(0, 0);
    });
  }
  const bridgeFilter = document.querySelector(".bridge-filter");
  const bridgeSwitch = bridgeFilter.querySelector("input");
  function filterTable() {
    for (const tile of main.querySelectorAll(".tile")) {
      tile.hidden = bridgeSwitch.checked && !knots.get(tile.dataset.knot).twoBridge;
    }
  }
  bridgeSwitch.addEventListener("change", filterTable);
  function showTable(group) {
    bridgeFilter.hidden = false;
    const fromRecord = page === 'record';
    if (page !== 'table') {
      leavePanel();
      page = 'table';
      activeKnot = activeTab = '';
      document.title = 'Rolfsen’s table · JonesRec';
      const cells = table
        .map(
          ({ id, image }, idx) =>
            '<a class="tile" href="' +
            link(id) +
            '" data-knot="' +
            id +
            '" aria-label="Knot ' +
            id.replace('_', ' sub ') +
            (commonNames[id] ? ', ' + esc(commonNames[id]) : '') +
            '"><img alt="" loading="' +
            (idx < 12 ? 'eager' : 'lazy') +
            '" decoding="async" width="220" height="170" draggable="false" src="' +
            esc(image) +
            '">' +
            notation(id) +
            '</a>',
        )
        .join('');
      main.innerHTML = (cells
          ? '<div class="grid">' + cells + '</div>'
          : '<p class="empty">The knot table could not be loaded.</p>');
    }
    filterTable();
    positionTable(group, fromRecord);
  }
  function header(k) {
    const meta = [];
    if (k.alternating != null && k.crossings > 0)
      meta.push(k.alternating ? 'Alternating' : 'Nonalternating');
    if (k.hyperbolic != null) meta.push(k.hyperbolic ? 'Hyperbolic' : 'Nonhyperbolic');
    const pair = window.JRLePresentations?.[k.id];
    const presentation = pair ? '<span>'+katex.renderToString('\\mathfrak{b}('+pair.join(',')+')')+'</span>' : '';
    const preview = 'assets/seifert/' + k.id;
    const viewer = 'https://rjacuna.github.io/SeifertSurface/#' + encodeURIComponent(seifertInputs[k.id] ?? k.id);
    return (
      '<header class="record-top"><div class="record-title"><h1>' +
      notation(k.id) +
      (commonNames[k.id] ? '<span class="common">' + esc(commonNames[k.id]) + '</span>' : '') +
      '</h1><p class="record-meta">' +
      meta.map((m) => '<span>' + esc(m) + '</span>').join('') + presentation +
      '</p></div><a class="record-thumb" href="' + viewer +
      '" target="_blank" rel="noopener" aria-label="Open Seifert surface in SeifertSurface" title="Open in SeifertSurface">' +
      '<img src="' + preview + '.webp?v=20261202e" alt="" width="640" height="640" decoding="async"></a></header>'
    );
  }
  let quantumParameter = 'q';
  function tabLinks(id, tab) {
    const enabled = Object.keys(labels).filter(key=>!leTabs.has(key)||window.JRLePresentations?.[id]);
    return (
      '<nav class="tabs" aria-label="Knot record sections">' +
      enabled
        .map(
          (key) =>
            '<a href="' +
            link(id, key) +
            '" ' +
            (key === tab ? 'aria-current="page"' : '') +
            '>' +
            (mathTabs[key]
              ? katex.renderToString(mathTabs[key])
              : esc(labels[key])) +
            '</a>',
        )
        .join('') +
      '<div class="quantum-parameter" role="group" aria-label="parameter" title="q = t⁻⁴">' +
      '<span>parameter</span><div class="quantum-options">' +
      ['q', 't'].map(parameter => '<button type="button" data-parameter="' + parameter +
        '" aria-pressed="' + (parameter === quantumParameter) + '">' + parameter + '</button>').join('') +
      '</div></div></nav>'
    );
  }
  async function showRecord(id, tab, ticket) {
    const k = knots.get(id),
      wasTable = page === 'table',
      same = page === 'record' && activeKnot === id;
    if (wasTable) {
      rememberedScroll = window.scrollY;
      rememberedId = id;
    }
    leavePanel();
    page = 'record';
    activeKnot = id;
    if (!same) {
      activeTab = '';
      window.scrollTo(0, 0);
      main.replaceChildren(JRDownloads.progress());
    }
    if (!k) {
      main.innerHTML =
        '<section class="error"><h1>Knot outside Rolfsen’s table</h1><a href="#table">Return to the table</a></section>';
      return;
    }
    try {
      await script('objects.js?v=20261203progress');
      await Promise.all([JRObjects.ready(), k.twoBridge ? script('assets/le/presentations.js') : null]);
      if (revision !== ticket) return;
      const pair = window.JRLePresentations?.[id];
      if (leTabs.has(tab) && !pair) tab = 'jones';
      document.title = id + ' · ' + labels[tab] + ' · JonesRec';
      const sameTab = same && activeTab === tab;
      if (!sameTab) {
        const navigatingTabs = same && document.activeElement?.closest('.tabs');
        main.innerHTML = header(k) + tabLinks(id, tab) + '<div id="panel"></div>';
        const choices = main.querySelectorAll('[data-parameter]');
        for (const choice of choices) {
          choice.addEventListener('click', () => {
            if (choice.dataset.parameter === quantumParameter) return;
            quantumParameter = choice.dataset.parameter;
            for (const option of choices) {
              option.setAttribute('aria-pressed',String(option === choice));
            }
            JRObjects.setParameter(main.querySelector('#panel'),quantumParameter);
          });
        }
        if (wasTable) main.focus({ preventScroll: true });
        else if (navigatingTabs)
          main.querySelector('.tabs [aria-current]')?.focus({ preventScroll: true });
      }
      activeTab = tab;
      const host = main.querySelector('#panel');
      if (!sameTab) host.replaceChildren(JRDownloads.progress());
      host.className = 'sheet';
      JRObjects.setParameter(host,quantumParameter);
      cleanup = () => JRObjects.unmount(host);
      if (leTabs.has(tab)) {
        await script('le-explorer.js?v=20261201ah');
        await Promise.all([script('assets/le/'+id+'-explorer.js?v=20261201i'),
          ...(tab==='lebox' ? [script('assets/le/explorer-template.js?v=20261201ac'),
            script('assets/le/insertion-cuts.js?v=20261201y')] : [])]);
        if (revision !== ticket) return;
        await JRLeExplorer.render(host,JRLeRecords[id],pair,tab,window.JRLeInsertionCuts?.[id]);
      } else if (classicalTabs[tab]) {
        await JRObjects.classical(host,id,classicalTabs[tab]);
      } else {
        await JRObjects.mount(host,id,{kind: {jones:'J',ahat:'A',habiro:'C',hhat:'H'}[tab]});
      }
    } catch (err) {
      if (revision !== ticket) return;
      const target = main.querySelector('#panel') || main;
      target.innerHTML =
        actionsEscape(err) + (target === main ? '<a href="#table">Return to the table</a>' : '');
      if (target === main) activeKnot = activeTab = '';
    }
  }
  function route() {
    const ticket = ++revision;
    const [section, key, rawTab, rawChoice] = location.hash.slice(1).split('/');
    if (!['record', 'explorer'].includes(section) || !key) {
      JRDownloads.select(null);
      showTable(section === 'table' ? key : null);
      return;
    }
    bridgeFilter.hidden = true;
    let id;
    try {
      id = decodeURIComponent(key);
    } catch {
      id = key;
    }
    let tab = Object.hasOwn(labels,rawTab) ? rawTab : 'jones';
    if (rawTab === 'hpoly') tab = 'epsh';
    if (rawTab === 'operator' || rawChoice === 'annihilator') tab = rawTab === 'habiro' ? 'hhat' : 'ahat';
    JRDownloads.select(id);
    showRecord(id, tab, ticket);
  }
  document.querySelector('.skip').addEventListener('click', (e) => {
    e.preventDefault();
    main.focus();
  });
  if ('scrollRestoration' in history) history.scrollRestoration = 'manual';
  window.addEventListener('hashchange', route);
  route();
  JRDownloads.preload();
})();
