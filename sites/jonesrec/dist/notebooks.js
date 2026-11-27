(() => {
  'use strict';

  const modes = { all: 'Code & output', code: 'Code', output: 'Output' };
  let refocusKey = '';
  let lastQuery = '';

  function element(tag, className, text) {
    const node = document.createElement(tag);
    if (className) node.className = className;
    if (text !== undefined) node.textContent = text;
    return node;
  }

  function route(book, cell, mode = 'all') {
    if (!book) return '#notebooks';
    return '#notebooks/' + [book.id, cell.index, mode].map(encodeURIComponent).join('/');
  }

  function localFile(raw, extensions) {
    if (typeof raw !== 'string' || !raw.trim()) return null;
    try {
      const base = new URL('.', document.baseURI);
      const url = new URL(raw, base);
      if (
        !['https:', 'http:', 'file:'].includes(url.protocol) ||
        url.origin !== base.origin ||
        !url.pathname.startsWith(base.pathname) ||
        url.username ||
        url.password ||
        !extensions.test(url.pathname)
      )
        return null;
      return url.href;
    } catch {
      return null;
    }
  }

  function link(label, url, className, focusKey) {
    const a = element('a', className, label);
    a.href = url;
    if (focusKey) {
      a.dataset.bookFocus = focusKey;
      a.addEventListener('click', (event) => {
        if (!event.ctrlKey && !event.metaKey && !event.shiftKey && a.hash !== location.hash)
          refocusKey = focusKey;
      });
    }
    return a;
  }

  function addIcon(node, name) {
    if (typeof window.JR?.icon !== 'function') return;
    try {
      const glyph = element('span', 'nb-icon');
      glyph.setAttribute('aria-hidden', 'true');
      glyph.innerHTML = window.JR.icon(name) || '';
      if (glyph.childElementCount) node.prepend(glyph);
    } catch {
      /* A text label accompanies each control. */
    }
  }

  function plainSource(cell) {
    return Array.isArray(cell?.code) ? cell.code.join('') : String(cell?.code ?? '');
  }

  function codeBlock(source, className = '') {
    const pre = element('pre', 'codeblock nb-code ' + className);
    const code = element('code');
    if (typeof window.JR?.highlight === 'function') code.innerHTML = window.JR.highlight(source);
    else code.textContent = source;
    pre.append(code);
    return pre;
  }

  function thumbnail(book) {
    const frame = element('div', 'nb-thumbnail');
    const firstImage = book.cells
      .flatMap((cell) => cell.outputs || [])
      .find(
        (output) => output.type === 'image' && localFile(output.src, /\.(?:svg|webp|jpe?g|png|gif)$/i),
      );
    if (firstImage) {
      const img = element('img');
      img.src = localFile(firstImage.src, /\.(?:svg|webp|jpe?g|png|gif)$/i);
      img.alt = '';
      img.loading = 'lazy';
      frame.append(img);
    } else {
      const samples = book.cells.map((cell) =>
        plainSource(cell)
          .split('\n')
          .filter((line) => line.trim() && !/^\s*(?:#|%|import |from |display\(Markdown)/.test(line)),
      );
      let lines = samples.find((lines) =>
        lines.some((line) => /\.guess\(|\.J\(|\.plot\(|\.diagram\(|\.morse\(|\.split\(/.test(line)),
      );
      lines = lines?.length ? lines : samples.find((lines) => lines.length);
      frame.append(codeBlock((lines || [book.filename || '']).slice(0, 4).join('\n'), 'nb-sample'));
    }
    return frame;
  }

  function count(n, noun) {
    return n + ' ' + noun + (n === 1 ? '' : 's');
  }

  function openingCell(cells) {
    return cells.find((cell) => cell.outputs?.length) || cells[0];
  }

  function card(book) {
    const cells = book.cells || [];
    const a = link(
      '',
      cells.length ? route(book, openingCell(cells)) : '#notebooks/' + encodeURIComponent(book.id),
      'nb-card',
    );
    a.append(thumbnail(book));
    const body = element('div', 'nb-card-body');
    const title = element('h2', '', book.title || book.filename);
    body.append(title);
    if (book.description) body.append(element('p', '', book.description));
    body.append(element('span', 'nb-card-meta', count(cells.length, 'example')));
    a.append(body);
    return a;
  }

  function library(container, catalog) {
    const header = element('header', 'nb-header');
    header.append(
      element('h1', 'title', 'Notebook library'),
      element(
        'p',
        'subtitle',
        'Explore the Sage examples behind JonesRec’s knots, operators and diagrams.',
      ),
    );
    const bar = element('div', 'nb-library-toolbar');
    const label = element('label', 'nb-search');
    const input = element('input');
    input.type = 'search';
    input.value = lastQuery;
    input.autocomplete = 'off';
    input.placeholder = 'Search notebooks';
    input.setAttribute('aria-label', 'Search notebooks by title or topic');
    label.append(input);
    addIcon(label, 'search');
    const results = element('span', 'nb-result-count');
    results.setAttribute('aria-live', 'polite');
    results.setAttribute('aria-atomic', 'true');
    bar.append(label, results);
    const grid = element('div', 'nb-grid');
    const covers = catalog.map((book) => ({
      node: card(book),
      words: [book.title, book.id, book.description, ...book.cells.map((cell) => cell.title)]
        .join(' ')
        .toLowerCase(),
    }));
    grid.append(...covers.map((cover) => cover.node));
    const empty = element('div', 'nb-empty');
    empty.append(element('h2', '', 'No matching notebooks'));
    const reset = element('button', 'nb-button', 'Clear search');
    reset.type = 'button';
    reset.addEventListener('click', () => {
      input.value = '';
      filter();
      input.focus();
    });
    empty.append(reset);
    function filter() {
      lastQuery = input.value;
      const terms = lastQuery.trim().toLowerCase().split(/\s+/).filter(Boolean);
      let total = 0;
      for (const cover of covers) {
        cover.node.hidden = !terms.every((term) => cover.words.includes(term));
        if (!cover.node.hidden) total++;
      }
      empty.hidden = total !== 0;
      results.textContent = count(total, 'notebook');
    }
    filter();
    input.addEventListener('input', filter);
    container.append(header, bar, grid, empty);
  }

  function artifact(output, number, cell) {
    if (output.type === 'text') {
      const pre = element('pre', 'nb-output-text');
      pre.tabIndex = 0;
      pre.textContent = String(output.text || '');
      if (typeof output.latex !== 'string' || !output.latex || output.latex === output.text) return pre;
      const block = element('div', 'nb-math-output');
      const latex = element('details', 'nb-tex');
      latex.append(
        element('summary', '', 'LaTeX source'),
        element('pre', 'nb-output-text', output.latex),
      );
      if (pre.textContent) block.append(pre);
      block.append(latex);
      return block;
    }
    const isFrame = output.type === 'interactive';
    const src = localFile(output.src, isFrame ? /\.html?$/i : /\.(?:svg|webp|jpe?g|png|gif)$/i);
    if (!src || (!isFrame && output.type !== 'image')) return null;
    const figure = element('figure', 'nb-figure');
    const name = output.alt || cell.title + ' · output ' + number;
    if (isFrame) {
      const iframe = element('iframe', 'nb-interactive');
      iframe.title = name;
      iframe.setAttribute('sandbox', 'allow-scripts');
      iframe.referrerPolicy = 'no-referrer';
      iframe.loading = 'lazy';
      iframe.src = src;
      figure.append(iframe);
    } else {
      const zoom = link('', src, 'nb-output-image');
      zoom.target = '_blank';
      zoom.rel = 'noopener noreferrer';
      zoom.setAttribute('aria-label', 'Open full-size output: ' + name);
      const img = element('img');
      img.alt = name;
      img.loading = 'lazy';
      img.src = src;
      zoom.append(img);
      figure.append(zoom);
    }
    return figure;
  }

  function section(title) {
    const article = element('section', 'nb-pane');
    const head = element('header', 'nb-pane-head');
    head.append(element('h3', '', title));
    article.append(head);
    return { article, head };
  }

  function reader(container, book, requestedCell, requestedMode) {
    const cells = book.cells || [];
    const selected =
      cells.find((cell) => String(cell.index) === String(requestedCell)) || openingCell(cells);
    const cellIndex = cells.indexOf(selected);
    const cell = cells[cellIndex];
    const mode = Object.hasOwn(modes, requestedMode) ? requestedMode : 'all';
    const crumb = link('Notebook library', '#notebooks', 'nb-back');
    addIcon(crumb, 'book');
    const header = element('header', 'nb-header');
    header.append(crumb, element('h1', 'title', book.title || book.filename));
    if (book.description) header.append(element('p', 'subtitle', book.description));
    container.append(header);
    const filebar = element('div', 'nb-filebar');
    filebar.append(element('code', 'nb-filename', book.filename || book.id + '.ipynb'));
    const download = localFile(book.download, /\.ipynb$/i);
    if (download) {
      const a = link('Download notebook', download, 'nb-button');
      a.download = String(book.filename || book.id + '.ipynb')
        .split('/')
        .pop();
      addIcon(a, 'download');
      filebar.append(a);
    }
    const original = localFile(book.originalDownload, /\.ipynb$/i);
    if (original) {
      const linkToSource = link('Original source', original, 'nb-button');
      linkToSource.download = book.filename;
      filebar.append(linkToSource);
    }
    container.append(filebar);
    if (!cell) {
      container.append(element('p', 'nb-empty', 'This notebook has no exported code cells.'));
      return;
    }
    const toolbar = element('div', 'nb-reader-toolbar');
    const label = element('label', 'nb-cells');
    label.append(element('span', 'nb-control-label', 'Example'));
    const select = element('select');
    select.dataset.bookFocus = 'select';
    cells.forEach((c, i) => {
      const option = element('option', '', i + 1 + '. ' + (c.title || 'Code cell'));
      option.value = c.index;
      option.selected = i === cellIndex;
      select.append(option);
    });
    select.addEventListener('change', () => {
      const c = cells.find((c) => String(c.index) === select.value);
      if (c) {
        refocusKey = 'select';
        location.hash = route(book, c, mode);
      }
    });
    label.append(select);
    const tabs = element('nav', 'nb-modes');
    tabs.setAttribute('aria-label', 'Display options');
    for (const [key, title] of Object.entries(modes)) {
      const a = link(title, route(book, cell, key), 'nb-mode', 'mode-' + key);
      if (key === mode) a.setAttribute('aria-current', 'page');
      tabs.append(a);
    }
    toolbar.append(label, tabs);
    const panel = element('div', 'nb-reader-content');
    panel.append(element('h2', 'nb-cell-title', cell.title || 'Code cell'));
    if (cell.note && typeof cell.note === 'string' && cell.note !== cell.title)
      panel.append(element('p', 'nb-note', cell.note));
    if (mode !== 'output') {
      const { article, head } = section('Sage code');
      const source = plainSource(cell),
        copy = element('button', 'nb-copy', 'Copy code');
      copy.type = 'button';
      addIcon(copy, 'copy');
      copy.addEventListener('click', () => {
        if (window.JR?.copy) {
          window.JR.copy(copy, source);
          return;
        }
        navigator.clipboard
          ?.writeText(source)
          .then(() => {
            copy.textContent = 'Copied';
          })
          .catch(() => {
            copy.textContent = 'Select code to copy';
          });
      });
      head.append(copy);
      const pre = codeBlock(source);
      pre.tabIndex = 0;
      article.append(pre);
      panel.append(article);
    }
    if (mode !== 'code') {
      const { article } = section('Saved output');
      const items = (cell.outputs || []).map((o, i) => artifact(o, i + 1, cell)).filter(Boolean);
      if (items.length) article.append(...items);
      else article.append(element('p', 'nb-no-output', 'This cell has no saved output.'));
      panel.append(article);
    }
    const foot = element('nav', 'nb-cell-nav');
    foot.setAttribute('aria-label', 'Previous and next examples');
    function step(target, label) {
      const key = 'step-' + label;
      if (target) return link(label, route(book, target, mode), 'nb-button', key);
      const disabled = element('button', 'nb-button', label);
      disabled.type = 'button';
      disabled.disabled = true;
      return disabled;
    }
    foot.append(
      step(cells[cellIndex - 1], 'Previous'),
      element('span', '', cellIndex + 1 + ' of ' + cells.length),
      step(cells[cellIndex + 1], 'Next'),
    );
    container.append(toolbar, panel, foot);
  }

  function render(container, catalog, id, cell, mode) {
    const list = Array.isArray(catalog) ? catalog : [];
    const root = element('div', 'nb-app');
    const book = list.find((item) => String(item.id) === String(id));
    if (book) reader(root, book, cell, mode);
    else library(root, list);
    container.replaceChildren(root);
    if (book && refocusKey) {
      const target = [...root.querySelectorAll('[data-book-focus]')].find(
        (n) => n.dataset.bookFocus === refocusKey,
      );
      (target || root.querySelector('select'))?.focus({ preventScroll: true });
    }
    refocusKey = '';
  }
  window.JRBooks = { render };
})();
