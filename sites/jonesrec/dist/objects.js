/* Hosted coefficient shards contain individually compressed runs. The portable
   archive wraps the same bytes in classic scripts for file:// browsers. */
(() => {
  'use strict';
  const scriptURL = new URL(document.currentScript.src);
  const base = new URL('assets/objects/', scriptURL);
  const offlineBase = new URL('assets/offline-objects/', scriptURL);
  const pending = new Map();
  const assets = new Map();
  const mounts = new WeakMap();
  const families = {
    jones: {values:'J', annihilator:'A', name:'Jones'},
    habiro: {values:'C', annihilator:'H', name:'Habiro'}
  };
  const tableGroups = new Map();
  async function tableData(knot, stored) {
    if (!/^([3-9]|10)_\d+$/.test(knot)) return null;
    const group = stored ? knot : 'first-colors';
    if (!tableGroups.has(group)) {
      const decoded = load('table/' + group).then(async encoded => {
        const bytes = Uint8Array.from(atob(encoded), c => c.charCodeAt(0));
        const stream = new Blob([bytes]).stream().pipeThrough(new DecompressionStream('gzip'));
        return new Response(stream).json();
      }).catch(error => { tableGroups.delete(group); throw error; });
      tableGroups.set(group,decoded);
      if (tableGroups.size > 3) tableGroups.delete(tableGroups.keys().next().value);
    }
    return (await tableGroups.get(group))[knot];
  }


  window.JRObjectAsset = (key, value) => {
    assets.set(key, value);
    // The manifest is shared across the atlas. Keep recent knot data only.
    if (assets.size > 12) {
      const oldest = [...assets.keys()].find(k => k !== 'manifest' && k !== key && !pending.has(k));
      if (oldest) assets.delete(oldest);
    }
  };

  function load(key, directory = base) {
    if (assets.has(key)) return Promise.resolve(assets.get(key));
    if (pending.has(key)) return pending.get(key);
    if (!JRDownloads.offline && directory === base) {
      const address = JRDownloads.url(new URL(key + '.js', base));
      const promise = JRDownloads.request(address).then(buffer => {
        const text = new TextDecoder().decode(buffer).trim();
        const prefix = 'JRObjectAsset(' + JSON.stringify(key) + ',';
        if (!text.startsWith(prefix) || !text.endsWith(');')) throw Error('Invalid atlas record.');
        const value = JSON.parse(text.slice(prefix.length,-2));
        JRObjectAsset(key,value);
        return value;
      }).finally(() => pending.delete(key));
      pending.set(key,promise);
      return promise;
    }
    const promise = new Promise((resolve, reject) => {
      const script = document.createElement('script');
      const source = new URL(key + '.js', directory);
      if (key.startsWith('classical/')) source.search = scriptURL.search;
      script.src = source;
      function finish(error) {
        script.remove();
        pending.delete(key);
        if (error) reject(error);
        else resolve(assets.get(key));
      }
      script.onload = () => finish(assets.has(key) ? null : Error('The object shard is incomplete.'));
      script.onerror = () => finish(Error('The stored mathematics could not be loaded.'));
      document.head.append(script);
    });
    pending.set(key, promise);
    return promise;
  }

  let renderer;
  function ready() {
    if (window.katex) return Promise.resolve();
    if (!renderer) renderer = new Promise((resolve, reject) => {
      const script = document.createElement('script');
      script.src = new URL('vendor/katex.min.js', base);
      script.onload = resolve;
      script.onerror = () => { renderer = null; reject(Error('The mathematics renderer could not be loaded.')); };
      document.head.append(script);
    });
    return renderer;
  }

  function node(tag, cls, text) {
    const el = document.createElement(tag);
    if (cls) el.className = cls;
    if (text !== undefined) el.textContent = text;
    return el;
  }

  const quantumParameters = new WeakMap();

  function bracketParameter(tex) {
    return tex.replace(/\\[a-zA-Z]+|q(?:\^\{([^{}]+)\}|\^([a-zA-Z0-9]))?/g,
      (match,group,single) => {
        if (match[0] === '\\') return match;
        const exponent = group ?? single ?? '1';
        const numeric = exponent.match(/^(-?\d+)(?:\/(\d+))?$/);
        if (numeric) return degreePower('t',-4*Number(numeric[1])/Number(numeric[2] ?? 1));
        const negative = exponent.startsWith('-');
        const unsigned = negative ? exponent.slice(1) : exponent;
        const factor = /^[a-zA-Z]$/.test(unsigned) ? unsigned : '\\left(' + unsigned + '\\right)';
        return 't^{' + (negative ? '4' : '-4') + factor + '}';
      });
  }

  function bracketOperator(tex) {
    return bracketParameter(tex).replace(/\\[a-zA-Z]+|Q(?:\^\{(-?\d+)\})?|E/g, (match, exponent) => {
      if (match[0] === 'Q') return degreePower('M', 2 * Number(exponent ?? 1));
      return match === 'E' ? 'L' : match;
    });
  }

  function renderFormula(element, parameter) {
    const value = parameter === 't' ? element.dataset.bracketTex : element.dataset.tex;
    window.katex.render(value, element, {displayMode:false, throwOnError:true, trust:false});
  }

  function formulaRenderer(host, convert = bracketParameter) {
    return (tex, bracketTex = convert(tex), tag = 'div') => {
      const wrapper = node(tag,'jr-formula');
      wrapper.dataset.tex = tex;
      wrapper.dataset.bracketTex = bracketTex;
      renderFormula(wrapper,quantumParameters.get(host));
      return wrapper;
    };
  }

  function setParameter(host, parameter) {
    quantumParameters.set(host,parameter);
    for (const element of host.querySelectorAll('.jr-formula[data-tex]')) {
      renderFormula(element,parameter);
    }
    for (const details of host.querySelectorAll('.jr-operator')) {
      details.dispatchEvent(new Event('parameterchange'));
    }
  }

  function additiveTerms(tex) {
    let depth = 0, start = 0;
    const terms = [];
    for (let i = 0; i < tex.length; i++) {
      if ('{(['.includes(tex[i])) depth++;
      if ('})]'.includes(tex[i])) depth--;
      if (!depth && i > start && /[+-]/.test(tex[i]) && tex[i-1] !== '^') {
        terms.push(tex.slice(start,i).trim());
        start = i;
      }
    }
    terms.push(tex.slice(start).trim());
    return terms;
  }

  function literatureTex(line) {
    return line.replace(/\\[a-zA-Z]+|t/g, token => token === 't' ? 'b' : token);
  }

  function literature(record, formula) {
    const [lines,[citation,url]] = record;
    const section = node('section');
    const typeset = line => formula(literatureTex(line));
    section.append(typeset(lines[0]));
    if (lines.length > 1) {
      const definitions = node('details','jr-expansion');
      definitions.append(node('summary',null,'Formula details'));
      for (const line of lines.slice(1)) definitions.append(typeset(line));
      section.append(definitions);
    }
    const source = node('a','jr-note',citation);
    source.href = url;
    section.append(source);
    return section;
  }

  function button(text, label, click, disabled = false) {
    const el = node('button', 'jr-button', text);
    el.type = 'button';
    el.setAttribute('aria-label', label);
    el.disabled = disabled;
    el.addEventListener('click', click);
    return el;
  }

  const binaryShards = new Map();
  async function objectBytes(key, index) {
    if (JRDownloads.offline) {
      const encoded = (await load(key,offlineBase))[index];
      return Uint8Array.from(atob(encoded), c => c.charCodeAt(0));
    }
    if (!binaryShards.has(key)) {
      const result = JRDownloads.request(JRDownloads.url(new URL(key+'.bin',base)))
        .catch(error => { binaryShards.delete(key); throw error; });
      binaryShards.set(key,result);
      if (binaryShards.size>4) binaryShards.delete(binaryShards.keys().next().value);
    }
    const blob = await binaryShards.get(key);
    const header = new DataView(blob);
    const count = header.getUint32(0,true);
    if (index>=count || 4*(count+2)>blob.byteLength) throw Error('Invalid coefficient shard.');
    const from = header.getUint32(4*(index+1),true), to = header.getUint32(4*(index+2),true);
    if (from<4*(count+2) || to<=from || to>blob.byteLength) throw Error('Invalid coefficient offsets.');
    return new Uint8Array(blob,from,to-from);
  }

  async function part(knot, ref) {
    const [shard,index] = ref;
    const binary = await objectBytes(knot + '/p' + shard,index);
    const stream = new Blob([binary]).stream().pipeThrough(new DecompressionStream('gzip'));
    const runs = await new Response(stream).json();
    const terms = [];
    for (const [first, coefficients] of runs) {
      let e = first;
      for (const c of coefficients.split(',')) {
        if (c !== '0') terms.push([e,c]);
        e++;
      }
    }
    return terms;
  }

  async function recurrenceGroups(knot, operator, checkActive) {
    const groups = Array.from({length:operator.order+1}, () => []);
    for (const [b, degree] of Object.entries(operator.degrees)) {
      for (const [j, record] of Object.entries(degree)) {
        for (const ref of (record.terms ? [null] : record.parts)) {
          checkActive();
          const terms = record.terms ?? await part(knot,ref);
          for (const [e, c] of terms) groups[b].push([Number(j),e,c]);
        }
      }
    }
    return groups;
  }

  function laurentPage(terms, initial) {
    return terms.map(([e,c], i) => {
      const negative = c.startsWith('-');
      const magnitude = negative ? c.slice(1) : c;
      const sign = negative ? '-' : (i || !initial ? '+' : '');
      if (e === 0) return sign + magnitude;
      const power = Math.abs(e) === 1 ? 'q' : 'q^{' + Math.abs(e) + '}';
      return sign + (e < 0 ? '\\frac{' + magnitude + '}{' + power + '}' :
        (magnitude === '1' ? '' : magnitude) + power);
    }).join(' ');
  }

  function errorMessage(holder, error, retry) {
    holder.replaceChildren(node('p','jr-note',error.message),button('Retry','Retry loading stored mathematics',retry));
  }


  const archives = new Map();
  let localWorkerSource;
  let removals;

  function stopArchive(host) {
    const archive = archives.get(host);
    if (archive) {
      archives.delete(host);
      archive.close();
      if (!archives.size && removals) {
        removals.disconnect();
        removals = null;
      }
    }
  }

  function unmount(host) {
    mounts.delete(host);
    stopArchive(host);
    stopEvaluator(host);
  }

  const evaluators = new WeakMap();

  function stopEvaluator(host) {
    const evaluator = evaluators.get(host);
    if (evaluator) {
      evaluators.delete(host);
      evaluator.close();
    }
  }

  function openEvaluator(host) {
    if (evaluators.has(host)) return evaluators.get(host);
    let worker, url, pending, connection;
    let closed = false;
    const seeded = {J:new Set(), C:new Set()};
    const abort = () => new DOMException('Evaluation stopped.','AbortError');
    async function connect() {
      let source = new URL('evaluator/worker.js',base);
      source.search = scriptURL.search;
      if (location.protocol === 'file:') {
        const script = await load('evaluator-offline',offlineBase);
        if (closed) throw abort();
        url = URL.createObjectURL(new Blob([script],{type:'text/javascript'}));
        source = url;
      }
      worker = new Worker(source);
      worker.onmessage = ({data}) => {
        if (!pending) return;
        if (data.progress) {
          pending.progress(...data.progress);
          return;
        }
        const {resolve,reject} = pending;
        pending = null;
        if (data.error) reject(Error(data.error));
        else resolve(data.terms);
      };
      worker.onerror = () => {
        const waiting = pending;
        pending = null;
        if (evaluators.get(host) === evaluator) stopEvaluator(host);
        waiting?.reject(Error('The exact polynomial evaluator could not complete the request.'));
      };
    }
    const evaluator = {
      seeded,
      recurrenceReady:false,
      close() {
        closed = true;
        worker?.terminate();
        if (url) URL.revokeObjectURL(url);
        pending?.reject(abort());
        pending = null;
      },
      async evaluate(request,progress) {
        if (closed) throw abort();
        await (connection ??= connect());
        if (closed) throw abort();
        const terms = await new Promise((resolve,reject) => {
          pending = {resolve,reject,progress};
          worker.postMessage({id:1,...request});
        });
        for (const [color] of request.seeds) seeded.J.add(color);
        for (const [color] of request.habiroSeeds ?? []) seeded.C.add(color);
        for (const [color] of request.recurrenceSeeds ?? []) seeded[request.kind].add(color);
        if (terms) seeded[request.kind].add(request.index);
        if (request.recurrence) evaluator.recurrenceReady = true;
        return terms;
      }
    };
    evaluators.set(host,evaluator);
    return evaluator;
  }

  function fileWorkerSource() {
    if (!localWorkerSource) localWorkerSource = new Promise((resolve,reject) => {
      const script = document.createElement('script');
      script.src = new URL('habiro-worker.js',base);
      script.onload = () => { script.remove(); resolve(window.JRHabiroWorkerSource); };
      script.onerror = () => { script.remove(); localWorkerSource=null; reject(Error('The archive decoder could not be loaded.')); };
      document.head.append(script);
    });
    return localWorkerSource;
  }

  function openArchive(host, codec, n, meta) {
    const old = archives.get(host);
    if (old && old.n === n) return old;
    stopArchive(host);
    let worker, url, closed=false, sequence=0, needsInit=true;
    const pending = new Map();
    const abort = () => new DOMException('Archive closed.','AbortError');
    function close() {
      closed=true;
      if (worker) worker.terminate();
      if (url) URL.revokeObjectURL(url);
      for (const request of pending.values()) request.reject(abort());
      pending.clear();
    }
    const readyWorker = (async () => {
      let source = new URL('habiro-worker.js',base);
      if (location.protocol === 'file:') {
        const code = await fileWorkerSource();
        if (closed) throw abort();
        url = URL.createObjectURL(new Blob([code],{type:'text/javascript'}));
        source = url;
      }
      worker = new Worker(source);
      worker.onmessage = ({data}) => {
        const request = pending.get(data.id);
        if (!request) return;
        if (data.progress) { request.progress(data.progress); return; }
        pending.delete(data.id);
        if (data.error) request.reject(Error(data.error));
        else request.resolve(data.terms);
      };
      worker.onerror = () => {
        for (const request of pending.values()) request.reject(Error('The archive worker could not read this color.'));
        pending.clear();
        if (archives.get(host) === archive) stopArchive(host);
      };
    })();
    const archive = {n,close, async read(start,amount,progress) {
      await readyWorker;
      if (closed) throw abort();
      const id = ++sequence;
      return new Promise((resolve,reject) => {
        pending.set(id,{resolve,reject,progress});
        worker.postMessage({id,init:needsInit?{n,codec,meta}:null,start,amount});
        needsInit=false;
      });
    }};
    archives.set(host,archive);
    if (!removals) {
      removals = new MutationObserver(() => {
        for (const container of archives.keys()) if (!container.isConnected) unmount(container);
      });
      removals.observe(document.body,{childList:true,subtree:true});
    }
    return archive;
  }

  function degreePower(symbol, exponent) {
    return exponent === 0 ? '' : exponent === 1 ? symbol : symbol + '^{' + exponent + '}';
  }

  function operatorActions(kind, formula) {
    const actions = node('p','jr-operator-actions');
    const index = kind === 'A' ? 'n' : 'k';
    const sequence = kind === 'A' ? 'J' : 'C';
    const value = sequence + '(' + index + ')';
    const shifted = sequence + '(' + index + '+1)';
    const inline = (tex, bracketTex) => formula(tex,bracketTex,'span');
    actions.append(
      'On the ' + (kind === 'A' ? 'Jones function' : 'Habiro coefficients') + ', the operators ',
      inline('Q','M'),
      ' and ',
      inline('E','L'),
      ' act by ',
      inline('Q\\,' + value + '=q^' + index + '\\,' + value,
        'M\\,' + value + '=t^{-2' + index + '}\\,' + value),
      ' and ',
      inline('E\\,' + value + '=' + shifted, 'L\\,' + value + '=' + shifted),
      ', respectively.'
    );
    return actions;
  }

  function continuationMark(edge) {
    const mark = node('span','jr-integer-mark jr-integer-mark-' + edge);
    mark.setAttribute('aria-hidden','true');
    return mark;
  }

  function mathHeader(...explanation) {
    const header = node('div','jr-math-header');
    const context = node('div','jr-math-context');
    const legend = node('p','jr-note jr-integer-legend');
    legend.hidden = true;
    legend.append(continuationMark('end'), continuationMark('start'),
      'The dots mark where an integer continues on the next line.');
    context.append(...explanation);
    header.append(context,legend);
    return header;
  }

  async function showInline(view, reader, count, current, retry, formula) {
    const previewCount = 96;
    const batchSize = 1024;
    const details = node('details','jr-operator');
    const summary = node('summary');
    const inline = node('span','jr-operator-inline');
    const line = node('span','jr-operator-line');
    const ellipsis = node('span','jr-operator-ellipsis','…');
    const expanded = node('div','jr-operator-terms');
    const full = node('div','jr-wrap');
    const more = button('Show more terms','Show more terms',appendTerms);
    more.hidden = true;
    inline.append(line,ellipsis,full);
    summary.append(inline);
    expanded.append(more);
    details.append(summary,expanded);

    const initial = [];
    const longIntegers = [];
    let rendered = 0;
    for (let i = 0; i < Math.min(previewCount,count); i++) {
      const item = await reader.next();
      if (!current()) return;
      if (item.done) throw Error('The stored expression is incomplete.');
      initial.push(item.value);
      line.append(formula(item.value));
    }
    view.replaceChildren(details);
    let lastWidth = -1;
    let lastExpandedWidth = -1;

    function updateLegend() {
      const panel = view.closest('#panel');
      const legend = panel?.querySelector('.jr-integer-legend');
      if (legend) legend.hidden = !panel.querySelector('.jr-operator[open] .jr-continued-integer');
    }

    function layoutLongIntegers() {
      const width = full.clientWidth;
      if (!width || width === lastExpandedWidth) return;
      lastExpandedWidth = width;
      for (const {holder, original, lines, sign, digits, suffix} of longIntegers) {
        const math = original.querySelector('.katex-html');
        const naturalWidth = math.getBoundingClientRect().width;
        const wrap = naturalWidth > width;
        holder.classList.toggle('jr-continued-integer',wrap);
        lines.replaceChildren();
        if (!wrap) continue;

        // KaTeX's digits are half an em wide. Leave room for the continuation
        // marks at both ends and for the variable powers on the final line.
        const em = parseFloat(getComputedStyle(original.querySelector('.katex')).fontSize);
        const digitWidth = em / 2;
        const surroundingWidth = Math.max(0,naturalWidth - digits.length*digitWidth);
        const step = Math.max(1,Math.floor((width - surroundingWidth - 2*em)/digitWidth));
        for (let start=0;start<digits.length;start+=step) {
          const end = Math.min(start+step,digits.length);
          const line = node('div','jr-integer-line');
          if (start > 0) line.append(continuationMark('start'));
          line.append(formula((start === 0 ? sign : '') + digits.slice(start,end) +
            (end === digits.length ? suffix : '')));
          if (end < digits.length) line.append(continuationMark('end'));
          lines.append(line);
        }
      }
      updateLegend();
    }

    function measure() {
      if (!current()) {
        observer.disconnect();
        return;
      }
      const width = details.clientWidth;
      if (details.open) {
        layoutLongIntegers();
        return;
      }
      if (width === lastWidth) return;
      lastWidth = width;
      details.classList.add('jr-operator-fits');
      const overflow = count > previewCount || line.scrollWidth > line.clientWidth;
      details.classList.toggle('jr-operator-fits',!overflow);
      ellipsis.hidden = !overflow;
      summary.tabIndex = overflow ? 0 : -1;
      if (overflow) summary.setAttribute('aria-label','Expand expression');
      else summary.removeAttribute('aria-label');
    }
    const observer = new ResizeObserver(measure);
    observer.observe(details);
    details.addEventListener('parameterchange',() => {
      lastWidth = -1;
      lastExpandedWidth = -1;
      measure();
    });

    details.addEventListener('toggle',() => {
      summary.setAttribute('aria-label',details.open ? 'Collapse expression' : 'Expand expression');
      if (details.open && !rendered && !more.disabled) appendTerms();
      if (!details.open) lastWidth = -1;
      updateLegend();
    });

    async function appendTerms() {
      more.disabled = true;
      more.before(JRDownloads.progress());
      try {
        const terms = rendered === 0 ? initial.slice() : [];
        const limit = Math.min(rendered+batchSize,count);
        while (rendered+terms.length < limit) {
          const item = await reader.next();
          if (!current()) return;
          if (item.done) throw Error('The stored expression is incomplete.');
          terms.push(item.value);
        }
        for (const tex of terms) {
          const fraction = tex.match(/^([+-]?)\s*\\frac\{(-?\d{24,})\}\{q(?:\^\{(\d+)\})?\}$/);
          let inlineTex = tex;
          if (fraction) {
            const [,outerSign,numerator,exponent = '1'] = fraction;
            const sign = numerator.startsWith('-') ? (outerSign === '-' ? '+' : '-') : outerSign;
            inlineTex = sign + numerator.replace(/^-/,'') + 'q^{-' + exponent + '}';
          }
          const original = formula(inlineTex);
          const integer = inlineTex.match(/^([+-]?)\s*(\d{24,})(.*)$/);
          if (!integer) {
            full.append(original);
            continue;
          }
          const [,sign,digits,suffix] = integer;
          const holder = node('div','jr-long-integer');
          const lines = node('div','jr-integer-lines');
          original.classList.add('jr-integer-original');
          holder.append(original,lines);
          full.append(holder);
          longIntegers.push({holder,original,lines,sign,digits,suffix});
        }
        lastExpandedWidth = -1;
        layoutLongIntegers();
        rendered += terms.length;
        more.hidden = rendered >= count;
      } catch (error) {
        if (current()) errorMessage(expanded,error,retry);
      } finally {
        expanded.querySelector('.jr-loading')?.remove();
        more.disabled = false;
      }
    }
  }

  function operatorExport(host, kind, groups, name = kind + 'hat') {
    const bracket = quantumParameters.get(host) === 't';
    return {type:'operator', name, label:'\\widehat{' + kind + '}',
      variables:bracket ? ['t','M'] : ['q','Q'], shift:bracket ? 'L' : 'E', scale:bracket ? -2 : 1,
      groups:groups.map(group => group.map(([m,p,c]) => bracket ? [-4*p,2*m,c] : [p,m,c]))};
  }

  function exportRow(container, label, read) {
    const display = node('div');
    container.append(display);
    JRCopy.attach(container,label,read);
    return display;
  }

  async function showOperator(view, knot, op, kind, current, formula, host) {
    const symbol = '\\widehat{' + kind + '}';
    const digits = n => n.toLocaleString('en-US');
    const row = node('div');
    view.replaceChildren(node('p','jr-detail','Order ' + op.order + ' · ' + digits(op.terms) + ' terms'),row);
    const expression = exportRow(row,kind + '-annihilator',async check =>
      operatorExport(host,kind,await recurrenceGroups(knot,op,check)));
    const render = () => {
      expression.replaceChildren(JRDownloads.progress());
      return showInline(expression,monomials(),op.terms+1,current,render,formula);
    };
    await render();

    async function* monomials() {
      yield symbol + '=';
      let first = true;
      for (const [e, qDegrees] of Object.entries(op.degrees)) {
        for (const [q, record] of Object.entries(qDegrees)) {
          const suffix = degreePower('Q',Number(q)) + degreePower('E',Number(e));
          const chunks = record.terms ? [record.terms] : (record.parts || []);
          for (const chunk of chunks) {
            const terms = record.terms || await part(knot,chunk);
            if (!current()) return;
            for (const [power, coefficient] of terms) {
              const negative = coefficient.startsWith('-');
              const sign = negative ? '-' : first ? '' : '+';
              const magnitude = negative ? coefficient.slice(1) : coefficient;
              const variables = degreePower('q',power) + suffix;
              yield sign + (magnitude === '1' && variables ? '' : magnitude) + variables;
              first = false;
            }
          }
        }
      }
    }
  }

  async function mount(host, knot, options = {}) {
    unmount(host);
    const state = {};
    mounts.set(host, state);
    const current = () => mounts.get(host) === state;
    const name = options.family || (['C','H'].includes(options.kind) ? 'habiro' : 'jones');
    const family = families[name];
    if (!family) throw Error('Unknown sequence family.');
    const mode = options.view || (['A','H'].includes(options.kind) ? 'annihilator' : 'values');
    if (!['values','annihilator'].includes(mode)) throw Error('Unknown sequence view.');
    const kind = family[mode];
    const view = node('div','jr-object-view');
    const root = node('div','jr-objects');
    root.append(view);
    host.replaceChildren(root);
    view.append(JRDownloads.progress());
    const retry = () => mount(host,knot,options);
    const formula = formulaRenderer(host, mode === 'annihilator' ? bracketOperator : bracketParameter);
    function operatorCard() {
      const card = node('section','sheet jr-operator-card');
      host.classList.remove('sheet');
      view.replaceChildren(mathHeader(operatorActions(kind,formula)),card);
      return card;
    }
    try {
      if (knot === '0_1' && mode === 'annihilator') {
        await ready();
        if (!current()) return;
        const card = operatorCard();
        const generators = kind === 'A' ?
          [['Ahat','\\widehat A=E-1',[[[0,0,'-1']],[[0,0,'1']]]]] :
          [['HhatE','EC=0',[[],[[0,0,'1']]]],['HhatQ','(Q-1)C=0',[[[0,0,'-1'],[1,0,'1']]]]];
        for (const [name,tex,groups] of generators) {
          const row = node('div');
          card.append(row);
          exportRow(row,name,() => ({...operatorExport(host,kind,groups,name),label:'\\mathrm{' + name + '}'}))
            .append(formula(tex));
        }
        return;
      }
      const catalog = await load('manifest');
      if (!current()) return;
      if (catalog.knotInfoMirrors?.includes(knot)) {
        root.append(node('p','jr-note','JonesRec uses the mirror of the KnotInfo diagram for this knot.'));
      }
      const literatureEntry = mode === 'values' ? (await load('formulas'))[knot] : null;
      if (!current()) return;
      const entry = catalog.knots[knot];
      const [stored, extra] = await Promise.all([
        entry ? load(knot + '/meta') : null,
        mode === 'values' && knot !== '0_1' && (!entry || kind === 'C') ? tableData(knot, entry) : null
      ]);
      if (!current()) return;
      const data = {
        ...stored,
        J: {...extra?.J,...stored?.J},
        C: {...extra?.C,...stored?.C},
        operators: stored?.operators || {}
      };
      if (knot === '0_1' && mode === 'values') {
        for (let i=0;i<10;i++) {
          if (kind === 'J') data.J[i+1] = {n:1,tex:'1',terms:[[0,'1']]};
          else data.C[i] = {n:1,tex:i === 0 ? '1' : '0',terms:i === 0 ? [[0,'1']] : []};
        }
      }
      const indices = Object.keys(data[kind] || {}).map(Number).sort((a,b) => a-b);
      const evaluatorSpec = knot === '0_1' ? {method:'unknot'} : literatureEntry?.evaluator;
      if (!current()) return;
      if (mode === 'annihilator' && !data.operators[kind]) {
        const subject = mode === 'annihilator' ? family.name + ' annihilator' : family.name + ' values';
        const message = node('p','jr-note','No ' + subject + ' recorded for this knot.');
        if (mode === 'annihilator') {
          await ready();
          if (current()) operatorCard().append(message);
        } else {
          view.replaceChildren(message);
        }
        return;
      }
      await ready();
      if (!current()) return;
      if (mode === 'values') {
        const table = node('table','jr-values');
        table.setAttribute('aria-label',family.name + ' values');
        const body = table.createTBody();
        view.replaceChildren();
        const header = mathHeader();
        const context = header.querySelector('.jr-math-context');
        const jonesNote = literatureEntry?.jonesNote;
        const closedForm = literatureEntry?.J;
        let values = view;
        view.append(header);
        if (kind === 'C') {
          const definition = node('p','jr-habiro-definition');
          const inline = tex => formula(tex,undefined,'span');
          definition.append(
            'The Habiro coefficients are the unique Laurent polynomials satisfying ',
            inline('J(n)=\\sum_{k=0}^{n-1}C(k)\\sigma_k(n)'),
            ', where ',
            inline('\\sigma_k(n)=\\prod_{j=1}^k\\bigl(q^n+q^{-n}-(q^j+q^{-j})\\bigr)'),
            ' and ',
            inline('\\sigma_0(n)=1'),
            '.'
          );
          context.append(definition);
        } else if (jonesNote) {
          const [citation,url] = jonesNote;
          const note = node('p','jr-jones-source');
          const source = node('a',null,citation);
          source.href = url;
          note.append('There is a closed form formula available due to Takata for 2-bridge knots. See ',source,'.');
          context.append(note);
        } else if (closedForm || knot === '0_1') {
          const closed = node('details','jr-expansion jr-closed-form');
          const title = node('summary',null,'Closed form formula');
          closed.append(title);
          closed.addEventListener('toggle',() => {
            if (!closed.open || closed.children.length > 1) return;
            const row = node('div');
            closed.append(row);
            const tex = 'J(n)=1,\\qquad n\\ge 1';
            exportRow(row,'closed form',() => ({
              type:'formula',
              tex:(closedForm ? closedForm[0].map(literatureTex) : [tex]).map(line =>
                quantumParameters.get(host) === 't' ? bracketParameter(line) : line).join('\n')
            })).append(closedForm ? literature(closedForm,formula) : formula(tex));
          });
          context.append(closed);
        }
        if (kind === 'C' || jonesNote) {
          host.classList.remove('sheet');
          values = node('section','sheet');
          view.append(values);
        }
        values.append(table);
        let printed = 0, evaluating = false;
        const more = button('Load more','Load more values',addRows);
        const status = node('p','jr-note jr-evaluation-status');
        const stop = button('Stop','Stop evaluation',() => {
          stopEvaluator(host);
          stopArchive(status);
        });
        status.setAttribute('role','status');
        stop.hidden = true;
        function appendRow(color, record) {
          const row = body.insertRow();
          const cell = row.insertCell();
          let count = record.n;
          const inlineTerms = record.tex !== undefined ? additiveTerms(record.tex) :
            !count ? ['0'] : null;
          if (inlineTerms) count = inlineTerms.length;
          const label = kind + '(' + color + ')';
          const display = exportRow(cell,label,async check => {
            const terms = [];
            for await (const [exponent,c] of coefficients(check)) {
              terms.push([exponent,c]);
            }
            const bracket = quantumParameters.get(host) === 't';
            return {type:'polynomial', name:kind+color, label, variables:[bracket ? 't' : 'q'],
              terms:bracket ? terms.map(([e,c])=>[-4*e,c]) : terms};
          });
          async function* coefficients(check = () => {}) {
            if (record.sha256) {
              const archive = openArchive(cell,data.habiroCodec,color,record);
              for (let start=0;start<record.n;start+=128) {
                check();
                yield* await archive.read(start,Math.min(128,record.n-start),()=>{});
              }
            } else if (record.terms) {
              yield* record.terms;
            } else {
              for (const ref of record.parts || []) {
                check();
                yield* await part(knot,ref);
              }
            }
          }
          async function* terms() {
            yield label+'=';
            if (inlineTerms) {
              yield* inlineTerms;
              return;
            }
            let first = true;
            for await (const value of coefficients()) {
              yield laurentPage([value],first);
              first = false;
            }
          }
          async function render() {
            display.replaceChildren(JRDownloads.progress());
            try {
              await showInline(display,terms(),count+1,current,render,formula);
            } catch (error) {
              if (current()) errorMessage(display,error,render);
            }
          }
          render();
        }
        async function addRows() {
          if (printed < indices.length) {
            const batch = indices.slice(printed,printed+10);
            for (const color of batch) appendRow(color,data[kind][color]);
            printed += batch.length;
            return;
          }
          if (evaluating) return;
          const color = (indices.at(-1) ?? (kind === 'J' ? 0 : -1)) + 1;
          evaluating = more.disabled = true;
          stop.hidden = false;
          const label = kind + '(' + color + ')';
          status.textContent = 'Evaluating ' + label + '…';
          const progressBar = JRDownloads.progress();
          status.before(progressBar);
          try {
            const evaluator = openEvaluator(host);
            const checkActive = () => {
              if (!current() || evaluators.get(host) !== evaluator) {
                throw new DOMException('Evaluation stopped.','AbortError');
              }
            };
            const spec = evaluatorSpec ?? (await load('fusion'))[knot];
            checkActive();
            if (!spec) {
              more.hidden = true;
              status.textContent = 'No evaluator is available for this knot.';
              return;
            }
            const request = {spec,kind,index:color,seeds:[]};
            const hasTerms = record => record && (record.terms || record.parts || record.sha256);
            async function storedTerms(record,index) {
              checkActive();
              if (record.terms) return record.terms;
              if (record.sha256) {
                try {
                  return await openArchive(status,data.habiroCodec,index,record).read(0,record.n,()=>{});
                } finally {
                  stopArchive(status);
                }
              }
              return (await Promise.all(record.parts.map(ref=>part(knot,ref)))).flat();
            }
            async function inversionInputs() {
              const seeds = [], habiroSeeds = [];
              for (let k=0;k<=color;k++) {
                if (evaluator.seeded.C.has(k)) continue;
                if (hasTerms(data.C[k])) {
                  habiroSeeds.push([k,await storedTerms(data.C[k],k)]);
                } else if (!evaluator.seeded.J.has(k+1) && hasTerms(data.J[k+1])) {
                  seeds.push([k+1,await storedTerms(data.J[k+1],k+1)]);
                }
              }
              return {seeds,habiroSeeds};
            }
            if (!evaluator.recurrenceReady && spec.method !== 'unknot' &&
                (kind !== 'J' || spec.method !== 'torus')) {
              const operator = data.operators[kind === 'J' ? 'A' : 'H'];
              const revision = operator ? (await load('recurrences'))[knot]?.[kind] : null;
              if (operator && revision === operator.revision) {
                const start = color-operator.order;
                const window = Array.from({length:operator.order},(_,i)=>data[kind][start+i]);
                if (window.every(hasTerms)) {
                  request.recurrence = await recurrenceGroups(knot,operator,checkActive);
                  request.recurrenceSeeds = [];
                  for (const [i,record] of window.entries()) {
                    request.recurrenceSeeds.push([start+i,await storedTerms(record,start+i)]);
                  }
                }
              }
            }
            if (kind === 'C' && !evaluator.recurrenceReady && !request.recurrence) {
              Object.assign(request,await inversionInputs());
            }
            const progress = (done,total) => {
              if (current()) status.textContent = 'Evaluating ' + label + '… ' +
                (total === null ? done + ' fusion states' : done + '/' + total);
            };
            checkActive();
            let terms = await evaluator.evaluate(request,progress);
            if (terms === null) {
              const known = await inversionInputs();
              checkActive();
              terms = await evaluator.evaluate({spec,kind,index:color,...known,allowRecurrence:false},progress);
            }
            if (!current()) return;
            const record = {n:terms.length,terms};
            data[kind][color] = record;
            appendRow(color,record);
            indices.push(color);
            printed++;
            status.textContent = '';
          } catch (error) {
            if (!current()) return;
            stopEvaluator(host);
            status.textContent = error.name === 'AbortError' ? 'Evaluation stopped.' : error.message;
          } finally {
            progressBar.remove();
            if (current()) {
              evaluating = more.disabled = false;
              stop.hidden = true;
            }
          }
        }
        values.append(more,stop,status);
        if (indices.length) addRows();
        return;
      }
      await showOperator(operatorCard(),knot,data.operators[kind],kind,current,formula,host);
    } catch (error) {
      if (current()) errorMessage(view,error,retry);
    }
  }

  async function classical(host, knot, kind) {
    unmount(host);
    const state = {};
    mounts.set(host,state);
    const current = () => mounts.get(host) === state;
    let record;
    try {
      const [knots] = await Promise.all([load('classical/index'),ready()]);
      if (!current()) return;
      if (knots.includes(knot)) record = await load('classical/' + knot);
    } catch (error) {
      if (current()) {
        host.className = 'sheet';
        errorMessage(host,error,() => {
          host.replaceChildren(JRDownloads.progress());
          return classical(host,knot,kind);
        });
      }
      return;
    }
    if (!current()) return;
    const rows = record?.[kind];
    const label = kind === 'A' ? 'A' : '\\varepsilon^*(\\widehat{' + kind.at(-1) + '})';
    if (!rows) {
      const message = kind === 'A' ? 'No A-polynomial recorded for this knot.' :
        'No stored ' + (kind === 'epsA' ? 'Â' : 'Ĥ') + ' to specialize for this knot.';
      host.replaceChildren(node('p','jr-note',message));
      return;
    }
    const polynomial = node('section','sheet jr-classical-polynomial');
    const expression = node('div');
    polynomial.append(mathHeader(),expression);
    host.classList.remove('sheet');
    host.replaceChildren(polynomial);
    function* terms(coefficients, prefix) {
      if (prefix) yield prefix;
      let first = true;
      for (const [degree, exponent, coefficient] of coefficients) {
        const sign = coefficient.startsWith('-') ? '-' : first ? '' : '+';
        const magnitude = coefficient.startsWith('-') ? coefficient.slice(1) : coefficient;
        const powers = degreePower('M',exponent) + degreePower('L',degree);
        yield sign + (magnitude === '1' && powers ? '' : magnitude) + powers;
        first = false;
      }
      if (first) yield '0';
    }
    const formula = formulaRenderer(host);
    function renderPolynomial(container, coefficients, name, tex = name, title = name) {
      const prefix = tex+'=';
      const display = exportRow(container,title,() => ({type:'polynomial',name,label:tex,variables:['L','M'],terms:coefficients}));
      const count = Math.max(coefficients.length,1) + Number(Boolean(prefix));
      const render = () => showInline(display,terms(coefficients,prefix),count,current,render,formula);
      return render();
    }
    const renders = [renderPolynomial(expression,rows,kind,label,kind === 'A' ? 'A-polynomial' : kind === 'epsA' ? 'specialized A-annihilator' : 'specialized H-annihilator')];
    const decomposition = record[kind+'Factors'];
    if (decomposition) {
      const {content,factors,contentFactors} = decomposition;
      const nontrivialContent = content.length !== 1 || content[0].join(',') !== '0,0,1';
      if (!nontrivialContent && !factors.length) {
        await Promise.all(renders);
        return;
      }
      const section = node('section','jr-factors');
      const groups = new Map();
      const symbols = factors.map((_,i) => (kind === 'A' ? 'A' : 'F') + '_{' + (i+1) + '}');
      const contentSymbol = '\\mathfrak{C}(M)';
      const factorProduct = (list,names) => list.map(({power},i) => names[i] +
        (power === 1 ? '' : '^{' + power + '}')).join('');
      const product = factorProduct(factors,symbols);
      const heading = node('div','jr-factor-heading');
      heading.append(node('h2',null,'Factor list'),formula(label+'='+
        (nontrivialContent ? contentSymbol : '')+product));
      section.append(heading);
      host.append(section);
      function groupWithTitle(title) {
        const group = node('section','sheet jr-factor-group');
        group.append(node('h3','jr-factor-degree',title));
        section.append(group);
        return group;
      }
      if (nontrivialContent) {
        const group = groupWithTitle('Content');
        const body = node('div','jr-content-body');
        const expression = node('div','jr-factor');
        group.append(body);
        body.append(expression);
        renders.push(renderPolynomial(expression,content,'content',contentSymbol));
        if (contentFactors?.factors.length) {
          const header = node('div','jr-content-header');
          const title = group.firstElementChild;
          title.replaceWith(header);
          header.append(title);
          let factored;
          const toggle = button('Factor','Factor content',async () => {
            const enabled = toggle.getAttribute('aria-pressed') !== 'true';
            toggle.setAttribute('aria-pressed',String(enabled));
            if (!enabled) {
              body.replaceChildren(expression);
              return;
            }
            if (factored) {
              body.replaceChildren(factored);
              return;
            }
            factored = node('div','jr-content-factors');
            const {scalar,factors:list} = contentFactors;
            const names = list.map((_,i)=>'\\mathfrak{C}_{' + (i+1) + '}');
            const coefficient = scalar === '1' ? '' : scalar === '-1' ? '-' : scalar;
            factored.append(formula(contentSymbol+'='+coefficient+factorProduct(list,names)),
              node('h4','jr-content-factor-title','Factors by M degree'));
            body.replaceChildren(factored);
            await Promise.all(list.map(({terms},i) => {
              const row = node('div','jr-factor');
              factored.append(row);
              return renderPolynomial(row,terms,'content'+(i+1),names[i]);
            }));
          });
          toggle.setAttribute('aria-pressed','false');
          header.append(toggle);
        }
      }
      for (const [i,{degree,power,terms: coefficients}] of factors.entries()) {
        if (!groups.has(degree)) {
          groups.set(degree,groupWithTitle('L degree ' + degree));
        }
        const item = node('div','jr-factor');
        const factor = node('div');
        item.append(factor);
        if (power > 1) item.append(node('span','jr-detail','Multiplicity ' + power));
        groups.get(degree).append(item);
        renders.push(renderPolynomial(factor,coefficients,symbols[i].replace(/[{}_]/g,''),symbols[i]));
      }
    }
    await Promise.all(renders);
  }
  async function renderExpressionRows(host, table, rows) {
    const body = table.createTBody();
    const formula = formulaRenderer(host, tex => tex);
    await Promise.all(rows.map(([label, terms, read]) => {
      const cell = body.insertRow().insertCell();
      const current = () => cell.isConnected;
      const display = read ? exportRow(cell,read.name,() => read) : cell;
      const render = () => showInline(display, [label + '=', ...terms].values(), terms.length + 1, current, render, formula);
      return render();
    }));
  }

  window.JRObjects = {catalog:() => load('manifest'), mount, unmount, classical, ready, setParameter, renderExpressionRows};
})();
