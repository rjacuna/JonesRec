'use strict';
(() => {
  const root = new URL('.', document.currentScript.src);
  const offline = location.protocol === 'file:' || document.querySelector('meta[name="jr-script-archive"]');
  const active = new Map();
  const completed = new Set();
  const urgent = [];
  const background = [];
  let selected, prefetching, foregroundCount = 0;
  let bytes = 0, sampleBytes = 0, sampleTime = performance.now(), rate = 0;
  let sizes = {};
  function pause(ms, signal) {
    return new Promise(resolve => {
      const done = () => {
        clearTimeout(timer);
        signal.removeEventListener('abort', done);
        resolve();
      };
      const timer = setTimeout(done, ms);
      signal.addEventListener('abort', done, {once: true});
      if (signal.aborted) done();
    });
  }

  function url(path) {
    const address = new URL(path, root);
    if (address.pathname.includes('/objects/classical/') || address.pathname.includes('/assets/le/')) address.search = rootVersion;
    return address.href;
  }
  const rootVersion = new URL(document.currentScript.src).search;

  function progress() {
    const box = document.createElement('div');
    box.className = 'jr-loading';
    box.setAttribute('role', 'group');
    const bar = document.createElement('progress');
    bar.setAttribute('aria-label', 'Loading mathematics');
    const speed = document.createElement('span');
    speed.textContent = '0 B/s';
    box.append(bar, speed);
    return box;
  }

  function update() {
    if (!document.querySelector('.jr-loading')) {
      sampleBytes = bytes;
      sampleTime = performance.now();
      rate = 0;
      return;
    }
    const now = performance.now();
    const instantaneous = (bytes - sampleBytes) * 1000 / Math.max(now - sampleTime, 1);
    rate = instantaneous ? (rate + instantaneous) / (rate ? 2 : 1) : rate * 0.55;
    sampleBytes = bytes;
    sampleTime = now;
    const downloads = [...active.values()].filter(job => job.foreground);
    const total = downloads.reduce((sum, job) => sum + job.total, 0);
    const received = downloads.reduce((sum, job) => sum + job.received, 0);
    const measured = rate >= 1048576 ? (rate / 1048576).toFixed(1) + ' MiB/s' :
      rate >= 1024 ? (rate / 1024).toFixed(1) + ' KiB/s' : Math.round(rate) + ' B/s';
    for (const box of document.querySelectorAll('.jr-loading')) {
      const [bar, speed] = box.children;
      if (total && downloads.every(job => job.total)) {
        bar.max = total;
        bar.value = Math.min(received, total);
      } else bar.removeAttribute('value');
      speed.textContent = measured + (downloads.some(job => job.reconnecting) ? ' · Reconnecting…' : '');
    }
  }
  setInterval(update, 400);

  async function transfer(job) {
    let delay = 600;
    for (;;) {
      job.received = 0;
      const request = new AbortController();
      const abort = () => request.abort();
      if (job.controller.signal.aborted) throw new DOMException('Download paused', 'AbortError');
      job.controller.signal.addEventListener('abort', abort, {once: true});
      let timeout = setTimeout(abort, 20000);
      try {
        const response = await fetch(job.address, {
          signal: request.signal, cache: job.reconnecting ? 'reload' : 'default',
          priority: 'high'
        });
        if (!response.ok) throw Error('HTTP ' + response.status);
        const reader = response.body.getReader();
        const chunks = [];
        job.reconnecting = false;
        for (;;) {
          const {done, value} = await reader.read();
          if (done) break;
          clearTimeout(timeout);
          timeout = setTimeout(abort, 20000);
          job.received += value.length;
          if (job.foreground) bytes += value.length;
          chunks.push(value);
        }
        if (job.total && job.received !== job.total) throw Error('Incomplete atlas download');
        const buffer = new Uint8Array(job.received);
        let offset = 0;
        for (const chunk of chunks) { buffer.set(chunk, offset); offset += chunk.length; }
        return buffer.buffer;
      } catch (error) {
        if (!job.foreground || job.controller.signal.aborted) throw error;
        job.reconnecting = true;
        await pause(delay, job.controller.signal);
        delay = Math.min(delay * 2, 8000);
      } finally {
        clearTimeout(timeout);
        job.controller.signal.removeEventListener('abort', abort);
      }
    }
  }

  function request(address, foreground = true) {
    const existing = active.get(address);
    if (existing && !existing.controller.signal.aborted) {
      if (foreground && !existing.foreground) {
        existing.foreground = true;
        foregroundCount++;
      }
      return existing.promise;
    }
    if (foreground && prefetching && !prefetching.foreground) prefetching.controller.abort();
    const job = {address, foreground, controller: new AbortController(), received: 0,
      total: sizes[new URL(address).pathname.slice(root.pathname.length)] || 0};
    if (foreground) foregroundCount++;
    else prefetching = job;
    const promise = transfer(job).then(buffer => {
      completed.add(address);
      return buffer;
    }).finally(() => {
      if (active.get(address) === job) active.delete(address);
      if (prefetching === job) prefetching = null;
      if (job.foreground) foregroundCount--;
      pump();
    });
    active.set(address, job);
    return job.promise = promise;
  }

  function next(queue) {
    while (queue.length) {
      const path = queue.shift();
      if (!completed.has(url(path))) return path;
    }
  }

  let groups = {};
  let running = false;
  async function pump() {
    if (running || foregroundCount || offline) return;
    const path = next(urgent) || next(background);
    if (!path) return;
    running = true;
    try {
      await request(url(path), false);
    } catch (error) {
      if (error.name === 'AbortError' || foregroundCount) background.unshift(path);
      else setTimeout(() => { background.push(path); pump(); }, 4000);
    } finally {
      running = false;
      pump();
    }
  }

  function select(knot) {
    if (selected === knot) return;
    selected = knot;
    urgent.splice(0, urgent.length, ...(groups[knot] || []));
    for (const job of active.values()) {
      const path = new URL(job.address).pathname;
      const record = path.match(/\/(\d+_\d+)(?:[\/.-]|$)/)?.[1];
      if (record && record !== knot) {
        if (job.foreground && !job.controller.signal.aborted) foregroundCount--;
        job.foreground = false;
        job.controller.abort();
      }
    }
    pump();
  }

  async function preload() {
    if (offline) return;
    const path = new URL('assets/atlas-assets.json', root);
    path.search = rootVersion;
    const manifest = JSON.parse(new TextDecoder().decode(await request(path.href)));
    const paths = entries => entries.map(([name, size]) => { sizes[name] = size; return name; });
    groups = Object.fromEntries(Object.entries(manifest.knots).map(([knot, entries]) => [knot, paths(entries)]));
    background.push(...paths(manifest.shared));
    for (const paths of Object.values(groups)) background.push(...paths);
    urgent.splice(0, urgent.length, ...(groups[selected] || []));
    pump();
  }

  window.JRDownloads = {offline, progress, request, select, preload, url};
})();
