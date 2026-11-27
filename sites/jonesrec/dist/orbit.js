(() => {
  'use strict';
  const states = new Map();
  const poses = new WeakMap();
  const clamp = (x, lo, hi) => Math.max(lo, Math.min(hi, x));
  const initial = (state) => Math.abs(state.yaw) + Math.abs(state.pitch) < 1e-9;

  function source(id) {
    if (!states.has(id)) states.set(id, { yaw: 0, pitch: 0 });
    const state = states.get(id);
    if (!state.request) {
      const path = 'assets/knots/' + id + '-space.json';
      const load =
        window.JRAssetJSON ||
        ((url) =>
          fetch(url).then((r) => {
            if (!r.ok) throw Error('Space curve unavailable');
            return r.json();
          }));
      state.request = Promise.resolve()
        .then(() => load(path))
        .then((curve) => {
          if (
            !Array.isArray(curve.points) ||
            curve.points.length < 3 ||
            curve.points.length > 4096 ||
            !curve.points.every((p) => Array.isArray(p) && p.length === 3 && p.every(Number.isFinite)) ||
            !Number.isFinite(curve.radius) ||
            !Number.isFinite(curve.extent) ||
            curve.radius <= 0 ||
            curve.extent <= 2 * curve.radius
          )
            throw Error('Invalid space curve');
          state.geometry = curve;
        })
        .catch(() => {
          state.request = null;
        });
    }
    return state;
  }

  function redraw(id, moving) {
    document.querySelectorAll('.jr-orbit-plot').forEach((plot) => {
      const view = poses.get(plot);
      if (!view || view.id !== id) return;
      view.moving = moving;
      if (!view.frame)
        view.frame = requestAnimationFrame(() => {
          view.frame = 0;
          paint(plot, view);
        });
    });
  }

  function paint(plot, view) {
    if (!plot.isConnected) return;
    const { state, canvas, context, reset } = view;
    reset.hidden = initial(state);
    if (initial(state) || !state.geometry) {
      plot.classList.remove('jr-orbit-rendered');
      return;
    }
    const rect = canvas.getBoundingClientRect();
    if (!rect.width || !rect.height) return;
    const size = clamp(
      Math.round(Math.min(rect.width, rect.height) * (window.devicePixelRatio || 1)),
      160,
      view.moving ? 400 : 710,
    );
    if (canvas.width !== size || !view.buffers) {
      canvas.width = canvas.height = size;
      const len = size * size;
      view.buffers = {
        depth: new Float32Array(len),
        nx: new Float32Array(len),
        ny: new Float32Array(len),
        pixels: context.createImageData(size, size),
      };
    }
    const { depth, nx, ny, pixels } = view.buffers;
    const out = pixels.data,
      curve = state.geometry;
    depth.fill(-Infinity);
    out.fill(0);
    const cy = Math.cos(state.yaw),
      sy = Math.sin(state.yaw),
      cx = Math.cos(state.pitch),
      sx = Math.sin(state.pitch);
    const scale = (0.91 * size) / curve.extent,
      r = curve.radius * scale,
      r2 = r * r;
    const transformed = curve.points.map(([x, y, z]) => {
      const zz = -sy * x + cy * z;
      return [
        size / 2 + scale * (cy * x + sy * z),
        size / 2 - scale * (cx * y - sx * zz),
        scale * (sx * y + cx * zz),
      ];
    });
    // Sweep the sphere front along every chord of the same space curve as the
    // initial illustration. A per-pixel depth comparison preserves overpasses.
    function sphere(x, y, z) {
      const y0 = Math.max(0, Math.ceil(y - r - 0.5)),
        y1 = Math.min(size - 1, Math.floor(y + r - 0.5));
      for (let j = y0; j <= y1; j++) {
        const dy = y - (j + 0.5),
          d = r2 - dy * dy,
          max = Math.sqrt(d);
        const lo = Math.max(0, Math.ceil(x - max - 0.5)),
          hi = Math.min(size - 1, Math.floor(x + max - 0.5));
        for (let i = lo; i <= hi; i++) {
          const dx = i + 0.5 - x,
            front = z + Math.sqrt(Math.max(0, d - dx * dx)),
            pos = j * size + i;
          if (front > depth[pos]) {
            depth[pos] = front;
            nx[pos] = dx / r;
            ny[pos] = dy / r;
          }
        }
      }
    }
    for (let i = 0; i < transformed.length; i++) {
      const a = transformed[i],
        b = transformed[(i + 1) % transformed.length];
      const dx = b[0] - a[0],
        dy = b[1] - a[1],
        dz = b[2] - a[2];
      const n = Math.max(1, Math.ceil(Math.hypot(dx, dy) / 2.3));
      for (let j = 0; j < n; j++) sphere(a[0] + (dx * j) / n, a[1] + (dy * j) / n, a[2] + (dz * j) / n);
    }
    const shadowDx = Math.round(-0.72 * r),
      shadowDy = Math.round(-1.01 * r);
    for (let i = 0; i < depth.length; i++) {
      if (depth[i] === -Infinity) continue;
      const x = nx[i],
        y = ny[i],
        z = Math.sqrt(Math.max(0, 1 - x * x - y * y));
      const diffuse = Math.max(0, -0.48 * x + 0.67 * y + 0.57 * z);
      const spec = Math.max(0, -0.271 * x + 0.378 * y + 0.885 * z) ** 8;
      const j = i + shadowDy * size + shadowDx;
      const shade = j >= 0 && j < depth.length && depth[j] > depth[i] + 0.86 * r + 2 ? 0.78 : 1;
      const k = i * 4;
      out[k] = (16 + 31 * diffuse + 63 * spec) * shade;
      out[k + 1] = (26 + 57 * diffuse + 76 * spec) * shade;
      out[k + 2] = (98 + 116 * diffuse + 48 * spec) * shade;
      out[k + 3] = 255;
    }
    context.putImageData(pixels, 0, 0);
    plot.classList.add('jr-orbit-rendered');
  }

  function mount(plot, id) {
    if (!plot || !/^\d+_\d+$/.test(String(id)) || poses.has(plot)) return;
    const image = plot.querySelector('img.knotart');
    if (!image || !image.src.endsWith('-ribbon.webp')) return;
    const canvas = document.createElement('canvas'),
      context = canvas.getContext('2d');
    if (!context) return;
    const state = source(id);
    canvas.className = 'knotart jr-orbit-canvas';
    canvas.setAttribute('aria-hidden', 'true');
    image.after(canvas);
    const buttons = document.createElement('div');
    buttons.className = 'jr-orbit-controls';
    const button = document.createElement('button'),
      reset = document.createElement('button');
    button.type = reset.type = 'button';
    button.textContent = 'Rotate';
    reset.textContent = 'Reset';
    button.setAttribute('aria-pressed', 'false');
    button.title =
      'Rotate with a drag or the arrow keys. On touch screens, enable Rotate for vertical dragging.';
    reset.title = 'Restore the original orientation';
    reset.hidden = true;
    buttons.append(button, reset);
    plot.append(buttons);
    plot.classList.add('jr-orbit-plot');
    const view = { state, id, canvas, context, reset, frame: 0, moving: false };
    poses.set(plot, view);
    let drag = null;
    function rotate(dx, dy, moving = false) {
      state.yaw = (state.yaw + dx) % (2 * Math.PI);
      state.pitch = (state.pitch + dy) % (2 * Math.PI);
      redraw(id, moving);
    }
    function restore() {
      state.yaw = state.pitch = 0;
      button.setAttribute('aria-pressed', 'false');
      plot.classList.remove('jr-orbit-armed');
      redraw(id, false);
      button.focus({ preventScroll: true });
    }
    button.addEventListener('click', () => {
      const on = button.getAttribute('aria-pressed') !== 'true';
      button.setAttribute('aria-pressed', String(on));
      plot.classList.toggle('jr-orbit-armed', on);
      if (on && initial(state)) rotate(0.26, -0.09);
    });
    button.addEventListener('keydown', (event) => {
      const change = {
        ArrowLeft: [-0.14, 0],
        ArrowRight: [0.14, 0],
        ArrowUp: [0, 0.14],
        ArrowDown: [0, -0.14],
      };
      if (event.key === 'Home') {
        event.preventDefault();
        restore();
      } else if (change[event.key]) {
        event.preventDefault();
        rotate(...change[event.key]);
      }
    });
    reset.addEventListener('click', restore);
    plot.addEventListener('dragstart', (e) => e.preventDefault());
    plot.addEventListener('pointerdown', (e) => {
      if (e.button !== 0 || !e.isPrimary || e.target.closest('button') || !state.geometry) return;
      drag = { id: e.pointerId, x: e.clientX, y: e.clientY };
      plot.setPointerCapture(e.pointerId);
    });
    plot.addEventListener('pointermove', (e) => {
      if (!drag || e.pointerId !== drag.id) return;
      const dx = e.clientX - drag.x,
        dy = e.clientY - drag.y;
      drag.x = e.clientX;
      drag.y = e.clientY;
      if (dx || dy) {
        const vertical = e.pointerType !== 'touch' || plot.classList.contains('jr-orbit-armed');
        rotate(dx * 0.01, vertical ? dy * 0.01 : 0, true);
      }
    });
    function end(e) {
      if (drag && drag.id === e.pointerId) {
        drag = null;
        redraw(id, false);
      }
    }
    for (const event of ['pointerup', 'pointercancel', 'lostpointercapture'])
      plot.addEventListener(event, end);
    state.request.then(() => {
      if (!state.geometry) {
        buttons.remove();
        canvas.remove();
        plot.classList.remove('jr-orbit-plot');
      } else redraw(id, false);
    });
  }
  window.JROrbit = { mount };
})();
