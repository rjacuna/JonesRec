"""The JonesRec store: one HDF5 file (out/jonesrec.h5) holding, per knot, the presentation, the honest coloured Jones
values, the engine values at points per prime (dense int64 matrices, resizable along both colours and points), and the
operators (rec_C, Ahat) with their certificates.  HDF5 because the bulk of the data is dense integer matrices that grow
along both axes, need chunked compressed storage and per-array provenance, and are read by numpy without conversion.

Layout
  /knots/<knot>                 attrs: crossings, route ('plat' | 'markov'), word (int array), strands, source, ...
  /knots/<knot>/honest/N<N>     vlen string, the value J_K(N)/[N] as 'c*q^e + ...' (Python ints, lossless); attrs terms, ...
  /knots/<knot>/points/p<p>     datasets a (K,), J (nmax, K) int64, resizable; attrs seed, backend, engine, created, nmax
  /knots/<knot>/ops/<kind>      datasets cells (T, 3) int64 [b, j, e], coefs vlen string (decimal, lossless);
                                attrs order, degree, valid, n_values, terms, info (JSON), created
  /runs                         vlen string JSON lines (provenance log)

    from jdb import JDB; db = JDB(); db.put_honest('6_2', 3, {e: c, ...}); a, J = db.points('8_5', p)
Single writer: open/close around every operation; the precompute driver and the solver's parent process are the only
writers, worker processes never touch the file.
"""
import os, json, time, subprocess
import numpy as np
import h5py

DEFAULT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'out', 'jonesrec.h5')

def _engine_version():
    try: return subprocess.run(['git', 'rev-parse', '--short', 'HEAD'], capture_output=True, text=True, cwd=os.path.dirname(os.path.abspath(__file__))).stdout.strip()
    except Exception: return 'unknown'

def fmt_poly(d): return ' + '.join(('%d*q^%d' % (c, e)) if e else '%d' % c for e, c in sorted(d.items()))

def parse_poly(s):
    """'c*q^e + ... + c' (the skein engine's format) -> {e: c}."""
    out = {}
    for term in s.split(' + '):
        term = term.strip()
        if not term: continue
        if '*q^' in term: c, e = term.split('*q^'); out[int(e)] = int(c)
        else: out[0] = int(term)
    return out


class JDB:
    def __init__(self, path=None): self.path = path or DEFAULT; os.makedirs(os.path.dirname(self.path), exist_ok=True)
    def _open(self, mode='r', wait=600):
        """Single writer: another process holding the file makes h5py raise; retry for up to `wait` seconds."""
        t0 = time.time()
        while True:
            try: return h5py.File(self.path, mode, locking=True)
            except (OSError, BlockingIOError) as e:
                if time.time() - t0 > wait: raise
                time.sleep(0.2 + 0.3 * np.random.rand())

    # ---- knots
    def knots(self):
        with self._open('a') as f: return sorted(f['knots'].keys()) if 'knots' in f else []
    def knot_meta(self, knot):
        with self._open('a') as f:
            g = f.get('knots/%s' % knot)
            return {k: (v.tolist() if isinstance(v, np.ndarray) else (v.decode() if isinstance(v, bytes) else v)) for k, v in g.attrs.items()} if g is not None else None
    def set_knot_meta(self, knot, **attrs):
        with self._open('a') as f:
            g = f.require_group('knots/%s' % knot)
            for k, v in attrs.items():
                if v is None: continue
                g.attrs[k] = np.array(v, dtype=np.int64) if isinstance(v, (list, tuple)) else v

    # ---- honest values
    def honest(self, knot):
        """Contiguous honest values J(1..NJ) as a list of {e: c} dicts (empty list if none)."""
        with self._open('a') as f:
            g = f.get('knots/%s/honest' % knot)
            if g is None: return []
            Ns = sorted(int(k[1:]) for k in g.keys()); out = []
            for N in range(1, (max(Ns) if Ns else 0) + 1):
                if N not in Ns: break
                out.append(parse_poly(g['N%d' % N][()].decode() if isinstance(g['N%d' % N][()], bytes) else g['N%d' % N][()]))
            return out
    def put_honest(self, knot, N, poly, **attrs):
        with self._open('a') as f:
            g = f.require_group('knots/%s/honest' % knot); name = 'N%d' % N
            if name in g: del g[name]
            d = g.create_dataset(name, data=fmt_poly(poly), dtype=h5py.string_dtype())
            d.attrs['terms'] = len(poly); d.attrs['created'] = time.time()
            for k, v in attrs.items():
                if v is not None: d.attrs[k] = v

    # ---- engine values at points
    def points(self, knot, p):
        with self._open('a') as f:
            g = f.get('knots/%s/points/p%d' % (knot, p))
            if g is None: return None, None
            return g['a'][()], g['J'][()]
    def points_meta(self, knot, p):
        with self._open('a') as f:
            g = f.get('knots/%s/points/p%d' % (knot, p)); return dict(g.attrs) if g is not None else None
    def put_points(self, knot, p, a, J, **attrs):
        """Store (replace) the points a (K,) and values J (nmax, K) for a prime, resizable for later extension."""
        a = np.asarray(a, dtype=np.int64); J = np.asarray(J, dtype=np.int64)
        have_a, have_J = self.points(knot, p)
        if have_a is not None and not attrs.pop('force', False):   # colours and points only ever grow
            if J.shape[0] < have_J.shape[0] or not set(have_a.tolist()) <= set(a.tolist()):
                raise ValueError("%s p=%d: refusing to shrink the stored points (%d x %d -> %d x %d)" % (
                    knot, p, have_J.shape[0], have_a.shape[0], J.shape[0], a.shape[0]))
        with self._open('a') as f:
            g = f.require_group('knots/%s/points/p%d' % (knot, p))
            for name in ('a', 'J'):
                if name in g: del g[name]
            g.create_dataset('a', data=a, maxshape=(None,), chunks=True)
            g.create_dataset('J', data=J, maxshape=(None, None), chunks=(min(64, J.shape[0]), min(64, J.shape[1])), compression='gzip', compression_opts=1)
            g.attrs['nmax'] = int(J.shape[0]); g.attrs['npoints'] = int(J.shape[1]); g.attrs['created'] = time.time(); g.attrs['engine'] = _engine_version()
            for k, v in attrs.items():
                if v is not None: g.attrs[k] = v

    # ---- operators (append-only record in aj/opstore.py; the HDF5 copies below are the pre-migration history)
    def op(self, knot, kind):
        from opstore import OpStore
        u, meta = OpStore().best(knot, kind)
        if u is not None: return u, meta
        return self._op_h5(knot, kind)
    def put_op(self, knot, kind, u, **attrs):
        from opstore import OpStore
        OpStore().put(knot, kind, u, valid=bool(attrs.get('valid')), info={k: v for k, v in attrs.items() if k != 'valid'},
                      source=attrs.get('source') or 'qholo')
    def _op_h5(self, knot, kind):
        """kind 'C' or 'A' -> (cells {(b, j, e): c} with Python-int coefficients, attrs) or (None, None)."""
        with self._open('a') as f:
            g = f.get('knots/%s/ops/%s' % (knot, kind))
            if g is None: return None, None
            cells = g['cells'][()]; coefs = g['coefs'][()]
            u = {(int(b), int(j), int(e)): int(c.decode() if isinstance(c, bytes) else c) for (b, j, e), c in zip(cells, coefs)}
            return u, {k: (v.decode() if isinstance(v, bytes) else v) for k, v in g.attrs.items()}
    def _put_op_h5(self, knot, kind, u, **attrs):
        with self._open('a') as f:
            path = 'knots/%s/ops/%s' % (knot, kind)
            if path in f: del f[path]
            g = f.create_group(path); keys = sorted(u)
            g.create_dataset('cells', data=np.array([[b, j, e] for (b, j, e) in keys], dtype=np.int64).reshape(-1, 3))
            g.create_dataset('coefs', data=[str(u[k]) for k in keys], dtype=h5py.string_dtype())
            g.attrs['order'] = max(b for (b, _, _) in keys) if keys else 0; g.attrs['degree'] = max(j for (_, j, _) in keys) if keys else 0
            g.attrs['terms'] = len(keys); g.attrs['created'] = time.time()
            for k, v in attrs.items():
                if v is None: continue
                g.attrs[k] = json.dumps(v) if isinstance(v, (dict, list, tuple)) else v

    # ---- provenance
    def log(self, **event):
        event['time'] = time.time()
        with self._open('a') as f:
            if 'runs' not in f: f.create_dataset('runs', shape=(0,), maxshape=(None,), dtype=h5py.string_dtype())
            d = f['runs']; d.resize((d.shape[0] + 1,)); d[-1] = json.dumps(event)
    def summary(self):
        rows = []
        with self._open('a') as f:
            for knot in sorted(f['knots'].keys()) if 'knots' in f else []:
                g = f['knots/%s' % knot]; NJ = len(g['honest']) if 'honest' in g else 0
                pts = {int(k[1:]): (int(g['points/%s' % k].attrs.get('nmax', 0)), int(g['points/%s' % k].attrs.get('npoints', 0))) for k in g['points']} if 'points' in g else {}
                ops = {k: (int(g['ops/%s' % k].attrs.get('order', 0)), int(g['ops/%s' % k].attrs.get('degree', 0)), int(g['ops/%s' % k].attrs.get('terms', 0)), bool(g['ops/%s' % k].attrs.get('valid', False))) for k in g['ops']} if 'ops' in g else {}
                rows.append((knot, g.attrs.get('route', '?'), NJ, pts, ops))
        return rows


if __name__ == '__main__':
    import sys
    db = JDB(sys.argv[1] if len(sys.argv) > 1 else None)
    for knot, route, NJ, pts, ops in db.summary():
        print("%-6s %-7s honest N<=%-3d points %s ops %s" % (knot, route, NJ, {p: '%dx%d' % v for p, v in pts.items()}, ops))
