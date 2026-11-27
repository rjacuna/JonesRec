"""Notebook bindings to the existing qhsolve/qholo reconstruction machinery.

This module runs only in the isolated JSON worker, where legacy store defaults
can be bound to the notebook's chosen databases without changing its process.
"""


def run(p):
    from knot_solver import knot_solver
    with knot_solver(p.get('kernel_backend')) as (solver, backend):
        return _guess(p, solver, backend)


def _guess(p, qh, backend):
    import numpy as np
    from knot_solver import point_sampler

    if p['primes'] > len(qh.PRIMES):
        raise ValueError('Requested too many available reconstruction primes.')
    store = None
    source = {'kernel_backend': backend}
    if p['method'] == 'modular':
        import jdb
        import opstore
        import qholo
        jdb.DEFAULT = p['database']
        opstore.DEFAULT = p['operator_db']
        db = jdb.JDB()
        name = p['descriptor']['name']
        J, meta = qholo.load_J(name)
        if not J or not meta[0]:
            raise ValueError('Stored Jones values and their presentation are required.')
        depth = qholo.deepest_depth(name, qh.PRIMES[0], 2)
        terms = max(p['terms'], len(J), depth)
        if p['max_terms']:
            terms = min(terms, p['max_terms'])
        if p['operator_class'] == 'H':
            seq = qholo.HabiroSequence(name, J, meta, p['workers'], terms)
        else:
            coefficients, revision = opstore.OpStore().best(name, 'C')
            rec = None
            if coefficients and revision['valid']:
                cells = {}
                for (b, j, e), c in coefficients.items():
                    cells.setdefault((b, j), {})[e] = c
                rec = max(b for b, j in cells), cells
                source['habiro_revision'] = revision['id']

            class Jones(qholo.JonesSequence):
                def at(self, prime, count):
                    if self.rec is not None:
                        q, values = super().at(prime, count)
                        return q, values[:self._cap]
                    points = qholo.points_for(name, prime, max(count, 2), self._cap)
                    return qholo.J_at_points(name, J, meta, prime, points,
                                            self._cap, self.procs)

                def grow(self, n):
                    self._terms = self._cap = min(n, p['max_terms'])
                    return self._terms

            seq = Jones(name, J, meta, rec, p['workers'], terms, point_sampler(backend))
        # qhsolve may request a growth step beyond grow_to; enforce the user's
        # actual cap in the source as well as in the detector.
        if p['max_terms'] and p['operator_class'] == 'H':
            grow = seq.grow
            seq.grow = lambda n: grow(min(n, p['max_terms']))
        store = db.kernel_store()
        source.update(initial_terms=terms, knot=name)
    else:
        polys = [{int(e): int(c) for e, c in value.items()} for value in p['values']]
        sampler = point_sampler(backend)

        class FiniteSequence(qh.Sequence):
            def __init__(self): self._cap = len(polys)
            @property
            def terms(self): return len(polys)
            @property
            def polys(self): return polys
            def cap(self, n): self._cap = min(n, len(polys))
            def at(self, prime, count):
                if count + 2 >= prime:
                    raise ValueError('Too many interpolation points for prime.')
                points = np.arange(2, count + 2, dtype=np.int64)
                def evaluate(batch):
                    return qh.eval_laurent(polys[:self._cap], batch, prime)
                if sampler is None:
                    return points, evaluate(points)
                return points, sampler.evaluate(prime, points, (self._cap,), evaluate)

        seq = FiniteSequence()

    candidate, info = qh.solve(seq, qh.PRIMES[:p['primes']], procs=p['workers'],
        max_order=p['max_order'], max_degree=p['max_degree'], min_primes=2,
        grow_to=p['max_terms'], max_points=p['max_points'],
        verbose=p.get('verbose', False), store=store)
    info.update(source)
    record = None
    if candidate:
        ok, windows = qh.annihilates_exactly(candidate, seq.polys)
        if not ok or windows <= 0:
            raise ArithmeticError('Reconstructed candidate failed the exact sequence-window check.')
        info.update(exact_windows=windows, finite_window_valid=True)
        record = {'order': max(b for b, j, e in candidate),
                  'coefficients': [[b, j, e, int(c)]
                                   for (b, j, e), c in sorted(candidate.items())]}
        if p['method'] == 'modular':
            record['revision'] = opstore.OpStore().put(name,
                'C' if p['operator_class'] == 'H' else 'A', candidate,
                valid=True, info=info, source='notebook modular guess')
    return {'record': record, 'info': info}
