"""Base change the existing relative fusion evaluator to GF(p)(A).

A remains an indeterminate. Use in a single-threaded worker: the context
temporarily changes coefficient parents and clears all affected caches.
It restores the characteristic-zero parents even on a frontier guard.
This computes geometric kernels, not an H-membership certificate by itself.
"""
from contextlib import contextmanager
import hashlib
from pathlib import Path
from sage.all import GF, PolynomialRing, LaurentPolynomialRing
import relative_fusion as F
import fusion_tangle as T
from skein_store import digest


def clear_caches():
    for module in (F, T, T.KL):
        for value in vars(module).values():
            if hasattr(value, 'cache_clear'):
                value.cache_clear()
    T.KL.ColouredBraid.sigma_matrix.cache_clear()


@contextmanager
def coefficient_field(prime):
    field = GF(prime)
    if field.degree() != 1 or prime == 2:
        raise ValueError('an odd prime is required')
    kl = T.KL
    saved = (kl.R, kl.A, kl.LR, F.R, F.A, F.P, F.xx, F.xp, F.yy, F.delta)
    clear_caches()
    try:
        kl.R = PolynomialRing(field, 'A').fraction_field()
        kl.A = kl.R.gen()
        kl.LR = LaurentPolynomialRing(field, 'A')
        F.R, F.A = kl.R, kl.A
        F.P = PolynomialRing(F.R, names=('x', 'xp', 'y'))
        F.xx, F.xp, F.yy = F.P.gens()
        F.delta = -F.A**2-F.A**-2
        yield F.P
    finally:
        clear_caches()
        (kl.R, kl.A, kl.LR, F.R, F.A, F.P, F.xx, F.xp, F.yy, F.delta) = saved


def evaluate(curves, colors, prime, store=None, max_states=None, progress=False):
    # Geometry and complete source identity keep fibers and old QQ tasks apart.
    from figure_eight_fused_residual import diagram_record
    sources = {name: hashlib.sha256(Path(__file__).with_name(name).read_bytes()).hexdigest()
               for name in ('symbolic_prime_fusion.py', 'relative_fusion.py',
                            'fusion_tangle.py', 'graph_bracket.py', 'skein2disk.py')}
    sources['recoupling.py'] = hashlib.sha256(Path(T.KL.__file__).read_bytes()).hexdigest()
    design = {'schema': 'symbolic-prime-relative-fusion-v1', 'prime': int(prime),
              'coefficient_field': 'GF(p)(A)', 'A_specialized': False,
              'geometry': diagram_record(curves), 'colors': list(colors), 'sources': sources}
    task = digest(design)
    if store is not None:
        store.put(task, 'input', 0, design)
    with coefficient_field(prime):
        old = store.get(task, 'result', 0) if store is not None else None
        if old is not None:
            return F.decode_poly(old['polynomial']), task, True
        value, stats = F.evaluate(curves, colors, progress=progress, store=store,
                                  task=task, max_states=max_states)
        if store is not None:
            store.put(task, 'result', 0, {'polynomial': F.encode_poly(value), 'stats': stats})
        return value, task, False
