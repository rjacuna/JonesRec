"""Select the reconstruction backend used by JonesRec's knot-specific callers."""
from contextlib import contextmanager
import os


KERNEL_BACKENDS = ('auto', 'flint', 'numpy', 'qhsolve')


def point_sampler(backend):
    """Hologuess 0.4 can reuse point images with JonesRec's own choice of points."""
    if backend == 'qhsolve':
        return None
    import hologuess
    sampler = getattr(hologuess, 'PointSampler', None)
    return sampler() if sampler is not None else None


@contextmanager
def knot_solver(backend=None):
    if backend is None:
        backend = os.environ.get('JONESREC_KERNEL_BACKEND', 'auto')
    if backend not in KERNEL_BACKENDS:
        raise ValueError(f'Unknown knot kernel backend {backend!r}. Choose from {KERNEL_BACKENDS}.')
    if backend != 'qhsolve':
        try:
            from hologuess import _qhsolve as solver
            from hologuess._kernels import kernel_scope
        except ModuleNotFoundError as exc:
            if exc.name != 'hologuess' or backend != 'auto':
                raise
        else:
            with kernel_scope(backend) as kernel:
                yield solver, 'numpy' if kernel is None else 'flint'
            return
    import qhsolve
    yield qhsolve, 'qhsolve'
