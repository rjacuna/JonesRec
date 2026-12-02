"""Select the Hologuess kernel for JonesRec's knot-specific callers."""
from contextlib import contextmanager
import os

from hologuess import PointSampler, _qhsolve
from hologuess._kernels import kernel_scope

KERNEL_BACKENDS = ('auto', 'flint', 'numpy')


def point_sampler():
    return PointSampler()


@contextmanager
def knot_solver(backend=None):
    if backend is None:
        backend = os.environ.get('JONESREC_KERNEL_BACKEND', 'auto')
    if backend not in KERNEL_BACKENDS:
        raise ValueError(f'Unknown knot kernel backend {backend!r}. Choose from {KERNEL_BACKENDS}.')
    with kernel_scope(backend) as kernel:
        yield _qhsolve, 'numpy' if kernel is None else 'flint'
