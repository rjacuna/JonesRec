"""Independent y-copies in one fixed interior collar, for every finite count.

The displacement i/(1000+16*i) is strictly increasing and less than 1/16.
Thus these loops never reach the boundary collar used by the handle slide.
"""
from fractions import Fraction as F
from operator import index as integer_index


def basis_offset(index):
    index=integer_index(index)
    if index < 0:
        raise ValueError('basis index must be a nonnegative integer')
    return F(index, 1000 + 16*index)


def basis_polygon(index):
    d = basis_offset(index)
    return [(F(1,4)-d,F(1,4)-d,F(1,2)),
            (F(23,4)+d,F(1,4)-d,F(1,2)),
            (F(23,4)+d,F(7,4)+d,F(1,2)),
            (F(1,4)-d,F(7,4)+d,F(1,2))]


def basis(count):
    count=integer_index(count)
    if count < 0:
        raise ValueError('basis count must be a nonnegative integer')
    from le_geometry import as_curve
    return [as_curve(basis_polygon(i), i+1,
                     perturbation=F(1,10**11*(i+1)*(i+2))) for i in range(count)]
