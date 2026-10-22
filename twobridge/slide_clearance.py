"""Exact clearance for the whole radial slide collar and a surrounding tube.

No motion is sampled. Segment-distance witnesses bound every edge point;
the box bounds the displacement at every radial depth. The extra tube leaves
room for the coordinate-dependent graph and default fusion perturbations.
"""
from fractions import Fraction as F
from geometry_certificate import certified_d2

CENTER = (F(3), F(1), F(1, 2))
BOX = (F(6), F(2), F(1))
RADIUS_BOUND = F(13, 4)
CONVERSION_BOUND = F(204, 10**11)


def collar_clearance(boundary, max_depth=F(1, 100000)):
    boundary = [tuple(map(F, p)) for p in boundary]
    max_depth = F(max_depth)
    if len(boundary) < 3 or not 0 < max_depth <= F(1, 100000):
        raise ValueError('invalid slide collar input')
    edges = list(zip(boundary, boundary[1:] + boundary[:1]))
    for a, b in edges:
        if a == b or not all(0 <= p[k] <= BOX[k] for p in (a,b) for k in range(3)):
            raise ValueError('invalid boundary edge')
        if not any(a[k] == b[k] and a[k] in (0, BOX[k]) for k in range(3)):
            raise ValueError('boundary edge leaves a box face')
    # Every box point is within sqrt(41/4) < 13/4 of CENTER.
    minimum = min(certified_d2(a,b,(F(x),F(1),F(0)),(F(x),F(1),F(1)))
                  for a,b in edges for x in (1,5))
    if minimum <= 16*CONVERSION_BOUND**2:
        raise ValueError('slide collar has insufficient conversion clearance')
    depth = max_depth
    halvings = 0
    while True:
        bound = max(RADIUS_BOUND*depth, CONVERSION_BOUND)
        if 16*bound**2 < minimum:
            break
        depth /= 2
        halvings += 1
    return depth, {
        'schema': 'jonesrec.slide-collar-clearance.v1',
        'minimum_puncture_distance_squared': str(minimum),
        'depth': str(depth), 'depth_halvings': halvings,
        'radial_displacement_and_tube_radius_bound': str(bound),
        'conversion_displacement_bound': str(CONVERSION_BOUND),
        'strict_clearance_check': '16*bound^2 < minimum_distance_squared',
        'box_radius_bound': str(RADIUS_BOUND),
        'coverage': 'all edge parameters and all radial depths, plus the bound-radius tube',
    }
