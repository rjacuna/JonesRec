"""Finite input predicate for SlideNeighborhood.checked_polygon_regular.

This checks the planar covering-space polygon. Periodic descent and puncture
selection are checked separately by slide_certificate.certify_ribbon.
"""
from fractions import Fraction as F


def separated(a, b, c, d):
    u = (b[0]-a[0], b[1]-a[1])
    v = (d[0]-c[0], d[1]-c[1])
    for n in (u, v, (-u[1],u[0]), (-v[1],v[0])):
        dot = lambda p: n[0]*p[0]+n[1]*p[1]
        x, y = (dot(a),dot(b)), (dot(c),dot(d))
        if max(x) < min(y) or max(y) < min(x):
            return True
    return False


def chain_check(vertices, closed):
    n = len(vertices)
    if n < (3 if closed else 2):
        return False
    es = list(zip(vertices, vertices[1:] + (vertices[:1] if closed else [])))
    for a,b in es:
        if a == b:
            return False
    for i in range(n) if closed else range(1,n-1):
        p,a,b = vertices[i], vertices[i-1], vertices[(i+1)%n]
        u,v = (a[0]-p[0],a[1]-p[1]), (b[0]-p[0],b[1]-p[1])
        if u[0]*v[1]-u[1]*v[0] == 0 and u[0]*v[0]+u[1]*v[1] >= 0:
            return False
    for i,(a,b) in enumerate(es):
        for j,(c,d) in enumerate(es):
            adjacent = (i == j or i+1 == j or j+1 == i or
                        closed and ((i == 0 and j+1 == len(es)) or
                                    (j == 0 and i+1 == len(es))))
            if not adjacent and not separated(a,b,c,d):
                return False
    return True


def neighborhood_check(core, boundary):
    # Import at call time to avoid a module initialization cycle.
    from slide_certificate import winding
    if not chain_check(core, False) or not chain_check(boundary, True):
        return False
    outer_edges = list(zip(boundary, boundary[1:] + boundary[:1]))
    if not all(separated(a,b,c,d) for a,b in zip(core,core[1:])
               for c,d in outer_edges):
        return False
    return winding(boundary,core[0]) != 0


def neighborhood_input(core, boundary, protected=()):
    core = [tuple(map(F,p)) for p in core]
    boundary = [tuple(map(F,p)) for p in boundary]
    protected = [tuple(map(F,p)) for p in protected]
    if not neighborhood_check(core, boundary):
        raise ValueError('regular-neighborhood polygon admission failed')
    from slide_certificate import winding
    es = list(zip(boundary,boundary[1:]+boundary[:1]))
    if not all(winding(boundary,q) == 0 and
               all(separated(a,b,q,q) for a,b in es) for q in protected):
        raise ValueError('protected point lies in the candidate neighborhood')
    return {'schema': 'jonesrec.slide-neighborhood-input.v1',
            'core': [[str(x) for x in p] for p in core],
            'boundary': [[str(x) for x in p] for p in boundary],
            'protected': [[str(x) for x in p] for p in protected],
            'checked': True,
            'outside_checked': True,
            'theorem': 'JonesRec.SkeinUV.SlideNeighborhood.checked_polygon_regular'}


def periodic_input(boundary):
    """Literal finite predicate in PeriodicRibbon.check (closed chain).

    Height bounds discharge every translate beyond N; the Lean theorem also
    derives negative-translate separation and rules out nested disk translates.
    """
    from math import ceil
    boundary = [tuple(map(F,p)) for p in boundary]
    if len(boundary) < 3:
        raise ValueError('short periodic boundary')
    lo = min(p[1] for p in boundary)
    hi = max(p[1] for p in boundary)
    count = ceil((hi-lo)/6)+1
    es = list(zip(boundary,boundary[1:]+boundary[:1]))
    if not hi-lo < 6*(count+1):
        raise ValueError('invalid periodic height bound')
    for k in range(1,count+1):
        if not all(separated(a,b,(c[0],c[1]+6*k),(d[0],d[1]+6*k))
                   for a,b in es for c,d in es):
            raise ValueError('periodic boundary contact')
    return {'schema': 'jonesrec.periodic-ribbon-input.v1',
            'lower': str(lo), 'upper': str(hi), 'count': count,
            'boundary': [[str(x) for x in p] for p in boundary],
            'checked': True,
            'theorem': 'JonesRec.SkeinUV.PeriodicRibbon.checked_boundary_transport'}
