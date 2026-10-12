"""Cheap geometric support witnesses and exact admissible interpolation.

These are unreduced handlebody bounds. Knot-exterior rank is never used to
discard terms before slide reduction. All parameter nodes remain symbolic.
"""
from fractions import Fraction as F
from sage.all import PolynomialRing
from skein2disk import seg_intersection
from fusion_tangle import KL


def count_cut(curve, path):
    count = 0
    for start, end in zip(path, path[1:]):
        for a, b, _, _ in curve.segments():
            # Reject cuts through projected vertices: every counted crossing
            # must be transverse and away from the smoothing disks.
            def on(p, q, r):
                return ((r[0]-q[0])*(p[1]-q[1]) == (r[1]-q[1])*(p[0]-q[0])
                        and min(q[0], r[0]) <= p[0] <= max(q[0], r[0])
                        and min(q[1], r[1]) <= p[1] <= max(q[1], r[1]))
            if on(a, start, end) or on(b, start, end) or on(start, a, b) or on(end, a, b):
                raise ValueError('nongeneric cut/vertex intersection')
            if seg_intersection(start, end, a, b) is not None:
                count += 1
    return count


def support_witness(curve, search=False):
    low = min(y for x, y in curve.v)-1
    slopes = [F(1, 137)]
    if search:
        slopes += [F(s, d) for d in (17, 31, 67, 137) for s in (-1, 1)]
    outward = []
    for slope in slopes:
        cuts = [[(F(x), F(1)), (F(x)+slope*(low-1), low)] for x in (1, 5)]
        try:
            counts = [count_cut(curve, c) for c in cuts]
        except ValueError:
            continue
        outward.append((sum(counts), max(counts), cuts, counts))
    if not outward:
        raise ValueError('no generic outward cuts')
    _, _, cuts, counts = min(outward, key=lambda item: item[:2])
    if search:
        # Search cheap straight cuts in all directions, rather than claiming
        # these are globally shortest paths in the planar dual graph.
        radius = 10+max(abs(v) for point in curve.v for v in point)
        directions = [(F(s, 137), F(t)) for s in (-1, 1) for t in (-1, 1)]
        directions += [(F(s), F(t, 137)) for s in (-1, 1) for t in (-1, 1)]
        directions += [(F(s), F(t)+F(1, 137)) for s in (-1, 1) for t in (-1, 1)]
        for index, x in enumerate((1, 5)):
            choices = [(counts[index], cuts[index])]
            for dx, dy in directions:
                path = [(F(x), F(1)), (F(x)+radius*dx, F(1)+radius*dy)]
                try:
                    choices.append((count_cut(curve, path), path))
                except ValueError:
                    continue
            counts[index], cuts[index] = min(choices, key=lambda item: item[0])
    middle = [F(1)+F(1, 137)]
    if search:
        middle += [F(1)+F(s, d) for d in (17, 31, 67, 137) for s in (-1, 1)]
        middle += [F(1, 4), F(7, 4)]
    connecting = []
    for y in middle:
        path = [(F(1), F(1)), (F(3), y), (F(5), F(1))]
        try:
            connecting.append((count_cut(curve, path), path))
        except ValueError:
            continue
    if not connecting:
        raise ValueError('no generic connecting cut')
    i12, cut12 = min(connecting, key=lambda item: item[0])
    # Check cuts avoid all projected self-crossings as well as vertices.
    segments = list(curve.segments())
    for i, (a, b, _, _) in enumerate(segments):
        for c, d, _, _ in segments[i+1:]:
            crossing = seg_intersection(a, b, c, d)
            if crossing is None:
                continue
            for path in cuts+[cut12]:
                for l, r in zip(path, path[1:]):
                    if ((r[0]-l[0])*(crossing[1]-l[1]) ==
                            (r[1]-l[1])*(crossing[0]-l[0]) and
                            min(l[0], r[0]) <= crossing[0] <= max(l[0], r[0]) and
                            min(l[1], r[1]) <= crossing[1] <= max(l[1], r[1])):
                        raise ValueError('cut passes through a crossing')
    return {'cuts': [[[str(x), str(y)] for x, y in c] for c in cuts+[cut12]],
            'intersections': counts+[i12], 'even_x': sum(counts) % 2 == 0,
            'lemma': 'r+v<=I1; s+v<=I2; r+s<=I12; r+s=I1+I2 mod2',
            'generic_vertices_and_crossings_checked': True}


def bounds(witness, maximum_core):
    i1, i2, i12 = witness['intersections']
    if not witness['even_x']:
        raise ValueError('even-x interpolation requires even meridian parity')
    return {'X': i12//2, 'y': min(i1, i2)+maximum_core,
            'total': (i1+i2)//2+maximum_core}


def nodes(bound):
    return [(a, b) for b in range(min(bound['y'], bound['total'])+1)
            for a in range(b, b+min(bound['X'], bound['total']-b)+1)]


def eigenvalue(n):
    return -(KL.A**(2*n+2)+KL.A**(-2*n-2))


def interpolate(values, bound):
    """Triangular Newton reconstruction; values[(a,b)] are exact Q(A)."""
    if set(values) != set(nodes(bound)):
        raise ValueError('incomplete or extra interpolation nodes')
    P = PolynomialRing(KL.R, names=('X', 'y')); X, y = P.gens()
    result = P(0); newton = P(1)
    for b in range(min(bound['y'], bound['total'])+1):
        label = eigenvalue(2*b)
        denominator = KL.R(newton(X=0, y=label))
        if not denominator:
            raise ValueError('singular interpolation fiber')
        row = [(a, (KL.R(values[a, b])-result(X=eigenvalue(a)**2, y=label))/denominator)
               for a in range(b, b+min(bound['X'], bound['total']-b)+1)]
        coefficient = P(0)
        for a, value in row:
            xa = eigenvalue(a)**2; basis = P(1); den = KL.R(1)
            for other, _ in row:
                if other == a:
                    continue
                xo = eigenvalue(other)**2; basis *= X-xo; den *= xa-xo
            if not den:
                raise ValueError('singular meridian interpolation fiber')
            coefficient += value/den*basis
        result += newton*coefficient; newton *= y-label
    if any(i > bound['X'] or j > bound['y'] or i+j > bound['total'] for i, j in result.dict()):
        raise ValueError('reconstruction exceeds certified support')
    for (a, b), value in values.items():
        if result(X=eigenvalue(a)**2, y=eigenvalue(2*b)) != value:
            raise ValueError('interpolation replay failed')
    return result


def writhe(curve):
    """Oriented self-writhe in the original xy projection, matching G ports."""
    segments = list(curve.segments()); answer = 0
    for i, (a, b, la, _) in enumerate(segments):
        for j, (c, d, lb, _) in enumerate(segments[i+1:], i+1):
            if j == i+1 or i == 0 and j == len(segments)-1:
                continue
            point = seg_intersection(a, b, c, d)
            if point is None:
                continue
            def height(layer, u, v):
                return layer[0]+(point[0]-u[0])/(v[0]-u[0])*(layer[1]-layer[0])
            det = (b[0]-a[0])*(d[1]-c[1])-(b[1]-a[1])*(d[0]-c[0])
            answer += (1 if det > 0 else -1)*(1 if height(la, a, b) > height(lb, c, d) else -1)
    # The bracket port convention uses the opposite crossing sign from
    # det(over tangent, under tangent); compare first-jet derivative / 6.
    return -answer
