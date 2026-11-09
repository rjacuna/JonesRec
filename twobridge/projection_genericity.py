"""Exact generic-projection admission and complete Morse event generation.

Pure Python/Fraction: no fusion or Sage dependency. A successful return checks
the supplied projection, not merely the existence of a nearby generic one.
"""
from fractions import Fraction as F


def compile_generic_events(points, punctures=None):
    """Return (segments, sorted events, certificate) for closed 3D polygons.

    Fixed punctures are included in every pair test. Only the common endpoint
    of two adjacent polygon edges is permitted as an endpoint intersection.
    Parallel disjoint projections are valid; collinear overlap is not.
    """
    if not points or any(len(p) < 3 for p in points):
        raise ValueError('projection requires nonempty closed polygons with at least three vertices')
    points = [[tuple(F(c) for c in v) for v in p] for p in points]
    heights = [v[2] for p in points for v in p]
    low, high = min(heights)-1, max(heights)+1
    segments = {(ci, i): (p[i], p[(i+1) % len(p)])
                for ci, p in enumerate(points) for i in range(len(p))}
    for index, (x, y) in enumerate(punctures or ((1, 1), (5, 1)), 1):
        segments[-index, 0] = ((F(x), F(y), low), (F(x), F(y), high))
    lines = {}
    for edge, (a, b) in segments.items():
        if a[2] == b[2]:
            raise ValueError('horizontal projected edge')
        slope = (b[0]-a[0])/(b[2]-a[2])
        lines[edge] = (slope, a[0]-slope*a[2])
    if len(set(heights)) != len(heights):
        raise ValueError('coincident Morse vertex heights')
    events = []
    for ci, p in enumerate(points):
        for i, v in enumerate(p):
            before, after = (ci, (i-1) % len(p)), (ci, i)
            if p[i-1][2] > v[2] < p[(i+1) % len(p)][2]:
                kind = 'cup'
            elif p[i-1][2] < v[2] > p[(i+1) % len(p)][2]:
                kind = 'cap'
            else:
                kind = 'vertex'
            events.append((v[2], kind, before, after, v[0]))
    keys = list(segments)
    pairs = crossings = 0
    for k, e in enumerate(keys):
        a, b = segments[e]
        me, ce = lines[e]
        for f in keys[k+1:]:
            pairs += 1
            c, d = segments[f]
            mf, cf = lines[f]
            lo = max(min(a[2], b[2]), min(c[2], d[2]))
            hi = min(max(a[2], b[2]), max(c[2], d[2]))
            if lo > hi:
                continue
            adjacent = (e[0] == f[0] and e[0] >= 0 and
                        (e[1]-f[1]) % len(points[e[0]]) in
                        (1, len(points[e[0]])-1))
            if me == mf:
                if ce != cf:
                    continue
                if lo < hi:
                    raise ValueError('collinear projected edge overlap')
                z = lo
            else:
                z = (cf-ce)/(me-mf)
                if not lo <= z <= hi:
                    continue
            endpoint = z in (a[2], b[2], c[2], d[2])
            if endpoint:
                shared = {v for v in (a, b) if v in (c, d) and v[2] == z}
                if adjacent and shared:
                    continue
                raise ValueError('projected vertex-on-edge or nonincident endpoint contact')
            if adjacent:
                raise ValueError('adjacent projected edges cross away from their vertex')
            ye = a[1]+(z-a[2])*(b[1]-a[1])/(b[2]-a[2])
            yf = c[1]+(z-c[2])*(d[1]-c[1])/(d[2]-c[2])
            if ye == yf:
                raise ValueError('non-generic overcrossing')
            events.append((z, 'crossing', e, f, e if ye > yf else f))
            crossings += 1
    events.sort(key=lambda event: event[0])
    if len({event[0] for event in events}) != len(events):
        raise ValueError('coincident Morse events')
    return segments, events, {
        'certified': True,
        'arithmetic': 'exact rational',
        'vertices': len(heights),
        'segments_including_punctures': len(segments),
        'pairs_checked': pairs,
        'crossings': crossings,
        'nonhorizontal_edges': True,
        'no_projected_overlaps_or_nonincident_endpoint_contacts': True,
        'transverse_double_crossings_with_distinct_depths': True,
        'distinct_event_heights': True,
        'puncture_pairs_included': True,
    }
