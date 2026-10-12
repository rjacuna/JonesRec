"""Certified combinatorial cuts in an exact rational planar arrangement.

Original diagram edges have cost one. Auxiliary bridge/bounding-box edges
have cost zero. A simple dual path gives an embedded cut crossing exactly
its cost in diagram edges. Interior face paths avoid the finitely many
vertices, crossings and punctures; no smoothing states are constructed.
"""
from fractions import Fraction as F
from functools import cmp_to_key
import heapq
from skein2disk import seg_intersection


def on(p, a, b):
    return ((b[0]-a[0])*(p[1]-a[1]) == (b[1]-a[1])*(p[0]-a[0])
            and min(a[0], b[0]) <= p[0] <= max(a[0], b[0])
            and min(a[1], b[1]) <= p[1] <= max(a[1], b[1]))


def angle_compare(a, b):
    half = lambda v: 0 if v[1] > 0 or v[1] == 0 and v[0] >= 0 else 1
    if half(a) != half(b):
        return -1 if half(a) < half(b) else 1
    cross = a[0]*b[1]-a[1]*b[0]
    return -1 if cross > 0 else 1 if cross < 0 else 0


def arrangement(curve):
    points = curve.v
    left = min(x for x, y in points)-2; right = max(x for x, y in points)+2
    low = min(y for x, y in points)-2; high = max(y for x, y in points)+2
    # A bridge connects the closed diagram to the bounding rectangle. Choose
    # a generic nonhorizontal endpoint; endpoint intersections are split.
    bridge = ((left, points[0][1]+F(1, 139)), points[0], 0)
    box = [(left, low), (right, low), (right, high), (left, high)]
    segments = [(a, b, 1) for a, b, _, _ in curve.segments()]
    segments += [(box[i], box[(i+1) % 4], 0) for i in range(4)]+[bridge]
    split = [{a, b} for a, b, _ in segments]
    for i, (a, b, _) in enumerate(segments):
        for j, (c, d, _) in enumerate(segments[i+1:], i+1):
            point = seg_intersection(a, b, c, d)
            if point is not None:
                split[i].add(point); split[j].add(point)
            else:
                for p in (a, b):
                    if on(p, c, d):
                        split[j].add(p)
                for p in (c, d):
                    if on(p, a, b):
                        split[i].add(p)
    graph = {}; edge_cost = {}
    for (a, b, cost), cuts in zip(segments, split):
        axis = 0 if a[0] != b[0] else 1
        ordered = sorted(cuts, key=lambda p: (p[axis]-a[axis])/(b[axis]-a[axis]))
        for u, v in zip(ordered, ordered[1:]):
            edge = tuple(sorted((u, v)))
            if edge in edge_cost:
                raise ValueError('overlapping arrangement edges')
            edge_cost[edge] = cost
            graph.setdefault(u, []).append(v); graph.setdefault(v, []).append(u)
    for vertex, neighbors in graph.items():
        neighbors.sort(key=cmp_to_key(lambda u, v: angle_compare(
            (u[0]-vertex[0], u[1]-vertex[1]), (v[0]-vertex[0], v[1]-vertex[1]))))
        for u, v in zip(neighbors, neighbors[1:]):
            if angle_compare((u[0]-vertex[0], u[1]-vertex[1]),
                             (v[0]-vertex[0], v[1]-vertex[1])) == 0:
                raise ValueError('overlapping outgoing rays')
    faces = []; assigned = {}
    for u in graph:
        for v in graph[u]:
            if (u, v) in assigned:
                continue
            face = []; edge = (u, v)
            while edge not in assigned:
                assigned[edge] = len(faces); face.append(edge[0])
                a, b = edge; neighbors = graph[b]
                edge = (b, neighbors[(neighbors.index(a)-1) % len(neighbors)])
            if edge != (u, v):
                raise ValueError('face walk merged incorrectly')
            faces.append(face)
    if len(graph)-len(edge_cost)+len(faces) != 2:
        raise ValueError('arrangement not connected planar cellular graph')
    area = [sum(a[0]*b[1]-a[1]*b[0] for a, b in zip(f, f[1:]+f[:1])) for f in faces]
    outside = [i for i, a in enumerate(area) if a < 0]
    if len(outside) != 1:
        raise ValueError('nonunique outer face')
    def locate(point):
        if any(on(point, u, v) for u, v in edge_cost):
            raise ValueError('puncture lies on an arrangement edge')
        candidates = []
        for i, face in enumerate(faces):
            if area[i] <= 0:
                continue
            winding = 0
            for a, b in zip(face, face[1:]+face[:1]):
                cross = (b[0]-a[0])*(point[1]-a[1])-(b[1]-a[1])*(point[0]-a[0])
                if a[1] <= point[1] < b[1] and cross > 0:
                    winding += 1
                if b[1] <= point[1] < a[1] and cross < 0:
                    winding -= 1
            if winding:
                candidates.append(i)
        if len(candidates) != 1:
            raise ValueError('ambiguous puncture face')
        return candidates[0]
    dual = [[] for _ in faces]
    edges = list(sorted(edge_cost))
    for index, (u, v) in enumerate(edges):
        a, b = assigned[u, v], assigned[v, u]
        if a != b:
            cost = edge_cost[u, v]
            dual[a].append((b, cost, index)); dual[b].append((a, cost, index))
    return edges, edge_cost, assigned, faces, dual, outside[0], locate


def shortest(dual, start, target):
    queue = [(0, start)]; distance = {start: 0}; previous = {}
    while queue:
        cost, face = heapq.heappop(queue)
        if cost != distance[face]:
            continue
        if face == target:
            break
        for other, weight, edge in dual[face]:
            value = cost+weight
            if value < distance.get(other, 10**100):
                distance[other] = value; previous[other] = (face, edge, weight)
                heapq.heappush(queue, (value, other))
    if target not in distance:
        raise ValueError('disconnected dual graph')
    path = []; current = target
    while current != start:
        face, edge, weight = previous[current]
        path.append([face, current, edge, weight]); current = face
    return distance[target], list(reversed(path))


def support_witness(curve):
    edges, costs, assigned, faces, dual, outer, locate = arrangement(curve)
    first = locate((F(1), F(1))); second = locate((F(5), F(1)))
    paths = [shortest(dual, first, outer), shortest(dual, second, outer), shortest(dual, first, second)]
    counts = [cost for cost, path in paths]
    return {'intersections': counts, 'even_x': sum(counts[:2]) % 2 == 0,
            'construction': 'simple shortest paths in rational planar arrangement dual',
            'arrangement_edges': [[[str(c) for c in p] for p in edge]+[costs[edge]] for edge in edges],
            'left_right_faces': [[assigned[u, v], assigned[v, u]] for u, v in edges],
            'faces': [[[str(c) for c in p] for p in face] for face in faces],
            'puncture_faces': [first, second], 'outer_face': outer,
            'dual_paths': [path for cost, path in paths],
            'lemma': 'embedded cuts realize simple dual paths; r+v<=I1; s+v<=I2; r+s<=I12'}
