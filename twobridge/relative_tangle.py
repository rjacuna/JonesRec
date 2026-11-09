"""Reidemeister search relative to fixed crossing data and puncture faces.

Boundary ports are the exterior halfedges meeting the selected region. They
retain their labels and component roles throughout the search. The fixed
exterior is never passed to an unrestricted link simplifier. Crossing-free
components remain in ``loops`` (with their display roles), not in a scalar.

The search explores an explicitly bounded number of R-III neighbours between
crossing-reducing R-I/R-II descents. No global minimum is claimed.
"""
from collections import deque
from copy import deepcopy
import operator
import graph_bracket as G
import u_laurent_engine as U
from skein_store import digest

VERSION = 'relative-tangle-v3'


def _integer(value, name):
    try:
        result = operator.index(value)
    except TypeError as exc:
        raise ValueError(name + ' must be an integer') from exc
    if isinstance(value, bool):
        raise ValueError(name + ' must be an integer')
    return int(result)


def _validate(spec):
    rows = spec['edges']
    if any(len(row) != 6 for row in rows):
        raise ValueError('Each edge row must have six entries.')
    for row in rows:
        for entry in row:
            _integer(entry, 'edge entry')
    edges = U.edges_of(spec)
    vertices = {v for v, h in edges}
    if len(rows) != len(edges) or set(edges) != {(v,h) for v in vertices for h in range(4)}:
        raise ValueError('Each crossing must have exactly four distinct ports.')
    for h, (d, w) in edges.items():
        if h == d or edges.get(d) != (h, G.neg(w)):
            raise ValueError('Edge pairing and windings must be reciprocal.')
    if len(spec['order']) != len(vertices) or set(spec['order']) != vertices:
        raise ValueError('The processing order must contain each crossing exactly once.')
    for loop in spec.get('loops', []):
        if len(loop) != 2:
            raise ValueError('Each closed component needs two puncture windings.')
        for entry in loop:
            _integer(entry, 'loop winding')
    if len(spec.get('loop_roles', [])) > len(spec.get('loops', [])):
        raise ValueError('A loop role must refer to a closed component.')
    for term in spec['factor']:
        if len(term) != 5:
            raise ValueError('A framing term needs four exponents and a coefficient.')
        for entry in term:
            _integer(entry, 'factor entry')


def region(source, movable=None):
    vertices = {v for v, h in U.edges_of(source)}
    movable = vertices if movable is None else {_integer(v, 'crossing') for v in movable}
    if not movable <= vertices:
        raise ValueError('Movable crossings must belong to the source diagram.')
    fixed = vertices - movable
    edges = U.edges_of(source)
    ports = [h for h, (d, w) in sorted(edges.items()) if h[0] in fixed and d[0] in movable]
    # Trace the boundary of the ribbon neighbourhood of the movable graph.
    # Each cycle gives the cyclic order on one boundary component, viewed
    # from inside the region. Port names are exterior halfedges, never indices
    # into a list that could be renumbered by a move.
    remaining = {edges[h][0] for h in ports}
    cycles = []
    while remaining:
        start = min(remaining)
        cur, cycle = start, []
        while True:
            remaining.remove(cur)
            cycle.append(list(edges[cur][0]))
            cur = (cur[0], (cur[1] + 1) % 4)
            while edges[cur][0][0] in movable:
                dest = edges[cur][0]
                cur = (dest[0], (dest[1] + 1) % 4)
            if cur == start:
                break
        cycles.append(cycle)
    return {'movable': sorted(movable), 'fixed': sorted(fixed),
            'ports': [list(h) for h in ports],
            'port_cycles': cycles,
            'exterior_edges': [row for row in source['edges'] if row[0] in fixed and row[2] in fixed]}


def inventory(spec):
    """Number of actual strand components, counted separately even if roles agree."""
    edges = U.edges_of(spec)
    seen = set()
    result = list(spec.get('loop_roles', []))
    result += [None] * (len(spec.get('loops', [])) - len(result))
    for h in sorted(edges):
        if h in seen:
            continue
        pending = [h]
        while pending:
            cur = pending.pop()
            if cur in seen:
                continue
            seen.add(cur)
            pending.extend([edges[cur][0], (cur[0], (cur[1] + 2) % 4)])
        result.append(edges.roles[h] if isinstance(edges, G.ComponentEdges) else None)
    return sorted(result, key=lambda r: (r is not None, str(r)))


def _splice(edges, vertices, pairs):
    """G.reconnect, retaining the origin of every newly closed component."""
    out, loops = G.reconnect(edges, vertices, pairs)
    pairing = {a: b for a, b in pairs for a, b in ((a, b), (b, a))}
    removed = set(pairing)
    used = set()
    for start, (cur, weight) in edges.items():
        if start in removed or cur not in removed:
            continue
        while cur in removed and cur not in used:
            used.add(cur)
            paired = pairing[cur]
            used.add(paired)
            cur = edges[paired][0]
    origins = []
    for h in sorted(removed):
        if h in used:
            continue
        cur = h
        cycle = set()
        while cur not in cycle:
            cycle.add(cur)
            paired = pairing[cur]
            cycle.add(paired)
            used.update((cur, paired))
            cur = edges[paired][0]
        origins.append((cycle, edges.roles[h] if isinstance(edges, G.ComponentEdges) else None))
    if len(origins) != len(loops):
        raise ValueError('Closed-component accounting failed.')
    return out, loops, origins


def reductions(spec, movable):
    edges = U.edges_of(spec)
    for h, (dest, w) in sorted(edges.items()):
        if h[0] not in movable:
            continue
        nxt = (dest[0], (dest[1] + 1) % 4)
        if nxt == h and w == (0, 0) and (
                'simplify_roles' not in spec or edges.roles[h] in spec['simplify_roles']):
            yield {'kind': 'R1', 'port': list(h)}
        if nxt not in edges or nxt[0] not in movable:
            continue
        d2, w2 = edges[nxt]
        if (d2[0], (d2[1] + 1) % 4) == h and h[0] != nxt[0] and G.add(w, w2) == (0, 0) and h[1] % 2 == dest[1] % 2:
            yield {'kind': 'R2', 'port': list(h)}


def faces(edges):
    seen = set()
    for h in sorted(edges):
        if h in seen:
            continue
        face, cur, winding = [], h, (0, 0)
        while cur not in seen:
            seen.add(cur)
            face.append(cur)
            dest, w = edges[cur]
            winding = G.add(winding, w)
            cur = (dest[0], (dest[1] + 1) % 4)
        yield face, winding


def births(spec, movable):
    """Two over/under choices for a finger move across an empty disk face."""
    from itertools import combinations
    edges = U.edges_of(spec)
    for face, winding in faces(edges):
        if winding != (0, 0) or len({v for v, h in face}) != len(face):
            continue
        for h, k in combinations(face, 2):
            if 'simplify_roles' in spec and not ({edges.roles[h],edges.roles[k]} & set(spec['simplify_roles'])):
                continue
            if not {h[0], k[0], edges[h][0][0], edges[k][0][0]} <= movable:
                continue
            if edges[h][0] == k:
                continue
            for over in (0, 1):
                yield {'kind': 'R2_birth', 'ports': [list(h), list(k)], 'over': over}


def _birth(edges, move):
    h, k = map(tuple, move['ports'])
    a, wh = edges[h]
    b, wk = edges[k]
    face = next(f for f,w in faces(edges) if w==(0,0) and h in f and k in f)
    potentials = {}
    value = (0,0)
    for dart in face:
        potentials[dart[0]] = value
        value = G.add(value,edges[dart][1])
    x = max((v for v, j in edges), default=-1) + 1
    y = x + 1
    rotation = move['over']
    def port(v, j):
        return (v, (j + rotation) % 4)
    out = {s: e for s, e in edges.items() if s not in (h, a, k, b)}
    # All four tails must use one face potential. Splitting each old edge
    # independently can create spurious puncture charges in the new faces.
    connections = [(h,port(y,0),G.neg(potentials[h[0]])),
                   (a,port(x,2),G.neg(G.add(potentials[h[0]],wh))),
                   (k,port(x,1),G.neg(potentials[k[0]])),
                   (b,port(y,1),G.neg(G.add(potentials[k[0]],wk))),
                   (port(x,0),port(y,2),(0,0)), (port(x,3),port(y,3),(0,0))]
    for s, d, w in connections:
        out[s] = (d, w)
        out[d] = (s, G.neg(w))
    if isinstance(edges, G.ComponentEdges):
        roles = dict(edges.roles)
        for j in (0,2):
            roles[port(x,j)] = roles[port(y,j)] = edges.roles[h]
        for j in (1,3):
            roles[port(x,j)] = roles[port(y,j)] = edges.roles[k]
        out = G.ComponentEdges(out, roles)
    if sum(1 for f,w in faces(out)) != sum(1 for f,w in faces(edges)) + 2:
        raise ValueError('The finger move does not preserve the planar embedding.')
    return out


def apply(spec, move, movable):
    """Validate a single local move, then preserve its framing and loop data."""
    edges = U.edges_of(spec)
    kind = move.get('kind')
    if kind == 'pickup':
        from marked_pickup import apply as pickup
        return pickup(spec, move, movable)
    child = deepcopy(spec)
    if kind == 'R2_birth':
        if move not in births(spec, movable):
            raise ValueError('R2 insertion is not inside a movable empty face.')
        out = _birth(edges, move)
        child['order'] = spec['order'] + sorted({v for v,h in out} - {v for v,h in edges})
    elif kind == 'R3':
        face = [tuple(h) for h in move['face']]
        if not {v for v, h in face} <= movable or face not in G.r3_faces(edges):
            raise ValueError('R3 is not a puncture-free face inside the movable region.')
        out = G.r3(edges, face)
    else:
        if move not in list(reductions(spec, movable)):
            raise ValueError('Reduction is not a puncture-free face inside the movable region.')
        h = tuple(move['port'])
        dest = edges[h][0]
        if kind == 'R1':
            v = h[0]
            others = [(v, j) for j in range(4) if (v, j) not in (h, dest)]
            out, loops, origins = _splice(edges, {v}, [(h, dest), tuple(others)])
            artificial = next(i for i, (cycle, role) in enumerate(origins) if cycle == {h, dest})
            if loops[artificial] != (0, 0):
                raise ValueError('The curl encloses a puncture.')
            loops.pop(artificial)
            origins.pop(artificial)
            exponent = -3 if {h[1], dest[1]} in ({0, 1}, {2, 3}) else 3
            child['factor'] = U.encode((G.Poly(U.decode(spec['factor'])) * G.Poly.const(-1, exponent)).d)
        elif kind == 'R2':
            vertices = {h[0], dest[0]}
            pairs = [((v, j), (v, j + 2)) for v in vertices for j in (0, 1)]
            out, loops, origins = _splice(edges, vertices, pairs)
        else:
            raise ValueError('Unknown relative Reidemeister move.')
        roles = list(child.get('loop_roles', []))
        roles += [None] * (len(child.get('loops', [])) - len(roles))
        child['loops'] = list(child.get('loops', [])) + [list(w) for w in loops]
        child['loop_roles'] = roles + [role for cycle, role in origins]
    child['edges'] = [[v, h, u, k, *w] for (v, h), ((u, k), w) in sorted(out.items())]
    child.update(G.component_data(out))
    remaining = {v for v, h in out}
    child['order'] = [v for v in child['order'] if v in remaining]
    child['contracted_crossings'] = len(remaining)
    return child


def _descend(spec, movable):
    moves = []
    while True:
        move = next(reductions(spec, movable), None)
        if move is None:
            return spec, moves
        spec = apply(spec, move, movable)
        moves.append(move)


def _identity(spec):
    # Keep vertex labels: boundary halfedges and the exterior must not be renumbered.
    return digest({key: spec.get(key) for key in ('edges', 'factor', 'loops', 'loop_roles', 'component_roles')})


def _score(spec):
    edges = U.edges_of(spec)
    done = set()
    cuts = []
    for v in spec['order']:
        done.add(v)
        cuts.append(sum(u not in done for (a, h), ((u, k), w) in edges.items() if a in done))
    return len(spec['order']), max(cuts, default=0), sum(cuts)


def _fixed(source, selected, boundary):
    before, after = U.edges_of(source), U.edges_of(selected)
    for v in boundary['fixed']:
        if any((v, h) not in after for h in range(4)):
            raise ValueError('A fixed crossing was removed.')
    for v, h, u, k, a, b in boundary['exterior_edges']:
        if after.get((v, h)) != ((u, k), (a, b)):
            raise ValueError('A fixed exterior edge was changed.')
    if isinstance(before, G.ComponentEdges):
        if any(after.roles[h] != before.roles[h] for h in before if h[0] in boundary['fixed']):
            raise ValueError('A boundary component label was changed.')
    if inventory(source) != inventory(selected):
        raise ValueError('A strand component was lost or relabelled.')


def _pickup_descend(source, spec, boundary):
    """Accept only independently replayed, strictly reducing pickup moves."""
    from marked_pickup import proposals
    path = []
    while True:
        active = {v for v,h in U.edges_of(spec)} - set(boundary['fixed'])
        winner = None
        for move in proposals(spec, active):
            if 'simplify_roles' in spec and U.edges_of(spec).roles[tuple(move['strand'][0])] not in spec['simplify_roles']:
                continue
            try:
                child = apply(spec, move, active)
                child, reductions = _descend(child, {v for v,h in U.edges_of(child)} - set(boundary['fixed']))
                _validate(child)
                _fixed(source, child, boundary)
            except ValueError:
                continue
            if _score(child) < _score(spec) and (winner is None or _score(child) < _score(winner[0])):
                winner = child, [move] + reductions
        if winner is None:
            return spec, path
        spec, moves = winner
        path.extend(moves)


def enhance(source, movable=None, max_states=3113, max_extra_crossings=2, pickup=True):
    _validate(source)
    max_states = _integer(max_states, 'max_states')
    if max_states < 1:
        raise ValueError('max_states must be positive.')
    max_extra_crossings = _integer(max_extra_crossings, 'max_extra_crossings')
    if max_extra_crossings < 0:
        raise ValueError('max_extra_crossings must be nonnegative.')
    if not isinstance(pickup, bool):
        raise ValueError('pickup must be True or False.')
    all_crossings = movable is None
    boundary = region(source, movable)
    movable = set(boundary['movable'])
    best, initial_moves = deepcopy(source), []
    if pickup:
        best, pickup_moves = _pickup_descend(source, best, boundary)
        initial_moves.extend(pickup_moves)
    best, reduction_moves = _descend(best, {v for v,h in U.edges_of(best)} - set(boundary['fixed']))
    initial_moves.extend(reduction_moves)
    best_moves = initial_moves
    queue = deque([(best, best_moves)])
    raised = deque()
    seen = {_identity(best)}
    tested = 0
    exhausted = False
    while (queue or raised) and tested < max_states:
        current, path = (raised if raised and (not queue or tested % 4 == 3) else queue).popleft()
        active = {v for v,h in U.edges_of(current)} - set(boundary['fixed'])
        tested += 1
        for face in G.r3_faces(U.edges_of(current)):
            if not {v for v, h in face} <= active:
                continue
            step = {'kind': 'R3', 'face': [list(h) for h in face]}
            child, descent = _descend(apply(current, step, active), active)
            key = _identity(child)
            if key in seen:
                continue
            # Bound both the work list and explored states, not just iterations.
            if len(seen) >= max_states:
                exhausted = True
                continue
            seen.add(key)
            moves = path + [step] + descent
            if _score(child) < _score(best):
                best, best_moves = child, moves
                queue.appendleft((child, moves))
            else:
                queue.append((child, moves))
        # Raised diagrams are kept until an R-III move has had a chance to
        # move the finger; immediately descending would simply erase it.
        if len(current['order']) + 2 <= len(best['order']) + max_extra_crossings:
            from itertools import islice
            for step in islice(births(current, active), 8):
                child = apply(current, step, active)
                key = _identity(child)
                if key in seen:
                    continue
                if len(seen) >= max_states:
                    exhausted = True
                    break
                seen.add(key)
                raised.append((child, path + [step]))
    if pickup:
        best, pickup_moves = _pickup_descend(source, best, boundary)
        best_moves += pickup_moves
    _fixed(source, best, boundary)
    receipt = {'schema': VERSION, 'source_sha256': digest(source), 'boundary': boundary,
               'all_crossings': all_crossings,
               'moves': best_moves, 'result_sha256': digest(best),
               'before': list(_score(source)), 'after': list(_score(best)),
               'states_examined': tested, 'states_discovered': len(seen),
               'max_states': max_states, 'search_exhausted': not queue and not raised and not exhausted,
               'max_extra_crossings': max_extra_crossings, 'births_per_state': 8,
               'pickup': pickup,
               'global_minimum_claimed': False}
    replay(source, best, receipt)
    return {'spec': best, 'enhancement': {'source_spec': source, 'relative_tangle': receipt}}


def replay(source, selected, receipt):
    _validate(source)
    _validate(selected)
    if receipt['schema'] not in (VERSION,'relative-tangle-v1','relative-tangle-v2') or receipt['source_sha256'] != digest(source):
        raise ValueError('The move record belongs to a different source.')
    if receipt['schema'] != VERSION and any(m['kind']=='R2_birth' for m in receipt['moves']):
        raise ValueError('Legacy R2-birth receipts must be recomputed with face-potential transport.')
    boundary = region(source, receipt['boundary']['movable'])
    if boundary != receipt['boundary']:
        raise ValueError('The fixed boundary does not match the source.')
    current = deepcopy(source)
    for move in receipt['moves']:
        active = {v for v,h in U.edges_of(current)} - set(boundary['fixed'])
        current = apply(current, move, active)
        _fixed(source, current, boundary)
    if current != selected or digest(selected) != receipt['result_sha256']:
        raise ValueError('The replayed result differs from the supplied diagram.')
    _fixed(source, selected, boundary)
    return True
