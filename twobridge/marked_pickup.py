"""Spherogram strand pickup inside a certified unpunctured disk of faces.

The dual-route proposal and strand surgery follow Spherogram's pickup code.
See https://snappy.computop.org/spherogram.html#spherogram.Link.simplify.
We retain the marked rotation system and prohibit changing the fixed exterior.
A proposal is accepted only with a disk of zero-winding faces supporting it;
cochain potentials on that disk transport the original edge windings exactly.
"""
from copy import deepcopy
import networkx as nx
from spherogram import Crossing, Link
from spherogram.links import simplify as S
import graph_bracket as G
import u_laurent_engine as U


class MarkedCrossing(Crossing):
    def __init__(self, label):
        super().__init__(label)
        self.port_rotation = 0

    def rotate(self, amount):
        super().rotate(amount)
        self.port_rotation = (self.port_rotation + amount) % 4


def _link(spec):
    vertices = {v: MarkedCrossing(v) for v in spec['order']}
    for v,h,u,k,a,b in spec['edges']:
        vertices[v][h] = vertices[u][k]
    link = Link(list(vertices.values()))
    return link


def _port(corner):
    return corner.crossing.label, (corner.strand_index + getattr(corner.crossing, 'port_rotation', 0)) % 4


def _edge(corner):
    return tuple(sorted((_port(corner), _port(corner.opposite()))))


def _prepare(dual, edges):
    if hasattr(dual,'face_edges'):
        return
    dual.face_edges = []
    dual.face_vertices = []
    dual.face_windings = []
    dual.edge_faces = {}
    dual.disk_cache = {}
    for i,face in enumerate(dual.faces):
        dual.face_edges.append({_edge(c.rotate(1)) for c in face})
        dual.face_vertices.append({_port(c)[0] for c in face})
        dual.face_windings.append(tuple(sum(edges[_port(c.rotate(1))][1][j] for c in face) for j in range(2)))
        for c in face:
            dual.edge_faces[_edge(c)] = {dual.edge_to_face[c],dual.edge_to_face[c.opposite()]}


def _disk(dual, face_ids, edges, movable):
    """Check that the face complex has an unpunctured disk neighbourhood."""
    _prepare(dual,edges)
    if any(dual.face_windings[f] != (0,0) for f in face_ids):
        return None
    support_edges = set().union(*(dual.face_edges[f] for f in face_ids))
    vertices = set().union(*(dual.face_vertices[f] for f in face_ids))
    boundary = []
    for a,b in support_edges:
        # Faces on the two sides of this edge.
        incident = dual.edge_faces[a,b]
        if not incident <= face_ids:
            boundary.append((a[0],b[0]))
    if len(vertices) - len(support_edges) + len(face_ids) != 1:
        return None
    boundary_graph = nx.MultiGraph()
    boundary_graph.add_edges_from(boundary)
    # Faces may meet at a vertex along the old strand. Their regular
    # neighbourhood is still a disk: connected planar support and chi=1
    # are the criterion, not a simple combinatorial boundary polygon.
    support_graph = nx.Graph()
    support_graph.add_edges_from((a[0],b[0]) for a,b in support_edges)
    if not boundary_graph or not nx.is_connected(support_graph):
        return None
    if not (vertices - set(boundary_graph)) <= movable:
        return None
    # Every edge of the disk is exact as a 1-cochain. This is also an
    # independent check that its boundary does not wind about a puncture.
    potential = {}
    neighbors = {v:[] for v in vertices}
    for a,b in support_edges:
        neighbors[a[0]].append((b[0],edges[a][1]))
        neighbors[b[0]].append((a[0],edges[b][1]))
    for root in sorted(vertices):
        if root in potential:
            continue
        potential[root] = (0,0)
        pending = [root]
        while pending:
            v = pending.pop()
            for dest,weight in neighbors[v]:
                proposed = G.add(potential[v],weight)
                if dest in potential:
                    if potential[dest] != proposed:
                        return None
                else:
                    potential[dest] = proposed
                    pending.append(dest)
    return potential


def _complete_disk(dual, seed, edges, movable):
    """Fill unmarked complementary holes before testing the supporting disk."""
    _prepare(dual,edges)
    key = frozenset(seed)
    if key in dual.disk_cache:
        return dual.disk_cache[key]
    result = _complete_disk_uncached(dual,seed,edges,movable)
    dual.disk_cache[key] = result
    return result


def _complete_disk_uncached(dual,seed,edges,movable):
    marked = {i for i,w in enumerate(dual.face_windings) if w != (0,0)}
    if seed & marked:
        return None
    outside = set(dual) - seed
    components = list(nx.connected_components(dual.subgraph(outside)))
    protected = [c for c in components if c & marked]
    if len(protected) > 1 or not components:
        return None
    exterior = protected[0] if protected else max(components,key=len)
    patch = set(dual) - exterior
    potential = _disk(dual,patch,edges,movable)
    return (patch,potential) if potential is not None else None


def _proposals(spec, movable):
    """Find shorter over/under routes using Spherogram's dual graph."""
    if not spec['order']:
        return
    link = _link(spec)
    dual = S.dual_graph_as_nx(link,graph_class=nx.MultiGraph)
    edges = U.edges_of(spec)
    _prepare(dual,edges)
    for kind in ('over', 'under'):
        for full_strand in S.over_or_under_strands(link, kind):
            # Include subarcs: a maximal strand may touch a puncture face
            # even when a smaller pickup has an unpunctured supporting disk.
            for length in range(len(full_strand), 1, -1):
                for start in range(len(full_strand)-length+1):
                    strand = full_strand[start:start+length]
                    removed = {c.crossing for c in strand}
                    if len(removed) != len(strand) or not {c.label for c in removed} <= movable:
                        continue
                    first, last = strand[0].previous(), strand[-1].next()
                    if first.crossing in removed or last.crossing in removed:
                        continue
                    crossed = S.dual_edges(strand, dual)
                    old_faces = {f for pair in crossed for f in pair}
                    # Build the graph with the exact primal interface retained.
                    # Parallel interfaces must not be conflated: only edges of
                    # the old arc are free after that arc has been removed.
                    free = {_edge(c) for c in strand + [last]}
                    route_graph = nx.Graph()
                    unmarked = {i for i,w in enumerate(dual.face_windings) if w == (0,0)}
                    route_graph.add_nodes_from(('face',f) for f in unmarked)
                    for f,g,data in dual.edges(data=True):
                        if f not in unmarked or g not in unmarked:
                            continue
                        c = data['interface'][f]
                        if c.crossing.label not in movable and c.opposite().crossing.label not in movable:
                            continue
                        w = 0 if _edge(c) in free else 1
                        # Subdivide every dual edge so equally cheap parallel
                        # interfaces remain different routes, including their
                        # different homotopy classes around a puncture.
                        middle = ('edge',_edge(c))
                        route_graph.add_node(middle,interface=data['interface'])
                        route_graph.add_edge(('face',f),middle,weight=w)
                        route_graph.add_edge(middle,('face',g),weight=w)
                    source, target = crossed[0][0], crossed[-1][0]
                    try:
                        from itertools import islice
                        for path in islice(nx.shortest_simple_paths(route_graph,('face',source),('face',target),weight='weight'),128):
                            doubled_cost = sum(route_graph[a][b]['weight'] for a,b in zip(path,path[1:]))
                            if doubled_cost >= 2*length:
                                break
                            route = [v for kind,v in path[::2]]
                            completions = [_complete_disk(dual,set(route) | side,edges,movable)
                                           for side in ({a for a,b in crossed},
                                                        {b for a,b in crossed},old_faces)]
                            completion = next((c for c in completions if c is not None),None)
                            if completion is not None:
                                patch,potential = completion
                                yield {'kind':'pickup','strand_kind':kind,
                                       'strand':[list(_port(c)) for c in strand],
                                       'route':route,'faces':sorted(patch),
                                       'route_edges':[list(_port(route_graph.nodes[node]['interface'][f]))
                                                      for f,node in zip(route,path[1::2])]}
                                break
                    except (nx.NetworkXNoPath,nx.NodeNotFound):
                        continue


def _apply(spec, move, movable):
    """Replay a disk-supported pickup without Spherogram's unlink cleanup."""
    link = _link(spec)
    dual = S.dual_graph_as_nx(link,graph_class=nx.MultiGraph)
    corners = {_port(c):c for c in link.crossing_entries()}
    try:
        strand = [corners[tuple(h)] for h in move['strand']]
    except KeyError as exc:
        raise ValueError('The pickup strand is not an oriented strand.') from exc
    kind = move['strand_kind']
    if kind not in ('over','under') or len(strand) < 2:
        raise ValueError('Invalid pickup kind or strand length.')
    if any(not getattr(c,'is_'+kind+'_crossing')() for c in strand):
        raise ValueError('The pickup mixes overpasses and underpasses.')
    if any(a.next() != b for a,b in zip(strand,strand[1:])):
        raise ValueError('The pickup strand is not contiguous.')
    removed = {c.crossing for c in strand}
    if len(removed) != len(strand) or not {c.label for c in removed} <= movable:
        raise ValueError('Pickup crosses itself or meets a fixed crossing.')
    start, end = strand[0].previous(), strand[-1].next()
    if start.crossing in removed or end.crossing in removed:
        raise ValueError('Pickup endpoints must survive the surgery.')
    crossed = S.dual_edges(strand,dual)
    route = move['route']
    if not route or route[0] != crossed[0][0] or route[-1] != crossed[-1][0] or len(set(route)) != len(route):
        raise ValueError('Pickup route endpoints or face order are invalid.')
    patch = set(move['faces'])
    if not patch <= set(range(len(dual.faces))):
        raise ValueError('Pickup refers to an unknown supporting face.')
    if not set(route) <= patch or any(not (set(pair) & patch) for pair in crossed):
        raise ValueError('Pickup supporting faces do not match its route.')
    edges = U.edges_of(spec)
    potential = _disk(dual,patch,edges,movable)
    if potential is None:
        raise ValueError('Pickup is not supported in an unpunctured movable disk.')
    free = {_edge(c) for c in strand + [end]}
    interfaces = []
    all_corners = {_port(c):c for v in link.crossings for c in v.crossing_strands()}
    if len(move['route_edges']) != len(route)-1:
        raise ValueError('Each dual route step needs its specific primal edge.')
    for f,g,h in zip(route,route[1:],move['route_edges']):
        c = all_corners.get(tuple(h))
        if c is None or dual.edge_to_face[c] != f or dual.edge_to_face[c.opposite()] != g:
            raise ValueError('Pickup route crosses nonadjacent faces.')
        if c.crossing.label not in movable and c.opposite().crossing.label not in movable:
            raise ValueError('Pickup route crosses a fixed exterior edge.')
        if _edge(c) not in free:
            interfaces.append(c)
    if len(interfaces) >= len(removed):
        raise ValueError('Pickup does not reduce the crossing count.')
    before_writhe = sum(c.sign for c in link.crossings)
    # Native reconnection retains any other component which loses its last
    # crossing when the lifted strand is removed.
    from relative_tangle import _splice
    vertices = {c.label for c in removed}
    pairs = [((v,j),(v,j+2)) for v in vertices for j in (0,1)]
    smoothed, loops, origins = _splice(edges,vertices,pairs)
    S.remove_strand(link,strand)
    loose = start.rotate(2)
    next_label = max(spec['order']) + 1
    new_crossings = []
    new_roles = {}
    for i,c in enumerate(interfaces):
        # Spherogram's cross() follows removed crossings to a surviving
        # endpoint. A now-isolated circle has none; reject this candidate
        # instead of letting that walk cycle forever or dropping the circle.
        for endpoint in (c,c.opposite()):
            cursor,seen = endpoint,set()
            while cursor.crossing not in link.crossings:
                if cursor in seen:
                    raise ValueError('Pickup interface has no surviving crossing anchor.')
                seen.add(cursor)
                cursor = cursor.next()
        crossed_role = edges.roles[_port(c)] if isinstance(edges,G.ComponentEdges) else None
        crossing, loose = S.cross(link,c,kind,loose,next_label+i)
        new_crossings.append(crossing)
        potential[crossing.label] = (0,0)
        if isinstance(edges,G.ComponentEdges):
            lifted_role = edges.roles[_port(strand[0])]
            for j in range(4):
                is_lifted = j%2 == (1 if kind=='over' else 0)
                new_roles[crossing.label,j] = lifted_role if is_lifted else crossed_role
    end.crossing[end.strand_index] = loose
    link.crossings.extend(new_crossings)
    writhe_change = before_writhe - sum(c.sign for c in link.crossings)
    out = {}
    def anchor(h):
        # Keep the original weight on a tail entering the moving disk. Its
        # outside endpoint need not itself lie in a selected face.
        if h in edges and edges[h][0][0] in vertices:
            d,w = edges[h]
            if d[0] in potential:
                return G.add(potential[d[0]],G.neg(w))
        if h[0] in potential:
            return potential[h[0]]
        raise ValueError('Pickup changes an edge outside its supporting disk.')
    for c in link.crossings:
        for j,(d,k) in enumerate(c.adjacent):
            h = c.label,(j+getattr(c,'port_rotation',0))%4
            dest = d.label,(k+getattr(d,'port_rotation',0))%4
            if h in edges and edges[h][0] == dest:
                w = edges[h][1]
            else:
                w = G.add(anchor(dest),G.neg(anchor(h)))
            out[h] = dest,w
    # A route can meet the same strand again after earlier reconnections.
    # Reject a stale Spherogram interface before passing it to the native
    # splice, which requires reciprocal halfedges.
    if any(out.get(dest) != (h, G.neg(w)) for h, (dest, w) in out.items()):
        raise ValueError('Pickup route produces nonreciprocal halfedges.')
    if isinstance(edges,G.ComponentEdges):
        roles = {h:edges.roles[h] for h in out if h in edges}
        roles.update(new_roles)
        # Propagate the surviving source roles along each complete strand.
        for h in out:
            if h not in roles:
                pending, component = [h],set()
                while pending:
                    a = pending.pop()
                    if a in component:
                        continue
                    component.add(a)
                    pending += [out[a][0],(a[0],(a[1]+2)%4)]
                labels = {roles[a] for a in component if a in roles}
                if len(labels) != 1:
                    raise ValueError('Pickup loses or merges component identities.')
                roles.update({a:next(iter(labels)) for a in component})
        out = G.ComponentEdges(out,roles)
    # Smoothing the new crossings must recover the same marked connections
    # as smoothing the old ones, including any crossing-free components.
    new_ids = {c.label for c in new_crossings}
    check, new_loops, new_origins = _splice(out,new_ids,
        [((v,j),(v,j+2)) for v in new_ids for j in (0,1)]) if new_ids else (out,[],[])
    if dict(check) != dict(smoothed):
        raise ValueError('Pickup does not preserve the marked straight connections.')
    # A loop still represented by new crossings is already present in out;
    # only components actually lost by Spherogram's surgery are made explicit.
    def loop_key(w, role):
        return min(tuple(w),G.neg(tuple(w))),role
    retained = [loop_key(w,role) for w,(cycle,role) in zip(new_loops,new_origins)]
    missing = []
    for w,(cycle,role) in zip(loops,origins):
        key = loop_key(w,role)
        if key in retained:
            retained.remove(key)
        else:
            missing.append((w,role))
    if retained:
        raise ValueError('Pickup creates an extra closed component.')
    result = deepcopy(spec)
    result['factor'] = U.encode((G.Poly(U.decode(spec['factor'])) *
        G.Poly.const(-1 if writhe_change%2 else 1,-3*writhe_change)).d)
    result['edges'] = [[v,h,u,k,*w] for (v,h),((u,k),w) in sorted(out.items())]
    result.update(G.component_data(out))
    result['order'] = [v for v in spec['order'] if v not in vertices] + sorted(new_ids)
    result['contracted_crossings'] = len(result['order'])
    result['loops'] = list(spec.get('loops',[])) + [list(w) for w,role in missing]
    roles = list(spec.get('loop_roles',[]))
    roles += [None]*(len(spec.get('loops',[]))-len(roles))
    result['loop_roles'] = roles + [role for w,role in missing]
    return result


def _label_components(spec):
    if 'component_roles' in spec:
        return deepcopy(spec)
    result = deepcopy(spec)
    edges = U.edges_of(spec)
    roles = {}
    for h in sorted(edges):
        if h in roles:
            continue
        role = '__pickup_component_' + str(len(set(roles.values())))
        pending = [h]
        while pending:
            a = pending.pop()
            if a in roles:
                continue
            roles[a] = role
            pending += [edges[a][0],(a[0],(a[1]+2)%4)]
    result['component_roles'] = [[v,h,r] for (v,h),r in sorted(roles.items())]
    return result


def _pin(spec, choice):
    """Replace each marked puncture by an immovable small collar circle.

    The collar meets one boundary edge twice. Its small marked bigon is
    excluded from routing; its outer face is unpunctured and can be traversed.
    This retains routes near punctures without allowing them across punctures.
    """
    from relative_tangle import faces
    current = _label_components(spec)
    pins = []
    for i in range(2):
        edges = U.edges_of(current)
        face_list = list(faces(edges))
        charges = [w[i] for f,w in face_list if w[i]]
        if charges and sorted(charges) != [-1,1]:
            raise ValueError('Face windings do not describe a single marked puncture.')
        marked = [(f,w) for f,w in face_list if w[i] == -1]
        if not marked:
            continue
        if len(marked) != 1:
            raise ValueError('A puncture must belong to one marked face.')
        face,w = marked[0]
        h = face[(choice // (4**i)) % len(face)]
        dest, old_weight = edges[h]
        x = max(current['order']) + 1
        y = x + 1
        out = {a:e for a,e in edges.items() if a not in (h,dest)}
        mark = tuple(-1 if j == i else 0 for j in range(2))
        connections = [(h,(y,0),old_weight),(dest,(x,2),(0,0)),
                       ((x,0),(y,2),(0,0)),((x,1),(y,1),mark),((x,3),(y,3),(0,0))]
        for a,b,z in connections:
            out[a] = b,z
            out[b] = a,G.neg(z)
        role = '__pickup_puncture_' + str(i)
        while role in edges.roles.values():
            role += '_'
        roles = dict(edges.roles)
        for v in (x,y):
            for j in range(4):
                roles[v,j] = edges.roles[h] if j%2==0 else role
        out = G.ComponentEdges(out,roles)
        current['edges'] = [[v,j,u,k,*z] for (v,j),((u,k),z) in sorted(out.items())]
        current.update(G.component_data(out))
        current['order'] += [x,y]
        pins.append({'vertices':[x,y],'role':role,'edge':list(h),'puncture':i})
    return current,pins


def _unpin(source, result, pins):
    from relative_tangle import _splice
    vertices = {v for p in pins for v in p['vertices']}
    edges = U.edges_of(result)
    out,loops,origins = _splice(edges,vertices,
        [((v,j),(v,j+2)) for v in vertices for j in (0,1)]) if vertices else (edges,[],[])
    roles = {p['role'] for p in pins}
    removed = set()
    remaining = []
    for w,(cycle,role) in zip(loops,origins):
        if role in roles:
            if role in removed:
                raise ValueError('A puncture collar has been split.')
            pin = next(p for p in pins if p['role']==role)
            expected = tuple(-1 if j==pin['puncture'] else 0 for j in range(2))
            if min(tuple(w),G.neg(tuple(w))) != min(expected,G.neg(expected)):
                raise ValueError('A puncture collar changed its winding.')
            removed.add(role)
        else:
            remaining.append((w,role))
    if removed != roles:
        raise ValueError('A puncture collar has been moved or crossed.')
    answer = deepcopy(source)
    answer['factor'] = result['factor']
    answer['edges'] = [[v,h,u,k,*w] for (v,h),((u,k),w) in sorted(out.items())]
    if 'component_roles' in source:
        answer.update(G.component_data(out))
    answer['order'] = [v for v in result['order'] if v not in vertices]
    answer['contracted_crossings'] = len(answer['order'])
    answer['loops'] = list(result.get('loops',[])) + [list(w) for w,role in remaining]
    answer['loop_roles'] = list(result.get('loop_roles',[]))
    answer['loop_roles'] += [None] * (len(result.get('loops',[]))-len(answer['loop_roles']))
    if 'component_roles' not in source:
        answer['loop_roles'] = [role if i<len(source.get('loops',[])) else None
                                for i,role in enumerate(answer['loop_roles'])]
    answer['loop_roles'] += [role if 'component_roles' in source else None for w,role in remaining]
    return answer


def proposals(spec, movable):
    # Alternative collar locations avoid unnecessarily pinning a useful arc.
    seen = set()
    for choice in range(16):
        pinned,pins = _pin(spec,choice)
        identity = tuple(tuple(p['edge']) for p in pins)
        if identity in seen:
            continue
        seen.add(identity)
        for move in _proposals(pinned,movable):
            yield dict(move,pin_choice=choice)


def apply(spec, move, movable):
    pinned,pins = _pin(spec,move['pin_choice'])
    candidate = _apply(pinned,move,movable)
    from relative_tangle import _fixed,region
    _fixed(pinned,candidate,region(pinned,movable))
    return _unpin(spec,candidate,pins)
