"""Piecewise-linear ribbon coordinates for the two notebook slide demonstrations."""
from fractions import Fraction

import numpy as np


def _area(a, b):
    return a[0]*b[1] - a[1]*b[0]


def _triangles(points):
    """Ear clipping in the unwrapped cylinder, retaining the two marked cuts."""
    indices = list(range(len(points)))
    if sum(_area(a,b) for a,b in zip(points, points[1:]+points[:1])) < 0:
        indices.reverse()
    while len(indices) > 3:
        for j, middle in enumerate(indices):
            tri = (indices[j-1], middle, indices[(j+1) % len(indices)])
            a,b,c = (points[i] for i in tri)
            if _area(b-a,c-a) <= 0:
                continue
            if any(all(_area(q-p,points[k]-p) >= 0 for p,q in ((a,b),(b,c),(c,a)))
                   for k in indices if k not in tri):
                continue
            yield tri
            indices.pop(j)
            break
        else:
            raise ValueError('Cannot triangulate the slide ribbon')
    yield tuple(indices)


def _clip(poly, values):
    """Clip a convex cell by an affine inequality and return its cut segment."""
    kept, cut = [], []
    for a,b,va,vb in zip(np.roll(poly,1,axis=0),poly,np.roll(values,1),values):
        if (va < 0) != (vb < 0):
            pt = a + va/(va-vb)*(b-a)
            kept.append(pt)
            cut.append(pt)
        if vb >= 0:
            kept.append(b)
    return np.asarray(kept), cut


def _fold(points, depth):
    x,s = np.asarray(points).T
    k = s % 6
    y = np.clip(np.minimum(k, 5-k), 0, 2)
    z = np.clip(np.maximum(3-k,k-5), 0, 1)
    return (1-depth)*np.column_stack((x,y,z)) + depth*np.array([3,1,.5])


def _cells(data):
    # Map the triangulated polygon to a convex polygon. P and Q become its
    # left and right extremes. Vertical chords give disjoint partition strings.
    points = [np.array(list(map(Fraction,p))) for p in data['omega']]
    first,last = data['cut_indices']
    indices = np.arange(len(points))
    halves = [indices[first:last+1], np.r_[indices[first::-1],indices[:last-1:-1]]]
    xy = np.array(points,float)
    uv = np.empty_like(xy)
    for half,sign in zip(halves,(1,-1)):
        cumulative = np.r_[0,np.linalg.norm(np.diff(xy[half],axis=0),axis=1).cumsum()]
        angle = np.pi*cumulative/cumulative[-1]
        uv[half] = np.column_stack((-np.cos(angle),sign*np.sin(angle)))
    uv[[first,last]] = [[-1,0],[1,0]]
    stations = np.unique(np.r_[uv[:,0], np.linspace(-1,1,17)])
    upper,lower = [np.interp(stations,uv[h,0],uv[h,1]) for h in halves]
    vertices = np.column_stack((uv,xy))
    cells = []
    strings = []
    for tri in _triangles(points):
        face = vertices[list(tri)]
        for i,(lo,hi) in enumerate(zip(stations,stations[1:])):
            if hi<=face[:,0].min() or lo>=face[:,0].max():
                continue
            strip,_ = _clip(face,face[:,0]-lo)
            strip,_ = _clip(strip,hi-strip[:,0])
            if len(strip)<3:
                continue
            # Split at every box fold so each displayed face is planar in 3D.
            for level in range(int(np.floor(strip[:,3].min())),int(np.ceil(strip[:,3].max()))):
                patch,_ = _clip(strip,strip[:,3]-level)
                if len(patch):
                    patch,_ = _clip(patch,level+1-patch[:,3])
                if len(patch)<3:
                    continue
                t = (patch[:,0]-lo)/(hi-lo)
                top = upper[i]+t*(upper[i+1]-upper[i])
                bottom = lower[i]+t*(lower[i+1]-lower[i])
                cell = np.column_stack((patch,top,bottom))
                cells.append(cell)
                side = cell[np.isclose(cell[:,0],lo,rtol=0,atol=1e-12)]
                if len(side)>=2 and lo in np.linspace(-1,1,17)[1:-1]:
                    strings.append(side[[np.argmin(side[:,1]),np.argmax(side[:,1])]])
    return cells,strings


def _frontier_path(cuts, depth):
    # Each clipped cell contributes a piece of the same graph over chart u.
    # Stitch by u, then discard triangulation subdivisions on straight runs.
    vertices = sorted((p for cut in cuts for p in cut), key=lambda p:p[0])
    xyz = _fold(np.array(vertices)[:,2:4], depth)
    path = []
    for point in xyz:
        if path and np.linalg.norm(point-path[-1]) < 1e-10:
            continue
        if len(path) >= 2:
            u, v = path[-1]-path[-2], point-path[-1]
            if u@v > 0 and np.linalg.norm(np.cross(u,v)) <= 1e-10*(np.linalg.norm(u)+np.linalg.norm(v)):
                path.pop()
        path.append(point)
    return np.asarray(path)


def slide_animation(data, fixed, *, colors=None, show_knot=False, show_strands=False, show_gamma=False,
                    gamma_width=None, gamma_height=None, a1_width=None, a1_depth=None, record_knot=None, three_views=False):
    """Return a native Sage 3D animation with an orbitable camera."""
    from sage.all import animate, line3d
    from sage.plot.plot3d.index_face_set import IndexFaceSet
    from jonesrec.visualization.box._box_interactive import sage_box_enclosure, sage_pipe
    from jonesrec.visualization._colors import slide_colors

    from jonesrec.visualization._rendering import positive
    from jonesrec.visualization.box._pipe_stills import clearance_radius

    depth = float(Fraction(data['push_depth']))
    palette = slide_colors(colors)
    left = fixed == 'left'
    fixed_color = palette[fixed]
    moving_color = palette['right' if left else 'left']
    def path(key):
        return np.array([[float(Fraction(x)) for x in p] for p in data[key]])
    fixed_arc = path('left_arc' if left else 'right_arc')
    other_arc = path('right_arc' if left else 'left_arc')
    connector = np.vstack((path('left_arc')[-1],path('connector'),path('left_arc')[0]))
    radius = data['pipe_radius']
    gamma = path('gamma')
    if gamma_width is not None or gamma_height is not None:
        for axis, size, name in ((0, gamma_width, 'gamma_width'), (1, gamma_height, 'gamma_height')):
            if size is None:
                continue
            width = positive(size, name)
            # Stay in the basis collar and leave one pipe diameter of air at both punctures.
            lower, upper = ((4 + 8*radius, 5.75) if axis == 0 else (8*radius, 1.75))
            if not lower <= width <= upper:
                raise ValueError(f'{name} must be between {lower:g} and {upper:g} box units.')
            coords = gamma[:, axis]
            center = (coords.min() + coords.max()) / 2
            coords[:] = center + np.sign(coords-center) * width/2
    if a1_width is not None or a1_depth is not None:
        bends = connector[1:-1]
        if a1_width is not None:
            width = positive(a1_width, 'a1_width')
            ys = bends[:, 1]
            center = ys.mean()
            if width/2 >= min(center, 2-center) - 4*radius:
                raise ValueError('a1_width puts a bend too close to the box boundary.')
            ys[:] = center + np.sign(ys-center) * width/2
        if a1_depth is not None:
            drop = positive(a1_depth, 'a1_depth')
            floor = connector[0, 2] - drop
            if drop < 4*radius or floor <= .5 + 4*radius:
                raise ValueError('a1_depth must leave pipe clearance below the endpoints and above the basis collar.')
            bends[:, 2] = floor
        paths = [(arc, None) for arc in (fixed_arc, other_arc, connector)]
        if clearance_radius(paths, radius) < radius - 1e-12:
            raise ValueError('The requested a1 dimensions leave insufficient pipe clearance at this knot.')
    static = sage_box_enclosure() + sage_pipe(fixed_arc, fixed_color, radius)
    common_arc = sage_pipe(connector, palette['connector'], radius)
    if three_views:
        static += common_arc
    else:
        final_arc = sage_pipe(connector, fixed_color, radius)

    if show_knot:
        from sage.all import text3d
        core = path('knot_u')
        static += sage_pipe(path('knot_complement'), palette['knot'], radius)
        static += sage_pipe(core, palette['u'], radius)
        for label, point in zip(('0', '0′'), (core[0], core[-1])):
            static += text3d(label, tuple(point + [0,0,.10]), color=palette['knot'])

    elif show_strands:
        # The complementary arc starts and ends with the two vertical segments.
        complement = path('knot_complement')
        for segment in (complement[:2], complement[-2:]):
            static += sage_pipe(segment, palette['knot'], radius)
    if show_gamma:
        static += sage_pipe(np.vstack((gamma, gamma[0])), palette['gamma'], radius)

    def frame(progress):
        t = progress*progress*(3-2*progress)
        surfaces, edges, threads = [], [], []
        def distance(cell):
            top,bottom = cell[:,4],cell[:,5]
            return cell[:,1]-(bottom+t*(top-bottom)) if left else top+t*(bottom-top)-cell[:,1]
        if t<1:
            for cell in cells:
                clipped,cut = _clip(cell,distance(cell))
                if len(clipped)>=3:
                    surfaces.append(_fold(clipped[:,2:4],depth))
                if len(cut)==2 and t>0:
                    edges.append(cut)
            for wire in strings:
                values = distance(wire)
                if values.max()>=0:
                    a,b = wire
                    if values.min()<0:
                        hit=a+values[0]/(values[0]-values[1])*(b-a)
                        wire=np.array([hit,b] if values[0]<0 else [a,hit])
                    threads.append(_fold(wire[:,2:4],depth))
        parts = [common_arc if progress < 1 else final_arc]
        if surfaces:
            parts.append(IndexFaceSet([list(map(tuple, poly)) for poly in surfaces],
                                      color=palette['ribbon'], opacity=.36))
        if t < 1:
            moving = other_arc if t == 0 else _frontier_path(edges, depth)
            parts.append(sage_pipe(moving, moving_color, radius))
        for points in threads:
            if np.any(points[0] != points[-1]):
                parts.append(line3d(points.tolist(), color=palette['strings'], thickness=1))
        return sum(parts)

    scene = static
    if not three_views:
        cells, strings = _cells(data)
        motion = animate([frame(t) for t in np.linspace(0,1,31)])
        scene = static + motion.interactive(viewer='threejs', online=False, frame=False,
                                           auto_play=False, animation_controls=True,
                                           loop=False, delay=15, projection='orthographic')

    if record_knot is None:
        return scene

    from jonesrec.visualization.slides._slide_record import recording_view
    # Preserve exact source vertices wherever a render option did not move them.
    def resized(original, changed):
        return [[str(old) if float(Fraction(old)) == coord else str(coord)
                 for old, coord in zip(point, row)] for point, row in zip(original, changed)]
    bends = resized(data['connector'], connector[1:-1])
    curve = data[fixed + '_arc'] + (bends if left else bends[::-1])
    curves = [curve]
    if show_gamma:
        curves.append(resized(data['gamma'], gamma))
    record = dict(schema='jonesrec.slide-view.v1', knot=record_knot,
        options=dict(fixed=fixed, show_knot=show_knot, show_strands=show_strands,
                     show_gamma=show_gamma, gamma_width=gamma_width, gamma_height=gamma_height,
                     a1_width=a1_width, a1_depth=a1_depth, colors=palette), curves=curves)
    if three_views:
        from jonesrec.visualization.slides._slide_three_views import three_panel_view
        record['insertion_disk'] = resized(data['gamma'], gamma)
        return three_panel_view(scene, record)
    return recording_view(scene, record)
