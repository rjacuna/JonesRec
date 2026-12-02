"""Solid-pipe still rendering of the interactive box's display geometry."""
from fractions import Fraction as F
from pathlib import Path


def save_pipe_still(data,which,path,*,colors=None,min_clearance=3,dpi=300):
    from jonesrec.visualization._colors import resolve_colors
    palette=resolve_colors(colors)
    from jonesrec.visualization._rendering import positive
    min_clearance=positive(min_clearance,'min_clearance');dpi=positive(dpi,'dpi')
    import numpy as np
    import matplotlib
    matplotlib.use('Agg')
    import matplotlib.pyplot as plt
    from matplotlib.colors import to_rgb
    from mpl_toolkits.mplot3d.art3d import Poly3DCollection
    from jonesrec.visualization.box._box_stills import _projection_layout, _closing_profile
    if which not in ('U','V'):raise ValueError("Choose 'U' or 'V'.")
    base,copy,zbase,zcopy,spacing,_,matrix,roles=_projection_layout(data,which,with_roles=True)
    core=np.array([[*p,z] for p,z in zip(base,zbase)])@matrix.T
    insertion=np.array([[*p,z] for p,z in zip(copy,zcopy)])@matrix.T
    color=palette[which]
    title={'U':'Longitude · U','V':'Longitude + meridian · V'}[which]
    light=np.array([.3,-.5,.8]);light/=np.linalg.norm(light)


    fig=plt.figure(figsize=(15,7),dpi=dpi,facecolor='white')
    ax=fig.add_axes([.01,.12,.73,.80],projection='3d');ax.set_proj_type('ortho')
    box=[[(1,0,0),(5,0,0),(5,2,0),(1,2,0)],[(0,0,1),(6,0,1),(6,2,1),(0,2,1)],
         [(1,0,0),(5,0,0),(5,0,1),(1,0,1)],[(1,2,0),(5,2,0),(5,2,1),(1,2,1)],
         [(1,0,0),(1,2,0),(1,2,1),(1,0,1)],[(5,0,0),(5,2,0),(5,2,1),(5,0,1)]]
    ax.add_collection3d(Poly3DCollection(box,facecolors='#e4edf5',edgecolors='#b9cad8',linewidths=.6,alpha=.09,clip_on=False))
    radius=min(.008,spacing*.18)
    paths=[(core,palette['plat']),(insertion,color,1,[palette[role] for role in roles])]
    for poly in data['basis']:
        points=np.array([[float(F(v)) for v in p] for p in poly]);paths.append((np.vstack([points,points[0]]),palette['basis']))
    radius=draw_pipes(ax,paths,radius)
    ax.set_xlim(-.2,6.2);ax.set_ylim(-.2,2.2);ax.set_zlim(-.1,1.1)
    ax.set_box_aspect((6,2,1),zoom=1.65);ax.view_init(elev=27,azim=-67);ax.set_axis_off()
    detail=fig.add_axes([.76,.2,.22,.64],projection='3d');detail.set_proj_type('ortho')
    steps,detail_roles=_closing_profile(data,which,.08)
    # The cross-section visits front, side, back, side and front once.
    q=np.array([[off,depth,4*t] for t,off,depth in steps])
    axis=np.array([[0.,0.,0.],[0.,0.,4.]])
    draw_pipes(detail,[(axis,palette['plat']),(q,color,1,[palette[role] for role in detail_roles])],.045)
    detail.set_xlim(-1.3,1.3);detail.set_ylim(-1.3,1.3);detail.set_zlim(-.2,4.2)
    detail.set_box_aspect((1,1,2));detail.view_init(elev=8,azim=-70);detail.set_axis_off()
    detail.set_title('Closing strand',fontsize=13,pad=2)
    fig.suptitle(data['knot']+' — '+title,fontsize=23,x=.04,ha='left',y=.97)
    fig.text(.04,.07,'Knot reference; '+('λ' if which=='U' else 'λ+μ')+' insertion',fontsize=12)
    fig.text(.04,.03,'Continuous pipes with round joins; depth shows the crossings.',fontsize=10,color='#637588')
    # The selected orthographic camera has the same screen basis used to
    # construct the parallel copy. Bound the spacing of its parallel tracks;
    # legitimate depth occlusions are not failures of this 3D view.
    from mpl_toolkits.mplot3d import proj3d
    def screen(p):
        x,y,z=proj3d.proj_transform(*p,ax.get_proj())
        return ax.transData.transform((x,y))
    def measure():
        fig.canvas.draw()
        origin=np.zeros(3);o=screen(origin)
        jac=np.column_stack([screen(np.eye(3)[i])-o for i in range(3)])
        # Restrict to the two orthonormal camera-plane directions.
        scale=float(np.linalg.svd(jac@matrix[:,:2],compute_uv=False)[-1])
        return max(0.,(spacing-2*radius)*scale)
    measured=measure();factor=max(1.,min_clearance/measured) if measured else float('inf')
    if not np.isfinite(factor) or np.prod(fig.get_size_inches()*dpi*factor)>120_000_000:
        plt.close(fig);raise ValueError('This view needs more than 120 megapixels for the requested track clearance.')
    if factor>1:fig.set_size_inches(fig.get_size_inches()*factor*1.01)
    measured=measure()
    import json
    report={'dpi':dpi,'pipe_diameter_box_units':2*radius,'minimum_parallel_track_clearance_px':measured,
            'requested_clearance_px':min_clearance,'camera':{'elevation':27,'azimuth':-67},
            'scope':'Parallel track spacing in this orthographic view; depth occlusions are intentional.',
            'colors':palette,'basis_count':len(data['basis']),
            'insertion_segment_roles':roles,'closing_detail_segment_roles':detail_roles}
    assert measured+1e-6>=min_clearance
    path=Path(path);fig.savefig(path,dpi=dpi,facecolor='white')
    path.with_suffix(path.suffix+'.rendering.json').write_text(json.dumps(report,indent=2)+'\n')
    plt.close(fig);return path


def clearance_radius(paths, requested):
    """Leave one pipe diameter of air between nonincident segments in 3D.

    For unequal radii use the larger diameter. Shared vertices are pipe joins.
    """
    import numpy as np
    starts, ends, scales = [], [], []
    for path in paths:
        points = np.asarray(path[0], dtype=float)
        scale = path[2] if len(path) >= 3 else 1
        for a, b in zip(points, points[1:]):
            if np.any(a != b):
                starts.append(a)
                ends.append(b)
                scales.append(scale)
    starts, ends, scales = map(np.asarray, (starts, ends, scales))
    radius = requested
    for i, (a, b) in enumerate(zip(starts, ends)):
        c, d = starts[:i], ends[:i]
        separate = (c != a).any(1) & (c != b).any(1) & (d != a).any(1) & (d != b).any(1)
        if not separate.any():
            continue
        c, d = c[separate], d[separate]
        u, v = b-a, d-c
        uu, vv = u @ u, (v*v).sum(1)
        def endpoint_distance(p, origin, direction, length2):
            offset = p-origin
            t = np.clip((offset*direction).sum(axis=-1)/length2, 0, 1)
            return np.linalg.norm(offset-t[:, None]*direction, axis=1)
        distance = np.minimum.reduce([endpoint_distance(a,c,v,vv), endpoint_distance(b,c,v,vv),
                                      endpoint_distance(c,a,u,uu), endpoint_distance(d,a,u,uu)])
        normal = np.cross(u,v)
        denom = (normal*normal).sum(1)
        safe = np.where(denom>0, denom, 1)
        s = (np.cross(c-a,v)*normal).sum(1)/safe
        t = (np.cross(c-a,u)*normal).sum(1)/safe
        interior = (denom>0) & (s>=0) & (s<=1) & (t>=0) & (t<=1)
        distance[interior] = np.abs(((c-a)*normal).sum(1)[interior])/np.sqrt(denom[interior])
        other = scales[:i][separate]
        required = scales[i]+other+2*np.maximum(scales[i],other)
        radius = min(radius, float(np.min(distance/required)))
    if radius <= 0:
        raise ValueError("Intersecting pipe centerlines have no positive clearance")
    return radius


def draw_pipes(ax,paths,radius, *, glossy=False, surface_faces=()):
    import numpy as np
    from matplotlib.colors import to_rgb
    light=np.array([.3,-.5,.8]);light/=np.linalg.norm(light)
    radius = clearance_radius(paths, radius)
    faces=[];colors=[]
    surface_normals=[]
    def add(face,normal,rgb):
        faces.append(face);n=np.linalg.norm(normal)
        shade=.65+.35*max(0,float(np.dot(normal/n,light))) if n else .8
        if glossy:
            surface_normals.append(normal/n if n else np.zeros(3))
            colors.append(rgb)
        else:
            colors.append(tuple(shade*c for c in rgb))
    for triangle, color in surface_faces:
        a,b,c = np.asarray(triangle)
        add([a,b,c,c],np.cross(b-a,c-a),to_rgb(color))
    angles=np.linspace(0,2*np.pi,49 if glossy else 13)
    for path in paths:
        points,c=path[:2]
        local_radius=radius*(path[2] if len(path)>=3 else 1)
        segment_colors=path[3] if len(path)>=4 else [c]*(len(points)-1)
        if len(segment_colors)!=len(points)-1:
            raise ValueError('Expected one color per pipe segment.')
        rgbs=[to_rgb(color) for color in segment_colors]
        for a,b,rgb in zip(points,points[1:],rgbs):
            direction=b-a;length=np.linalg.norm(direction)
            if length<1e-10:continue
            direction/=length
            reference=np.array([0.,0.,1.]) if abs(direction[2])<.9 else np.array([1.,0.,0.])
            u=np.cross(direction,reference);u/=np.linalg.norm(u);v=np.cross(direction,u)
            ring=np.array([local_radius*(np.cos(t)*u+np.sin(t)*v) for t in angles])
            for i in range(len(ring)-1):
                add([a+ring[i],b+ring[i],b+ring[i+1],a+ring[i+1]],ring[i]+ring[i+1],rgb)
        vertices=points[:-1] if np.linalg.norm(points[0]-points[-1])<1e-9 else points
        for index,center in enumerate(vertices):
            rgb=rgbs[min(index,len(rgbs)-1)]
            bands = 16 if glossy else 6
            for latitude in np.linspace(-np.pi/2,np.pi/2,bands+1)[:-1]:
                high=latitude+np.pi/bands
                for a,b in zip(angles,angles[1:]):
                    normals=[np.array([np.cos(t)*np.cos(p),np.sin(t)*np.cos(p),np.sin(p)])
                             for t,p in ((a,latitude),(b,latitude),(b,high),(a,high))]
                    add([center+local_radius*n for n in normals],sum(normals),rgb)
    if not faces:
        return radius
    from matplotlib.artist import Artist

    class PipeSurface(Artist):
        def draw(self, renderer):
            from mpl_toolkits.mplot3d import proj3d
            xyz = np.asarray(faces)
            x, y, depth = proj3d.proj_transform(*xyz.reshape(-1, 3).T, ax.get_proj())
            xy = ax.transData.transform(np.column_stack((x, y)))
            projected = np.column_stack((xy, depth)).reshape(xyz.shape)
            face_colors = colors
            if glossy:
                elev, azim = np.radians([ax.elev, ax.azim])
                eye = np.array([np.cos(elev)*np.cos(azim), np.cos(elev)*np.sin(azim), np.sin(elev)])
                half = light + eye
                half /= max(np.linalg.norm(half), 1e-10)
                normals = np.asarray(surface_normals)
                diffuse = .42 + .58*np.maximum(0, normals @ light)
                highlight = .83*np.maximum(0, normals @ half)**22
                face_colors = np.clip(np.asarray(colors)*diffuse[:, None] + highlight[:, None], 0, 1)
            origin, pixels = _rasterize_pipe_faces(projected, face_colors, ax.figure.bbox)
            if pixels.size:
                gc = renderer.new_gc()
                try:
                    renderer.draw_image(gc, *origin, pixels)
                finally:
                    gc.restore()

    surface = PipeSurface()
    surface.set_zorder(10)
    ax.add_artist(surface)
    return radius


def _rasterize_pipe_faces(faces, colors, bounds):
    """Resolve visibility at pixel centers using interpolated camera depth."""
    import numpy as np
    low = np.maximum(np.floor(faces[:, :, :2].min(axis=(0, 1))), bounds.min).astype(int)
    high = np.minimum(np.ceil(faces[:, :, :2].max(axis=(0, 1))), bounds.max).astype(int)
    width, height = np.maximum(high - low, 0)
    pixels = np.zeros((height, width, 4), dtype=np.uint8)
    depths = np.full((height, width), np.inf)
    for face, color in zip(faces, colors):
        for indices in ((0, 1, 2), (0, 2, 3)):
            a, b, c = face[list(indices)]
            ab, ac = b - a, c - a
            det = ab[0] * ac[1] - ab[1] * ac[0]
            if abs(det) < 1e-10:
                continue
            left, bottom = np.maximum(np.floor(np.minimum.reduce([a, b, c])[:2]), low).astype(int)
            right, top = np.minimum(np.ceil(np.maximum.reduce([a, b, c])[:2]), high).astype(int)
            if left >= right or bottom >= top:
                continue
            x = np.arange(left, right) + .5 - a[0]
            for start in range(bottom, top, 32):
                end = min(start + 32, top)
                y = np.arange(start, end)[:, None] + .5 - a[1]
                u = (x * ac[1] - y * ac[0]) / det
                v = (ab[0] * y - ab[1] * x) / det
                z = a[2] + u * ab[2] + v * ac[2]
                rows = slice(start - low[1], end - low[1])
                cols = slice(left - low[0], right - low[0])
                tile = depths[rows, cols]
                visible = (u >= 0) & (v >= 0) & (u + v <= 1) & (z < tile)
                tile[visible] = z[visible]
                pixels[rows, cols][visible] = (*np.rint(255 * np.asarray(color)), 255)
    return tuple(low), pixels
