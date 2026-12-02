"""Export JonesRec's standard and plat figures, and shaded views of the same diagrams.

Run with sage -python sites/jonesrec/tools/export_knots.py from the JonesRec checkout.
"""
import argparse
from concurrent.futures import ProcessPoolExecutor
import io
import json
from pathlib import Path
import sqlite3
from xml.etree import ElementTree as ET

import numpy as np
from matplotlib import rc_context
from matplotlib.transforms import Bbox
from PIL import Image
from jonesrec import Knot
from spherogram import Link
from scipy.ndimage import gaussian_filter


OUT = Path(__file__).resolve().parents[1] / "dist/assets/knots"
NAMES = {"3_1": "Trefoil", "4_1": "Figure-eight", "5_2": "Three-twist knot", "6_1": "Stevedore"}
GAP = 0.16
INK = "#364cb7"


def native_figure(knot, name, style):
    options = {"gap": GAP} if style == "standard" else {}
    image = knot.plot(style, color=INK, thickness=2.8, **options)
    fig = image.matplotlib(figsize=[6, 6], axes=False)
    fig.canvas.draw()
    ax = fig.axes[0]
    bounds = Bbox.union([artist.get_window_extent() for artist in [*ax.lines, *ax.patches]
                         if len(artist.get_path().vertices)])
    bounds = bounds.expanded(1.09, 1.09).transformed(fig.dpi_scale_trans.inverted())
    data = io.BytesIO()
    with rc_context({"svg.hashsalt": f"JonesRec-{name}-{style}"}):
        fig.savefig(data, format="svg", transparent=True, bbox_inches=bounds,
                    metadata={"Date": None, "Creator": "JonesRec with SageMath"})
    ET.register_namespace("", "http://www.w3.org/2000/svg")
    ET.register_namespace("xlink", "http://www.w3.org/1999/xlink")
    xml = ET.fromstring(data.getvalue())
    xml.insert(0, ET.Element("{http://www.w3.org/2000/svg}title"))
    xml[0].text = f"{NAMES.get(name, name)} — {style} diagram"
    # Sage leaves its axes rectangle as a clip path, even when axes are hidden.
    (OUT / f"{name}-{style}.svg").write_bytes(ET.tostring(xml, encoding="utf-8"))
    return fig, ax


def standard_curve(ax):
    """Traverse the Sage curves, closing each underpass along its original line."""
    paths = []
    for artist in [*ax.lines, *ax.patches]:
        path = artist.get_path()
        if len(path.vertices) < 2:
            continue
        pts = []
        for bezier, action in path.iter_bezier():
            if action == path.MOVETO:
                continue
            length = np.linalg.norm(np.diff(bezier.control_points, axis=0), axis=1).sum()
            pts.extend(bezier(np.linspace(0, 1, max(3, int(length*110))))[:-1])
        pts.append(path.vertices[-1])
        arr = np.asarray(pts)
        if len(arr)>1 and np.linalg.norm(np.ptp(arr, axis=0)) > 1.e-5:
            paths.append(arr)
    tip = lambda a: tuple(np.round(a, 6))
    ends = {}
    for a in paths:
        for v in [a[0], a[-1]]:
            ends[tip(v)] = ends.get(tip(v), 0) + 1
    loose = {v for v, count in ends.items() if count == 1}
    centers = []
    while loose:
        a = min(loose)
        loose.remove(a)
        b = min(loose, key=lambda v: np.linalg.norm(np.subtract(a, v)))
        loose.remove(b)
        v, w = np.asarray(a), np.asarray(b)
        delta = w-v
        assert abs(np.linalg.norm(delta) - 2*GAP) < 1e-5, (a,b)
        centers.append(((v+w)/2, delta / np.linalg.norm(delta)))
        paths.append(np.linspace(v, w, 37))
    walk = [paths.pop()]
    while paths:
        end = tip(walk[-1][-1])
        for i, a in enumerate(paths):
            if tip(a[0]) == end or tip(a[-1]) == end:
                paths.pop(i)
                walk.append(a if tip(a[0]) == end else a[::-1])
                break
        else:
            raise ValueError("The exported primitives did not form one closed knot.")
    assert tip(walk[-1][-1]) == tip(walk[0][0])
    xy = np.concatenate([part[:-1] for part in walk] + [walk[-1][-1:]])
    arclen = np.r_[0, np.cumsum(np.linalg.norm(np.diff(xy, axis=0), axis=1))]
    samples = max(3200, int(np.ceil(arclen[-1] / .015)))
    dist = np.linspace(0, arclen[-1], samples, endpoint=False)
    xy = np.stack([np.interp(dist, arclen, a) for a in xy.T], axis=1)
    deriv = np.roll(xy,-1,axis=0) - np.roll(xy,1,axis=0)
    deriv /= np.linalg.norm(deriv,axis=1)[:,None]
    z = np.zeros(len(xy))
    for center, under_axis in centers:
        ds = np.linalg.norm(xy-center,axis=1)
        for under in (False,True):
            hits = np.flatnonzero((np.abs(deriv @ under_axis) > .7) == under)
            at = hits[np.argmin(ds[hits])]
            assert ds[at] < .015
            d = np.abs(dist - dist[at]); d = np.minimum(d, arclen[-1]-d)
            z += (-1 if under else 1)*.25*np.exp(-.5*(d/.43)**2)
    return np.column_stack((xy,z)), len(centers)


def trefoil_curve(writhe):
    # The three-crossing Fourier trefoil, rotated by pi in the projection plane.
    # The height sign selects the handedness of JonesRec's checked presentation.
    assert abs(writhe) == 3
    t = np.linspace(0, 2*np.pi, 3200, endpoint=False)
    return np.column_stack((-(np.sin(t) + 2*np.sin(2*t)),
                            -(np.cos(t) - 2*np.cos(2*t)),
                            np.sign(writhe)*.61*np.sin(3*t)))


def projected_crossings(curve, stride):
    """For every crossing return under-arc time, over-arc time, and their determinant."""
    a = curve[2::stride] if stride != 1 else curve
    v = np.roll(a, -1, axis=0) - a
    determinant = lambda x, y: x[...,0]*y[...,1] - x[...,1]*y[...,0]
    crossings = []
    for i in range(len(a)-2):
        following = v[i+2:]
        delta = a[i+2:] - a[i]
        det = determinant(v[i], following)
        divisor = np.where(np.abs(det) > 1e-10, det, 1)
        f, g = determinant(delta, following)/divisor, determinant(delta, v[i])/divisor
        at = np.flatnonzero((np.abs(det)>1e-10) & (f>0) & (f<1) & (g>0) & (g<1))
        for j in at:
            second = i+2+j
            if i == 0 and second == len(a)-1:
                continue
            t, u = i+f[j], second+g[j]
            z = a[i,2] + f[j]*v[i,2]
            w = a[second,2] + g[j]*following[j,2]
            if abs(z-w) < 1e-7:
                raise ValueError("Intersecting branches in space curve")
            crossings.append((t,u,det[j]) if z < w else (u,t,-det[j]))
    return crossings


def verify_projected_jones(curve, expected):
    """Independently recover an oriented PD from the rounded orbit coordinates."""
    crossings = projected_crossings(curve, stride=1)
    along = sorted(t for under,over,_ in crossings for t in (under,over))
    index = {t:i for i,t in enumerate(along)}
    size = len(along)
    pd = []
    for under,over,det in crossings:
        u, v = index[under], index[over]
        # PD starts on the incoming underpass and continues counterclockwise.
        left, right = ((v-1) % size, v) if det > 0 else (v, (v-1) % size)
        pd.append(((u-1) % size,left,u,right))
    jones = Link(pd).jones_polynomial(new_convention=False)
    if jones.dict() != expected.dict():
        raise ValueError("The space curve disagrees with the stored J(2).")
    return [-int(np.sign(det)) for _,_,det in crossings]


def export_space_curve(name, curve, radius, signs, expected):
    """Compact equal-length samples of the same closed curve used by the renderer."""
    closed = np.vstack((curve, curve[0]))
    length = np.r_[0, np.cumsum(np.linalg.norm(np.diff(closed,axis=0),axis=1))]
    along = np.linspace(0,length[-1],768,endpoint=False)
    points = np.stack([np.interp(along,length,column) for column in closed.T],axis=1)
    center = (np.min(curve[:,:2],axis=0)+np.max(curve[:,:2],axis=0))/2
    points[:,:2] -= center
    extent = float(np.max(np.ptp(curve[:,:2],axis=0))) + 2*radius
    geometry = dict(points=points.round(5).tolist(),radius=radius,extent=extent)
    published = np.asarray(geometry["points"])
    assert sorted(verify_projected_jones(published, expected)) == sorted(signs), name
    (OUT/f"{name}-space.json").write_text(json.dumps(geometry,separators=(",",":"))+"\n")


def render_tube(name, curve, radius):
    """Orthographic render of a tube swept over the closed space curve."""
    n = 960
    center = (np.min(curve[:,:2],axis=0)+np.max(curve[:,:2],axis=0))/2
    scale = (n*.91)/(np.max(np.ptp(curve[:,:2], axis=0))+2*radius)
    x = n/2 + scale*(curve[:,0]-center[0]); y = n/2-scale*(curve[:,1]-center[1])
    z = scale*curve[:,2]; r = scale*radius
    zbuf = np.full((n,n), -np.inf, dtype=np.float32)
    nxbuf,nybuf = np.zeros((2,n,n),dtype=np.float32)
    for cx,cy,cz in zip(x,y,z):
        u,v=int(cx-r),int(cy-r)
        w,h=int(cx+r)+1,int(cy+r)+1
        xx=(np.arange(u,w)+.5-cx)/r
        yy=(cy-np.arange(v,h)-.5)/r
        ss=1-xx[None,:]**2-yy[:,None]**2
        depth=cz+r*np.sqrt(np.maximum(ss,0))
        view=zbuf[v:h,u:w]
        use=(ss>=0)&(depth>view)
        np.copyto(view,depth,where=use)
        np.copyto(nxbuf[v:h,u:w],xx,where=use)
        np.copyto(nybuf[v:h,u:w],yy[:,None],where=use)
    visible=np.isfinite(zbuf)
    nz=np.sqrt(np.maximum(0,1-nxbuf**2-nybuf**2))
    # Ambient blue and a broad upper-left softbox. A narrower white reflection
    # gives the round cross section a legible edge at small display sizes.
    light=np.array([-.48,.67,.57]);light/=np.linalg.norm(light)
    half=light+np.array([0,0,1]);half/=np.linalg.norm(half)
    diffuse=np.maximum(0,nxbuf*light[0]+nybuf*light[1]+nz*light[2])
    spec=np.maximum(0,nxbuf*half[0]+nybuf*half[1]+nz*half[2])**8
    shade = np.ones_like(zbuf)
    for offset in np.arange(6, int(r*1.9), 4):
        du,dv=int(round(offset*light[0])),int(round(-offset*light[1]))
        sample=np.roll(zbuf,(-dv,-du),axis=(0,1))
        shade[(sample>zbuf+offset*light[2]+2)&visible]=.72
    shade=gaussian_filter(shade,sigma=r*.15)
    color = (np.array([16,26,98])[None,None,:] +
             diffuse[:,:,None]*np.array([31,57,116]) +
             spec[:,:,None]*np.array([63,76,48]))*shade[:,:,None]
    rgba=np.empty((n,n,4),dtype=np.uint8); rgba[:,:,:3]=np.uint8(np.clip(color,0,255));rgba[:,:,3]=255*visible
    image=Image.fromarray(rgba).resize((768,768),Image.Resampling.LANCZOS)
    image.save(OUT/f"{name}-ribbon.webp",quality=94,method=5)


def verify_plat(presentation, expected):
    """Close the actual drawn word using the cups and caps in the Jones presentation."""
    from spherogram.links.tangles import BraidTangle, join_strands
    strands = presentation["strands"]
    braid = BraidTangle(presentation["word"], strands)
    for end, offset in [("bottom", 0), ("top", strands)]:
        for a, b in presentation[end]:
            join_strands(braid.adjacent[offset+a-1], braid.adjacent[offset+b-1])
    closed = Link(braid.crossings)
    if len(closed.link_components) != 1 or closed.jones_polynomial(new_convention=False).dict() != expected.dict():
        raise ValueError("Plat closure disagrees with the stored knot and J(2).")


def export_one(name):
    from matplotlib import pyplot
    knot = Knot(name)
    result = {"knot": name, "name": NAMES.get(name, name)}
    try:
        fig, ax = native_figure(knot, name, "standard")
        data = knot._presentation_data["standard"]
        result.update(standard=f"{name}-standard.svg", standard_pd=data["pd"],
                      standard_mirrored_from_catalogue=data["mirror"])
        writhe = int(Link(data["pd"]).writhe())
        result.update(standard_writhe=writhe, crossings=len(data["pd"]))
        curve,crossings=standard_curve(ax)
        assert crossings == len(data["pd"]) == int(name.split('_')[0]), name
        if name == "3_1":
            curve, radius = trefoil_curve(writhe), .219
        else:
            a=np.deg2rad(16)
            rotation=np.array([[np.cos(a),-np.sin(a)],[np.sin(a),np.cos(a)]])
            curve[:,:2] = curve[:,:2] @ rotation.T
            radius = .115
        signs = [-int(np.sign(det)) for _,_,det in projected_crossings(curve,stride=7)]
        assert len(signs) == crossings and sum(signs) == writhe, (name, signs, writhe)
        export_space_curve(name,curve,radius,signs,knot.J()(2))
        render_tube(name,curve,radius)
        result.update(ribbon_crossing_signs=signs, ribbon=f"{name}-ribbon.webp", space=f"{name}-space.json")
    except (ValueError, RuntimeError, AssertionError) as exc:
        print(f"{name}: {type(exc).__name__} in standard or spatial diagram: {exc}", flush=True)
    finally:
        pyplot.close("all")
    try:
        native_figure(knot,name,"plat")
        verify_plat(knot._presentation_data["plat"], knot.J()(2))
        result.update(plat=f"{name}-plat.svg", plat_source=knot._presentation_data["plat"]["source"])
    except (ValueError, RuntimeError) as exc:
        print(f"{name}: plat unavailable: {exc}", flush=True)
    finally:
        pyplot.close("all")
    print(name, [s for s in ["standard","plat","ribbon"] if s in result],flush=True)
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--workers", type=int, default=2)
    parser.add_argument("--refresh", action="store_true", help="Rebuild already validated diagrams")
    options = parser.parse_args()
    OUT.mkdir(parents=True,exist_ok=True)
    db = Path(__file__).resolve().parents[3] / "out/jonesrec.sqlite"
    with sqlite3.connect(db.as_uri()+"?mode=ro",uri=True) as con:
        names = [row[0] for row in con.execute("SELECT DISTINCT knot FROM honest")]
    names.sort(key=lambda name: tuple(map(int,name.split("_"))))
    manifest = OUT / "manifest.json"
    existing = {r["knot"]:r for r in json.loads(manifest.read_text())} if manifest.exists() else {}
    todo = [k for k in names if options.refresh or not all((OUT/existing.get(k,{}).get(mode,"")).is_file()
                                                           for mode in ("standard","space","plat","ribbon"))]
    with ProcessPoolExecutor(max_workers=options.workers) as pool:
        for record in pool.map(export_one,todo):
            existing[record["knot"]] = record
    manifest.write_text(json.dumps([existing[k] for k in names],indent=2)+"\n")


if __name__ == "__main__":
    main()
