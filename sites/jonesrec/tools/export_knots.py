"""Export JonesRec's standard and plat figures, and shaded views of the same diagrams.

Run with sage -python sites/jonesrec/tools/export_knots.py from the JonesRec checkout.
"""
import io
import json
from pathlib import Path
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
    xml[0].text = f"{NAMES[name]} — {style} diagram"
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
    dist = np.linspace(0, arclen[-1], 3200, endpoint=False)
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


def crossing_signs(curve):
    """Read oriented double points from the projected space curve as a separate check."""
    # A rotated starting sample keeps grid vertices away from true double points.
    a = curve[2::7]
    v = np.roll(a, -1, axis=0)-a
    determinant = lambda x, y: x[...,0]*y[...,1]-x[...,1]*y[...,0]
    signs = []
    for i in range(len(a)-2):
        following = v[i+2:]
        delta = a[i+2:] - a[i]
        det = determinant(v[i], following)
        divisor = np.where(np.abs(det) > 1e-10, det, 1)
        f, g = determinant(delta, following)/divisor, determinant(delta, v[i])/divisor
        at = np.flatnonzero((np.abs(det)>1e-10) & (f>0) & (f<1) & (g>0) & (g<1))
        for j in at:
            first_depth = a[i,2] + f[j]*v[i,2]
            second_depth = a[i+2+j,2] + g[j]*following[j,2]
            signs.append(int(np.sign(det[j]*(first_depth-second_depth))))
    return signs


def export_space_curve(name, curve, radius):
    """Compact equal-length samples of the same closed curve used by the renderer."""
    closed = np.vstack((curve, curve[0]))
    length = np.r_[0, np.cumsum(np.linalg.norm(np.diff(closed,axis=0),axis=1))]
    along = np.linspace(0,length[-1],768,endpoint=False)
    points = np.stack([np.interp(along,length,column) for column in closed.T],axis=1)
    center = (np.min(curve[:,:2],axis=0)+np.max(curve[:,:2],axis=0))/2
    points[:,:2] -= center
    extent = float(np.max(np.ptp(curve[:,:2],axis=0))) + 2*radius
    geometry = dict(points=points.round(5).tolist(),radius=radius,extent=extent)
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


def main():
    from matplotlib import pyplot
    OUT.mkdir(parents=True,exist_ok=True)
    items=[]
    for name,label in NAMES.items():
        k=Knot(name)
        fig,ax=native_figure(k,name,"standard")
        curve,crossings=standard_curve(ax)
        pyplot.close(fig)
        data=k._presentation_data["standard"]
        writhe=int(Link(data["pd"]).writhe())
        assert crossings==len(data["pd"])==int(name.split('_')[0])
        if name=="3_1":
            curve=trefoil_curve(writhe)
            radius=.219
        else:
            # Rotate the native presentation slightly as on an illustration plate.
            a=np.deg2rad(16); R=np.array([[np.cos(a),-np.sin(a)],[np.sin(a),np.cos(a)]])
            curve[:,:2]=curve[:,:2]@R.T
            radius=.115
        signs=crossing_signs(curve)
        assert len(signs)==crossings and sum(signs)==writhe, (name, signs, writhe)
        export_space_curve(name,curve,radius)
        render_tube(name,curve,radius)
        fig,_=native_figure(k,name,"plat");pyplot.close(fig)
        items.append(dict(knot=name,name=label,crossings=crossings,
                          standard_pd=data["pd"],standard_writhe=writhe,ribbon_crossing_signs=signs,
                          standard_mirrored_from_catalogue=data["mirror"],
                          standard=f"{name}-standard.svg",plat=f"{name}-plat.svg",
                          ribbon=f"{name}-ribbon.webp",space=f"{name}-space.json"))
        print(f"{name}: wrote two Sage figures and checked tube",flush=True)
    (OUT/"manifest.json").write_text(json.dumps(items,indent=2)+"\n")


if __name__=="__main__":
    main()
