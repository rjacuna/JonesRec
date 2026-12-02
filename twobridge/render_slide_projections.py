"""Draw the two slide closures and their insertion slice before and after shear.

Run: sage -python twobridge/render_slide_projections.py --output slides.pdf
"""
import argparse
from fractions import Fraction as F
from pathlib import Path

from basis_geometry import basis_polygon
from projection_genericity import compile_generic_events
from slide_geometry import slide, slide_with_certificate
from vertex_perturbation import sweep_vertex

PUNCTURE = '#126b91'
CLOSURE = '#412e46'
GAMMA = '#c66c0c'


def at_height(segment, z):
    a, b = segment
    ratio = (z - a[2]) / (b[2] - a[2])
    return tuple(x + ratio * (y - x) for x, y in zip(a, b))


def render_slide_projections(p=3, m=1, shear=10):
    """Return a Matplotlib figure for the two certified slide polygons."""
    import matplotlib.pyplot as plt
    from punctured_fusion import certify_block_straightening

    fig, axes = plt.subplots(2, 3, figsize=(14, 6.4), layout='constrained')
    loop = basis_polygon(0)
    z = loop[0][2]
    for row, (name, curve) in enumerate(zip(('L', 'R'), slide(p, m))):
        plan = axes[row, 0]
        plan.set_title(r'$\mathcal{' + name + r'}_0$   •   slice at $z=1/2$')
        outline = loop + loop[:1]
        plan.plot([float(a[0]) for a in outline], [float(a[1]) for a in outline], color=GAMMA)
        plan.set(xlabel='x', ylabel='y', ylim=(-.3, 2.3), aspect='equal')
        for column, slope in enumerate((0, shear), 1):
            ax = axes[row, column]
            vertices = [sweep_vertex(v, horizontal_shear=slope) for v in curve]
            segments, events, _ = compile_generic_events([vertices])
            hits = []
            for edge, (a, b) in segments.items():
                fixed = edge[0] < 0
                color = PUNCTURE if fixed else CLOSURE
                ax.plot([float(a[0]), float(b[0])], [float(a[2]), float(b[2])], color=color, lw=1.4)
                if min(a[2], b[2]) < z < max(a[2], b[2]):
                    x, y, _ = at_height((a, b), z)
                    hits.append((x, y, 'a' if fixed else '1'))
                    ax.scatter(float(x), float(z), color=color, zorder=5)
                    if column == 1:
                        plan.scatter(float(x), float(y), color=color)
            for height, kind, _, _, over in events:
                if kind != 'crossing':
                    continue
                segment = segments[over]
                x, _, _ = at_height(segment, height)
                ax.plot(float(x), float(height), 'o', ms=5, color='white')
                a, b = segment
                # Redraw a short piece of the overstrand along its projected tangent.
                fraction = min(F(1, 25) / max(abs(b[0]-a[0]), abs(b[2]-a[2])),
                               abs((height-a[2])/(b[2]-a[2])), abs((height-b[2])/(b[2]-a[2])))
                dx, dz = fraction*(b[0]-a[0]), fraction*(b[2]-a[2])
                ax.plot([float(x-dx), float(x+dx)], [float(height-dz), float(height+dz)],
                        color=PUNCTURE if over[0]<0 else CLOSURE, lw=1.4)
            hits.sort()
            order = ', '.join(label for _, _, label in hits)
            if slope:
                indices = certify_block_straightening([(x,y) for x,y,_ in hits], slope)
                assert [hits[i][2] for i in indices] == ['a', 'a']
            ax.axhline(.5, ls=':', color='#999999', zorder=0)
            horizontal = 'x' if not slope else f'x + {slope}(y−1)'
            ax.set(title=f'Horizontal coordinate {horizontal}   ·   ({order})',
                   xlabel=horizontal, ylabel='z', ylim=(-.07, 1.07))
    fig.suptitle('Slide closures   •   blue puncture strands, purple closure, orange γ')
    return fig


def render_slide_boxes(p=3, m=1, shear=10, *, rotate=False, construction=False):
    """Show each closure in 3D, with γ marking the insertion slice."""
    import sys
    import numpy as np
    import matplotlib.pyplot as plt
    from itertools import product

    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
    try:
        from jonesrec.visualization.box._pipe_stills import draw_pipes
    finally:
        sys.path.pop(0)

    fig = plt.figure(figsize=(12, 7))
    fig.subplots_adjust(left=.02, right=.98, top=.90, bottom=.04, wspace=.04, hspace=.20)
    gamma = basis_polygon(0)
    left, right, cert = slide_with_certificate(p, m, initial_width=F(1,6))
    for row, (name, curve) in enumerate(zip(('L', 'R'), (left, right))):
        for col, factor in enumerate((0, 0 if rotate else shear)):
            ax = fig.add_subplot(2, 2, 2*row+col+1, projection='3d')
            ax.set_proj_type('ortho')

            def transform(points):
                return np.array([(float(x + factor*(y-1)), float(y), float(z))
                                 for x, y, z in points])

            corners = list(product((0, 6), (0, 2), (0, 1)))
            for i, a in enumerate(corners):
                for b in corners[i+1:]:
                    if sum(x != y for x, y in zip(a, b)) == 1:
                        ax.plot(*transform([a, b]).T, color='#cbd3da', lw=.65, clip_on=False)
            paths = [(transform(curve + curve[:1]), CLOSURE),
                     (transform(gamma + gamma[:1]), GAMMA)]
            for x in (1, 5):
                paths.append((transform([(x, 1, 0), (x, 1, 1)]), PUNCTURE))
            paths[0] = (paths[0][0], '#714194', 1,
                        ['#714194']*(len(curve)-3) + ['#179777']*3)
            if construction:
                paths = paths[:1]
                if col == 0:
                    paths = [(transform(curve[:-2]), '#714194')]
            draw_pipes(ax, paths, .038, glossy=True)
            xyz = transform(corners)
            ax.auto_scale_xyz(*xyz.T)
            ax.set_box_aspect((6, 3, 2), zoom=1.25)
            ax.view_init(elev=30 if construction else (16 if rotate and col else 23), azim=-58 if construction else (-10 if rotate and col else -77))
            ax.set_axis_off()
            stage = 'Before shear' if not factor else f'After shear   x′ = x + {factor}(y−1)'
            if rotate:
                stage = "Side view" if col else "Original view"
            if construction:
                stage = "Cut arc" if col == 0 else "Add the common connector"
            ax.set_title(r'$\mathcal{' + name + r'}_0$' + '    ' + stage)
    title = ('Trefoil slide closures   •   purple cut arc, green connector' if construction
             else 'Purple arc + green connector   •   blue puncture strands, orange γ')
    fig.suptitle(title)
    fig.text(.5, .015, f"Display ribbon half-width {cert['width']} in box coordinates", ha='center')
    return fig


def _ribbon_faces(core, width, depth):
    """Tile the ribbon in cylinder coordinates and fold each tile onto box faces."""
    import numpy as np
    from slide_geometry import offset
    from le_geometry import crosssection
    left, right = offset(core, 1, width), offset(core, -1, width)
    tiles = [[left[i], left[i+1], right[i+1], right[i]] for i in range(len(core)-1)]
    for i, sign in ((0,-1),(-1,1)):
        x,s = core[i]
        tiles.append([left[i], (x+sign*width,s), right[i]])
    def clip(poly, level, direction):
        result = []
        for a,b in zip(poly[-1:]+poly[:-1],poly):
            inside = direction*(b[1]-level) >= 0
            if inside != (direction*(a[1]-level) >= 0):
                result.append((a[0]+(b[0]-a[0])*(level-a[1])/(b[1]-a[1]),level))
            if inside:
                result.append(b)
        return result
    for tile in tiles:
        for level in range(min(s for _,s in tile).__floor__(), max(s for _,s in tile).__ceil__()):
            polygon = clip(clip(tile, level, 1), level+1, -1)
            points = [np.array([float((1-depth)*x+3*depth),
                                float((1-depth)*y+depth),float((1-depth)*z+depth/2)])
                      for x,s in polygon for y,z in [crosssection(s)]]
            for i in range(1,len(points)-1):
                yield [points[0],points[i],points[i+1]], '#ead6a6'


def render_attaching_ribbon(p=3, m=1, *, half_width=F(1,10), handle_section=False, closure=None):
    """Front view of the intact attaching ribbon with both cut points marked."""
    import numpy as np
    import matplotlib.pyplot as plt
    from itertools import product
    from mpl_toolkits.mplot3d import proj3d
    from jonesrec.visualization.box._pipe_stills import draw_pipes

    left,right,cert = slide_with_certificate(p,m,initial_width=half_width)
    data = cert['construction']
    core = [tuple(map(F,v)) for v in data['core']]
    faces = list(_ribbon_faces(core,F(cert['width']),F(data['push_depth'])))
    colors = ['#087c91','#973b79']
    arcs = [np.asarray(curve[:-2],float) for curve in (left,right)]
    paired = handle_section or closure is not None
    fig = plt.figure(figsize=(12,4.5) if paired else (8,4.5))
    for panel in range(2 if closure else 1):
        if closure:
            bounds = [.015+.50*panel,.09,.47,.77]
        else:
            bounds = [.02,.06,.55,.81] if handle_section else [.04,.03,.92,.85]
        ax = fig.add_axes(bounds,projection='3d')
        ax.set_proj_type('ortho')
        corners = list(product((0,6),(0,2),(0,1)))
        for i,a in enumerate(corners):
            for b in corners[i+1:]:
                if sum(x!=y for x,y in zip(a,b))==1:
                    ax.plot(*zip(a,b),color='#c5cbd1',lw=.7,clip_on=False)
        ax.set_box_aspect((6,2,1.5),zoom=1.55)
        ax.view_init(elev=56,azim=-59 if closure else -84)
        ax.set_axis_off()
        paths = list(zip(arcs,colors))
        surface = faces
        if closure:
            which = ('L','R').index(closure)
            if panel == 0:
                paths[1-which] = (arcs[1-which], '#94999b')
                ax.set_title('Cut the boundary at P and Q')
            else:
                curve = (left,right)[which]
                connector = np.asarray([curve[-3], *curve[-2:], curve[0]],float)
                paths = [(arcs[which],colors[which]),(connector,'#e26718')]
                surface = ()
                ax.set_title('Join the selected arc with the common connector')
        draw_pipes(ax,paths,.014,glossy=True,surface_faces=surface)
        for name,pt,dy in zip(('P','Q'),arcs[0][[0,-1]],(18,-22)):
            x,y,_ = proj3d.proj_transform(*pt,ax.get_proj())
            ax.annotate(name,xy=(x,y),xytext=(9,dy),textcoords='offset points',
                        weight='bold',zorder=15,arrowprops=dict(arrowstyle='->',lw=.9))
    fig.suptitle('Attaching ribbon before cutting   •   teal arc for ℒ₀, purple arc for ℛ₀')
    if closure:
        fig.suptitle(r'Trefoil slide closure $\mathcal{' + closure + r'}_0$')
        arc_color = 'Teal' if closure == 'L' else 'Purple'
        fig.text(.5,.055,arc_color+' traces the selected boundary arc. Orange closes it from one cut point to the other.',ha='center')
    if handle_section:
        # The attaching circle is the ribbon boundary. Cross its collar on
        # the top face, along a normal to the first teal boundary segment.
        a,b = arcs[0][:2]
        midpoint = (a+b)/2
        normal = np.array([a[1]-b[1], b[0]-a[0], 0.])
        normal *= .06/np.linalg.norm(normal)
        endpoints = [midpoint-normal, midpoint+normal]
        x,y,_ = proj3d.proj_transform(*np.array(endpoints).T,ax.get_proj())
        ink = '#cf420d'
        from matplotlib.lines import Line2D
        ax.add_artist(Line2D(x,y,color=ink,lw=3,zorder=20))
        for i,marker in enumerate(('o','D')):
            ax.add_artist(Line2D([x[i]],[y[i]],marker=marker,color=ink,ms=5,zorder=21))
        section = fig.add_axes([.62,.20,.34,.60])
        section.fill([0,2,2,0],[0,0,1,1],color='#f6e9cf',ec='#695d50')
        section.plot([0,0],[0,1],color=ink,lw=3)
        for y0,marker in enumerate(('o','D')):
            section.plot(0,y0,marker=marker,color=ink,ms=7)
        section.plot([0,2],[.5,.5],ls='--',color='#716256')
        section.text(1,.57,'diameter of the core disk',ha='center',fontsize=10)
        section.set(xlim=(-.18,2.18),ylim=(-.3,1.3),aspect='equal')
        section.axis('off')
        ax.set_title('Attaching circle in Lê’s box')
        section.set_title('Handle section through a diameter')
        fig.suptitle('Attaching a 2-handle along the ribbon boundary')
        fig.text(.50,.08,'Orange marks one transverse interval of the attaching annulus.',ha='center')
    return fig


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, default=Path('slide-projections.pdf'))
    parser.add_argument('--view', choices=('3d', 'rotation', 'construction', 'ribbon', 'handle', 'L0', 'R0', 'projection'), default='3d')
    args = parser.parse_args()
    if args.view in ("ribbon","handle","L0","R0"):
        import sys
        sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
        figure = render_attaching_ribbon(handle_section=args.view == "handle",
                                         closure=args.view[0] if args.view in ("L0","R0") else None)
    else:
        figure = render_slide_boxes(rotate=args.view in ('rotation', 'construction'), construction=args.view == 'construction') if args.view != 'projection' else render_slide_projections()
    if args.view != 'projection' and args.output.suffix.lower() == '.pdf':
        from matplotlib.backends.backend_agg import FigureCanvasAgg
        import numpy as np
        from PIL import Image
        figure.set_dpi(220)
        canvas = FigureCanvasAgg(figure)
        canvas.draw()
        Image.fromarray(np.asarray(canvas.buffer_rgba())).convert('RGB').save(args.output, resolution=220)
    else:
        figure.savefig(args.output, dpi=220)
