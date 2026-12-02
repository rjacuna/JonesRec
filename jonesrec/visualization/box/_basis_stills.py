"""Expose the basis loop and the vertical closing strands it surrounds."""
from fractions import Fraction
from pathlib import Path


def save_basis_still(data, path, *, colors=None):
    from jonesrec.visualization._colors import resolve_colors
    palette=resolve_colors(colors)
    import numpy as np
    from matplotlib.figure import Figure
    from matplotlib.backends.backend_agg import FigureCanvasAgg
    from jonesrec.visualization.box._pipe_stills import draw_pipes
    if not data['basis']:
        raise ValueError('Request at least one basis copy with plot_diagrams(basis=1).')
    convert = lambda points: np.array([[float(Fraction(v)) for v in p] for p in points])
    knot = convert(data['curves']['plat'])
    knot = np.vstack([knot, knot[0]])
    basis = [convert(p) for p in data['basis']]
    vertical = [np.array([[x, 1., 0.], [x, 1., 1.]]) for x in (1., 5.)]
    # These are actual closing edges, not auxiliary puncture strands.
    for strand in vertical:
        if not any((np.allclose(a, strand[0]) and np.allclose(b, strand[1])) or
                   (np.allclose(b, strand[0]) and np.allclose(a, strand[1]))
                   for a, b in zip(knot, knot[1:])):
            raise ValueError('The two expected vertical closing edges were not found.')
    fig = Figure(figsize=(16, 8))
    FigureCanvasAgg(fig)
    for i, context in enumerate((True, False)):
        ax = fig.add_axes([.02+.49*i, .16, .47, .68], projection='3d')
        ax.set_proj_type('ortho')
        if context:
            ax.plot(*knot.T, color='#bcc5cf', linewidth=.65, alpha=.45)
        paths = [(p, palette['plat']) for p in vertical]
        paths += [(np.vstack([p, p[0]]), palette['basis']) for p in basis]
        # One mesh collection permits per-face depth sorting between loop and strands.
        draw_pipes(ax, paths, .025)
        ax.set_xlim(0, 6); ax.set_ylim(0, 2); ax.set_zlim(-.1, 1.1)
        ax.set_box_aspect((6, 2, 1), zoom=1.15)
        ax.view_init(elev=38, azim=-62)
        ax.set_axis_off()
        ax.set_title('Knot context faded' if context else 'The same loop and two closing strands isolated', fontsize=14)
    fig.suptitle(data['knot']+' — γ surrounds both vertical closing strands', x=.04, ha='left', fontsize=23)
    fig.text(.04, .10, 'Teal: γ at half height     Blue: the two vertical closing edges of the knot', fontsize=13)
    fig.text(.04, .05, 'Both strands pierce the rectangle bounded by γ. The two panels use identical loop and strand coordinates.', fontsize=11)
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    fig.savefig(path, dpi=240, facecolor='white')
    fig.clear()
    return path
