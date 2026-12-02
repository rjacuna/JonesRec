"""Color provenance attached to the existing three-dimensional box curves.

The two slopes use a common zero-framed closing path, followed by a straight
segment for U and one positive turn for V. This only reparametrizes the
certified closing cylinder. Projection and drawing remain in their original
modules; this module has no renderer.
"""
from copy import deepcopy
from fractions import Fraction as F


def _paired_closing_paths(data):
    """Return exact closed polygons and the four edges of the added turn."""
    points = lambda values: [tuple(map(F, p)) for p in values]
    u, v = (points(data['curves'][s]) for s in ('U', 'V'))
    pu, pv = (points(data['patches'][s]['points']) for s in ('U', 'V'))
    if data['patches']['V']['turns'] != data['patches']['U']['turns'] + 1:
        raise ValueError('The peripheral slopes must differ by one turn.')
    if pu[0] != pv[0] or pu[-1] != pv[-1]:
        raise ValueError('The closing patches must have the same endpoints.')
    prefix = u[:-(len(pu)-1)]
    if (u[-(len(pu)-1):] != pu[:-1] or v[-(len(pv)-1):] != pv[:-1]
            or v[:-(len(pv)-1)] != prefix or pu[-1] != u[0]):
        raise ValueError('Expected a common closing-cylinder decomposition.')
    bottom, top = pu[0], pu[-1]
    radius = F(data['patches']['U']['radius'])
    if (radius <= 0 or top[2] <= bottom[2] or bottom[:2] != top[:2]
            or radius != F(data['patches']['V']['radius'])):
        raise ValueError('Expected one upward closing cylinder of positive radius.')
    split = bottom[2] + F(3, 4)*(top[2]-bottom[2])
    base = [(x, y, bottom[2]+F(3, 4)*(z-bottom[2])) for x, y, z in pu]
    cx, cy = bottom[0]-radius, bottom[1]
    corners = [(radius, 0), (0, radius), (-radius, 0), (0, -radius), (radius, 0)]
    turn = [(cx+x, cy+y, split+F(i, 4)*(top[2]-split))
            for i, (x, y) in enumerate(corners)]
    common = prefix + base
    return {'U': common, 'V': common + turn[1:-1],
            'extra_edges': list(range(len(common)-1, len(common)+3)),
            'local_U': [turn[0], top], 'local_V': turn,
            'center': (cx, cy), 'radius': radius, 'split': split,
            'top': top[2], 'base_turns': data['patches']['U']['turns']}



def marked_peripheral_geometry(data):
    """Return 3D source data with a separately identified positive meridian.

    Keep the original construction as provenance. Each segment has a display
    role, independent of the component's algebraic role. Existing marked data
    is returned unchanged, so loading and re-exporting is idempotent.
    """
    if 'segment_roles' in data:
        return deepcopy(data)
    result=deepcopy(data)
    g=_paired_closing_paths(data)
    result['unmarked_closing_paths']={side:deepcopy(data['patches'][side]) for side in ('U','V')}
    for side in ('U','V'):
        result['curves'][side]=[[str(x) for x in p] for p in g[side]]
    # Keep patch views consistent with the full source polygons.
    prefix_count=len(data['curves']['U'])-(len(data['patches']['U']['points'])-1)
    for side in ('U','V'):
        curve=result['curves'][side]
        result['patches'][side]['points']=curve[prefix_count:]+[curve[0]]
    result['segment_roles']={'U':['U']*len(g['U']), 'V':['U']*len(g['V'])}
    for index in g['extra_edges']:result['segment_roles']['V'][index]='meridian'
    result['meridian_marking']={'schema':'positive-meridian-v1', 'source':'isolated closing cylinder',
        'base_turns':g['base_turns'], 'added_turns':1, 'segments':g['extra_edges'],
        'base_roles':{'U':'U','V':'U'}}
    return result
