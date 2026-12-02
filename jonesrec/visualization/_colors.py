"""Shared, per-render colors; palette choices never change geometric data."""
from collections.abc import Mapping

DEFAULT_COLORS={'plat':'#223b5b','U':'#0072b2','V':'#009e73',
                'basis':'#d55e00','puncture':'#000000','meridian':'#d73027'}
ALIASES={'knot':'plat','longitude':'U','longitude_plus_meridian':'V','gamma':'basis'}


def resolve_colors(colors=None):
    """Return a fresh palette. Values accept Matplotlib color specifications."""
    return _palette(DEFAULT_COLORS, colors, ALIASES)


def slide_colors(colors=None):
    palette = _palette({'left':'#007788','right':'#903a79','connector':'#d4ac67',
                     'strings':'#8e7352','ribbon':'#d4ac67','knot':'#273440','u':'#2676e2','gamma':'#d55e00'}, colors, {})
    if colors is None or 'connector' not in colors:
        palette['connector'] = palette['ribbon']
    return palette


def _palette(defaults, colors, aliases):
    result=dict(defaults)
    if colors is None:return result
    if not isinstance(colors,Mapping):raise TypeError('colors must be a mapping of diagram roles to colors.')
    from matplotlib.colors import to_rgba,to_hex
    for role,value in colors.items():
        key=aliases.get(role,role)
        if key not in result:raise ValueError(f"Unknown color role {role!r}. Choose from {', '.join(defaults)}.")
        rgba=to_rgba(value)
        if rgba[3]!=1:raise ValueError('Diagram colors must be opaque.')
        result[key]=to_hex(rgba)
    return result
