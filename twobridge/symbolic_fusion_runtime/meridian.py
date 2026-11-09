"""Insert a local full twist directly on an evaluated fusion frontier.

This is the meridional winding of a peripheral curve, not multiplication
by a separate meridian loop. The two adjacent strands return to their
original order. No intermediate crossed frontier is constructed.
"""
from functools import lru_cache
import generic as G
import tuple_indices as TI


@lru_cache(None)
def full_twist_coefficients(x, a, b, y, sign):
    """Recouple, multiply by the squared braiding eigenvalue, recouple back."""
    if sign not in (-1, 1):
        raise ValueError('A full twist requires sign +1 or -1.')
    result={}
    channels=G.intersect(a,b,x,y)
    states=G.intersect(x,a,b,y)
    for old in states:
        for new in states:
            value=sum((G.recouple(x,a,old,b,y,e)*G.twist(a,b,e,sign)**2
                       *G.recouple(a,b,e,y,x,new) for e in channels),G.F(0))
            if value:result[old,new]=value
    return result


def full_twist(colors, states, position, sign):
    """Apply one signed full twist without replaying two crossing events."""
    TI.event_layout(colors,('crossing',position,sign))
    a,b=colors[position-1:position+1]
    out={}
    for state,value in states.items():
        old,x,y=TI.crossing_context(colors,state,position)
        if position==1:
            out[state]=value*G.twist(a,b,old,sign)**2
            continue
        for (source,target),coefficient in full_twist_coefficients(x,a,b,y,sign).items():
            if source==old:
                key=TI.replace(state,position-2,target)
                out[key]=out.get(key,G.F(0))+value*coefficient
    return tuple(colors),{s:c for s,c in out.items() if c}
