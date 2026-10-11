"""Bilinear pivotal pairing for the existing left-associated fusion basis."""
from functools import lru_cache
from mixed_fusion_tree import KL,cup,cap,act

@lru_cache(None)
def norm(colors,state):
    out=KL.R(1);previous=colors[0]
    for color,total in zip(colors[1:],state):
        out*=KL.theta(previous,color,total)/KL.Delta(total);previous=total
    return out


def step(colors,values,event,reverse=False):
    kind,*args=event
    if reverse:
        if kind=='cup':kind='cap'
        elif kind=='cap':kind='cup'
    if kind=='cup':return cup(colors,values,args[0],1)
    if kind=='cap':return cap(colors,values,args[0])
    if kind=='crossing':return act(colors,values,*args)
    raise ValueError('core insertion must be handled separately')
