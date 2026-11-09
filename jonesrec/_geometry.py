"""Peripheral geometry identification without loading an algebra engine."""


def geometry(name, link=None):
    import snappy
    if link is None: link=snappy.Link(name)
    exterior=link.exterior(); word=list(map(int,link.braid_word()))
    pair=exterior.is_two_bridge()
    if pair:
        b,p=map(int,pair); b%=p
        if b%2==0:b=p-b
        method='SnapPy is_two_bridge'
    elif word and set(map(abs,word))=={1} and len(set(word))==1 and len(word)%2:
        p,b=len(word),1;method='SnapPy two-strand torus braid'
    else:
        raise ValueError('automatic geometry currently requires a two-bridge knot or a two-strand torus braid')
    group=exterior.fundamental_group()
    return {'knot':name,'presentation':[p,b],'snappy_version':snappy.__version__,
            'method':method,'braid':word,'PD':link.PD_code(),
            'generators':group.generators(),'relators':group.relators(),
            'peripheral_curves':group.peripheral_curves(),
            'geometry_scope':'trusted SnapPy identification and Le rectangular peripheral construction'}
