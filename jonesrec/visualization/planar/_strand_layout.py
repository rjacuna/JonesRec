"""Transport source-arc color runs through the existing orthogonal layout."""
from fractions import Fraction
from math import hypot


def validate_coloring(coloring, ports):
    arcs={}
    for v,h,runs in coloring['arcs']:
        if (v,h) in arcs or not runs:
            raise ValueError('Color runs require each port exactly once.')
        parsed=[(Fraction(w),r) for w,r in runs]
        if any(w<=0 or not isinstance(r,str) for w,r in parsed):
            raise ValueError('Color runs need positive weights and string roles.')
        arcs[v,h]=parsed
    if set(arcs)!=set(ports):raise ValueError('Color runs must cover all ports.')
    for h,k in ports.items():
        if arcs[h]!=list(reversed(arcs[k])):
            raise ValueError('Color runs must reverse across each edge.')
        if arcs[h][0][1]!=arcs[h[0],(h[1]+2)%4][0][1]:
            raise ValueError('Opposite crossing ports must have the same strand color.')
    return arcs


def colored_layout(points, arrows, crossings, strands, coloring, ports, rotations):
    """Return split line segments and independent under/over color roles.

    Spherogram's arrows are straight, corner-to-corner segments and can cross
    several stored vertices. Split at those crossings first, trace each
    original graph edge, then transport its source color runs in order.
    """
    from spherogram.links.links_base import Strand
    arcs=validate_coloring(coloring,ports)
    positions={}
    for under,over,virtual,label in crossings:
        a,b=(points[i] for i in arrows[under]);c,d=(points[i] for i in arrows[over])
        positions[label]=(a[0] if a[0]==b[0] else c[0],a[1] if a[1]==b[1] else c[1])
    def original_port(cep):
        return (cep.crossing.label,(cep.strand_index+rotations[cep.crossing.label])%4)
    groups={};crossing_roles={}
    for arrow,strand in zip(arrows,strands):
        locations=[tuple(points[arrow[0]])]+[positions[c.crossing.label] for c in strand[1:-1]]+[tuple(points[arrow[1]])]
        for cep in strand[1:-1]:
            role=arcs[original_port(cep)][0][1]
            crossing_roles.setdefault(cep.crossing.label,{})['under' if cep.is_under_crossing() else 'over']=role
        for i,(a,b) in enumerate(zip(locations,locations[1:])):
            cep=strand[i+1];seen=set()
            while isinstance(cep.crossing,Strand):
                if cep in seen:raise ValueError('Colored arc has no stored crossing.')
                seen.add(cep);cep=cep.next()
            if a!=b:groups.setdefault(original_port(cep),[]).append((a,b))
    result=[]
    for end,pieces in groups.items():
        start=positions[ports[end][0]]
        remaining=dict(pieces);ordered=[]
        if len(remaining)!=len(pieces):raise ValueError('Ambiguous colored edge layout.')
        while remaining:
            if start not in remaining:raise ValueError('Broken colored edge layout.')
            stop=remaining.pop(start);ordered.append((start,stop));start=stop
        lengths=[hypot(b[0]-a[0],b[1]-a[1]) for a,b in ordered]
        total=sum(lengths)
        runs=list(reversed(arcs[end]));weight=sum(w for w,r in runs)
        boundaries=[];at=0.
        for w,role in runs:
            at+=float(w/weight)*total;boundaries.append((at,role))
        boundaries[-1]=(total,boundaries[-1][1])
        at=0.;ri=0
        for (a,b),length in zip(ordered,lengths):
            pos=0.
            while pos<length-1e-10:
                while ri<len(boundaries)-1 and boundaries[ri][0]<=at+pos+1e-9:ri+=1
                stop=min(length,max(pos,boundaries[ri][0]-at))
                if stop<=pos:stop=length
                interp=lambda d:[a[k]+(b[k]-a[k])*d/length for k in (0,1)]
                result.append([interp(pos),interp(stop),boundaries[ri][1]])
                pos=stop
            at+=length
    return result,crossing_roles


def simplify_colored(diagram, **options):
    """Reuse relative moves, fixing colored arcs and their endpoints.

    Outside that fixed region every arc has its component's base color, so
    Reidemeister moves can change its geometry without losing a color boundary.
    The existing move verifier still checks the fixed exterior and framing.
    """
    from copy import deepcopy
    from jonesrec.connectivity import ConnectivityDiagram
    source=diagram.spec;plain=deepcopy(source);coloring=plain.pop('strand_coloring')
    arcs={(v,h):runs for v,h,runs in coloring['arcs']}
    edges={(v,h):(u,k) for v,h,u,k,*_ in source['edges']}
    roles={(v,h):r for v,h,r in source['component_roles']}
    bases=coloring.get('base_roles',{})
    protected=set()
    for port,runs in arcs.items():
        base=bases.get(roles[port],roles[port])
        if any(r!=base for w,r in runs):
            protected.update((port[0],edges[port][0]))
    selected=options.pop('movable')
    selected=set(source['order'] if selected is None else selected)-protected
    result=ConnectivityDiagram(plain,title=diagram.title,database=diagram._database)._enhance_graph(
        method='tangle',movable=sorted(selected),**options)
    spec=result.spec;new_roles={(v,h):r for v,h,r in spec['component_roles']}
    new_arcs=[]
    for v,h,u,k,*_ in spec['edges']:
        port=(v,h)
        runs=arcs[port] if edges.get(port)==(u,k) else [['1',bases.get(new_roles[port],new_roles[port])]]
        new_arcs.append([v,h,runs])
    spec['strand_coloring']=dict(coloring,arcs=new_arcs,
        loops=[coloring['loops'][i] if i<len(coloring['loops']) else [['1',bases.get(r,r)]]
               for i,r in enumerate(spec.get('loop_roles',[]))])
    restored=ConnectivityDiagram(spec,title=result.title,database=diagram._database)
    restored._enhancement=deepcopy(result.enhancement_details)
    restored._enhancement['strand_coloring']={'source':coloring,'fixed_crossings':sorted(protected)}
    return restored
