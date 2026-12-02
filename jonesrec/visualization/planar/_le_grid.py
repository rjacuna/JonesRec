"""Rectilinear sweep of Lê's production presentation, without Reidemeister moves."""
from fractions import Fraction as F
from jonesrec.visualization.planar._diagrams import COLORS, projection


def panel(production,side):
    curves=[{'points':[tuple(map(F,p)) for p in production['curves'][key]],'color':COLORS[key]}
            for key in ('plat',side)]
    curves += [{'points':[tuple(map(F,p)) for p in polygon],'color':COLORS['basis']}
               for polygon in production['basis']]
    edges,crossings,camera=projection(curves)
    tags={}
    for eid,e in enumerate(edges):
        ci=e['curve'];k=e['index'];a=curves[ci]['points'][k];b=curves[ci]['points'][(k+1)%len(curves[ci]['points'])]
        if ci==0 and a[0]==b[0] and a[1]==b[1]==1 and abs(a[2]-b[2])==1:
            tags[eid]='UV' if a[0]==1 else 'U′V′'
        if ci==1 and side=='V' and production['patches'][side]['turns']:
            count=len(production['patches'][side]['points'])-1
            if k>=len(curves[ci]['points'])-count:tags[eid]='μ'
    divider=next(e['index'] for eid,e in enumerate(edges) if tags.get(eid)=='U′V′')
    for name,before in [('u',True),('v',False)]:
        candidates=[eid for eid,e in enumerate(edges) if e['curve']==0 and eid not in tags
                    and (e['index']<divider)==before]
        if candidates:
            tags[max(candidates,key=lambda i:abs(edges[i]['b'][0]-edges[i]['a'][0]))]=name
    shear=F(0)
    if any(e['a'][0]==e['b'][0] for e in edges):
        # An orientation-preserving plane shear makes rectangular basis
        # edges transverse to the sweep without changing any crossing.
        shear=next(F(1,k) for k in range(101,101+len(edges)+1)
                   if all(e['a'][0]+F(1,k)*e['a'][1]!=e['b'][0]+F(1,k)*e['b'][1] for e in edges))
        for e in edges:
            for key in ('a','b'):
                x,y,z=e[key];e[key]=(x+shear*y,y,z)
    events=[]
    for ci,curve in enumerate(curves):
        ids=[i for i,e in enumerate(edges) if e['curve']==ci]
        for k,eid in enumerate(ids):
            prev=ids[k-1];P=edges[eid]['a'];left=[];right=[]
            for e in (prev,eid):
                E=edges[e];other=E['a'] if e==prev else E['b']
                (left if other[0]<P[0] else right).append(e)
            events.append((P[0],P[1],'vertex',(left,right)))
    for n,(i,t,j,s,under) in enumerate(crossings):
        A,B=edges[i]['a'],edges[i]['b']
        events.append((A[0]+t*(B[0]-A[0]),A[1]+t*(B[1]-A[1]),'cross',(i,j,under,n)))
    events.sort(key=lambda x:(x[0],x[1],x[2]))
    active=[];levels={};last={};coords=[];coordinate_ids={};arrows=[];components=[];output_crossings=[];arrow_tags=[]
    ranges=[];max_layer=0;base_layer=0;bucket=-1
    xmin,xmax=events[0][0],events[-1][0]

    def y_at(e,x):
        A,B=edges[e]['a'],edges[e]['b']
        return A[1]+(x-A[0])*(B[1]-A[1])/(B[0]-A[0])
    def point(p):
        if p not in coordinate_ids:
            coordinate_ids[p]=len(coords);coords.append(p)
        return coordinate_ids[p]
    def path(points,ci,tag=None):
        out=[]
        for a,b in zip(points,points[1:]):
            if a==b:continue
            if a[0]!=b[0] and a[1]!=b[1]:raise ValueError('Nonrectilinear sweep path.')
            out.append(len(arrows));arrows.append((point(a),point(b)));components.append(ci);arrow_tags.append(tag)
        return out
    def lead(e,x):
        start=last[e];end=(x,levels[e]);path([start,end],edges[e]['curve'],tags.get(e))
    def layer(lo,hi):
        nonlocal max_layer
        value=max([base_layer,*[t+1 for a,b,t in ranges if max(a,lo)<=min(b,hi)]])
        ranges.append((lo,hi,value));max_layer=max(max_layer,value)
        return value*10

    for x,y,kind,data in events:
        new_bucket=min(5,int(6*(x-xmin)/(xmax-xmin)))
        if new_bucket!=bucket:bucket=new_bucket;base_layer=max_layer+1
        if kind=='vertex':
            incoming,outgoing=data
            if len(incoming)==1:
                old,new=incoming[0],outgoing[0]
                if old in tags:
                    X=layer(levels[old],levels[old]);lead(old,X);last[old]=(X,levels[old])
                p=active.index(old);active[p]=new
                levels[new]=levels.pop(old);last[new]=last.pop(old)
                continue
            if not incoming:
                p=sum(y_at(e,x)<y for e in active)
                if not active:lo,hi=F(0),F(2)
                elif p==0:lo,hi=levels[active[0]]-2,levels[active[0]]-1
                elif p==len(active):lo,hi=levels[active[-1]]+1,levels[active[-1]]+2
                else:
                    a,b=levels[active[p-1]],levels[active[p]]
                    lo,hi=(2*a+b)/3,(a+2*b)/3
                outgoing.sort(key=lambda e:(edges[e]['b'][1]-edges[e]['a'][1])/(edges[e]['b'][0]-edges[e]['a'][0]))
                a,b=outgoing;X=layer(lo,hi)
                path([(X+8,lo),(X+4,lo),(X+4,hi),(X+8,hi)],edges[a]['curve'])
                levels[a],levels[b]=lo,hi;last[a],last[b]=(X+8,lo),(X+8,hi)
                active[p:p]=[a,b]
            else:
                ids=sorted(active.index(e) for e in incoming)
                if ids[1]!=ids[0]+1:raise ValueError('Nonadjacent Lê cap.')
                a,b=active[ids[0]:ids[1]+1];lo,hi=levels[a],levels[b];X=layer(lo,hi)
                lead(a,X);lead(b,X)
                path([(X,lo),(X+4,lo),(X+4,hi),(X,hi)],edges[a]['curve'])
                del active[ids[0]:ids[1]+1]
                for e in (a,b):del levels[e];del last[e]
        else:
            i,j,under,n=data;ids=sorted((active.index(i),active.index(j)))
            if ids[1]!=ids[0]+1:raise ValueError('Nonadjacent Lê crossing.')
            a,b=active[ids[0]:ids[1]+1];lo,hi=levels[a],levels[b];mid=(lo+hi)/2;X=layer(lo,hi)
            lead(a,X);lead(b,X)
            low=path([(X,lo),(X+4,lo),(X+4,hi),(X+8,hi)],edges[a]['curve'],tags.get(a))
            high=path([(X,hi),(X+2,hi),(X+2,mid),(X+6,mid),(X+6,lo),(X+8,lo)],edges[b]['curve'],tags.get(b))
            u,o=(low[1],high[2]) if under==a else (high[2],low[1])
            output_crossings.append((u,o,False,n))
            levels[a],levels[b]=hi,lo;last[a],last[b]=(X+8,hi),(X+8,lo)
            active[ids[0]:ids[1]+1]=[b,a]
    if active:raise ValueError('The Lê sweep did not close all strands.')
    # Rank compression is monotone in each coordinate, preserving the full
    # arrangement while giving every distinct track an integer grid line.
    xs={v:i*10 for i,v in enumerate(sorted({p[0] for p in coords}))}
    ys={v:i*10 for i,v in enumerate(sorted({p[1] for p in coords},reverse=True))}
    points=[(xs[x],ys[y]) for x,y in coords]
    return {'points':points,'arrows':arrows,'components':components,'crossings':output_crossings,
            'arrow_tags':arrow_tags,
            'source_crossings':len(crossings),'camera':list(map(str,camera)),
            'sweep_shear':str(shear),
            'framing_offsets':{},'source_writhe':{},'display_writhe':{},'linking':{},
            'presentation_preserved':True}
