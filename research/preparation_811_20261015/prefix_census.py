"""Exact prefix graph isomorphisms, including order-preserving port labels."""
from pathlib import Path
import sys,json
ROOT=Path(__file__).resolve().parents[2];sys.path.insert(0,str(ROOT/'twobridge'))
from run import inputs
from structural_burden import U,digest


def prefix(spec,layer):
    e=U.edges_of(spec);order=spec['order'][:layer];rank={v:i for i,v in enumerate(order)}
    rows=[];ports={}
    for v in order:
        i=rank[v]
        for h in range(4):
            ports[('v',i,h)]=4*v+h
            (u,k),w=e[v,h]
            if u in rank:rows.append([i,h,rank[u],k,*w])
            else:
                rows.append([i,h,-1,-1,*w]);ports[('b',i,h)]=4*u+k
    return digest(rows),ports


def mapping(source,target,layer):
    a,pa=prefix(source,layer);b,pb=prefix(target,layer)
    if a!=b:return None
    pairs=sorted((pa[k],pb[k]) for k in pa)
    if len({x for x,y in pairs})!=len(pairs) or len({y for x,y in pairs})!=len(pairs):return None
    if [y for x,y in pairs]!=sorted(y for x,y in pairs):return None
    return dict(pairs)

if __name__=='__main__':
    rows=list(inputs());out=[]
    for name in ['left','right']:
        source=next(r['selected_spec'] for r in rows if r['diagram']==name and r['core_power']==25)
        for r in rows:
            if r['diagram']!=name:continue
            deepest=0
            for layer in range(20,len(r['selected_spec']['order']),20):
                if mapping(source,r['selected_spec'],layer) is not None:deepest=layer
            out.append({'diagram':name,'core_power':r['core_power'],'shared_monotone_prefix':deepest})
    print(json.dumps(out),flush=True)
