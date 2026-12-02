"""Append-only exact U-only diagram inputs for b(13,5)=6_3.

Uses the existing relative TL frontier and exact integer-polynomial frontier pipeline.
No scalar recurrence, color evaluation, V or oriented longitude is read.
"""
import argparse
import time
from sage.all import ZZ
from skein_store import Store,digest
from trefoil_pipeline import DEFAULT_DB,polynomial
from exact_relative_frontier import compile_exact,contract_exact
from le_geometry import as_curve,peripheral,knot,project_pd
from slide_geometry import slide
from basis_geometry import basis
from bracket_first_jet import product_jet
from quantum_longitude import K,t,SlideReducer
from figure_eight_pipeline import immutable_export

DESIGN={'schema':'six-three-U-only-v2-exact','knot':'6_3','presentation':[13,5],
        'rank':7,'basis':['y^'+str(i) for i in range(7)],'q':'t^-4',
        'meridian':'x=-(M+M^-1)','trace_only':True}
RUN=digest(DESIGN)


def choose_order(spec,store,slot):
    """Choose a smaller cut before contraction; retain any started frontier."""
    original=digest(spec)
    if (store.get(original,'result',0) is not None or
        store.slots(original,'exact_frontier') or
        store.slots(original,'exact_frontier_sharded')):
        return spec
    from graph_bracket import decode
    def score(candidate):
        e=decode(tuple(tuple(row) for row in candidate['edges']))
        done=set();cut=peak=area=0
        for v in candidate['order']:
            for h in range(4):
                target=e[v,h][0][0]
                if target!=v:cut+=-1 if target in done else 1
            done.add(v);peak=max(peak,cut);area+=cut
        assert cut==0
        return peak,area
    candidates=[spec]
    for name in store.slots(RUN,'order_candidate'):
        if not name.startswith(slot+':'):continue
        ref=store.get(RUN,'order_candidate',name)
        candidate=store.get(ref['search'],'result',0)['spec']
        assert digest(candidate)==ref['diagram']
        assert {k:v for k,v in candidate.items() if k!='order'}=={k:v for k,v in spec.items() if k!='order'}
        assert sorted(candidate['order'])==sorted(spec['order'])
        candidates.append(candidate)
    def completed_layers(candidate):
        key=digest(candidate)
        if store.get(key,'result',0) is not None:return len(candidate['order'])+1
        return max([0]+list(map(int,store.slots(key,'exact_frontier')))+
                   list(map(int,store.slots(key,'exact_frontier_sharded'))))
    # A new compilation must not abandon an already persisted alternative.
    best=min(candidates,key=lambda c:(-completed_layers(c),score(c),digest(c)))
    store.put(RUN,'order_choice',slot+':'+digest(best),
              {'original':original,'selected':digest(best),'cut_score':list(score(best))})
    return best


def compute(max_terms=500000000,max_memory_gib=18):
    started=time.time();store=Store(DEFAULT_DB);store.put(RUN,'input',0,DESIGN)
    import snappy
    link=snappy.Link(project_pd(knot(13,5)[0]));link.simplify('global')
    identification=list(map(str,link.exterior().identify()))
    assert '6_3(0,0)' in identification and len(link.crossings)==6
    store.put(RUN,'geometry','identification',{'identified':identification,'crossings':6})
    left,right=slide(13,5)
    curves={'U':peripheral(13,5,0)[0],'left':left,'right':right}
    from geometry_certificate import certify_polygon
    for name,curve in curves.items():
        certificate=store.get(RUN,'geometry','perturbation:'+name)
        if certificate is None:
            certificate=certify_polygon(curve)
            store.put(RUN,'geometry','perturbation:'+name,certificate)
        assert certificate['certified']
    dependencies={}
    def evaluate(name,j):
        slot=f'{name}:{j}'
        old=store.get(RUN,'reconstruction',slot)
        if old is not None:
            raw=store.get(old['task'],'result',0)
            if raw is not None:
                dependencies[slot]={'task':old['task'],'sha256':digest(raw)}
                print('reused',slot,'seconds',round(time.time()-started,2),flush=True)
                return polynomial(raw)
        spec=compile_exact([as_curve(curves[name])]+basis(j),store)
        # Preserve the first compilation binding as historical input; the
        # reconstruction binding below identifies the evaluated candidate.
        baseline=digest(spec);store.put(baseline,'diagram',0,spec)
        store.put(RUN,'diagram',slot,{'hash':baseline})
        spec=choose_order(spec,store,slot);key=digest(spec)
        store.put(key,'diagram',0,spec)
        print('compiled',slot,'crossings',len(spec['order']),
              'seconds',round(time.time()-started,2),flush=True)
        raw,task,reused=contract_exact(spec,store,max_terms=max_terms,max_memory_gib=max_memory_gib)
        store.put(RUN,'reconstruction',slot,{'task':task})
        dependencies[slot]={'task':task,'sha256':digest(raw)}
        print('completed',slot,'terms',len(raw),'seconds',round(time.time()-started,2),flush=True)
        return polynomial(raw)
    columns=[evaluate('U',j) for j in range(7)]
    maximum=max(p.degree() for p in columns)
    rows={}
    for j in range(maximum-7+1):
        rows[7+j]=evaluate('right',j)-evaluate('left',j)
    U=SlideReducer(7,rows).columns(columns)
    first=product_jet(curves['U'],0)[1];framing=first(x=-2,y=-2)/6
    assert framing in ZZ
    U*=(-K(t)**3)**(-int(framing))
    record={'design':DESIGN,'dependencies':dependencies,'surface_framing':int(framing),
            'U':[[str(c) for c in row] for row in U.rows()],
            'slide_rows':{str(d):str(p) for d,p in rows.items()},
            'checks':['SnapPy complement identification','exact embedding-isotopy certificates for projection perturbations','independent slide per reduction degree',
                      'exact integer-polynomial contraction; full durable frontiers; no interpolation or floating arithmetic'],
            'scalar_Jones_recurrence_used':False,'V_used':False}
    store.put(RUN,'trace',0,record)
    print('SAVED',immutable_export('six_three_U_trace',record),'seconds',round(time.time()-started,2),flush=True)
    return record

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--max-terms',type=int,default=500000000)
    parser.add_argument('--max-memory-gib',type=float,default=18)
    args=parser.parse_args()
    compute(args.max_terms,args.max_memory_gib)
