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
from k811_longitude_first_jet import basis,product_jet
from quantum_longitude import K,t,SlideReducer
from figure_eight_pipeline import immutable_export

DESIGN={'schema':'six-three-U-only-v2-exact','knot':'6_3','presentation':[13,5],
        'rank':7,'basis':['y^'+str(i) for i in range(7)],'q':'t^-4',
        'meridian':'x=-(M+M^-1)','trace_only':True}
RUN=digest(DESIGN)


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
        spec=compile_exact([as_curve(curves[name])]+basis(j),store);key=digest(spec)
        store.put(key,'diagram',0,spec);store.put(RUN,'diagram',slot,{'hash':key})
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
