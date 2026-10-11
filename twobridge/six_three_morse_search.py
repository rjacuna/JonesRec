"""Search certified Morse projections before contracting a peripheral row.

The original running contraction is preserved. Shears fix the puncture axes;
compile_morse certifies the inverse-transformed perturbed polygon. Final
pairing checks compare exactly with previously completed Q(A) pairings.
"""
from fractions import Fraction as F
import hashlib,time
from pathlib import Path
from punctured_fusion import compile_morse,evaluate,KL
from le_geometry import peripheral
from k811_longitude_first_jet import basis
from skein_store import Store,digest
from trefoil_pipeline import DEFAULT_DB
from figure_eight_pipeline import immutable_export

REFERENCE='5a3f927418137b6a84074b33d1da640c0310fde8e8ca6d694aaf55b6d9b492bb'


def run():
    started=time.time();store=Store(DEFAULT_DB)
    curves=[peripheral(13,5,0)[0],[(*v,F(1,2)) for v in basis(1)[0].v]]
    import sys
    moves=[]
    if '--simplify' in sys.argv:
        from polygon_simplify import simplify_polygon
        obstacles=[((F(x),F(1),F(0)),(F(x),F(1),F(1))) for x in (1,5)]
        for core in basis(7):
            p=[(*v,F(1,2)) for v in core.v]
            obstacles.extend((v,p[(i+1)%len(p)]) for i,v in enumerate(p))
        original=curves[0]
        curves[0],moves=simplify_polygon(original,obstacles)
        print('certified polygon removal',len(original),'to',len(curves[0]),'vertices',flush=True)
    source=hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    design={'schema':'six-three-peripheral-Morse-search-v1','source':source,
            'curves':[[list(map(str,v)) for v in p] for p in curves],
            'triangle_isotopies':moves}
    task=digest(design);store.put(task,'input',0,design)
    candidates=[]
    for a in [F(0),F(1,100),F(-1,100),F(1,4),F(-1,4),F(1),F(-1)]:
        for b in [F(0),F(1,8),F(-1,8)]:
            slot=f'{a}:{b}';cached=store.get(task,'candidate',slot)
            if cached is None:
                try:
                    d=compile_morse(curves,height_shear=a,height_y_shear=b,certify=False)
                    n=2;area=0
                    for event in d['instructions']:
                        n+=2 if event[0]=='cup' else -2 if event[0]=='cap' else 0
                        area+=n
                    cached={'shears':[str(a),str(b)],'score':[d['peak_objects'],area,len(d['instructions'])]}
                except ValueError as error:cached={'shears':[str(a),str(b)],'error':str(error)}
                store.put(task,'candidate',slot,cached)
            if 'score' in cached:candidates.append(cached)
            print('projection',cached,flush=True)
    candidates.sort(key=lambda c:c['score'])
    selected=None
    for candidate in candidates:
        a,b=map(F,candidate['shears'])
        try:d=compile_morse(curves,height_shear=a,height_y_shear=b)
        except ValueError as error:
            store.put(task,'rejected',':'.join(candidate['shears']),{'error':str(error)})
            continue
        selected=candidate;break
    if selected is None:raise ValueError('no certified projection')
    store.put(task,'selected',0,{'candidate':selected,'diagram':d})
    print('SELECTED',selected,'seconds',round(time.time()-started,2),flush=True)
    checked=[]
    for a,b in [(0,0),(1,0),(1,1)]:
        pointtask=digest({'parent':task,'diagram':digest(d),'punctures':[a,a,2*b]})
        value,stats=evaluate(d,[1,1],a,a,2*b,store,pointtask,max_states=200000)
        original=store.get(REFERENCE,'pairing',f'{a}:{b}')
        if original is None:raise ValueError('reference pairing missing')
        # Reference stores the surface framing (w=-9), independent of projection.
        value*=(-KL.A**3)**(-9-d['writhes'][0])
        value*=(-KL.A**3)**(-d['writhes'][1])
        if value!=KL.R(original['value']):raise ValueError('exact pairing mismatch')
        checked.append({'punctures':[a,a,2*b],'task':pointtask,'stats':stats})
    result={'design':design,'task':task,'selected':selected,'checks':checked,
            'certified_projection':True,'exact_reference_pairings_agree':True,
            'full_row_computed':False,'peripheral_PChat_computed':False,
            'elapsed_seconds':time.time()-started}
    store.put(task,'result',0,result)
    print('SAVED',immutable_export('six_three_morse_search',result),flush=True)
    return result


if __name__=='__main__':run()
