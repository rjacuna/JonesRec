"""8_11 geometry-only comparison. Hard fail if a skein evaluator is called."""
import sys,json,time,gzip
from pathlib import Path
HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
sys.path[:0]=[str(ROOT/'twobridge'),str(ROOT/'research/narrow_62_20261015')]
from width_search import profile,forbidden
import u_laurent_engine as U
from le_geometry import peripheral,as_curve,knot,project_pd,linking
from slide_geometry import slide
from k811_longitude_first_jet import basis
import snappy

def signature(points):
    L=snappy.Link(project_pd(points));L.simplify('global')
    return L.exterior().isometry_signature(of_link=True,ignore_orientation=False,verified=True)

def reflect(p):return [(x,y,1-z) for x,y,z in p]

if __name__=='__main__':
    target=HERE/'pilot.json.gz'
    assert not target.exists()
    ref=signature(knot(27,17)[0])
    result={'knot':'8_11','reference_signature':ref,'skein_contraction_performed':False,'families':{}}
    for m in (17,19):
        kp=knot(27,m)[0];sig=signature(kp);mirror=sig!=ref
        assert signature(reflect(kp) if mirror else kp)==ref
        pp={n:peripheral(27,m,(-s if mirror else s))[0] for s,n in enumerate(('U','V'))}
        pp.update(zip(('left','right'),slide(27,m)))
        if mirror:pp={n:reflect(p) for n,p in pp.items()};kp=reflect(kp)
        assert [linking(kp,pp[n]) for n in ('U','V')]==[0,1]
        fam={'reflect_z':mirror,'records':[],'source_polygons':{n:[[str(c) for c in v] for v in p] for n,p in pp.items()}}
        for n in ('U','V','left','right'):
            for j in (0,13):
                t=time.perf_counter();spec,_=U.compile_diagram([as_curve(pp[n])]+basis(j),r3=200,beam=50)
                row={'diagram':n,'core_power':j,'seconds':time.perf_counter()-t,**profile(U.edges_of(spec),spec['order']),'original_crossings':spec['original_crossings'],'spec':spec}
                fam['records'].append(row)
                print(m,json.dumps({k:v for k,v in row.items() if k!='spec'}),flush=True)
        result['families'][str(m)]=fam
        (HERE/f'pilot_{m}.json.gz').write_bytes(gzip.compress(json.dumps(fam).encode(),mtime=0))
    target.write_bytes(gzip.compress(json.dumps(result,indent=2).encode(),mtime=0))
