"""Width-only comparison of complete geometrically bounded 6_2 input families.

Uses the mirror correction identified by SnapPy. In the mirrored presentation
the pre-reflection V has linking number -1, so the final V has linking +1.
No skein coefficient, matrix, or slide relation is evaluated.
"""
import gzip
import json
from pathlib import Path
import sys
import time
ROOT=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(ROOT/'twobridge'))
from width_search import profile,forbidden
from le_geometry import peripheral,as_curve,knot,linking,project_pd
from slide_geometry import slide
from k811_longitude_first_jet import basis
from geometry_certificate import certify_polygon
from u_support import support_witness
import u_laurent_engine as U
import snappy
HERE=Path(__file__).resolve().parent
U.evaluate=forbidden
if (HERE/'presentation_family.json').exists() or (HERE/'presentation_family.json.gz').exists():
    raise FileExistsError('A completed family receipt already exists')


def reflected(points):return [(x,y,1-z) for x,y,z in points]


identity=json.loads((HERE/'presentation_identity.json').read_text())
assert identity['candidate_reflect_z']
old=json.loads((HERE/'baseline.json').read_text())
cached={(r['diagram'],r['core_power']):r for r in old['records']}
result={'knot':'6_2','rank':6,'metric':'peak crossing-graph edge cut',
        'skein_contraction_performed':False,'families':{}}
for denominator,mirror in ((3,False),(7,True)):
    points={name:peripheral(11,denominator,(-slope if mirror else slope))[0]
            for slope,name in enumerate(('U','V'))}
    points.update(dict(zip(('left','right'),slide(11,denominator))))
    kpoints=knot(11,denominator)[0]
    if mirror:
        points={name:reflected(p) for name,p in points.items()}
        kpoints=reflected(kpoints)
    assert linking(kpoints,points['U'])==0
    assert linking(kpoints,points['V'])==1
    polygon_checks={name:certify_polygon(p) for name,p in points.items()}
    if mirror:
        check=snappy.Link(project_pd(kpoints));check.simplify('global')
        sig=check.exterior().isometry_signature(of_link=True,ignore_orientation=False,verified=True)
        assert sig==identity['original_Les_polygon_signature']
    support={name:support_witness(as_curve(points[name]),search=True) for name in ('U','V')}
    # Each essential y loop crosses both outward cuts. Adding j ordinary
    # core copies increases this bound by at most j. Cover both U and V.
    y_bound=max(min(w['intersections'][:2])+5 for w in support.values())
    slide_power=max(0,y_bound-6)
    family={'presentation':[11,denominator],'reflect_z':mirror,
            'V_input_slope':-1 if mirror else 1,'final_linking_U_V':[0,1],
            'source_polygons':{name:[[str(a) for a in v] for v in p] for name,p in points.items()},
            'polygon_checks':polygon_checks,'support_witnesses':support,
            'unreduced_y_degree_bound':y_bound,'slide_maximum_core_power':slide_power,
            'records':[]}
    print('FAMILY',denominator,'y_bound',y_bound,'slide max',slide_power,flush=True)
    for name in ('U','V','left','right'):
        maximum=5 if name in ('U','V') else slide_power
        for power in range(maximum+1):
            start=time.perf_counter()
            if not mirror and (name,power) in cached:
                spec=cached[name,power]['spec']
                reuse=True
            else:
                spec,unused=U.compile_diagram([as_curve(points[name])]+basis(power),store=None,r3=200,beam=50)
                reuse=False
            row={'diagram':name,'core_power':power,**profile(U.edges_of(spec),spec['order']),
                 'original_crossings':spec['original_crossings'],'spec':spec,
                 'compilation_seconds':time.perf_counter()-start,'baseline_compilation_reused':reuse}
            family['records'].append(row)
            print(json.dumps({'presentation':denominator,**{k:v for k,v in row.items() if k!='spec'}}),flush=True)
    result['families'][str(denominator)]=family
old_rows={(r['diagram'],r['core_power']):r for r in result['families']['3']['records']}
new_rows={(r['diagram'],r['core_power']):r for r in result['families']['7']['records']}
result['comparison']=[{'diagram':key[0],'core_power':key[1],
                       'old_peak_cut':old_rows[key]['peak_cut'],
                       'new_peak_cut':new_rows[key]['peak_cut'],
                       'old_crossings':old_rows[key]['crossings'],
                       'new_crossings':new_rows[key]['crossings']}
                      for key in sorted(old_rows.keys() & new_rows.keys())]
result['old_maximum_peak_cut']=max(r['peak_cut'] for r in old_rows.values())
result['new_maximum_peak_cut']=max(r['peak_cut'] for r in new_rows.values())
target=HERE/'presentation_family.json.gz'
if target.exists():raise FileExistsError(target)
target.write_bytes(gzip.compress((json.dumps(result,indent=2)+'\n').encode(),mtime=0))
print('COMPLETE',json.dumps({k:v for k,v in result.items() if k not in ('families','comparison')}),flush=True)
