"""Replay structural width witnesses and selected source compilations; no U evaluation."""
import gzip
import hashlib
import json
from pathlib import Path
import sys
ROOT=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(ROOT/'twobridge'))
from width_search import forbidden
from le_geometry import as_curve
from k811_longitude_first_jet import basis
import u_laurent_engine as U
U.evaluate=forbidden
HERE=Path(__file__).resolve().parent
payload=gzip.decompress((HERE/'presentation_family.json.gz').read_bytes())
data=json.loads(payload)
summary=json.loads((HERE/'comparison.json').read_text())
assert hashlib.sha256(payload).hexdigest()==summary['uncompressed_receipt_sha256']
count=0
for family in data['families'].values():
    required_bound=max(min(w['intersections'][:2])+5 for w in family['support_witnesses'].values())
    assert required_bound==family['unreduced_y_degree_bound']
    assert family['slide_maximum_core_power']==required_bound-6
    for row in family['records']:
        spec=row['spec'];n=len(spec['order'])
        edges={(v,h):((u,k),(a,b)) for v,h,u,k,a,b in spec['edges']}
        assert set(spec['order'])==set(range(n)) and len(set(spec['order']))==n
        assert len(edges)==4*n
        for port,(other,w) in edges.items():
            assert edges[other]==(port,tuple(-a for a in w))
        # Independent boundary-toggle computation, rather than the search's
        # count of processed-to-unprocessed edges at each layer.
        boundary=set();peak=area=0
        for v in spec['order']:
            for h in range(4):
                other,w=edges[v,h]
                if other[0]==v:continue
                edge=tuple(sorted(((v,h),other)))
                if edge in boundary:boundary.remove(edge)
                else:boundary.add(edge)
            peak=max(peak,len(boundary));area+=len(boundary)
        assert not boundary
        assert peak==row['peak_cut'] and area==row['cut_area']
        count+=1

fresh=[]
family=data['families']['7']
for name,power in (('U',5),('V',5),('left',9),('right',9)):
    points=[tuple(__import__('fractions').Fraction(a) for a in v)
            for v in family['source_polygons'][name]]
    spec,unused=U.compile_diagram([as_curve(points)]+basis(power),store=None,r3=200,beam=50)
    saved=next(r['spec'] for r in family['records'] if (r['diagram'],r['core_power'])==(name,power))
    for key in ('edges','loops','factor','order'):
        assert spec[key]==saved[key],(name,power,key)
    fresh.append([name,power])
assert count==64 and len(data['comparison'])==32
assert all(r['new_peak_cut']<r['old_peak_cut'] for r in data['comparison'])
sidecar=json.loads((HERE/'narrow_U_grid_sidecar.json').read_text())
identity=json.loads((HERE/'presentation_identity.json').read_text())
assert sidecar['verified_oriented_link_signature']==identity['original_Les_polygon_signature']
result={'compiled_width_witnesses_replayed':count,'strictly_improved_input_pairs':32,
        'geometric_degree_bounds_rechecked':True,'fresh_source_compilations_matched':fresh,
        'narrow_PLink_export_matches_oriented_knot':True,
        'old_maximum_peak_cut':data['old_maximum_peak_cut'],
        'new_maximum_peak_cut':data['new_maximum_peak_cut'],
        'skein_contraction_performed':False}
path=HERE/'width_verification.json'
if path.exists():raise FileExistsError(path)
path.write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result),flush=True)
