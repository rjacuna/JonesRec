from pilot import *
from geometry_certificate import certify_polygon
from u_support import support_witness
ref=signature(knot(27,17)[0]);kp=knot(27,19)[0]
sig=signature(kp);mirror=sig!=ref
assert signature(reflect(kp) if mirror else kp)==ref
pp={n:peripheral(27,19,-s if mirror else s)[0] for s,n in enumerate(('U','V'))}
pp.update(zip(('left','right'),slide(27,19)))
if mirror:pp={n:reflect(p) for n,p in pp.items()};kp=reflect(kp)
checks={n:certify_polygon(p) for n,p in pp.items()}
support={n:support_witness(as_curve(pp[n]),search=True) for n in ('U','V')}
info={'reference_signature':ref,'candidate_unmirrored_signature':sig,'reflect_z':mirror,'polygon_checks':checks,'support':support,'final_linking':[linking(kp,pp[n]) for n in ('U','V')]}
assert info['final_linking']==[0,1]
(HERE/'candidate_identity.json').write_text(json.dumps(info,indent=2)+'\n')
for n in ('U','V','left','right'):
 t=time.perf_counter();spec,_=U.compile_diagram([as_curve(pp[n])],r3=200,beam=50)
 row={'diagram':n,'core_power':0,'seconds':time.perf_counter()-t,**profile(U.edges_of(spec),spec['order']),'spec':spec}
 (HERE/f'candidate_{n}_0.json.gz').write_bytes(gzip.compress(json.dumps(row).encode(),mtime=0))
 print(json.dumps({k:v for k,v in row.items() if k!='spec'}),flush=True)
