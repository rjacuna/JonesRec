"""Project the derived four-shape row through the existing exact source chart.
Untrusted coefficient production; does not assert a Lean binding or Ann theorem.
Run through aj/memory_guard.py from the repository root.
"""
import runpy,json,time,hashlib
from pathlib import Path
from sage.all import load,save,vector
started=time.monotonic()
d=runpy.run_path('aj/bench/certificate_811_four_support_exact.py')
root=Path('out/holonomic_source/parallel_811')
source=root/'actual_integrated_second_source_char0_chart.sobj'
c=load(str(source));K=c['field'];V,NN,ZZ=K.gens();T=c['original_second_connection44'].base_ring();Y=T.gen()
def scalar2(f):
 def pol(p):return sum(K(a)*V**i*NN**j for (i,j),a in p.dict().items())
 return pol(f.numerator())/pol(f.denominator())
def scalar(f):
 def pol(p):return sum(scalar2(a)*ZZ**i for i,a in enumerate(p.list()))
 return pol(f.numerator())/pol(f.denominator())
a=vector(K,[scalar(f) for f in d['ambient_coefficients']])
assert list(c['retained_indices'])==d['keep']
b=a*c['projection'];flux=a.change_ring(T)*c['quotient_flux_corrections']
print(json.dumps({'phase':'projected','seconds':time.monotonic()-started}),flush=True)
out=Path('out/qholo/811_color2_moving_pole_consumer_root/second_four_projection.sobj')
if out.exists():raise FileExistsError(out)
artifact={'ambient_row':a,'selected_row':b,'flux':flux,'source_sha256':hashlib.sha256(source.read_bytes()).hexdigest(),'verified':False}
save(artifact,str(out))
shifted=vector(T,[T(f.numerator()(V**2*Y))/f.denominator()(V**2*Y) for f in flux])
lhs=a.change_ring(T)*c['ambient_physical44_basis']
rhs=b.change_ring(T)*c['retained_physical44_basis']+shifted*c['original_second_connection44']-flux
for j in range(44):
 assert lhs[j]==rhs[j],j
 print(json.dumps({'verified_coordinate':j}),flush=True)
artifact['verified']=True;save(artifact,str(out))
report={'status':'exact_four_shape_projection_verified','coordinates':44,'selected_dimension':130,'ambient_dimension':176,'source_sha256':artifact['source_sha256'],'lean_export_bound':False,'ann_all_proved':False,'seconds':time.monotonic()-started}
out.with_suffix('.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report),flush=True)
