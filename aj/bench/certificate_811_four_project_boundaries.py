"""Extract endpoint-safe faces of the exact four-shape projection certificate.
These rational data still require Lean coefficient/guard bindings.
"""
import hashlib,json,time
from pathlib import Path
from sage.all import load,save,vector
start=time.monotonic();folder=Path('out/qholo/811_color2_moving_pole_consumer_root')
source=Path('out/holonomic_source/parallel_811/actual_integrated_second_source_char0_chart.sobj')
p=load(str(folder/'second_four_projection.sobj'));assert p['verified']
assert p['source_sha256']==hashlib.sha256(source.read_bytes()).hexdigest()
c=load(str(source));K=c['field'];v,N,Z=K.gens();T=c['original_second_connection44'].base_ring();Y=T.gen()
f=p['flux'];shifted=vector(T,[T(g.numerator()(v**2*Y))/g.denominator()(v**2*Y) for g in f])
transported=shifted*c['original_second_connection44']
def at(g,y):
 den=g.denominator()(y)
 if not den:raise ArithmeticError('endpoint remains singular after contraction')
 return K(g.numerator()(y))/den
lo=vector(K,[at(g,K(1)) for g in f]);up=vector(K,[at(g,N**2) for g in transported])
lhs=p['ambient_row'].change_ring(T)*c['ambient_physical44_basis'];sel=p['selected_row'].change_ring(T)*c['retained_physical44_basis']
for j in range(44):assert at(lhs[j],N**2)==at(sel[j],N**2)+up[j]-at(f[j],N**2),j
out=folder/'second_four_projection_boundaries.sobj'
if out.exists():raise FileExistsError(out)
save({'lower44':lo,'upper44':up,'projection_sha256':hashlib.sha256((folder/'second_four_projection.sobj').read_bytes()).hexdigest(),'verified':True},str(out))
report={'status':'contracted_projection_boundaries_verified','upper_coordinates':44,'lower_coordinates':44,'terminal_coefficient_checks':44,'lean_export_bound':False,'ann_all_proved':False,'seconds':time.monotonic()-start}
out.with_suffix('.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report),flush=True)
