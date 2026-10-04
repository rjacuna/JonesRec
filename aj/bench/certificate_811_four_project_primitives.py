"""Extract the two canonical primitive coefficients and exact denominator factors."""
import json,time
from pathlib import Path
from sage.all import load,save,vector
start=time.monotonic();folder=Path('out/qholo/811_color2_moving_pole_consumer_root')
p=load(str(folder/'second_four_projection.sobj'));b=load(str(folder/'second_four_projection_boundaries.sobj'))
assert p['verified'] and b['verified']
f=p['flux'];T=f.base_ring();K=T.base_ring();v,N,Z=K.gens();Y=T.gen();x=v**2*N**2
linear=[];reciprocal=[]
for j,g in enumerate(f):
 h=g*Y
 assert h.denominator().degree()==0 and h.numerator().degree()<=2,j
 co=[K(h.numerator()[i])/K(h.denominator()[0]) for i in range(3)]
 a,c=co[2],co[0]
 assert g==a*(Y-x)+c*(1/Y-1/x),j
 linear.append(a);reciprocal.append(c)
entries=list(p['selected_row'])+linear+reciprocal+list(b['lower44'])+list(b['upper44'])
factors={}
for g in entries:
 for fac,e in g.denominator().factor():
  factors[str(fac)]=max(factors.get(str(fac),0),int(e))
out=folder/'second_four_projection_primitives.sobj'
if out.exists():raise FileExistsError(out)
save({'linear':vector(K,linear),'reciprocal':vector(K,reciprocal),'verified':True},str(out))
report={'status':'two_primitive_decomposition_verified','coordinates':44,'coefficient_entries':len(entries),'denominator_factors':factors,'lean_export_bound':False,'seconds':time.monotonic()-start}
out.with_suffix('.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report),flush=True)
