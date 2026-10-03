"""Bind portable offset1 DAG leaves to immutable literal witness roles."""
import sys,json,hashlib
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];OUT=ROOT/'out/holonomic_source/parallel_811';sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from streaming_sage_pickle import load
from tensor174_rational_matrix_action import Tensor174RowAction

def main():
 p=OUT/'actual_physical_offset1_reduction_dag_coordinate0.json';packet=json.loads(p.read_text())
 for t in packet['report']['inputs']:
  if hashlib.sha256(Path(t['path']).read_bytes()).hexdigest()!=t['sha256']:raise ArithmeticError('input changed')
 c=load(packet['report']['inputs'][0]['path']);s=load(packet['report']['inputs'][1]['path']);f=c['fiber_fields'];a=Tensor174RowAction(f['K'],f['M']);a.bind_source();G=a.G;K=f['K'];Z=f['Z'];q=f['q'];flux=s['recipe']['original_third_flux174'];co=s['row'];roles={}
 def add(value,role):roles.setdefault(a.to_flat(K(value)),[]).append(role)
 add(0,dict(kind='constant',value=0));add(-1,dict(kind='constant',value=-1))
 for i in range(174):
  add(flux[i],dict(kind='literal_flux',index=i));x=K(flux[i]);add(K(x.numerator()(q*Z))/x.denominator()(q*Z),dict(kind='shifted_literal_flux',index=i))
 add(s['recipe']['original_new_third_row174'][0],dict(kind='literal_input_row',index=0))
 for (i,j),x in a.core.items():
  if j==0:add(a.from_flat(x),dict(kind='actual_core_matrix',row=i,column=j))
 add(a.from_flat(a.R),dict(kind='actual_normalized_leaf_R'))
 for k in range(5):add(co[174*k],dict(kind='literal_output_coefficient',index=174*k));add(f['shapes'][k],dict(kind='actual_shape',index=k))
 add(co[870],dict(kind='literal_output_coefficient',index=870));add(f['shapes'][6],dict(kind='actual_shape',index=6))
 for offset,key,shape in [(1044,'frame_old',5),(1056,'future_old',7)]:
  add(f['shapes'][shape],dict(kind='actual_shape',index=shape))
  for i in range(12):add(co[offset+i],dict(kind='literal_output_coefficient',index=offset+i));add(f[key][i,0],dict(kind=key,row=i,column=0))
 P=G.ring();xs=G.gens() if hasattr(G,'gens') else P.gens()
 def pol(ts):return P({tuple(e):int(c) for e,c in ts})
 inventory=[]
 for i,n in enumerate(packet['nodes']):
  if n['op']=='rational_leaf':
   x=G(pol(n['numerator']))/G(pol(n['denominator']));r=roles.get(x)
   if not r:raise ArithmeticError('unmapped original leaf')
   inventory.append(dict(node=i,roles=r,denominator=n['denominator']))
 report=dict(proposal_sha256=hashlib.sha256(p.read_bytes()).hexdigest(),original_input_pins=packet['report']['inputs'],leaf_roles=inventory,all_leaf_roles_bound=True,actual_shape_roles=[t for t in inventory if any(r['kind']=='actual_shape' for r in t['roles'])],literal_witnesses_untrusted=True,requires_each_original_denominator_nonzero=True,kernel_bound=False,ann_all_proved=False)
 dest=OUT/'actual_physical_offset1_reduction_coordinate0_leaf_roles.json';dest.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(dict(path=str(dest),leaves=len(inventory),nonconstant_roles=[dict(node=t['node'],roles=[r for r in t['roles'] if r['kind'] not in ['literal_flux','shifted_literal_flux','literal_output_coefficient']]) for t in inventory if t['node']!=0])))
if __name__=='__main__':main()
