"""Exact original source-alias audit for offset1 Born created box."""
import sys,json,hashlib
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];OUT=ROOT/'out/holonomic_source/parallel_811';sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from streaming_sage_pickle import load
from flat_rational_matrix_action import FlatRowAction
p=OUT/'actual_raw9_parameter_fiber_char0_v_N.sobj';s=OUT/'actual_raw9_physical_pullback_char0_offset1.sobj'
if hashlib.sha256(p.read_bytes()).hexdigest()!='e6388f57bb039611deee4ca910b02c173cc7c11f5bca3ad00da5ce51dc5d2930':raise ValueError('cache pin')
if hashlib.sha256(s.read_bytes()).hexdigest()!='f6d33c930374edc3c02e45a78c8b12c03221aa7b5d99c2b0dff289cc08430165':raise ValueError('recipe pin')
x=load(str(p));saved=load(str(s));f=x['fiber_fields'];b=x['born_fields'];v=f['v'];N=f['N'];Y=b['Y'];K=b['K'];a=FlatRowAction(K)
original0=(v**2*N**2-1)*(v**4*N**2+1)*(v**10*N**4-1)**2*(v**2*N**2-Y)/(-v**18*N**10*(v**4*N**2-1)**2*(v**6*N**4-1)*(v**4*N**2-Y))
original1=-(v**2*N**2-1)*(v**4*N**2+1)*(v**10*N**4-1)**2*(v**2*N**2-Y)/(-v**22*N**12*(v**4*N**2-1)**2*(v**4*N**2-Y))
original2=-(v**2-1)*(v**2*N**2-1)*(v**4*N**2+1)*(v**10*N**4-1)**2*(v**2*N**2-Y)/(-v**13*N**6*(v**4*N**2-1)**2*(v**6*N**4-1)**2*(v**4*N**2-Y))
original=[original0,original1,original0,original1,original0,original1,K(0),original0,original1,K(0),original2]
endpoint=f['Enext'][0,0]
checks=[]
for i in range(11):
 c=a.to_flat(b['C'][0,i]);o=a.to_flat(original[i]);box=a.to_flat(saved['recipe']['original_combined_old_born3_box11'][i]);factored=a.to_flat(endpoint)*o
 if c!=o or box!=factored:raise ArithmeticError(('actual row binding',i))
 checks.append(dict(index=i,C0i_binding=True,old_box_binding=True))
report=dict(all11_actual_created_box_coefficients_bound=True,coordinates=checks,both_inputs=[dict(path=str(t),sha256=hashlib.sha256(t.read_bytes()).hexdigest()) for t in [p,s]],kernel_checked=False,ann_all_proved=False)
(OUT/'actual_physical_offset1_born_created_row_alias_audit.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report),flush=True)
