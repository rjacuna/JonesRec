"""Replay seven literal leaves of the immutable moving-pole scalar seed.
This exporter binds original rational entries, not finite-color2 or Ann claims.
Existing output is compared byte-for-byte, never overwritten on drift.
"""
from pathlib import Path
import json, hashlib
R=Path(__file__).resolve().parents[2]
packet=R/'out/holonomic_source/parallel_811/skein_811_color2_first_axis_moving_pole_seed.json'
assert hashlib.sha256(packet.read_bytes()).hexdigest()=='f1dbfc32102e28548dc9037556fa16183ff3b2eb45e49a3d06f369b1fcefd386'
d=json.loads(packet.read_text())
p=R/'lean/JonesRec/Skein/K811Color2FirstAxisLiteral811.lean'
def poly(ts):
 out='(0 : K)'
 for e,c in ts:
  term=f'({c} : K)'
  for x,a in zip(['v','N','X','Y'],e):
   if a:term+=f'*{x}^{a}'
  out+=' + '+term
 return out
L=['import JonesRec.Skein.K811Color2FirstAxisMovingPole811','namespace JonesRec.Skein.K811Color2FirstAxisLiteral811','open K811Color2FirstAxisMovingPole811 Holonomic.ChannelState811Rational','noncomputable section','variable {K : Type*} [Field K]','set_option maxHeartbeats 2000000']
names=list(d['leaves'])
assert names==['source','rho','flux','shifted_flux','constant','pole_coefficient','pole_shape']
facts=[('(-v^6*N^2)*(X-v^2*N^2)','(v^4*N^2*X-1)*(v^6*N^2*X-1)','colorEdge v N X / (X-1/(v^6*N^2))'),('v^2*N^2*X*(v^2*X*Y-1)','(X-N^2)*(v^4*N^2*X-1)','rho1 v N X Y'),('v^6*N^2*(X-v^2*N^2)*(1-v^8*N^4)','(Y-v^4*N^2)*(1-v^4*N^2*X)','flux v N X Y'),('v^6*N^2*(v^2*X-v^2*N^2)*(1-v^8*N^4)','(Y-v^4*N^2)*(1-v^4*N^2*(v^2*X))','flux v N (v^2*X) Y'),(None,'v^4*N^2-Y','constant v N Y'),(None,'v^2*N^2*(v^4*N^2-Y)','pole_coefficient v N Y'),('v^4*N^2','v^4*N^2*X-1','1/(X-1/(v^4*N^2))')]
for i,name in enumerate(names):
 r=d['leaves'][name];nu,de=poly(r['numerator']),poly(r['denominator']);L +=[f'def numerator{i} (v N X Y : K) : K := {nu}',f'def denominator{i} (v N X Y : K) : K := {de}',f'def literal{i} (v N X Y : K) : K := numerator{i} v N X Y / denominator{i} v N X Y']
for i,(num,den,target) in enumerate(facts):
 L +=[f'theorem literal{i}_alias (v N X Y : K) (h : Regular v N X Y) :',f'    literal{i} v N X Y = {target} := by','  have h4 : 1-v^4*N^2*X≠0 := sub_ne_zero.mpr (sub_ne_zero.mp h.retained).symm','  have h6 : 1-v^6*N^2*X≠0 := sub_ne_zero.mpr (sub_ne_zero.mp h.moving).symm','  have hSF : 1-v^4*N^2*(v^2*X)≠0 := by convert h6 using 1 <;> ring','  have hY : Y-v^4*N^2≠0 := sub_ne_zero.mpr (sub_ne_zero.mp h.remaining).symm',f'  have hd : denominator{i} v N X Y = {den} := by unfold denominator{i}; ring',f'  unfold literal{i}','  rw [hd]']
 if num:L +=[f'  have hn : numerator{i} v N X Y = {num} := by unfold numerator{i}; ring','  rw [hn]']
 L +=[f'  try simp only [numerator{i}, colorEdge, rho1, flux, constant, pole_coefficient]','  all_goals (field_simp [h.v_ne,h.N_ne,h.retained,h.moving,h.interior,h.remaining,h4,h6,hY,hSF] <;> ring)']
L +=[f'#print axioms literal{i}_alias' for i in range(7)]+['end','end JonesRec.Skein.K811Color2FirstAxisLiteral811']
text='\n'.join(L)+'\n'
if p.exists():assert p.read_text()==text,'Existing literal source drift'
else:p.write_text(text)
print(json.dumps(dict(path=str(p),sha256=hashlib.sha256(text.encode()).hexdigest(),byte_reproduced=True)))
