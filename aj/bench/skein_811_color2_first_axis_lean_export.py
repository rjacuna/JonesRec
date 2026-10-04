"""Actual rational moving-pole first-axis scalar telescope (not full vector)."""
from pathlib import Path
import json,hashlib
R=Path(__file__).resolve().parents[2];packet=R/'out/holonomic_source/parallel_811/skein_811_color2_first_axis_moving_pole_seed.json';d=json.loads(packet.read_text());p=R/'lean/JonesRec/Skein/K811Color2FirstAxisMovingPole811.lean'
def poly(terms):
 out='(0 : K)'
 for e,c in terms:
  term=f'({c} : K)'
  for x,a in zip(['v','N','X','Y'],e):
   if a:term+=f'*{x}^{a}'
  out+=' + '+term
 return out
L=['import JonesRec.Holonomic.FirstAxisColorOne811','namespace JonesRec.Skein.K811Color2FirstAxisMovingPole811','open Holonomic.ChannelState811Rational Holonomic.FirstAxisColorOne811','noncomputable section','variable {K : Type*} [Field K]','set_option maxHeartbeats 0','set_option maxRecDepth 100000',f'-- Immutable scalar seed SHA256 {hashlib.sha256(packet.read_bytes()).hexdigest()}', 'def flux (v N X Y : K) : K :=','  v^6*N^2*(X-v^2*N^2)*(1-v^8*N^4)/((Y-v^4*N^2)*(1-v^4*N^2*X))']
for name in ['constant','pole_coefficient']:
 r=d['leaves'][name];L +=[f'def {name} (v N Y : K) : K :=',f'  ({poly(r["numerator"])}) / ('+ ("v^4*N^2-Y"if name=="constant"else"v^2*N^2*(v^4*N^2-Y)") + ")"]
L += ['structure Regular (v N X Y : K) : Prop where','  v_ne : v≠0','  N_ne : N≠0','  retained : v^4*N^2*X-1≠0','  moving : v^6*N^2*X-1≠0','  interior : X-N^2≠0','  remaining : v^4*N^2-Y≠0','theorem scalar_telescope (v N X Y : K) (h : Regular v N X Y) :','    colorEdge v N X / (X-1/(v^6*N^2)) =','      rho1 v N X Y * flux v N (v^2*X) Y - flux v N X Y +','        constant v N Y + pole_coefficient v N Y / (X-1/(v^4*N^2)) := by','  have h4 : 1-v^4*N^2*X≠0 := sub_ne_zero.mpr (sub_ne_zero.mp h.retained).symm','  have h6 : 1-v^6*N^2*X≠0 := sub_ne_zero.mpr (sub_ne_zero.mp h.moving).symm','  have hY : Y-v^4*N^2≠0 := sub_ne_zero.mpr (sub_ne_zero.mp h.remaining).symm','  have hp : X-1/(v^4*N^2)≠0 := by','    intro hz','    apply h.retained','    have he := sub_eq_zero.mp hz','    rw [he]','    field_simp [h.v_ne,h.N_ne] <;> ring','  have hm : X-1/(v^6*N^2)≠0 := by','    intro hz','    apply h.moving','    have he := sub_eq_zero.mp hz','    rw [he]','    field_simp [h.v_ne,h.N_ne] <;> ring','  have hSF : 1-v^4*N^2*(v^2*X)≠0 := by convert h6 using 1 <;> ring','  unfold colorEdge rho1 flux constant pole_coefficient','  field_simp [h.v_ne,h.N_ne,h.retained,h.moving,h.interior,h.remaining,hSF,h4,h6,hY,hp,hm] <;> ring','#print axioms scalar_telescope','end','end JonesRec.Skein.K811Color2FirstAxisMovingPole811']
text='\n'.join(L)+'\n'
if p.exists():assert p.read_text()==text, 'Existing scalar source drift'
else:p.write_text(text)
