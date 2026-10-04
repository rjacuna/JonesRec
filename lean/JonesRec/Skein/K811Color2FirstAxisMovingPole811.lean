import JonesRec.Holonomic.FirstAxisColorOne811
namespace JonesRec.Skein.K811Color2FirstAxisMovingPole811
open Holonomic.ChannelState811Rational Holonomic.FirstAxisColorOne811
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 0
set_option maxRecDepth 100000
-- Immutable scalar seed SHA256 f1dbfc32102e28548dc9037556fa16183ff3b2eb45e49a3d06f369b1fcefd386
def flux (v N X Y : K) : K :=
  v^6*N^2*(X-v^2*N^2)*(1-v^8*N^4)/((Y-v^4*N^2)*(1-v^4*N^2*X))
def constant (v N Y : K) : K :=
  ((0 : K) + (1 : K)*v^2 + (-1 : K)*v^2*Y^1 + (-1 : K)*v^10*N^4 + (1 : K)*v^10*N^4*Y^1) / (v^4*N^2-Y)
def pole_coefficient (v N Y : K) : K :=
  ((0 : K) + (1 : K) + (-1 : K)*Y^1 + (-1 : K)*v^6*N^4 + (1 : K)*v^6*N^4*Y^1 + (-1 : K)*v^8*N^4 + (1 : K)*v^8*N^4*Y^1 + (-1 : K)*v^10*N^6 + (1 : K)*v^14*N^8) / (v^2*N^2*(v^4*N^2-Y))
structure Regular (v N X Y : K) : Prop where
  v_ne : v≠0
  N_ne : N≠0
  retained : v^4*N^2*X-1≠0
  moving : v^6*N^2*X-1≠0
  interior : X-N^2≠0
  remaining : v^4*N^2-Y≠0
theorem scalar_telescope (v N X Y : K) (h : Regular v N X Y) :
    colorEdge v N X / (X-1/(v^6*N^2)) =
      rho1 v N X Y * flux v N (v^2*X) Y - flux v N X Y +
        constant v N Y + pole_coefficient v N Y / (X-1/(v^4*N^2)) := by
  have h4 : 1-v^4*N^2*X≠0 := sub_ne_zero.mpr (sub_ne_zero.mp h.retained).symm
  have h6 : 1-v^6*N^2*X≠0 := sub_ne_zero.mpr (sub_ne_zero.mp h.moving).symm
  have hY : Y-v^4*N^2≠0 := sub_ne_zero.mpr (sub_ne_zero.mp h.remaining).symm
  have hp : X-1/(v^4*N^2)≠0 := by
    intro hz
    apply h.retained
    have he := sub_eq_zero.mp hz
    rw [he]
    field_simp [h.v_ne,h.N_ne] <;> ring
  have hm : X-1/(v^6*N^2)≠0 := by
    intro hz
    apply h.moving
    have he := sub_eq_zero.mp hz
    rw [he]
    field_simp [h.v_ne,h.N_ne] <;> ring
  have hSF : 1-v^4*N^2*(v^2*X)≠0 := by convert h6 using 1 <;> ring
  unfold colorEdge rho1 flux constant pole_coefficient
  field_simp [h.v_ne,h.N_ne,h.retained,h.moving,h.interior,h.remaining,hSF,h4,h6,hY,hp,hm] <;> ring
#print axioms scalar_telescope
end
end JonesRec.Skein.K811Color2FirstAxisMovingPole811
