import JonesRec.Skein.K811Color2FirstAxisMovingPole811
namespace JonesRec.Skein.K811Color2FirstAxisLiteral811
open K811Color2FirstAxisMovingPole811 Holonomic.ChannelState811Rational
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 2000000
def numerator0 (v N X Y : K) : K := (0 : K) + (-1 : K)*v^6*N^2*X^1 + (1 : K)*v^8*N^4
def denominator0 (v N X Y : K) : K := (0 : K) + (1 : K) + (-1 : K)*v^4*N^2*X^1 + (-1 : K)*v^6*N^2*X^1 + (1 : K)*v^10*N^4*X^2
def literal0 (v N X Y : K) : K := numerator0 v N X Y / denominator0 v N X Y
def numerator1 (v N X Y : K) : K := (0 : K) + (-1 : K)*v^2*N^2*X^1 + (1 : K)*v^4*N^2*X^2*Y^1
def denominator1 (v N X Y : K) : K := (0 : K) + (-1 : K)*X^1 + (1 : K)*N^2 + (1 : K)*v^4*N^2*X^2 + (-1 : K)*v^4*N^4*X^1
def literal1 (v N X Y : K) : K := numerator1 v N X Y / denominator1 v N X Y
def numerator2 (v N X Y : K) : K := (0 : K) + (1 : K)*v^6*N^2*X^1 + (-1 : K)*v^8*N^4 + (-1 : K)*v^14*N^6*X^1 + (1 : K)*v^16*N^8
def denominator2 (v N X Y : K) : K := (0 : K) + (1 : K)*Y^1 + (-1 : K)*v^4*N^2 + (-1 : K)*v^4*N^2*X^1*Y^1 + (1 : K)*v^8*N^4*X^1
def literal2 (v N X Y : K) : K := numerator2 v N X Y / denominator2 v N X Y
def numerator3 (v N X Y : K) : K := (0 : K) + (1 : K)*v^8*N^2*X^1 + (-1 : K)*v^8*N^4 + (-1 : K)*v^16*N^6*X^1 + (1 : K)*v^16*N^8
def denominator3 (v N X Y : K) : K := (0 : K) + (1 : K)*Y^1 + (-1 : K)*v^4*N^2 + (-1 : K)*v^6*N^2*X^1*Y^1 + (1 : K)*v^10*N^4*X^1
def literal3 (v N X Y : K) : K := numerator3 v N X Y / denominator3 v N X Y
def numerator4 (v N X Y : K) : K := (0 : K) + (1 : K)*v^2 + (-1 : K)*v^2*Y^1 + (-1 : K)*v^10*N^4 + (1 : K)*v^10*N^4*Y^1
def denominator4 (v N X Y : K) : K := (0 : K) + (-1 : K)*Y^1 + (1 : K)*v^4*N^2
def literal4 (v N X Y : K) : K := numerator4 v N X Y / denominator4 v N X Y
def numerator5 (v N X Y : K) : K := (0 : K) + (1 : K) + (-1 : K)*Y^1 + (-1 : K)*v^6*N^4 + (1 : K)*v^6*N^4*Y^1 + (-1 : K)*v^8*N^4 + (1 : K)*v^8*N^4*Y^1 + (-1 : K)*v^10*N^6 + (1 : K)*v^14*N^8
def denominator5 (v N X Y : K) : K := (0 : K) + (-1 : K)*v^2*N^2*Y^1 + (1 : K)*v^6*N^4
def literal5 (v N X Y : K) : K := numerator5 v N X Y / denominator5 v N X Y
def numerator6 (v N X Y : K) : K := (0 : K) + (1 : K)*v^4*N^2
def denominator6 (v N X Y : K) : K := (0 : K) + (-1 : K) + (1 : K)*v^4*N^2*X^1
def literal6 (v N X Y : K) : K := numerator6 v N X Y / denominator6 v N X Y
theorem literal0_alias (v N X Y : K) (h : Regular v N X Y) :
    literal0 v N X Y = colorEdge v N X / (X-1/(v^6*N^2)) := by
  have h4 : 1-v^4*N^2*X≠0 := sub_ne_zero.mpr (sub_ne_zero.mp h.retained).symm
  have h6 : 1-v^6*N^2*X≠0 := sub_ne_zero.mpr (sub_ne_zero.mp h.moving).symm
  have hSF : 1-v^4*N^2*(v^2*X)≠0 := by convert h6 using 1 <;> ring
  have hY : Y-v^4*N^2≠0 := sub_ne_zero.mpr (sub_ne_zero.mp h.remaining).symm
  have hd : denominator0 v N X Y = (v^4*N^2*X-1)*(v^6*N^2*X-1) := by unfold denominator0; ring
  unfold literal0
  rw [hd]
  have hn : numerator0 v N X Y = (-v^6*N^2)*(X-v^2*N^2) := by unfold numerator0; ring
  rw [hn]
  try simp only [numerator0, colorEdge, rho1, flux, constant, pole_coefficient]
  all_goals (field_simp [h.v_ne,h.N_ne,h.retained,h.moving,h.interior,h.remaining,h4,h6,hY,hSF] <;> ring)
theorem literal1_alias (v N X Y : K) (h : Regular v N X Y) :
    literal1 v N X Y = rho1 v N X Y := by
  have h4 : 1-v^4*N^2*X≠0 := sub_ne_zero.mpr (sub_ne_zero.mp h.retained).symm
  have h6 : 1-v^6*N^2*X≠0 := sub_ne_zero.mpr (sub_ne_zero.mp h.moving).symm
  have hSF : 1-v^4*N^2*(v^2*X)≠0 := by convert h6 using 1 <;> ring
  have hY : Y-v^4*N^2≠0 := sub_ne_zero.mpr (sub_ne_zero.mp h.remaining).symm
  have hd : denominator1 v N X Y = (X-N^2)*(v^4*N^2*X-1) := by unfold denominator1; ring
  unfold literal1
  rw [hd]
  have hn : numerator1 v N X Y = v^2*N^2*X*(v^2*X*Y-1) := by unfold numerator1; ring
  rw [hn]
  try simp only [numerator1, colorEdge, rho1, flux, constant, pole_coefficient]
  all_goals (field_simp [h.v_ne,h.N_ne,h.retained,h.moving,h.interior,h.remaining,h4,h6,hY,hSF] <;> ring)
theorem literal2_alias (v N X Y : K) (h : Regular v N X Y) :
    literal2 v N X Y = flux v N X Y := by
  have h4 : 1-v^4*N^2*X≠0 := sub_ne_zero.mpr (sub_ne_zero.mp h.retained).symm
  have h6 : 1-v^6*N^2*X≠0 := sub_ne_zero.mpr (sub_ne_zero.mp h.moving).symm
  have hSF : 1-v^4*N^2*(v^2*X)≠0 := by convert h6 using 1 <;> ring
  have hY : Y-v^4*N^2≠0 := sub_ne_zero.mpr (sub_ne_zero.mp h.remaining).symm
  have hd : denominator2 v N X Y = (Y-v^4*N^2)*(1-v^4*N^2*X) := by unfold denominator2; ring
  unfold literal2
  rw [hd]
  have hn : numerator2 v N X Y = v^6*N^2*(X-v^2*N^2)*(1-v^8*N^4) := by unfold numerator2; ring
  rw [hn]
  try simp only [numerator2, colorEdge, rho1, flux, constant, pole_coefficient]
  all_goals (field_simp [h.v_ne,h.N_ne,h.retained,h.moving,h.interior,h.remaining,h4,h6,hY,hSF] <;> ring)
theorem literal3_alias (v N X Y : K) (h : Regular v N X Y) :
    literal3 v N X Y = flux v N (v^2*X) Y := by
  have h4 : 1-v^4*N^2*X≠0 := sub_ne_zero.mpr (sub_ne_zero.mp h.retained).symm
  have h6 : 1-v^6*N^2*X≠0 := sub_ne_zero.mpr (sub_ne_zero.mp h.moving).symm
  have hSF : 1-v^4*N^2*(v^2*X)≠0 := by convert h6 using 1 <;> ring
  have hY : Y-v^4*N^2≠0 := sub_ne_zero.mpr (sub_ne_zero.mp h.remaining).symm
  have hd : denominator3 v N X Y = (Y-v^4*N^2)*(1-v^4*N^2*(v^2*X)) := by unfold denominator3; ring
  unfold literal3
  rw [hd]
  have hn : numerator3 v N X Y = v^6*N^2*(v^2*X-v^2*N^2)*(1-v^8*N^4) := by unfold numerator3; ring
  rw [hn]
  try simp only [numerator3, colorEdge, rho1, flux, constant, pole_coefficient]
  all_goals (field_simp [h.v_ne,h.N_ne,h.retained,h.moving,h.interior,h.remaining,h4,h6,hY,hSF] <;> ring)
theorem literal4_alias (v N X Y : K) (h : Regular v N X Y) :
    literal4 v N X Y = constant v N Y := by
  have h4 : 1-v^4*N^2*X≠0 := sub_ne_zero.mpr (sub_ne_zero.mp h.retained).symm
  have h6 : 1-v^6*N^2*X≠0 := sub_ne_zero.mpr (sub_ne_zero.mp h.moving).symm
  have hSF : 1-v^4*N^2*(v^2*X)≠0 := by convert h6 using 1 <;> ring
  have hY : Y-v^4*N^2≠0 := sub_ne_zero.mpr (sub_ne_zero.mp h.remaining).symm
  have hd : denominator4 v N X Y = v^4*N^2-Y := by unfold denominator4; ring
  unfold literal4
  rw [hd]
  try simp only [numerator4, colorEdge, rho1, flux, constant, pole_coefficient]
  all_goals (field_simp [h.v_ne,h.N_ne,h.retained,h.moving,h.interior,h.remaining,h4,h6,hY,hSF] <;> ring)
theorem literal5_alias (v N X Y : K) (h : Regular v N X Y) :
    literal5 v N X Y = pole_coefficient v N Y := by
  have h4 : 1-v^4*N^2*X≠0 := sub_ne_zero.mpr (sub_ne_zero.mp h.retained).symm
  have h6 : 1-v^6*N^2*X≠0 := sub_ne_zero.mpr (sub_ne_zero.mp h.moving).symm
  have hSF : 1-v^4*N^2*(v^2*X)≠0 := by convert h6 using 1 <;> ring
  have hY : Y-v^4*N^2≠0 := sub_ne_zero.mpr (sub_ne_zero.mp h.remaining).symm
  have hd : denominator5 v N X Y = v^2*N^2*(v^4*N^2-Y) := by unfold denominator5; ring
  unfold literal5
  rw [hd]
  try simp only [numerator5, colorEdge, rho1, flux, constant, pole_coefficient]
  all_goals (field_simp [h.v_ne,h.N_ne,h.retained,h.moving,h.interior,h.remaining,h4,h6,hY,hSF] <;> ring)
theorem literal6_alias (v N X Y : K) (h : Regular v N X Y) :
    literal6 v N X Y = 1/(X-1/(v^4*N^2)) := by
  have h4 : 1-v^4*N^2*X≠0 := sub_ne_zero.mpr (sub_ne_zero.mp h.retained).symm
  have h6 : 1-v^6*N^2*X≠0 := sub_ne_zero.mpr (sub_ne_zero.mp h.moving).symm
  have hSF : 1-v^4*N^2*(v^2*X)≠0 := by convert h6 using 1 <;> ring
  have hY : Y-v^4*N^2≠0 := sub_ne_zero.mpr (sub_ne_zero.mp h.remaining).symm
  have hd : denominator6 v N X Y = v^4*N^2*X-1 := by unfold denominator6; ring
  unfold literal6
  rw [hd]
  have hn : numerator6 v N X Y = v^4*N^2 := by unfold numerator6; ring
  rw [hn]
  try simp only [numerator6, colorEdge, rho1, flux, constant, pole_coefficient]
  all_goals (field_simp [h.v_ne,h.N_ne,h.retained,h.moving,h.interior,h.remaining,h4,h6,hY,hSF] <;> ring)
#print axioms literal0_alias
#print axioms literal1_alias
#print axioms literal2_alias
#print axioms literal3_alias
#print axioms literal4_alias
#print axioms literal5_alias
#print axioms literal6_alias
end
end JonesRec.Skein.K811Color2FirstAxisLiteral811
