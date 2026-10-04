import JonesRec.Holonomic.ThirdSourceTensorUnitGuard811
namespace JonesRec.Holonomic.ThirdSourceTensorUnitNormalForm811
open ThirdSourceTensorNodeAffine811 ThirdSourceIndex811
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

theorem b0_fraction (v N Z : K) (h : Regular v N 1 Z) :
    b0 v N Z = (v^2*N^2-Z)^2 /
      (N^2*v^2*(v^2*Z-1)^2*(N^2-Z)*(v^6*N^4-1)) := by
  change indexFactor v N Z *
    ((v^2*N^2-Z)*(v^4*N^2*Z-1)/(N^2*Z*v*(v^2-1)^2)) *
    (-(v^2*N^2-Z)/(N^2*Z*v*(v^2-1)^2*(v^6*N^4-1))) = _
  unfold indexFactor
  simp only [div_mul_div_comm]
  apply (div_eq_div_iff ?_ ?_).2
  · ring
  all_goals repeat' first | apply mul_ne_zero | apply pow_ne_zero | exact h.N_ne | exact h.v_ne | exact h.x3_ne | exact h.quantum | exact h.self | exact h.interior | exact h.mixed | exact h.color3
#print axioms b0_fraction
end
end JonesRec.Holonomic.ThirdSourceTensorUnitNormalForm811
