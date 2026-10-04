import JonesRec.Holonomic.PhysicalFirstLiteral811
import JonesRec.Skein.K811PhysicalSecondLocal08Data811
import JonesRec.Skein.K811PhysicalSecondLocal12Data811
import JonesRec.Skein.K811PhysicalSecondLocal40Data811
namespace JonesRec.Skein.K811PhysicalFirstCompactAliases
open Holonomic.PhysicalFirstLiteral811 Holonomic.PhysicalColorCompact811 Holonomic.FirstAxisColorOne811 Holonomic.ChannelState811Rational
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
noncomputable section
variable {K : Type*} [Field K] [Algebra ℚ K]
structure FirstRegular (v N Y Z : K) : Prop where
  v_ne : v ≠ 0
  N_ne : N ≠ 0
  color : v^4*N^2-1 ≠ 0
  odd : v^6*N^4-1 ≠ 0
  Y_ne : v^4*N^2*Y-1 ≠ 0
  Z_ne : v^4*N^2*Z-1 ≠ 0
def compact0 (v N Y Z : K) : K := K811PhysicalSecondLocal08Data811.originalNode2 v N Y Z
theorem compact0_source (v N Y Z : K) (h : FirstRegular v N Y Z) : compact0 v N Y Z = remainingColor v N Y Z*c0 v N := by
  have hD : K811PhysicalSecondLocal08Data811.p3 v N Y Z = v^6*N^6*(v^4*N^2-1)*(v^4*N^2*Y-1)*(v^4*N^2*Z-1) := by
    simp only [K811PhysicalSecondLocal08Data811.p2,K811PhysicalSecondLocal08Data811.p3] <;> ring
  unfold compact0 K811PhysicalSecondLocal08Data811.originalNode2
  rw [hD]
  simp only [K811PhysicalSecondLocal08Data811.p2,K811PhysicalSecondLocal08Data811.p3,remainingColor,commonChild,c0,c1,pole,colorEdge,zpow_neg,zpow_ofNat]
  field_simp [h.v_ne,h.N_ne,h.color,h.odd,h.Y_ne,h.Z_ne] <;> ring
#print axioms compact0_source
def compact1 (v N Y Z : K) : K := K811PhysicalSecondLocal12Data811.originalNode2 v N Y Z
theorem compact1_source (v N Y Z : K) (h : FirstRegular v N Y Z) : compact1 v N Y Z = remainingColor v N Y Z*c1 v N := by
  have hD : K811PhysicalSecondLocal12Data811.p3 v N Y Z = v^10*N^8*(v^4*N^2-1)*(v^4*N^2*Y-1)*(v^4*N^2*Z-1) := by
    simp only [K811PhysicalSecondLocal12Data811.p2,K811PhysicalSecondLocal12Data811.p3] <;> ring
  unfold compact1 K811PhysicalSecondLocal12Data811.originalNode2
  rw [hD]
  simp only [K811PhysicalSecondLocal12Data811.p2,K811PhysicalSecondLocal12Data811.p3,remainingColor,commonChild,c0,c1,pole,colorEdge,zpow_neg,zpow_ofNat]
  field_simp [h.v_ne,h.N_ne,h.color,h.odd,h.Y_ne,h.Z_ne] <;> ring
#print axioms compact1_source
def compact2 (v N Y Z : K) : K := K811PhysicalSecondLocal40Data811.originalNode2 v N Y Z
theorem compact2_source (v N Y Z : K) (h : FirstRegular v N Y Z) : compact2 v N Y Z = commonChild v N Y Z := by
  have hD : K811PhysicalSecondLocal40Data811.p3 v N Y Z = v*N^2*(v^4*N^2-1)*(v^6*N^4-1)*(v^4*N^2*Y-1)*(v^4*N^2*Z-1) := by
    simp only [K811PhysicalSecondLocal40Data811.p2,K811PhysicalSecondLocal40Data811.p3] <;> ring
  unfold compact2 K811PhysicalSecondLocal40Data811.originalNode2
  rw [hD]
  simp only [K811PhysicalSecondLocal40Data811.p2,K811PhysicalSecondLocal40Data811.p3,remainingColor,commonChild,c0,c1,pole,colorEdge,zpow_neg,zpow_ofNat]
  field_simp [h.v_ne,h.N_ne,h.color,h.odd,h.Y_ne,h.Z_ne] <;> ring
#print axioms compact2_source
theorem first_regular_at (v : K) [Ore.QGeneric v] (n k2 k3 : ℕ) : FirstRegular v (v^n) ((v^k2)^2) ((v^k3)^2) := by
  have hv : v ≠ 0 := Ore.QGeneric.ne_zero
  refine ⟨hv,pow_ne_zero _ hv,?_,?_,?_,?_⟩
  · rw [← pow_mul,← pow_add]
    exact sub_ne_zero.mpr (Ore.QGeneric.pow_ne_one _ (by omega))
  · rw [← pow_mul,← pow_add]
    exact sub_ne_zero.mpr (Ore.QGeneric.pow_ne_one _ (by omega))
  · exact (Holonomic.ThirdEndpointSource811.original_shape_denominators v n k2).1
  · exact (Holonomic.ThirdEndpointSource811.original_shape_denominators v n k3).1
#print axioms first_regular_at
end
end JonesRec.Skein.K811PhysicalFirstCompactAliases
