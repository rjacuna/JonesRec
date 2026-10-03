import JonesRec.Holonomic.PhysicalReductionOffset1BornInteriorCoordinate0
import JonesRec.Holonomic.BornPhysicalLiteral811
import JonesRec.Holonomic.ThirdEndpointBinding811

/-! Exact original created-box input. The endpoint coefficient and original
born color coefficient are multiplied on their original regular domain. -/
namespace JonesRec.Holonomic.PhysicalReductionOffset1BornCreatedBox811
noncomputable section
variable {K : Type*} [Field K]
def xs (v N Y : K) : Fin 3 → K := ![v,N,Y]
def normalizedOldBox (v N Y : K) : K :=
  (v^2-1)*(v^2*N^2-1)*(Y-v^2*N^2)/(v^5*N^4*(v^4*N^2-1)*(v^6*N^4-1)*(v^4*N^2*Y-1))

theorem literal_old_box_binding (v N Y : K) :
    Recon.RationalCircuit.eval (xs v N Y) PhysicalReductionOffset1BornInteriorCoordinate0.node13 =
      normalizedOldBox v N Y := by
  simp [PhysicalReductionOffset1BornInteriorCoordinate0.node13,Recon.RationalCircuit.eval,xs,
    normalizedOldBox,div_eq_mul_inv]
  congr 1
  · ring
  · apply inv_injective
    simp only [mul_inv_rev,inv_inv,inv_pow]
    ring

theorem actual_created_box_product (v N Y : K)
    (hv : v ≠ 0) (hN : N ≠ 0) (hColor2 : v^4*N^2-1 ≠ 0)
    (hColor3 : v^6*N^4-1 ≠ 0) (hNextPlus : v^4*N^2+1 ≠ 0)
    (hNextColor : v^10*N^4-1 ≠ 0) (hMixed : v^4*N^2*Y-1 ≠ 0)
    (hMoving : v^4*N^2-Y ≠ 0) :
    Recon.RationalCircuit.eval (xs v N Y) PhysicalReductionOffset1BornInteriorCoordinate0.node13 =
      ThirdEndpointRational811.tailFraction v (v*N) Y 0 * BornPhysicalLiteral811.original0 v N Y := by
  rw [literal_old_box_binding]
  unfold ThirdEndpointRational811.tailFraction BornPhysicalLiteral811.original0
  rw [(ThirdEndpointRational811.tail_factors v (v*N) Y).1,
    (ThirdEndpointRational811.tail_factors v (v*N) Y).2,
    BornPhysicalLiteral811.numerator0_factor,BornPhysicalLiteral811.denominator0_factor]
  simp only [Matrix.cons_val_zero,mul_pow]
  unfold normalizedOldBox
  field_simp [hv,hN,hColor2,hColor3,hNextPlus,hNextColor,hMixed,hMoving] <;> ring

#print axioms literal_old_box_binding
#print axioms actual_created_box_product
end
end JonesRec.Holonomic.PhysicalReductionOffset1BornCreatedBox811
