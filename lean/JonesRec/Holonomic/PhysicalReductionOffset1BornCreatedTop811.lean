import JonesRec.Holonomic.PhysicalReductionOffset1BornUpperCoordinate0
import JonesRec.Holonomic.ThirdEndpointBinding811

/-! The retained upper created-box coefficient is an actual next-color
source endpoint entry. No endpoint matrix is evaluated before contraction
where it has a pole; this regular entry uses its original fraction. -/
namespace JonesRec.Holonomic.PhysicalReductionOffset1BornCreatedTop811
noncomputable section
variable {K : Type*} [Field K]
def xs (v N Y : K) : Fin 3 → K := ![v,N,Y]

theorem original_created_tail (v N Y : K) :
    Recon.RationalCircuit.eval (xs v N Y) PhysicalReductionOffset1BornUpperCoordinate0.node1 =
      ThirdEndpointRational811.tailFraction v (v*N) (v^2*N^2) 0 := by
  unfold PhysicalReductionOffset1BornUpperCoordinate0.node1 ThirdEndpointRational811.tailFraction
    ThirdEndpointRational811.tailNumerator ThirdEndpointRational811.tailDenominator
  simp [Recon.RationalCircuit.eval,xs,div_eq_mul_inv]
  congr 1 <;> ring

theorem original_created_endpoint (v N Y : K) :
    Recon.RationalCircuit.eval (xs v N Y) PhysicalReductionOffset1BornUpperCoordinate0.node1 =
      ThirdEndpointBinding811.originalEndpointMatrix v (v*N) (v^2*N^2) 0 0 := by
  change _ = ThirdEndpointRational811.tailFraction v (v*N) (v^2*N^2) 0
  exact original_created_tail v N Y

theorem actual_created_endpoint (v : K) [Ore.QGeneric v] (n : ℕ) (Y : K) :
    ThirdEndpointSource811.serializedEndpointMatrix v (n+1) (n+1) 0 0 =
      Recon.RationalCircuit.eval (xs v (v^n) Y) PhysicalReductionOffset1BornUpperCoordinate0.node1 := by
  rw [ThirdEndpointBinding811.original_endpoint_at]
  rw [original_created_endpoint]
  congr 2 <;> simp [pow_succ,mul_pow] <;> ring

#print axioms original_created_tail
#print axioms original_created_endpoint
#print axioms actual_created_endpoint
end
end JonesRec.Holonomic.PhysicalReductionOffset1BornCreatedTop811
