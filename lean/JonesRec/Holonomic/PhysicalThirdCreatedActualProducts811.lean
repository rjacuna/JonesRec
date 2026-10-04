import JonesRec.Holonomic.PhysicalThirdCreatedLiteralGuards811
import JonesRec.Holonomic.PhysicalThirdCreated811

namespace JonesRec.Holonomic.PhysicalThirdCreatedActualProducts811
open PhysicalThirdCreatedLiteralProducts811 PhysicalThirdCreatedLiteralGuards811
open PhysicalThirdCreated811
variable {K : Type*} [Field K]

theorem endpoint_alias (v N Y : K) :
    numerator100 v N Y / denominator100 v N Y =
      ThirdEndpointRational811.tailFraction v (v*N) Y 0 := by
  unfold numerator100 denominator100 ThirdEndpointRational811.tailFraction
    ThirdEndpointRational811.tailNumerator ThirdEndpointRational811.tailDenominator
  simp only [Matrix.cons_val_zero]
  congr 1 <;> ring

theorem bare1_alias (v N Y : K) :
    numerator102 v N Y / denominator102 v N Y = BornPhysicalLiteral811.original1 v N Y := by
  unfold numerator102 denominator102 BornPhysicalLiteral811.original1
    BornPhysicalLiteral811.numerator1 BornPhysicalLiteral811.denominator1
  congr 1 <;> ring

theorem bare2_alias (v N Y : K) :
    numerator103 v N Y / denominator103 v N Y = BornPhysicalLiteral811.original2 v N Y := by
  unfold numerator103 denominator103 BornPhysicalLiteral811.original2
    BornPhysicalLiteral811.numerator2 BornPhysicalLiteral811.denominator2
  congr 1 <;> ring

theorem actual_class1 [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v)
    (n k : ℕ) (hk : k≤n) :
    numerator3 v (v^n) (v^(2*k)) / denominator3 v (v^n) (v^(2*k)) =
      oldColorRow v n k 1 := by
  have h := actual_denominators v hv n k hk
  rw [product3 _ _ _ h.1 h.2.1 h.2.2.1, endpoint_alias, bare1_alias]
  simp only [oldColorRow, BornPhysicalLiteral811.originalRow]
  congr 2 <;> simp [pow_succ, pow_mul, Nat.mul_comm, mul_comm]

theorem actual_class2 [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v)
    (n k : ℕ) (hk : k≤n) :
    numerator105 v (v^n) (v^(2*k)) / denominator105 v (v^n) (v^(2*k)) =
      oldColorRow v n k 10 := by
  have h := actual_denominators v hv n k hk
  rw [product105 _ _ _ h.2.2.2.2 h.2.1 h.2.2.2.1, endpoint_alias, bare2_alias]
  simp only [oldColorRow, BornPhysicalLiteral811.originalRow]
  congr 2 <;> simp [pow_succ, pow_mul, Nat.mul_comm, mul_comm]

#print axioms endpoint_alias
#print axioms bare1_alias
#print axioms bare2_alias
#print axioms actual_class1
#print axioms actual_class2
end JonesRec.Holonomic.PhysicalThirdCreatedActualProducts811
