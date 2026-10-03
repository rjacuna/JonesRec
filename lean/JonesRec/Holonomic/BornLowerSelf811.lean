import JonesRec.Holonomic.LowerFirstSource811

/-! The lower self/true-child identity survives the genuine third endpoint.
Cancel a proved nonzero original tail coefficient, keeping affine15 child10.
No reconstructed recurrence, sampled zero or annihilation premise is used. -/
namespace JonesRec.Holonomic.BornLowerSelf811
open ThirdEndpointSource811 ThirdEndpointTail811 ThirdEndpointRational811
open ThirdEndpointBinding811 ThirdCoupledSource811
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]

theorem actual_endpoint_self_child (v : K) [Ore.QGeneric v] (n : ℕ) :
    source44 v n 0 n (6,3)=
      LowerFirstSource811.childCoefficient v (v^n)*source44 v n 0 n (10,3) := by
  simpa [actualLowerFamily32,originalLowerRow,originalLowerGroups,serializedSource44]
    using LowerFirstSource811.actual_lower_family_self_child v n n 3

theorem endpoint_tail_ne (v : K) [Ore.QGeneric v] (n : ℕ) :
    weightedTail v n 0 3 ≠ 0 := by
  rw [original_tail_at]
  unfold tailFraction
  apply div_ne_zero
  · rw [(tail_factors v (v^n) ((v^0)^2)).1]
    exact mul_ne_zero (neg_ne_zero.mpr Ore.QGeneric.ne_zero) (regular_at v n 0).color
  · exact tail_denominators_ne v (v^n) ((v^0)^2) (regular_at v n 0) 3

/-- All natural colors, including zero; only Field and QGeneric are needed. -/
theorem actual_born_lower_self_child (v : K) [Ore.QGeneric v] (n : ℕ) :
    born3Source v n 0 6=
      LowerFirstSource811.childCoefficient v (v^n)*born3Source v n 0 10 := by
  apply mul_left_cancel₀ (endpoint_tail_ne v n)
  calc
    weightedTail v n 0 3*born3Source v n 0 6=source44 v n 0 n (6,3) :=
      (actual_source_component v n 0 (by omega) (6,3)).symm
    _=LowerFirstSource811.childCoefficient v (v^n)*source44 v n 0 n (10,3) :=
      actual_endpoint_self_child v n
    _=weightedTail v n 0 3*
        (LowerFirstSource811.childCoefficient v (v^n)*born3Source v n 0 10) := by
      rw [actual_source_component v n 0 (by omega) (10,3)]
      ring

#print axioms actual_endpoint_self_child
#print axioms endpoint_tail_ne
#print axioms actual_born_lower_self_child
end
end JonesRec.Holonomic.BornLowerSelf811
