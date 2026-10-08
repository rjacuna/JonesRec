import JonesRec.Character.FieldMultiplicity

/-! The field-degree effect of powering a longitude under a peripheral
map. The exponent in a norm is a field degree, not the integer power. -/
namespace JonesRec.Character
open Module
open scoped IntermediateField

theorem power_image_field_le {K E : Type*} [Field K] [Field E] [Algebra K E]
    (x : E) (d : ℕ) : K⟮x^d⟯ ≤ K⟮x⟯ := by
  apply IntermediateField.adjoin_le_iff.mpr
  rintro y (rfl : y=x^d)
  simpa using (K⟮x⟯).pow_mem (IntermediateField.mem_adjoin_simple_self K x) (d : ℤ)

theorem power_image_degree {K E : Type*} [Field K] [Field E] [Algebra K E]
    [FiniteDimensional K E] (x : E) (d : ℕ) :
    letI := (IntermediateField.inclusion (power_image_field_le (K:=K) x d)).toRingHom.toAlgebra
    finrank K⟮x^d⟯ E = finrank K⟮x⟯ E * finrank K⟮x^d⟯ K⟮x⟯ := by
  letI := (IntermediateField.inclusion (power_image_field_le (K:=K) x d)).toRingHom.toAlgebra
  haveI : IsScalarTower K⟮x^d⟯ K⟮x⟯ E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  rw [← finrank_mul_finrank K⟮x^d⟯ K⟮x⟯ E, Nat.mul_comm]

/-- Powering the longitude can increase the generic degree; divisibility
holds independently of any chosen field basis. -/
theorem power_image_degree_dvd {K E : Type*} [Field K] [Field E] [Algebra K E]
    (x : E) (d : ℕ) : finrank K⟮x⟯ E ∣ finrank K⟮x^d⟯ E :=
  IntermediateField.finrank_dvd_of_le_left (power_image_field_le x d)

theorem zpower_image_field_le {K E : Type*} [Field K] [Field E] [Algebra K E]
    (x : E) (d : ℤ) : K⟮x^d⟯ ≤ K⟮x⟯ := by
  apply IntermediateField.adjoin_le_iff.mpr
  rintro y (rfl : y=x^d)
  exact (K⟮x⟯).pow_mem (IntermediateField.mem_adjoin_simple_self K x) d

/-- The same tower formula includes orientation-reversing longitude powers. -/
theorem zpower_image_degree {K E : Type*} [Field K] [Field E] [Algebra K E]
    [FiniteDimensional K E] (x : E) (d : ℤ) :
    letI := (IntermediateField.inclusion (zpower_image_field_le (K:=K) x d)).toRingHom.toAlgebra
    finrank K⟮x^d⟯ E = finrank K⟮x⟯ E * finrank K⟮x^d⟯ K⟮x⟯ := by
  letI := (IntermediateField.inclusion (zpower_image_field_le (K:=K) x d)).toRingHom.toAlgebra
  haveI : IsScalarTower K⟮x^d⟯ K⟮x⟯ E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  rw [← finrank_mul_finrank K⟮x^d⟯ K⟮x⟯ E, Nat.mul_comm]

end JonesRec.Character
#print axioms JonesRec.Character.power_image_degree
#print axioms JonesRec.Character.power_image_degree_dvd
#print axioms JonesRec.Character.zpower_image_degree
