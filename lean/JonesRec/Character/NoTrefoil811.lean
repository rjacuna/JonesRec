import JonesRec.Character.RileyRepresentation
import JonesRec.Character.RepairFacts

/-!
# The proposed standard trefoil quotient of 8_11 fails

This rules out a map taking the two displayed Schubert generators to the
specified standard trefoil meridians. It does not quantify over arbitrary
alternative generator images or assert a general knot-group nonexistence theorem.
-/

namespace JonesRec.Character.Presentations

open Riley

theorem schubert_relation (p q : ℕ) :
    wordValue (PresentedGroup.of true : SchubertGroup p q) (PresentedGroup.of false)
        (schubertWord p q) * PresentedGroup.of true =
      PresentedGroup.of false * wordValue (PresentedGroup.of true) (PresentedGroup.of false)
        (schubertWord p q) := by
  have h := PresentedGroup.one_of_mem (rels := {relator (schubertWord p q)})
    (Set.mem_singleton (relator (schubertWord p q)))
  change PresentedGroup.mk {relator (schubertWord p q)}
    (wordValue (FreeGroup.of true) (FreeGroup.of false) (schubertWord p q) * FreeGroup.of true *
      (FreeGroup.of false * wordValue (FreeGroup.of true) (FreeGroup.of false) (schubertWord p q))⁻¹) = 1 at h
  simp only [map_mul, map_inv, wordValue_map] at h
  exact eq_of_mul_inv_eq_one h

def trefoilParabolic : TrefoilGroup →* SL2 ℚ :=
  PresentedGroup.toGroup (f := sendGenerator
    (upperSL 1 * lowerSL 1 1 * upperSL 1) (upperSL 1 * lowerSL 1 1)) (by
      rintro r (rfl : r = torusRelator)
      have h : (upperSL (1 : ℚ) * lowerSL 1 1 * upperSL 1) ^ 2 =
          (upperSL 1 * lowerSL 1 1) ^ 3 := by decide +kernel
      simp [torusRelator, sendGenerator, h])

theorem trefoilParabolic_upper : trefoilParabolic meridianX = upperSL (1 : ℚ) := by
  simp [meridianX, alpha, beta, trefoilParabolic, PresentedGroup.toGroup.of, sendGenerator]
  decide +kernel

theorem trefoilParabolic_lower : trefoilParabolic meridianY = lowerSL (1 : ℚ) 1 := by
  simp [meridianY, alpha, beta, trefoilParabolic, PresentedGroup.toGroup.of, sendGenerator]
  decide +kernel

theorem k811_matrix_obstruction :
    wordMatrix (1 : ℚ) (schubertWord 27 17) * upper 1 ≠
      lower 1 1 * wordMatrix (1 : ℚ) (schubertWord 27 17) := by
  intro h
  have hzero := (schubert_relation_iff (1 : ℚ) Check.k8_11.valid).mp h
  rw [← polynomial_eval₂, Check.k8_11.polynomial_eq] at hzero
  norm_num [Check.k8_11.phi] at hzero

theorem no_standard_trefoil_map_811
    (f : SchubertGroup 27 17 →* TrefoilGroup)
    (hx : f (PresentedGroup.of true) = meridianX)
    (hy : f (PresentedGroup.of false) = meridianY) : False := by
  have h := congrArg (trefoilParabolic.comp f) (schubert_relation 27 17)
  simp only [map_mul, wordValue_map, MonoidHom.comp_apply, hx, hy,
    trefoilParabolic_upper, trefoilParabolic_lower] at h
  have hm := congrArg (fun A : SL2 ℚ => (A : Mat ℚ)) h
  simp only [Matrix.SpecialLinearGroup.coe_mul,
    signed_wordValue_matrix (1 : ℚ) _ (schubert_signed 27 17)] at hm
  exact k811_matrix_obstruction hm

end JonesRec.Character.Presentations

#print axioms JonesRec.Character.Presentations.no_standard_trefoil_map_811
