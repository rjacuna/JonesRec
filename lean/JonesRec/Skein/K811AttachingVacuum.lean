import JonesRec.Skein.BoundaryGenerators
import JonesRec.Skein.K811BoundaryWord

/-! The actual eight-letter plat vacuum and its transported cup-loop relation.
This is a knot-specific all-color TL tangle identity. Its identification with
Le's named attaching curve on the punctured sphere is not assumed. -/
namespace JonesRec.Skein.K811AttachingVacuum
open JonesRec.TLC
open K811BoundaryWord
universe u
variable {K : Type*} [Field K]

theorem inverse_cable (T : TLCat.{u} K) (A : K) (hA : A ≠ 0)
    (hδ : TLCat.HδB T A) (n : ℕ) :
    T.cable A n inverseWord * T.cable A n word = 1 := by
  have h2 := T.cross_inv A hA hδ n 2 (by decide)
  have h1 : T.cross A n 1 * T.cross A n (-1) = 1 := by
    simpa only [TLCat.cross, show ¬ (0 : ℤ) < -1 by decide,
      show (0 : ℤ) < 1 by decide, if_true, if_false,
      show Int.natAbs (-1) ≠ 2 by decide,
      show Int.natAbs (1) ≠ 2 by decide, inv_inv] using
      T.Xab_inv (inv_ne_zero hA) hδ.inv (n + n + n) 0 n n (by omega)
  have hc2 (z : T.End (n + n + n)) :
      T.cross A n (-2) * (T.cross A n 2 * z) = z := by
    rw [← mul_assoc, h2, one_mul]
  have hc1 (z : T.End (n + n + n)) :
      T.cross A n 1 * (T.cross A n (-1) * z) = z := by
    rw [← mul_assoc, h1, one_mul]
  simp only [inverseWord, word, List.reverse_cons, List.reverse_nil,
    List.map_append, List.map_cons, List.map_nil, List.append_nil,
    List.nil_append, List.cons_append, TLCat.cable]
  norm_num only [neg_neg]
  simp only [mul_assoc, hc1, hc2, h1, h2, mul_one, one_mul]

noncomputable def lowerVacuum (T : TLCat.{u} K) (A : K) (n : ℕ) :
    T.Hom n (n + n + n) := T.comp (T.cable A n word) (T.vY n n n 0)

noncomputable def lowerCupLoop (T : TLCat.{u} K) (A : K) (n : ℕ) :
    T.End (n + n + n) :=
  T.comp (T.cable A n word)
    (T.comp (firstPairLoop T A n) (T.cable A n inverseWord))

/-- Actual transported cup-loop relation for the stored 8_11 plat, at every
color. The knot-specific word is evaluated as a genuine cabled TL braid. -/
theorem lowerCupLoop_vacuum (T : TLCat.{u} K) (D : TLCat.Dagger T)
    (A : K) (hA : A ≠ 0) (h4 : A ^ (2 : ℤ) - A ^ (-2 : ℤ) ≠ 0)
    (hδ : TLCat.HδB T A) (hδ0 : T.δ ≠ 0) (n : ℕ)
    (hΔ : ∀ k ≤ 1, JW.Δ T.δ k ≠ 0)
    (hq : ∀ i, 1 ≤ i → i ≤ 2 → Engine.qint A i ≠ 0) :
    T.comp (lowerCupLoop T A n) (lowerVacuum T A n) =
      T.δ • lowerVacuum T A n := by
  have hi : T.comp (T.cable A n inverseWord) (T.cable A n word) = T.id _ := by
    simpa only [T.mul_def, T.one_def] using inverse_cable T A hA hδ n
  unfold lowerCupLoop lowerVacuum
  simp only [T.comp_assoc]
  rw [← T.comp_assoc (T.cable A n inverseWord), hi, T.id_comp,
    firstPairLoop_vY T D A hA h4 hδ hδ0 n n 0 hΔ hq,
    T.comp_smul_right]
  exact congrArg (fun x : K => x • T.comp (T.cable A n word) (T.vY n n n 0)) hδ.symm

#print axioms inverse_cable
#print axioms lowerCupLoop_vacuum
end JonesRec.Skein.K811AttachingVacuum
