import JonesRec.Skein.BraidLoopConjugacy
import JonesRec.TL.BraidRep

/-! The actual cabled TL crossings are invertible linear maps and satisfy
Reidemeister III. This binds the functional-calculus conjugacy machinery to
genuine colored tangles, not candidate braid matrices. -/
namespace JonesRec.Skein
open JonesRec.TLC Polynomial
universe u
variable {K : Type*} [Field K]

theorem cross_pos_neg_inv (T : TLCat.{u} K) (A : K) (hA : A ≠ 0)
    (hδ : TLCat.HδB T A) (n : ℕ) (l : ℤ) (hl : 0 < l) :
    T.cross A n l * T.cross A n (-l) = 1 := by
  have hn : ¬ (0 < -l) := by omega
  simp only [TLCat.cross, hl, hn, if_true, if_false, Int.natAbs_neg]
  simpa only [inv_inv] using T.Xab_inv (inv_ne_zero hA) hδ.inv
    (n + n + n) (if l.natAbs = 2 then n else 0) n n (by split_ifs <;> omega)

noncomputable def blockCrossEquiv (T : TLCat.{u} K) (A : K) (hA : A ≠ 0)
    (hδ : TLCat.HδB T A) (n r : ℕ) (l : ℤ) (hl : 0 < l) :
    T.Hom r (n + n + n) ≃ₗ[K] T.Hom r (n + n + n) where
  toFun x := T.comp (T.cross A n l) x
  invFun x := T.comp (T.cross A n (-l)) x
  left_inv x := by
    change T.comp (T.cross A n (-l)) (T.comp (T.cross A n l) x) = x
    rw [← T.comp_assoc, ← T.mul_def, T.cross_inv A hA hδ n l hl, T.one_def, T.id_comp]
  right_inv x := by
    change T.comp (T.cross A n l) (T.comp (T.cross A n (-l)) x) = x
    rw [← T.comp_assoc, ← T.mul_def, cross_pos_neg_inv T A hA hδ n l hl,
      T.one_def, T.id_comp]
  map_add' x y := T.comp_add_right _ x y
  map_smul' c x := T.comp_smul_right c _ x

/-- The genuine two cabled crossings satisfy braid Reidemeister III on every
relative tangle input. The existing block Yang–Baxter theorem supplies it. -/
theorem blockCrossEquiv_braid (T : TLCat.{u} K) (A : K) (hA : A ≠ 0)
    (hδ : TLCat.HδB T A) (n r : ℕ) (x : T.Hom r (n + n + n)) :
    blockCrossEquiv T A hA hδ n r 1 (by decide)
      (blockCrossEquiv T A hA hδ n r 2 (by decide)
        (blockCrossEquiv T A hA hδ n r 1 (by decide) x)) =
    blockCrossEquiv T A hA hδ n r 2 (by decide)
      (blockCrossEquiv T A hA hδ n r 1 (by decide)
        (blockCrossEquiv T A hA hδ n r 2 (by decide) x)) := by
  change T.comp (T.cross A n 1) (T.comp (T.cross A n 2) (T.comp (T.cross A n 1) x)) =
    T.comp (T.cross A n 2) (T.comp (T.cross A n 1) (T.comp (T.cross A n 2) x))
  have h := T.Xab_YB hA hδ (n + n + n) 0 n n n (by omega)
  have he := congrArg (fun z => T.comp z x) h.symm
  simpa only [TLCat.cross, show (0 : ℤ) < 1 by decide,
    show (0 : ℤ) < 2 by decide, if_true,
    show Int.natAbs (1) ≠ 2 by decide, if_false,
    show Int.natAbs (2) = 2 by decide, Nat.zero_add, T.mul_def, T.comp_assoc] using he

/-- Every common polynomial of the actual two colored crossings satisfies
this genuine inverse-side loop conjugacy. -/
theorem actual_crossing_polynomial_conjugacy (T : TLCat.{u} K)
    (A : K) (hA : A ≠ 0) (hδ : TLCat.HδB T A) (n r : ℕ) (p : K[X]) :
    let e₁ := blockCrossEquiv T A hA hδ n r 1 (by decide)
    let e₂ := blockCrossEquiv T A hA hδ n r 2 (by decide)
    (e₁.conjAlgEquiv K) (Polynomial.aeval e₂.toLinearMap p) =
      (e₂.symm.conjAlgEquiv K) (Polynomial.aeval e₁.toLinearMap p) := by
  apply braid_polynomial_conjugacy
  exact blockCrossEquiv_braid T A hA hδ n r

#print axioms blockCrossEquiv_braid
#print axioms actual_crossing_polynomial_conjugacy
end JonesRec.Skein
