import JonesRec.TL.KLJonesModels

/-!
# In the matching model the augmentation is the identity coefficient

`CutOpen.lean` reduces the closure of `f_n * x`, for `x` in the Temperley–Lieb subalgebra `JW.A n`, to `c * Δ_n`
where `c` is the augmentation of `x`: the scalar with `x - c • 1` in the ideal `JW.I n` spanned by the nonempty
words in the `e_i` (it exists by `JW.A_decomp`).  This file makes `c` explicit in the matching model
`matchCat δ`, whose `n`-strand endomorphisms are finitely supported `K`-combinations of noncrossing diagrams
(`NCDiag n n →₀ K`): `c` is the coefficient of the identity diagram, `idCoeff δ x` (`sub_idCoeff_mem_I`).  This is
what makes the augmentation computable from the diagram expansion, and so what lets the base change to `ℤ[A^±]`
(`BaseChange.lean`) produce an integral Laurent polynomial.

* `idCoeff δ x` is evaluation of the `Finsupp` at the identity diagram; it is additive and `K`-linear
  (`idCoeff_add`, `idCoeff_smul`, `idCoeff_sub`, `idCoeff_zero`) and `idCoeff_one` is `1`.
* **No identity term in `e * y`.**  In `matchCat` the generator `e_{l+1}` is a cup–cap composite.  In every
  composite with a cup on top the two top points `l`, `l + 1` of the cup are connected (`comp_cupP_rel`), and in
  the identity diagram they are not (`idP_not_rel`).  So every diagram in the expansion of `e_{l+1} * y` differs from
  the identity, and `idCoeff δ (e_{l+1} * y) = 0` (`idCoeff_e_mul`).
* **No identity term in the ideal.**  A nonempty word starts with some `e_i`, so `idCoeff` vanishes on `JW.I n`
  (`idCoeff_I`).  Applying `idCoeff` to `x - c • 1 ∈ JW.I n` gives `c = idCoeff δ x` (`sub_idCoeff_mem_I`).

Mathlib supplies `Finsupp` (`Finsupp.induction_linear`, `Finsupp.single_eq_of_ne`) and `Submodule.span_induction`;
the matching model (`matchCat`, `compD_single`, `cupD_of_le`, `capD_of_le`) and `JW.A_decomp` are the project's own.
Headline: `sub_idCoeff_mem_I`; also `idCoeff`, `idCoeff_I`.
-/

namespace JonesRec.Recon
open JonesRec.TLC JonesRec.TLC.TLCat JonesRec.TLC.Match

section Aug
variable {K : Type*} [Field K] (δ : K)

theorem one_eq_single (n : ℕ) : (1 : (matchCat δ).End n) = Finsupp.single (did admissible_nc n) 1 := rfl

/-- A cup on top relates its two top points in every composite. -/
theorem comp_cupP_rel {n m : ℕ} (l : ℕ) (hl : l ≤ m) (q : Part (Fin n) (Fin m)) :
    comp (cupP m l) q (Sum.inr ⟨l, by omega⟩) (Sum.inr ⟨l + 1, by omega⟩) := by
  show glue _ _ (Sum.inr (Sum.inr _)) (Sum.inr (Sum.inr _))
  refine step_x (x := cupP m l) (u := Sum.inr ⟨l, by omega⟩) (w := Sum.inr ⟨l + 1, by omega⟩) ?_
  show cupL m l _ = cupL m l _
  simp [cupL]

theorem idP_not_rel (m l : ℕ) (hl : l + 1 < m) :
    ¬ idP m (Sum.inr ⟨l, by omega⟩) (Sum.inr ⟨l + 1, hl⟩) := by
  show ¬ idL m _ = idL m _
  simp [idL]

/-- The identity coefficient of an `n`-strand element. -/
noncomputable def idCoeff {n : ℕ} (x : (matchCat δ).End n) : K := (_root_.id x : NCDiag n n →₀ K) (did admissible_nc n)

theorem idCoeff_add {n : ℕ} (x y : (matchCat δ).End n) : idCoeff δ (x + y) = idCoeff δ x + idCoeff δ y := rfl
theorem idCoeff_smul {n : ℕ} (c : K) (x : (matchCat δ).End n) : idCoeff δ (c • x) = c * idCoeff δ x := rfl
theorem idCoeff_sub {n : ℕ} (x y : (matchCat δ).End n) : idCoeff δ (x - y) = idCoeff δ x - idCoeff δ y := rfl
theorem idCoeff_zero (n : ℕ) : idCoeff δ (0 : (matchCat δ).End n) = 0 := rfl
theorem idCoeff_one (n : ℕ) : idCoeff δ (1 : (matchCat δ).End n) = 1 := by
  simp [idCoeff, one_eq_single]

/-- A left multiple of a cap–cup has no identity coefficient. -/
theorem idCoeff_e_mul (m l : ℕ) (hl : l ≤ m) (y : (matchCat δ).End (m + 2)) :
    idCoeff δ ((matchCat δ).e (m + 2) (l + 1) * y) = 0 := by
  have he : (matchCat δ).e (m + 2) (l + 1) = compD admissible_nc δ (cupD admissible_nc m l)
      (capD admissible_nc m l) := (matchCat δ).e_eq m l hl
  rw [mul_def, he]
  show idCoeff δ (compD admissible_nc δ (compD admissible_nc δ (cupD admissible_nc m l)
    (capD admissible_nc m l)) y) = 0
  rw [cupD_of_le admissible_nc m l hl, capD_of_le admissible_nc m l hl, compD_single]
  set D : NCDiag (m + 2) (m + 2) := dcomp admissible_nc ⟨cupP m l, admissible_nc.cup m l hl⟩
    ⟨capP m l, admissible_nc.cap m l hl⟩
  have hD : ∀ d : NCDiag (m + 2) (m + 2), dcomp admissible_nc D d ≠ did admissible_nc (m + 2) := by
    intro d h
    have h1 := congrArg Subtype.val h
    simp only [D, dcomp, did, comp_assoc'] at h1
    have h2 := comp_cupP_rel l hl (comp (capP m l) d.1)
    rw [h1] at h2
    exact idP_not_rel (m + 2) l (by omega) h2
  induction y using Finsupp.induction_linear with
  | zero => simp only [map_zero]; rfl
  | add y y' hy hy' =>
    rw [map_add]; unfold idCoeff at hy hy' ⊢; simp only [_root_.id] at hy hy' ⊢
    rw [Finsupp.add_apply, hy, hy', add_zero]
  | single d b =>
    rw [compD_single]
    exact Finsupp.single_eq_of_ne (hD d).symm

/-- The ideal has no identity coefficient. -/
theorem idCoeff_I (n : ℕ) {y : (matchCat δ).End n} (hy : y ∈ JW.I ((matchCat δ).tl n) n) :
    idCoeff δ y = 0 := by
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, hne, hl, rfl⟩ := hx
    obtain ⟨i, t, rfl⟩ := List.exists_cons_of_ne_nil hne
    have hi := hl i List.mem_cons_self
    rw [JW.word_cons, tl_e]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    obtain ⟨l', rfl⟩ : ∃ l', i = l' + 1 := ⟨i - 1, by omega⟩
    exact idCoeff_e_mul δ m l' (by omega) _
  | zero => rfl
  | add x y _ _ hx hy => rw [idCoeff_add, hx, hy, add_zero]
  | smul a x _ hx => rw [idCoeff_smul, hx, mul_zero]

/-- **The augmentation is the identity coefficient.** -/
theorem sub_idCoeff_mem_I (n : ℕ) {x : (matchCat δ).End n} (hx : x ∈ JW.A ((matchCat δ).tl n) n) :
    x - idCoeff δ x • 1 ∈ JW.I ((matchCat δ).tl n) n := by
  obtain ⟨c, hc⟩ := JW.A_decomp _ hx
  have h := idCoeff_I δ n hc
  rw [idCoeff_sub, idCoeff_smul, idCoeff_one, mul_one, sub_eq_zero] at h
  rwa [h]

end Aug

end JonesRec.Recon

#print axioms JonesRec.Recon.idCoeff_one
#print axioms JonesRec.Recon.idCoeff_e_mul
#print axioms JonesRec.Recon.idCoeff_I
#print axioms JonesRec.Recon.sub_idCoeff_mem_I
