import JonesRec.Recon.Plat.Merge
import JonesRec.Recon.MStrand.Integrality
import JonesRec.Recon.Specialise

/-!
# Integrality of the Kauffman–Lins coloured Jones value of a plat knot

`Recon/MStrand/Integrality.lean` proves that the Kauffman–Lins value `klJonesM` of the Markov closure of a knot word
on `k + 1` strands is one integral Laurent polynomial `jonesPolyM k w n ∈ ℤ[A, A⁻¹]`, evaluated.  This file proves
the same for the Kauffman–Lins value `klJonesP` of a plat knot on `2b` strands (`IsPlatKnot P`), for any non-crossing
cup and cap pairings, about the definition itself (no engine), in the matching model `matchCat δ`,
`δ = −(A² + A⁻²)`.

* **The mirror.**  `Recon/Plat/Word.lean` writes the plat bracket as the closure of one word `platWord P` in cabled
  crossings (`Letter.X`) and cabled cup–caps (`Letter.E`) on the `2b` cables, `cableW`.  Over a commutative ring `R`
  the cup–cap is mirrored by nested cups over nested caps (`cupsGR`, `capsGR`, `EcabR`), cast to the cables of
  `NS n k` strands by the mirror `conjHR` of `conjH` (`EcabMR`); a letter is `crossRM` or `EcabMR` (`letterRM`),
  and `cableWR d u n k w` is the word, first letter first, the same recursions as `cableW`.
* **Transport** (`bc_cableWR`).  A ring homomorphism `φ : R →+* K` with `φ d = δ` carries `cableWR d u n k w` onto
  `cableW (φ u) n k w` in `matchCat δ`: `bc_cupsGR`, `bc_capsGR`, `bc_EcabR`, `bc_conjHR` for the cup–caps,
  `bc_crossRM` of `MStrand/BaseChange.lean` for the crossings.
* **The polynomial.**  `jonesPolyP P n = frameZP n P · (cutRM δZ n P.k (cableWR δZ unitT n P.k (platWord P)))(id)`:
  the framing `μ_n^{−wr}` with the plat writhe `wr = platWrithe P` (`frameZP`), times the identity coefficient of
  the plat word with all but the first cable closed, computed over `ℤ[A, A⁻¹]`.
* **Integrality** (`klJonesP_eq_eval`).  For a plat knot, at every `A ≠ 0` of every field with `[j] ≠ 0` for
  `1 ≤ j ≤ n + 2`, `klJonesP A n P` in `matchCat δ` is the evaluation of `jonesPolyP P n` at `A`.  The genericity is
  what the definition divides by, as for `klJonesM_eq_eval`.  Proof: merge and cut (`tr_PoutP_cable` of
  `Recon/Plat/Merge.lean`, with the augmentation `idCoeff`), then base change (`bc_cableWR`, `bc_cutRM`,
  `idCoeff_bc`) and `eval_frameZP`.
* **Markov closures** (`jonesPolyP_ofBraid`).  For a knot word on `k + 1` strands, the plat polynomial of its nested
  plat `Plat.ofBraid (k + 1) w` is `jonesPolyM k w n`.  The two are different computations (`2k + 2` cables against
  `k + 1`); they are equal because their evaluations at the variable `X` of `RatFunc ℚ` are the Kauffman–Lins values
  `klJonesP X n (ofBraid (k + 1) w) = klJonesM X n k w` (`klJonesP_ofBraid`, where every `[j]` is nonzero,
  `qint_X_ne`), and evaluation at `X` is injective on `ℤ[A, A⁻¹]` (`eval₂_X_injective`: clear the denominator with
  `exists_T_pow`, then `ℤ[X] → ℚ[X] → ℚ(X)` is injective).

Mathlib supplies `LaurentPolynomial` (`eval₂`, `eval₂_toLaurent`, `exists_T_pow`), `Polynomial.map_injective` and
`RatFunc.algebraMap_injective`; the matching model, the mirror (`compR`, `cupR`, `capR`, `oneR`, `crossRM`,
`cutRM`), its base change and the augmentation are the project's own.  Headlines: `klJonesP_eq_eval`,
`jonesPolyP_ofBraid`; also `cableWR`, `bc_cableWR`, `frameZP`, `jonesPolyP`, `eval₂_X_injective`.
-/

namespace JonesRec.Recon
open JonesRec.TLC JonesRec.TLC.TLCat JonesRec.TLC.Match LaurentPolynomial JonesRec.Engine.Plat

/-! ### The mirror of the plat word over a commutative ring -/
section Mirror
variable {R : Type*} [CommRing R] (d : R)

/-- The identity cast along an equality of strand counts, over `R`, mirroring `TLCat.eqH`. -/
noncomputable def eqHR {a b : ℕ} (h : a = b) : NCDiag a b →₀ R := h ▸ oneR a

/-- Conjugation by the cast, over `R`, mirroring `TLCat.conjH`. -/
noncomputable def conjHR {a b : ℕ} (h : a = b) (X : NCDiag a a →₀ R) : NCDiag b b →₀ R :=
  compR d (eqHR h) (compR d X (eqHR h.symm))

/-- `m` nested cups at position `q` on `C` strands, over `R`, mirroring `TLCat.cupsG`. -/
noncomputable def cupsGR (C q : ℕ) : (m : ℕ) → (NCDiag C (C + 2 * m) →₀ R)
  | 0 => oneR C
  | m + 1 => compR d (cupR (C + 2 * m) (q + m)) (cupsGR C q m)

/-- `m` nested caps at position `q`, over `R`, mirroring `TLCat.capsG`. -/
noncomputable def capsGR (C q : ℕ) : (m : ℕ) → (NCDiag (C + 2 * m) C →₀ R)
  | 0 => oneR C
  | m + 1 => compR d (capsGR C q m) (capR (C + 2 * m) (q + m))

/-- The `n`-cabled cup–cap on `C + 2n` strands, over `R`, mirroring `TLCat.Ecab`. -/
noncomputable def EcabR (C q n : ℕ) : NCDiag (C + 2 * n) (C + 2 * n) →₀ R :=
  compR d (cupsGR d C q n) (capsGR d C q n)

/-- The cabled cup–cap joining cables `j, j + 1` of `k + 1` cables, over `R`, mirroring `TLCat.EcabM`. -/
noncomputable def EcabMR (n : ℕ) : (k : ℕ) → ℕ → (NCDiag (NS n k) (NS n k) →₀ R)
  | 0, _ => oneR _
  | k + 1, j => conjHR d (NS_succ_eq n k) (EcabR d (n * k) (n * (j - 1)) n)

/-- A letter on `k + 1` cables, over `R`, mirroring `TLCat.letterM`. -/
noncomputable def letterRM (u : Rˣ) (n k : ℕ) : Letter → (NCDiag (NS n k) (NS n k) →₀ R)
  | .X l => crossRM d u n k l
  | .E j => EcabMR d n k j

/-- **The cabled braid–Temperley–Lieb word** on `k + 1` cables over `R`, first letter first, mirroring
`TLCat.cableW`. -/
noncomputable def cableWR (u : Rˣ) (n k : ℕ) : List Letter → (NCDiag (NS n k) (NS n k) →₀ R)
  | [] => oneR _
  | a :: w => compR d (cableWR u n k w) (letterRM d u n k a)

end Mirror

/-! ### Transport to the matching model -/
section BC
variable {R : Type*} [CommRing R] {K : Type*} [Field K] (φ : R →+* K) (d : R) (δ : K) (hd : φ d = δ)
include hd

omit hd in
theorem bc_eqHR {a b : ℕ} (h : a = b) : bc φ (eqHR h : NCDiag a b →₀ R) = (matchCat δ).eqH h := by
  subst h; exact bc_oneR φ δ a

theorem bc_conjHR {a b : ℕ} (h : a = b) (X : NCDiag a a →₀ R) :
    bc φ (conjHR d h X) = (matchCat δ).conjH h (bc φ X) := by
  unfold conjHR conjH
  rw [bc_compR' φ d δ hd, bc_compR' φ d δ hd, bc_eqHR, bc_eqHR]

theorem bc_cupsGR (C q : ℕ) : ∀ m, bc φ (cupsGR d C q m) = (matchCat δ).cupsG C q m
  | 0 => bc_oneR φ δ C
  | m + 1 => by rw [cupsGR, bc_compR' φ d δ hd, bc_cupR, bc_cupsGR C q m]; rfl

theorem bc_capsGR (C q : ℕ) : ∀ m, bc φ (capsGR d C q m) = (matchCat δ).capsG C q m
  | 0 => bc_oneR φ δ C
  | m + 1 => by rw [capsGR, bc_compR' φ d δ hd, bc_capR, bc_capsGR C q m]; rfl

theorem bc_EcabR (C q n : ℕ) : bc φ (EcabR d C q n) = (matchCat δ).Ecab C q n := by
  rw [EcabR, bc_compR' φ d δ hd, bc_cupsGR φ d δ hd, bc_capsGR φ d δ hd]; rfl

theorem bc_EcabMR (n : ℕ) : ∀ k j, bc φ (EcabMR d n k j) = (matchCat δ).EcabM n k j
  | 0, _ => bc_oneR φ δ _
  | k + 1, j => by rw [EcabMR, bc_conjHR φ d δ hd, bc_EcabR φ d δ hd]; rfl

theorem bc_letterRM (u : Rˣ) (n k : ℕ) : ∀ a,
    bc φ (letterRM d u n k a) = (matchCat δ).letterM (φ ↑u) n k a
  | .X l => bc_crossRM φ d δ hd u n k l
  | .E j => bc_EcabMR φ d δ hd n k j

/-- **The cabled plat word commutes with base change.** -/
theorem bc_cableWR (u : Rˣ) (n k : ℕ) : ∀ w,
    bc φ (cableWR d u n k w) = (matchCat δ).cableW (φ ↑u) n k w
  | [] => bc_oneR φ δ _
  | a :: w => by rw [cableWR, bc_compR' φ d δ hd, bc_cableWR u n k w, bc_letterRM φ d δ hd]; rfl

end BC

/-! ### The polynomial and integrality -/

/-- The framing factor of a plat, `μ_n^{−wr}` with `μ_n = (−1)^n A^{n²+2n}` and `wr` the plat writhe, as a unit. -/
noncomputable def frameZP (n : ℕ) (P : Engine.Plat) : (LaurentPolynomial ℤ)ˣ :=
  ((-1) ^ n * unitT ^ (n ^ 2 + 2 * n)) ^ (-platWrithe P)

/-- **The coloured Jones Laurent polynomial of a plat knot**: the framing times the identity coefficient of the
plat word with all but the first cable closed, computed over `ℤ[A, A⁻¹]`. -/
noncomputable def jonesPolyP (P : Engine.Plat) (n : ℕ) : LaurentPolynomial ℤ :=
  ↑(frameZP n P) * (cutRM δZ n P.k (cableWR δZ unitT n P.k (platWord P))) (did admissible_nc n)

variable {K : Type*} [Field K]

theorem eval_frameZP (A : K) (hA : A ≠ 0) (n : ℕ) (P : Engine.Plat) :
    eval₂ (Int.castRingHom K) (Units.mk0 A hA) ↑(frameZP n P) =
      ((-1) ^ n * A ^ (n ^ 2 + 2 * n)) ^ (-platWrithe P) := by
  set φ := eval₂ (Int.castRingHom K) (Units.mk0 A hA)
  have h : Units.map (φ : LaurentPolynomial ℤ →* K) (frameZP n P) =
      ((-1) ^ n * (Units.mk0 A hA) ^ (n ^ 2 + 2 * n)) ^ (-platWrithe P) := by
    have hu : Units.map (φ : LaurentPolynomial ℤ →* K) unitT = Units.mk0 A hA :=
      Units.ext (by rw [Units.coe_map]; exact eval_unitT A hA)
    have hm : Units.map (φ : LaurentPolynomial ℤ →* K) (-1) = -1 := Units.ext (by simp)
    simp only [frameZP, map_zpow, map_mul, map_pow, hu, hm]
  have h2 := congrArg Units.val h
  rw [Units.coe_map] at h2
  rw [show φ ↑(frameZP n P) = _ from h2, Units.val_zpow_eq_zpow_val, Units.val_mul, Units.val_pow_eq_pow_val,
    Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, Units.val_mk0]

/-- **Integrality, plats.** For a plat knot on `2b` strands (any non-crossing pairings), the Kauffman–Lins value at
every point `A ≠ 0` of every field with `[j] ≠ 0` for `1 ≤ j ≤ n + 2` is the evaluation of one integral Laurent
polynomial. -/
theorem klJonesP_eq_eval (P : Engine.Plat) (hP : IsPlatKnot P) (n : ℕ) (A : K) (hA : A ≠ 0)
    (hq : ∀ j, 1 ≤ j → j ≤ n + 2 → Engine.qint A j ≠ 0) :
    (matchCat (-(A ^ (2 : ℤ) + A ^ (-2 : ℤ)))).klJonesP A n P =
      eval₂ (Int.castRingHom K) (Units.mk0 A hA) (jonesPolyP P n) := by
  set φ := eval₂ (Int.castRingHom K) (Units.mk0 A hA)
  set δ : K := -(A ^ (2 : ℤ) + A ^ (-2 : ℤ)) with hδdef
  have hd : φ δZ = δ := eval_δZ A hA
  have hu : φ ↑unitT = A := eval_unitT A hA
  have hδ0 : δ ≠ 0 := δ_ne_of_qint A rfl (hq 1 le_rfl (by omega)) (hq 2 (by omega) (by omega))
  have hΔ := Δ_ne_of_qint A hA (δ := δ) rfl n (fun j h1 h2 => hq j h1 (by omega))
  have hGood : JW.Good ((matchCat δ).tl n) n := fun j hj => hΔ j hj.le
  have hx := (matchCat δ).cutM_platWord_mem_A A n P hP.1
  unfold klJonesP
  rw [(matchCat δ).tr_PoutP_cable hδ0 A hA rfl n hGood (fun j hj => hΔ j hj.le) P hP
    (sub_idCoeff_mem_I δ n hx)]
  have hΔn : JW.Δ (matchCat δ).δ n ≠ 0 := hΔ n le_rfl
  rw [mul_div_assoc, mul_div_cancel_right₀ _ hΔn]
  have hc : (matchCat δ).cableW A n P.k (platWord P) = bc φ (cableWR δZ unitT n P.k (platWord P)) := by
    rw [bc_cableWR φ δZ δ hd, hu]
  rw [hc, ← bc_cutRM φ δZ δ hd, idCoeff_bc, jonesPolyP, map_mul, eval_frameZP]

/-! ### Markov closures -/

/-- **Evaluation at the variable is injective** on `ℤ[A, A⁻¹]`: evaluating at `X ∈ ℚ(X)` loses nothing. -/
theorem eval₂_X_injective :
    Function.Injective (eval₂ (Int.castRingHom (RatFunc ℚ)) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  obtain ⟨N, g, hg⟩ := f.exists_T_pow
  have h1 : eval₂ (Int.castRingHom (RatFunc ℚ)) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
      (Polynomial.toLaurent g) = 0 := by rw [hg, map_mul, hf, zero_mul]
  rw [eval₂_toLaurent, Units.val_mk0] at h1
  have h2 : Polynomial.eval₂ (Int.castRingHom (RatFunc ℚ)) RatFunc.X g =
      algebraMap (Polynomial ℚ) (RatFunc ℚ) (g.map (Int.castRingHom ℚ)) := by
    conv_rhs => rw [← Polynomial.eval₂_C_X (p := g.map (Int.castRingHom ℚ)), Polynomial.hom_eval₂,
      RatFunc.algebraMap_X, Polynomial.eval₂_map]
    congr 1
    exact RingHom.ext_int _ _
  have hg0 : g = 0 := by
    refine Polynomial.map_injective (Int.castRingHom ℚ) (RingHom.injective_int _) ?_
    rw [Polynomial.map_zero]
    exact RatFunc.algebraMap_injective ℚ (by rw [map_zero, ← h2, h1])
  have h3 : f * T (N : ℤ) = 0 := by rw [← hg, hg0, map_zero]
  have h4 : f * T (N : ℤ) * T (-(N : ℤ)) = 0 * T (-(N : ℤ)) := by rw [h3]
  rwa [mul_assoc, ← T_add, add_neg_cancel, T_zero, mul_one, zero_mul] at h4

/-- **The plat polynomial of a Markov closure.** For a knot word on `k + 1` strands, the polynomial of its nested
plat is `jonesPolyM k w n`: both evaluate at the variable `X` to the Kauffman–Lins value there. -/
theorem jonesPolyP_ofBraid (k : ℕ) (w : List ℤ) (hv : Valid k w) (hw : IsKnotWordM k w) (n : ℕ) :
    jonesPolyP (ofBraid (k + 1) w) n = jonesPolyM k w n := by
  apply eval₂_X_injective
  have hX := (RatFunc.X_ne_zero : (RatFunc.X : RatFunc ℚ) ≠ 0)
  have hq : ∀ j, 1 ≤ j → j ≤ n + 2 → Engine.qint (RatFunc.X : RatFunc ℚ) j ≠ 0 :=
    fun j hj _ => Specialise.qint_X_ne j hj
  have hΔ := Δ_ne_of_qint (RatFunc.X : RatFunc ℚ) hX
    (δ := -((RatFunc.X : RatFunc ℚ) ^ (2 : ℤ) + (RatFunc.X : RatFunc ℚ) ^ (-2 : ℤ))) rfl n
    (fun j h1 _ => Specialise.qint_X_ne j h1)
  rw [← klJonesP_eq_eval _ (isPlatKnot_ofBraid k w hv hw) n _ hX hq, ← klJonesM_eq_eval k w hv hw n _ hX hq]
  exact TLCat.klJonesP_ofBraid _ _ n k w hv fun j hj => hΔ j hj.le

end JonesRec.Recon

#print axioms JonesRec.Recon.bc_cableWR
#print axioms JonesRec.Recon.klJonesP_eq_eval
#print axioms JonesRec.Recon.eval₂_X_injective
#print axioms JonesRec.Recon.jonesPolyP_ofBraid
