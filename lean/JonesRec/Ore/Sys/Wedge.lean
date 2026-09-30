import JonesRec.Ore.Pluecker

/-!
# S3: compound matrices and the polynomial form of `Λᵏ C`

`wedgeMat A k` (`JonesRec/Ore/Casoratian.lean`) is the `k`-th compound `Λᵏ A`, `(Λᵏ A)_{I,J} = det A_{I,J}`, indexed
by the `k`-subsets `Incr k n` (strictly increasing `Fin k → Fin n`; MINCERT's lexicographic order is one
enumeration of them).

**Headlines** (namespace `JonesRec.Ore.Sys`).
* Compounds: `wedgeMat_mul` (Cauchy–Binet, `Λᵏ(AB) = Λᵏ A Λᵏ B`), `wedgeMat_one`, `wedgeMat_transpose`, `wedgeMat_map`
  (ring homs commute with `Λᵏ`).
* `rowComp c n`, the row companion of MINCERT_FORMAT.md (`C[i, i+1] = 1`, `C[n-1, l] = -c_l / c_n`), is the transpose
  of the column companion `DCurv.comp P n` (`comp_transpose`).
* **S3** `smul_wedgeMat_rowComp`: `c_n • Λᵏ(rowComp c n) = wedgePoly c n k`, where
  `wedgePoly c n k I J = (if n-1 ∈ I then 1 else c_n) · det (rowCompU c n)_{I,J}` is built over any commutative ring
  from the unscaled companion `rowCompU` (last row `-c_l`): only the last row of `rowComp` has a denominator, and a
  `k × k` minor uses it at most once.  So `B_k := wedgePoly r n k` is a polynomial matrix when the `r_i` are
  polynomials (`wedgePoly_map`), and `r_n Λᵏ C = B_k`
  - in `QRat`, in the orientation of `pl_hyper`: `smul_wedgeMat_comp`, entrywise `lc_mul_det_comp`
    (`p_n det (comp P n)_{I,J} = ι (B_k J I)` when `P.coeff i = ι (a i)`);
  - at every point `y` with `r_n(y) ≠ 0`: `wedgePoly_eval` (used by the rank witness).
* The sparse form of `Λᵏ C`, for a computable witness matrix (MINCERT's `Compound`): `shiftMat ℓ` (rows `e_{i+1}`,
  last row `ℓ`; `rowComp_eq_shiftMat`); `det_shiftMat_submatrix_of_lt`: `(Λᵏ C)_{I,J} = [J = I + 1]` if `n-1 ∉ I`;
  `det_shiftMat_submatrix_of_last`: `(Λᵏ C)_{I,J} = ∑_b (-1)^(k-1+b) ℓ_{J b} [J ∖ {J b} = I' + 1]` if `I = I' ∪ {n-1}`.
-/

namespace JonesRec.Ore.Sys

open Matrix JonesRec.Ore JonesRec.Ore.DCurv

/-! ## Compound matrices -/

section Compound

variable {R : Type*} [CommRing R] {n k : ℕ}

lemma wedgeMat_apply (A : Matrix (Fin n) (Fin n) R) (I J : Incr k n) :
    wedgeMat A k I J = (A.submatrix I.1 J.1).det := rfl

/-- **Cauchy–Binet**: `Λᵏ(AB) = Λᵏ A · Λᵏ B`. -/
theorem wedgeMat_mul (A B : Matrix (Fin n) (Fin n) R) : wedgeMat (A * B) k = wedgeMat A k * wedgeMat B k := by
  ext I J
  rw [wedgeMat_apply, Matrix.mul_apply]
  have : (A * B).submatrix I.1 J.1 = A.submatrix I.1 id * B.submatrix id J.1 := by
    ext a b; simp [Matrix.mul_apply]
  rw [this, det_mul_eq_sum_incr]
  rfl

theorem wedgeMat_transpose (A : Matrix (Fin n) (Fin n) R) : wedgeMat Aᵀ k = (wedgeMat A k)ᵀ := by
  ext I J
  rw [transpose_apply, wedgeMat_apply, wedgeMat_apply, ← det_transpose]
  rfl

theorem wedgeMat_map {S : Type*} [CommRing S] (f : R →+* S) (A : Matrix (Fin n) (Fin n) R) :
    (wedgeMat A k).map f = wedgeMat (A.map f) k := by
  ext I J
  rw [map_apply, wedgeMat_apply, wedgeMat_apply, RingHom.map_det]
  rfl

/-- Two `k`-subsets with every element of the first in the second are equal. -/
lemma incr_eq_of_forall_mem {I J : Incr k n} (h : ∀ a, ∃ b, I.1 a = J.1 b) : I = J := by
  classical
  have hsub : Finset.univ.image I.1 ⊆ Finset.univ.image J.1 := by
    intro x hx
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨b, hb⟩ := h a
    exact Finset.mem_image.2 ⟨b, Finset.mem_univ _, hb.symm⟩
  have hcard : (Finset.univ.image J.1).card ≤ (Finset.univ.image I.1).card := by
    rw [Finset.card_image_of_injective _ I.2.injective, Finset.card_image_of_injective _ J.2.injective]
  have heq := Finset.eq_of_subset_of_card_le hsub hcard
  have hrange : Set.range I.1 = Set.range J.1 := by
    have h1 := congrArg (fun s : Finset (Fin n) => (s : Set (Fin n))) heq
    simpa [Finset.coe_image] using h1
  exact Subtype.ext ((I.2.range_inj J.2).1 hrange)

theorem wedgeMat_one : wedgeMat (1 : Matrix (Fin n) (Fin n) R) k = 1 := by
  classical
  ext I J
  rw [wedgeMat_apply, one_apply]
  by_cases hIJ : I = J
  · subst hIJ
    rw [if_pos rfl]
    have : (1 : Matrix (Fin n) (Fin n) R).submatrix I.1 I.1 = 1 := submatrix_one _ I.2.injective
    rw [this, det_one]
  · rw [if_neg hIJ]
    have : ∃ a, ∀ b, I.1 a ≠ J.1 b := by
      by_contra hc
      push Not at hc
      exact hIJ (incr_eq_of_forall_mem hc)
    obtain ⟨a, ha⟩ := this
    exact det_eq_zero_of_row_eq_zero a fun b => by
      rw [submatrix_apply, one_apply, if_neg (ha b)]

end Compound

/-! ## Companion matrices and S3 -/

section Companion

variable {n k : ℕ}

/-- The row companion with unscaled last row: `C₁[i, i+1] = 1` (`i + 1 < n`), `C₁[n-1, l] = -c_l`. -/
def rowCompU {R : Type*} [CommRing R] (c : ℕ → R) (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => if (i : ℕ) + 1 < n then (if (j : ℕ) = i + 1 then 1 else 0) else -c j

/-- The row companion of MINCERT_FORMAT.md: `C[i, i+1] = 1` (`i + 1 < n`), `C[n-1, l] = -c_l / c_n`. -/
def rowComp {F : Type*} [Field F] (c : ℕ → F) (n : ℕ) : Matrix (Fin n) (Fin n) F :=
  Matrix.of fun i j => if (i : ℕ) + 1 < n then (if (j : ℕ) = i + 1 then 1 else 0) else -(c j / c n)

/-- **`B_k`**, the polynomial form of `c_n Λᵏ(rowComp c n)`: `(if n-1 ∈ I then 1 else c_n) · det (C₁)_{I,J}`. -/
def wedgePoly {R : Type*} [CommRing R] (c : ℕ → R) (n k : ℕ) : Matrix (Incr k n) (Incr k n) R :=
  Matrix.of fun I J => (if ∃ t, (I.1 t : ℕ) + 1 = n then 1 else c n) * ((rowCompU c n).submatrix I.1 J.1).det

lemma rowCompU_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (c : ℕ → R) :
    (rowCompU c n).map f = rowCompU (fun i => f (c i)) n := by
  ext i j
  simp only [map_apply, rowCompU, of_apply]
  split_ifs <;> simp

/-- `B_k` commutes with ring homs (so it is polynomial when the `c_i` are). -/
theorem wedgePoly_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (c : ℕ → R) :
    (wedgePoly c n k).map f = wedgePoly (fun i => f (c i)) n k := by
  ext I J
  simp only [map_apply, wedgePoly, of_apply, map_mul, RingHom.map_det, ← rowCompU_map f c]
  split_ifs <;> simp [RingHom.mapMatrix_apply, Matrix.submatrix_map]

/-- `wedgePoly` only reads `c_0, …, c_n`. -/
lemma wedgePoly_congr {R : Type*} [CommRing R] {c c' : ℕ → R} (h : ∀ i ≤ n, c i = c' i) :
    wedgePoly c n k = wedgePoly c' n k := by
  have hU : rowCompU c n = rowCompU c' n := by
    ext i j
    simp only [rowCompU, of_apply, h j (by have := j.isLt; omega)]
  ext I J
  simp only [wedgePoly, of_apply, hU, h n le_rfl]

/-- **S3.**  `c_n • Λᵏ(rowComp c n) = wedgePoly c n k` when `c_n ≠ 0`. -/
theorem smul_wedgeMat_rowComp {F : Type*} [Field F] (c : ℕ → F) (hc : c n ≠ 0) :
    c n • wedgeMat (rowComp c n) k = wedgePoly c n k := by
  classical
  ext I J
  rw [Matrix.smul_apply, wedgeMat_apply, wedgePoly, of_apply, smul_eq_mul]
  split_ifs with h
  · -- the last row is among the rows `I`: it is `c_n⁻¹` times the unscaled one
    obtain ⟨t, ht⟩ := h
    have hrow : (rowComp c n).submatrix I.1 J.1 =
        ((rowCompU c n).submatrix I.1 J.1).updateRow t ((c n)⁻¹ • ((rowCompU c n).submatrix I.1 J.1) t) := by
      ext a b
      by_cases hat : a = t
      · subst hat
        rw [updateRow_self, submatrix_apply, Pi.smul_apply, submatrix_apply, rowComp, rowCompU, of_apply,
          of_apply, if_neg (by omega), if_neg (by omega), smul_eq_mul, div_eq_inv_mul, mul_neg]
      · rw [updateRow_ne hat, submatrix_apply, submatrix_apply, rowComp, rowCompU, of_apply, of_apply]
        have hIa : (I.1 a : ℕ) + 1 < n := by
          have h1 : I.1 a ≠ I.1 t := fun h' => hat (I.2.injective h')
          have h2 : (I.1 a : ℕ) ≠ I.1 t := fun h' => h1 (Fin.ext h')
          have := (I.1 a).isLt
          omega
        rw [if_pos hIa, if_pos hIa]
    rw [hrow, det_updateRow_smul, updateRow_eq_self, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]
  · -- the last row is not among the rows `I`: the minors agree
    have hsame : (rowComp c n).submatrix I.1 J.1 = (rowCompU c n).submatrix I.1 J.1 := by
      ext a b
      have hIa : (I.1 a : ℕ) + 1 < n := by
        have := (I.1 a).isLt
        have : (I.1 a : ℕ) + 1 ≠ n := fun h' => h ⟨a, h'⟩
        omega
      rw [submatrix_apply, submatrix_apply, rowComp, rowCompU, of_apply, of_apply, if_pos hIa, if_pos hIa]
    rw [hsame]

/-- The column companion of `DCurv.lean` is the transpose of the row companion. -/
theorem comp_transpose {F : Type*} [Field F] [MulSemiringAction (Multiplicative ℕ) F] (P : SkewPolynomial F) :
    (DCurv.comp P n)ᵀ = rowComp P.coeff n := by
  ext i j
  simp only [transpose_apply, DCurv.comp, rowComp, of_apply]

/-- **S3, the form of `pl_hyper`** (column companion, row vectors): `p_n • Λᵏ(comp P n) = B_kᵀ`, and `B_k` is the
image of the polynomial matrix `wedgePoly a n k` when `P.coeff i = ι (a i)` for `i ≤ n`. -/
theorem smul_wedgeMat_comp {F A : Type*} [Field F] [MulSemiringAction (Multiplicative ℕ) F] [CommRing A]
    (ι : A →+* F) (a : ℕ → A) (P : SkewPolynomial F) (hPc : ∀ i ≤ n, P.coeff i = ι (a i))
    (hn : P.coeff n ≠ 0) :
    P.coeff n • wedgeMat (DCurv.comp P n) k = ((wedgePoly a n k).map ι)ᵀ := by
  rw [wedgePoly_map, wedgePoly_congr (c := fun i => ι (a i)) (c' := P.coeff) (fun i hi => (hPc i hi).symm),
    ← smul_wedgeMat_rowComp _ hn, ← comp_transpose, wedgeMat_transpose, transpose_smul, transpose_transpose]

/-- The entrywise form, as `pl_hyper` reads it: `p_n · det (comp P n)_{I,J} = ι (B_k J I)`. -/
theorem lc_mul_det_comp {F A : Type*} [Field F] [MulSemiringAction (Multiplicative ℕ) F] [CommRing A]
    (ι : A →+* F) (a : ℕ → A) (P : SkewPolynomial F) (hPc : ∀ i ≤ n, P.coeff i = ι (a i))
    (hn : P.coeff n ≠ 0) (I J : Incr k n) :
    P.coeff n * ((DCurv.comp P n).submatrix I.1 J.1).det = ι (wedgePoly a n k J I) := by
  have := congrFun (congrFun (smul_wedgeMat_comp (k := k) ι a P hPc hn) I) J
  simpa [wedgeMat_apply] using this

/-- **S3 at a point**: `B_k(y) = r_n(y) Λᵏ C(y)` whenever `r_n(y) ≠ 0`. -/
theorem wedgePoly_eval {K : Type*} [Field K] (r : ℕ → Polynomial K) (y : K) (hy : (r n).eval y ≠ 0) :
    (wedgePoly r n k).map (Polynomial.evalRingHom y) =
      (r n).eval y • wedgeMat (rowComp (fun l => (r l).eval y) n) k := by
  rw [wedgePoly_map, smul_wedgeMat_rowComp (fun l => (r l).eval y) hy]
  rfl

/-! ### The sparse form of `Λᵏ C` (for a computable witness) -/

/-- A matrix whose rows `i < n - 1` are `e_{i+1}` and whose last row is `ℓ`: the row companion in general form
(`rowComp_eq_shiftMat`, `rowCompU_eq_shiftMat`). -/
def shiftMat {R : Type*} [CommRing R] (ℓ : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => if (i : ℕ) + 1 < n then (if (j : ℕ) = i + 1 then 1 else 0) else ℓ j

lemma rowComp_eq_shiftMat {F : Type*} [Field F] (c : ℕ → F) :
    rowComp c n = shiftMat (fun j : Fin n => -(c j / c n)) := rfl

lemma rowCompU_eq_shiftMat {R : Type*} [CommRing R] (c : ℕ → R) :
    rowCompU c n = shiftMat (fun j : Fin n => -c j) := rfl

/-- **Rows of `Λᵏ C` avoiding the last row**: `(Λᵏ C)_{I,J} = [J = I + 1]` when `n - 1 ∉ I`. -/
theorem det_shiftMat_submatrix_of_lt {R : Type*} [CommRing R] (ℓ : Fin n → R) (I J : Incr k n)
    (hI : ∀ a, (I.1 a : ℕ) + 1 < n) :
    ((shiftMat ℓ).submatrix I.1 J.1).det = if ∀ a, (J.1 a : ℕ) = I.1 a + 1 then 1 else 0 := by
  classical
  have hentry : ∀ a b, (shiftMat ℓ).submatrix I.1 J.1 a b = if (J.1 b : ℕ) = I.1 a + 1 then 1 else 0 :=
    fun a b => by simp only [submatrix_apply, shiftMat, of_apply, if_pos (hI a)]
  split_ifs with h
  · have : (shiftMat ℓ).submatrix I.1 J.1 = 1 := by
      ext a b
      rw [hentry, one_apply, h b]
      by_cases hab : a = b
      · subst hab; simp
      · rw [if_neg (fun h' => hab (I.2.injective (Fin.ext (by omega)))), if_neg hab]
    rw [this, det_one]
  · -- `I + 1` is a `k`-subset; it is not `J`, so some `I a + 1` is missing from `J`: a zero row
    set I1 : Incr k n := ⟨fun a => ⟨I.1 a + 1, hI a⟩, fun a b hab => by
      have := I.2 hab; simp only [Fin.mk_lt_mk]; exact Nat.succ_lt_succ (Fin.lt_def.1 this)⟩
    have hne : ∃ a, ∀ b, (J.1 b : ℕ) ≠ I.1 a + 1 := by
      by_contra hc
      push Not at hc
      have hIJ : I1 = J := incr_eq_of_forall_mem fun a => by
        obtain ⟨b, hb⟩ := hc a
        exact ⟨b, Fin.ext hb.symm⟩
      apply h
      intro a
      have := congrArg (fun K : Incr k n => (K.1 a : ℕ)) hIJ
      simpa [I1] using this.symm
    obtain ⟨a, ha⟩ := hne
    exact det_eq_zero_of_row_eq_zero a fun b => by rw [hentry, if_neg (ha b)]

/-- **Rows of `Λᵏ C` through the last row**: for `I = I' ∪ {n - 1}`, expanding along the last row,
`(Λᵏ C)_{I,J} = ∑_b (-1)^(k-1+b) ℓ_{J b} [J ∖ {J b} = I' + 1]` (MINCERT's sparse compound, `mincert_check.Compound`). -/
theorem det_shiftMat_submatrix_of_last {R : Type*} [CommRing R] {k' : ℕ} (ℓ : Fin n → R) (I J : Incr (k' + 1) n)
    (hI : (I.1 (Fin.last k') : ℕ) + 1 = n) :
    ((shiftMat ℓ).submatrix I.1 J.1).det = ∑ b : Fin (k' + 1), (-1) ^ (k' + (b : ℕ)) * ℓ (J.1 b) *
      (if ∀ a : Fin k', (J.1 (b.succAbove a) : ℕ) = I.1 (Fin.castSucc a) + 1 then 1 else 0) := by
  rw [det_succ_row _ (Fin.last k')]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hlast : (shiftMat ℓ).submatrix I.1 J.1 (Fin.last k') b = ℓ (J.1 b) := by
    simp only [submatrix_apply, shiftMat, of_apply, if_neg (show ¬ ((I.1 (Fin.last k') : ℕ) + 1 < n) by omega)]
  set I' : Incr k' n := ⟨I.1 ∘ Fin.castSucc, I.2.comp Fin.strictMono_castSucc⟩
  set J' : Incr k' n := ⟨J.1 ∘ b.succAbove, J.2.comp (Fin.strictMono_succAbove b)⟩
  have hI' : ∀ a, (I'.1 a : ℕ) + 1 < n := fun a => by
    have : I.1 (Fin.castSucc a) < I.1 (Fin.last k') := I.2 (Fin.castSucc_lt_last a)
    have := Fin.lt_def.1 this
    simp only [I', Function.comp_apply]
    omega
  have hminor : ((shiftMat ℓ).submatrix I.1 J.1).submatrix (Fin.last k').succAbove b.succAbove =
      (shiftMat ℓ).submatrix I'.1 J'.1 := by
    ext a a'
    simp only [submatrix_apply, Fin.succAbove_last, I', J', Function.comp_apply]
  rw [hlast, hminor, det_shiftMat_submatrix_of_lt ℓ I' J' hI', Fin.val_last]
  simp only [I', J', Function.comp_apply]
  split_ifs <;> rfl

end Companion

end JonesRec.Ore.Sys
