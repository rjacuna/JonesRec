import JonesRec.Ore.DCurv
import JonesRec.Ore.Casoratian

/-!
# The Plücker system of a right factor (no adjoint, no sequences)

The algebraic half of the system route to complete candidate lists, in the coordinates of
`JonesRec/Ore/DCurv.lean`.  `F` is a field with a `Multiplicative ℕ`-action, `σ = ofAdd 1 • ·`, and `P = Y * G` in
`F[E; σ]` with `P` of exact order `n` and `G` of exact order `s`.  The Plücker vector of `G` (the maximal minors of
the matrix of `D / D P → D / D G`) is a hypergeometric solution of the `s`-th exterior power of the companion
system of `P`; only right division is used, no fundamental system and no germs.

**Headlines** (namespace `JonesRec.Ore.DCurv`).
* `projMat G s n` (`s × n`): column `i` holds the coordinates of `Eⁱ mod D G`.  It is the matrix of the quotient
  map `D / D P → D / D G` (`proj_eq_mulVec`), and its first `s` columns are the identity.
* `projMat_mul_comp`: **`Π · C_P = C_G · σ(Π)`**, where `C_P`, `C_G` are the column companion matrices (`comp`).
* `pl_hyper`: taking `s × s` minors (Cauchy–Binet, `det_mul_eq_sum_incr`, `JonesRec/Ore/Casoratian.lean`), the
  Plücker row vector `pl_I = det Π_{·,I}` satisfies `∑_I pl_I · det (C_P)_{I,J} = det C_G · σ(pl_J)` for every
  `s`-subset `J`: a hypergeometric solution of the transposed system `σ(y) = c⁻¹ · y · Λˢ(C_P)`, with
  `pl_{[0,s)} = 1` (`pl_first`) and `c = det C_G = (-1)ˢ g₀ / g_s` (`det_comp`, which is `casCoeff G s`).

Every `s` with `1 ≤ s ≤ n` is allowed, so the orders `n - 1` (left factors of order `1`) and `s > n - s` need no
adjoint and no dual exterior power.
-/

namespace JonesRec.Ore.DCurv

open SkewPolynomial Multiplicative JonesRec.Ore

variable {F : Type*} [Field F] [MulSemiringAction (Multiplicative ℕ) F]

/-- The matrix of `D / D P → D / D G`: column `i` holds the coordinates of `Eⁱ` modulo `D G`. -/
noncomputable def projMat (G : SkewPolynomial F) (s n : ℕ) : Matrix (Fin s) (Fin n) F :=
  Matrix.of fun j i => coords G s (monomial (i : ℕ) 1) j

omit [MulSemiringAction (Multiplicative ℕ) F] in
lemma ofVec_single {n : ℕ} (i : Fin n) : ofVec (Pi.single i (1 : F)) = monomial (i : ℕ) 1 :=
  SkewPolynomial.ext fun k => by
    rw [coeff_ofVec, coeff_monomial]
    split_ifs with h1 h2 h2
    · rw [show (⟨k, h1⟩ : Fin n) = i from Fin.ext h2.symm, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne (fun h => h2 (by rw [← h]))]
    · exact absurd (h2 ▸ i.2) h1
    · rfl

variable {P G Y : SkewPolynomial F} {n s : ℕ}

lemma proj_eq_mulVec (hG : ExactOrd G s) (v : Fin n → F) : proj hG n v = (projMat G s n).mulVec v := by
  have : LinearMap.toMatrix' (proj hG n) = projMat G s n := by
    ext j i
    rw [LinearMap.toMatrix'_apply]
    show coords G s (ofVec (Pi.single i 1)) j = _
    rw [ofVec_single]; rfl
  rw [← this, LinearMap.toMatrix'_mulVec]

/-- The quotient map is compatible with left multiplication by any `B` (no centrality needed). -/
lemma proj_coords_mul (hP : ExactOrd P n) (hG : ExactOrd G s) (hfac : P = Y * G) (B : SkewPolynomial F)
    (v : Fin n → F) : proj hG n (coords P n (B * ofVec v)) = coords G s (B * ofVec (proj hG n v)) := by
  show coords G s (ofVec (coords P n (B * ofVec v))) = coords G s (B * ofVec (coords G s (ofVec v)))
  rw [ofVec_coords hP, ofVec_coords hG]
  unfold coords
  rw [rem_rem_of_factor hP hG hfac, rem_mul_rem hG]

lemma σF_comp_single {m : ℕ} (i : Fin m) : (σF ∘ Pi.single i (1 : F)) = Pi.single i 1 := by
  funext k
  by_cases h : k = i
  · subst h; simp
  · simp [Pi.single_eq_of_ne h]

/-- **The intertwining identity** `Π · C_P = C_G · σ(Π)`. -/
theorem projMat_mul_comp (hP : ExactOrd P n) (hG : ExactOrd G s) (hfac : P = Y * G) :
    projMat G s n * comp P n = comp G s * (projMat G s n).map σF := by
  apply Matrix.ext_of_mulVec_single
  intro i
  have h := proj_coords_mul hP hG hfac SkewPolynomial.X (Pi.single i 1)
  rw [coords_X_mul_ofVec hP, coords_X_mul_ofVec hG, σF_comp_single, proj_eq_mulVec, proj_eq_mulVec] at h
  rw [← Matrix.mulVec_mulVec, h, ← Matrix.mulVec_mulVec]
  congr 1
  funext j
  rw [Function.comp_apply, RingHom.map_mulVec, σF_comp_single]

/-- The Plücker coordinate `pl_I = det Π_{·,I}` of the right factor. -/
noncomputable def pl (G : SkewPolynomial F) (s n : ℕ) (I : Incr s n) : F :=
  ((projMat G s n).submatrix id I.1).det

omit [MulSemiringAction (Multiplicative ℕ) F] in
lemma submatrix_mul_col {a b c e : ℕ} (A : Matrix (Fin a) (Fin b) F) (B : Matrix (Fin b) (Fin e) F)
    (J : Fin c → Fin e) : (A * B).submatrix id J = A * B.submatrix id J := by
  ext i j; simp [Matrix.mul_apply]

/-- **The exterior-power system.**  For every `s`-subset `J`:
`∑_I pl_I · det (C_P)_{I,J} = det C_G · σ(pl_J)`. -/
theorem pl_hyper (hP : ExactOrd P n) (hG : ExactOrd G s) (hfac : P = Y * G) (J : Incr s n) :
    ∑ I : Incr s n, pl G s n I * ((comp P n).submatrix I.1 J.1).det = (comp G s).det * σF (pl G s n J) := by
  have h := congrArg (fun M => (M.submatrix id J.1).det) (projMat_mul_comp hP hG hfac)
  rw [submatrix_mul_col, submatrix_mul_col, det_mul_eq_sum_incr, Matrix.det_mul] at h
  rw [pl, RingHom.map_det, RingHom.mapMatrix_apply, ← Matrix.submatrix_map, ← h]
  refine Finset.sum_congr rfl fun I _ => ?_
  rfl

/-- The first `s` columns of `Π` are the identity: `Eⁱ mod D G = Eⁱ` for `i < s`. -/
theorem pl_first (hG : ExactOrd G s) (hsn : s ≤ n) :
    pl G s n ⟨Fin.castLE hsn, Fin.strictMono_castLE hsn⟩ = 1 := by
  have : (projMat G s n).submatrix id (Fin.castLE hsn) = 1 := by
    ext j i
    simp only [Matrix.submatrix_apply, id, projMat, Matrix.of_apply, Fin.val_castLE, coords,
      rem_of_ordLT hG (ordLT_monomial i.2 _), coeff_monomial, Matrix.one_apply]
    by_cases h : i = j
    · subst h; simp
    · rw [if_neg (fun h' => h (Fin.ext h')), if_neg (fun h' => h h'.symm)]
  rw [pl, this, Matrix.det_one]

omit [MulSemiringAction (Multiplicative ℕ) F] in
/-- `det C_G = (-1)ˢ g₀ / g_s`, i.e. `casCoeff G s` of `Casoratian.lean` (for `s ≥ 1`). -/
theorem det_comp (G : SkewPolynomial F) (m : ℕ) :
    (comp G (m + 1)).det = (-1) ^ (m + 1) * (G.coeff 0 / G.coeff (m + 1)) := by
  rw [Matrix.det_succ_row_zero, Finset.sum_eq_single (Fin.last m)]
  · have hsub : (comp G (m + 1)).submatrix Fin.succ (Fin.last m).succAbove = 1 := by
      ext i j
      simp only [Matrix.submatrix_apply, Fin.succAbove_last, comp, Matrix.of_apply, Fin.val_castSucc,
        Fin.val_succ, Matrix.one_apply]
      rw [if_pos (by omega)]
      by_cases h : i = j
      · subst h; simp
      · rw [if_neg (fun h' => h (Fin.ext (by omega))), if_neg h]
    rw [hsub, Matrix.det_one, mul_one]
    simp only [comp, Matrix.of_apply, Fin.val_last, Fin.val_zero, lt_irrefl, if_false]
    rw [pow_succ]; ring
  · intro j _ hj
    have hj' : (j : ℕ) + 1 < m + 1 := by
      have := j.2; have : (j : ℕ) ≠ m := fun h => hj (Fin.ext h); omega
    simp only [comp, Matrix.of_apply, Fin.val_zero, if_pos hj']
    rw [if_neg (by omega), mul_zero, zero_mul]
  · simp

end JonesRec.Ore.DCurv
