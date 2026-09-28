import JonesRec.Engine.SixJOrth
import JonesRec.Engine.SixJWeights

/-! # `SixJFacts` from genericity: the 6j table is tridiagonal, hence the row recurrence is exact

This closes layer 4(a). With `M[i, k] = S(amin + i, amin + k)` the matrix of Racah sums, `X` the diagonal
of Casimir eigenvalues, `T` the tridiagonal recurrence matrix (`T_M_eq_M_X`), and `W` the weights:

* `M` is symmetric (`Mmat_symm`), so `T M = M X` transposes to `X M = M Tᵀ`;
* the symmetrisation `symW` says `Tᵀ D_W = D_W T`;
* hence `V = M D_W` satisfies `V X = T V` and `X V = V T`, so `V²` commutes with `X` (distinct diagonal:
  `V²` is diagonal) and with `T` (nonzero superdiagonal: `V²` is scalar): `V² = λ 1`;
* λ is read off the last diagonal entry, a single-term row, where the very-well-poised `₆φ₅` sum
  (`vwp_sum`) gives `λ = ([n]!³ [j]!)²`;
* unwinding `V²`: `∑_k S(i,k) W(k) S(i',k) · W(i') = λ δ`, which with `gB² g = c² W` and
  `normD = W / fA²` is exactly the orthogonality `SixJFacts.orth` of the engine's table.

Together with `sixj_poly` this gives `SixJFacts A n j` for every `A` generic to order `6(2n + j) + 8`,
hence `Tridiag A n j` (layer 5) and `sixjRec A n j = sixjDirect A n j`.
-/

namespace JonesRec
namespace Table

open QSeries Matrix

variable {K : Type*} [Field K]

section Assembly

variable {A : K} {L : ℕ} (hA : A ≠ 0) (hg : Generic (A ^ 2) L) {n j p amin : ℕ} {d : ℕ}
  (hp : n + j = 2 * p) (hamin : amin = n - p ∨ amin = p - n) (hlo1 : n ≤ p + amin) (hlo2 : p ≤ n + amin)
  (hd : amin + d = min n p + 1) (hL : 6 * (n + p) + 8 ≤ L)

/-- The weights on the table's columns. -/
noncomputable def Wvec (A : K) (n j p amin : ℕ) (d : ℕ) : Fin d → K := fun k => Wt A n j p (amin + k)

/-- `V = M D_W`. -/
noncomputable def Vmat (A : K) (n j p amin : ℕ) (d : ℕ) : Matrix (Fin d) (Fin d) K :=
  Mmat (A ^ 2) n p amin * diagonal (Wvec A n j p amin d)

include hA hg hp hamin hlo1 hlo2 hd hL

/-- `X M = M Tᵀ`, from `T M = M X` and the symmetry of `M`. -/
theorem X_M_eq_M_Tt :
    diagonal (xvec (A ^ 2) amin) * Mmat (A ^ 2) n p amin (d := d)
      = Mmat (A ^ 2) n p amin * (Tmat (A ^ 2) ((A ^ 2) ^ n) ((A ^ 2) ^ p) amin).transpose := by
  have h := T_M_eq_M_X n p amin hA hg hamin hlo1 hlo2 (by omega) hd
  have := congrArg Matrix.transpose h
  rw [transpose_mul, transpose_mul, Mmat_symm, diagonal_transpose] at this
  exact this.symm

/-- `Tᵀ D_W = D_W T`: the symmetrisation. -/
theorem Tt_DW_eq_DW_T :
    (Tmat (A ^ 2) ((A ^ 2) ^ n) ((A ^ 2) ^ p) amin (d := d)).transpose * diagonal (Wvec A n j p amin d)
      = diagonal (Wvec A n j p amin d) * Tmat (A ^ 2) ((A ^ 2) ^ n) ((A ^ 2) ^ p) amin := by
  ext i k
  have hi := i.isLt
  have hk := k.isLt
  rw [mul_diagonal, diagonal_mul, transpose_apply]
  simp only [Tmat, Wvec, of_apply]
  by_cases h1 : k.val = i.val + 1
  · rw [if_neg (by omega : ¬ (i.val = k.val + 1)), if_neg (Fin.ne_of_val_ne (by omega) : i ≠ k),
      if_pos (by omega : i.val + 1 = k.val), if_pos h1]
    have := symW hA hg hp hamin hlo1 hlo2 (a := amin + i) (by omega) (by omega) (by omega)
    rw [show amin + k.val = amin + i.val + 1 by omega]
    linear_combination -this
  by_cases h2 : k = i
  · subst h2; simp [mul_comm]
  by_cases h3 : k.val + 1 = i.val
  · rw [if_pos (by omega : i.val = k.val + 1), if_neg h1, if_neg h2, if_pos h3]
    have := symW hA hg hp hamin hlo1 hlo2 (a := amin + k) (by omega) (by omega) (by omega)
    rw [show amin + i.val = amin + k.val + 1 by omega]
    linear_combination this
  · rw [if_neg (by omega : ¬ (i.val = k.val + 1)), if_neg (Ne.symm h2), if_neg (by omega : ¬ (i.val + 1 = k.val)),
      if_neg h1, if_neg h2, if_neg h3]
    ring

theorem V_X_eq_T_V :
    Vmat A n j p amin d * diagonal (xvec (A ^ 2) amin)
      = Tmat (A ^ 2) ((A ^ 2) ^ n) ((A ^ 2) ^ p) amin * Vmat A n j p amin d := by
  unfold Vmat
  rw [mul_assoc, diagonal_mul_diagonal, ← mul_assoc, T_M_eq_M_X n p amin hA hg hamin hlo1 hlo2 (by omega) hd,
    mul_assoc, diagonal_mul_diagonal]
  congr 2; funext k; ring

theorem X_V_eq_V_T :
    diagonal (xvec (A ^ 2) amin) * Vmat A n j p amin d
      = Vmat A n j p amin d * Tmat (A ^ 2) ((A ^ 2) ^ n) ((A ^ 2) ^ p) amin := by
  unfold Vmat
  rw [← mul_assoc, X_M_eq_M_Tt hA hg hp hamin hlo1 hlo2 hd hL, mul_assoc, Tt_DW_eq_DW_T hA hg hp hamin hlo1 hlo2 hd hL,
    ← mul_assoc]

/-- **`V² = λ 1`.** -/
theorem VV_scalar :
    ∃ lam : K, Vmat A n j p amin d * Vmat A n j p amin d = lam • (1 : Matrix (Fin d) (Fin d) K) := by
  set V := Vmat A n j p amin d
  set T := Tmat (A ^ 2) ((A ^ 2) ^ n) ((A ^ 2) ^ p) amin (d := d)
  have hVX := V_X_eq_T_V hA hg hp hamin hlo1 hlo2 hd hL
  have hXV := X_V_eq_V_T hA hg hp hamin hlo1 hlo2 hd hL
  -- `V²` commutes with `X`, hence is diagonal
  have hcommX : V * V * diagonal (xvec (A ^ 2) amin) = diagonal (xvec (A ^ 2) amin) * (V * V) := by
    rw [mul_assoc, hVX, ← mul_assoc, ← hXV, mul_assoc]
  have hinj : Function.Injective (xvec (A ^ 2) amin (d := d)) := by
    intro b b' hbb
    by_contra hne
    exact racX_ne (pow_ne_zero _ hA) hg (b := amin + b) (b' := amin + b') (fun e => hne (Fin.ext (by omega)))
      (by omega) hbb
  have hdiag := diagonal_of_comm (V * V) _ hinj hcommX
  set y : Fin d → K := fun i => (V * V) i i with hy
  have hVV : V * V = diagonal y := by
    ext i k; rw [diagonal_apply]; split_ifs with h
    · subst h; rfl
    · exact hdiag i k h
  -- `V²` commutes with `T`, hence is scalar
  have hcommT : diagonal y * T = T * diagonal y := by
    rw [← hVV, mul_assoc, ← hXV, ← mul_assoc, hVX, mul_assoc]
  have hT : ∀ i k : Fin d, k.val = i.val + 1 → T i k ≠ 0 := by
    intro i k hik
    simp only [T, Tmat, of_apply, if_pos hik]
    exact alC_ne (pow_ne_zero _ hA) hg (by omega) (by omega) (by omega) (by omega)
  have hsc := scalar_of_comm_tridiag y T hT hcommT
  rcases Nat.eq_zero_or_pos d with hd0 | hd0
  · subst hd0; exact ⟨0, by ext i; exact absurd i.isLt (Nat.not_lt_zero _)⟩
  · refine ⟨y ⟨0, hd0⟩, ?_⟩
    rw [hVV]; ext i k
    rw [diagonal_apply, Matrix.smul_apply, one_apply]
    split_ifs with h
    · subst h; simp [hsc i ⟨0, hd0⟩]
    · simp

/-- **The last diagonal entry of `V²` is `([n]!³ [j]!)²`**: the last row is a single term and the sum over the
columns is the very-well-poised `₆φ₅` sum. -/
theorem VV_last (hd1 : 0 < d) :
    (Vmat A n j p amin d * Vmat A n j p amin d) ⟨d - 1, by omega⟩ ⟨d - 1, by omega⟩
      = (qfac (A ^ 2) n ^ 3 * qfac (A ^ 2) j) ^ 2 := by
  have hm : amin + (d - 1) = min n p := by omega
  rw [mul_apply]
  unfold Vmat
  simp only [mul_diagonal, Mmat, of_apply, Wvec]
  have hterm : ∀ k : Fin d,
      racS (A ^ 2) n p (amin + (d - 1)) (amin + k) * Wt A n j p (amin + k)
        * (racS (A ^ 2) n p (amin + k) (amin + (d - 1)) * Wt A n j p (amin + (d - 1)))
      = (qfac (A ^ 2) n ^ 3 * qfac (A ^ 2) j) ^ 2 * (vwpT (A ^ 2) n p amin (amin + k) / vwpR (A ^ 2) n p amin) := by
    intro k
    rw [racS_symm (A ^ 2) n p (amin + k) (amin + (d - 1)), hm, racS_last,
      Wt_eq hg hp (b := amin + k) (by omega) (by omega) (by omega) (by omega) (by omega),
      Wt_eq hg hp (b := min n p) (by omega) (by omega) (by omega) (by omega) (by omega),
      ← lastrow_term hg hamin hlo1 hlo2 (b := amin + k) (by omega) (by omega) (by omega)]
    ring
  rw [Finset.sum_congr rfl (fun k _ => hterm k), ← Finset.mul_sum, ← Finset.sum_div,
    vwpT_sum_cols _ hd, vwp_sum (pow_ne_zero _ hA) hg (by omega),
    div_self (vwpR_ne hg (by omega) (by omega) (by omega)), mul_one]

omit hA hamin hlo1 hlo2 hd in
/-- `c² · ([n]!³ [j]!)² = 1`. -/
theorem cN_sq_mul :
    cN A n j ^ 2 * (qfac (A ^ 2) n ^ 3 * qfac (A ^ 2) j) ^ 2 = 1 := by
  unfold cN
  rw [engine_qfact_eq_sq, engine_qfact_eq_sq]
  have h1 := qfac_ne_zero hg n (by omega)
  have h2 := qfac_ne_zero hg j (by omega)
  field_simp

/-- **The orthogonality sum**, with the prefactors in place: for rows `i, i'` of the table,
`(∑_k (fA gB S)(i,k) · g[k] · (fA gB S)(i',k)) · normD(i') = δ_{i i'}`. -/
theorem orth_sum (i i' : Fin d) :
    (∑ k : Fin d, (fA A n p (amin + i) * gB A n j p (amin + k) * racS (A ^ 2) n p (amin + i) (amin + k))
        * (Engine.theta A n j (2 * (amin + k)) * Engine.theta A n n (2 * (amin + k)) / Engine.loop A (2 * (amin + k)))
        * (fA A n p (amin + i') * gB A n j p (amin + k) * racS (A ^ 2) n p (amin + i') (amin + k)))
      * (Engine.loop A (2 * (amin + i')) / (Engine.theta A n n (2 * (amin + i')) * Engine.theta A n j (2 * (amin + i'))))
      = if i = i' then 1 else 0 := by
  have hd1 : 0 < d := i.pos
  obtain ⟨lam, hlam⟩ := VV_scalar hA hg hp hamin hlo1 hlo2 hd hL
  -- `λ = ([n]!³ [j]!)²` from the last diagonal entry
  have hlamv : lam = (qfac (A ^ 2) n ^ 3 * qfac (A ^ 2) j) ^ 2 := by
    have h := congrFun (congrFun hlam ⟨d - 1, by omega⟩) ⟨d - 1, by omega⟩
    rw [VV_last hA hg hp hamin hlo1 hlo2 hd hL hd1, Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one] at h
    exact h.symm
  -- the `(i, i')` entry of `V² = λ 1`
  have hVV : (∑ k : Fin d, racS (A ^ 2) n p (amin + i) (amin + k) * Wt A n j p (amin + k)
        * racS (A ^ 2) n p (amin + i') (amin + k)) * Wt A n j p (amin + i') = lam * (if i = i' then 1 else 0) := by
    have h := congrFun (congrFun hlam i) i'
    unfold Vmat at h
    rw [← mul_assoc, mul_diagonal, mul_apply, Matrix.smul_apply, one_apply, smul_eq_mul] at h
    simp only [mul_diagonal, Mmat, of_apply, Wvec] at h
    rw [← h]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    rw [racS_symm (A ^ 2) n p (amin + k) (amin + i')]
  -- each summand: `gB² g = c² W`
  have hk : ∀ k : Fin d,
      (fA A n p (amin + i) * gB A n j p (amin + k) * racS (A ^ 2) n p (amin + i) (amin + k))
        * (Engine.theta A n j (2 * (amin + k)) * Engine.theta A n n (2 * (amin + k)) / Engine.loop A (2 * (amin + k)))
        * (fA A n p (amin + i') * gB A n j p (amin + k) * racS (A ^ 2) n p (amin + i') (amin + k))
      = (fA A n p (amin + i) * fA A n p (amin + i') * cN A n j ^ 2)
        * (racS (A ^ 2) n p (amin + i) (amin + k) * Wt A n j p (amin + k)
            * racS (A ^ 2) n p (amin + i') (amin + k)) := by
    intro k
    have := gB_sq_normG hg hp (b := amin + k) (by omega) (by omega) (by omega) (by omega) (by omega)
    linear_combination (fA A n p (amin + i) * fA A n p (amin + i') * racS (A ^ 2) n p (amin + i) (amin + k)
      * racS (A ^ 2) n p (amin + i') (amin + k)) * this
  rw [Finset.sum_congr rfl (fun k _ => hk k), ← Finset.mul_sum]
  rw [Wt_eq_normD A n j p (amin + i')] at hVV
  have hc := cN_sq_mul hg hp hL
  by_cases hii : i = i'
  · subst hii
    rw [if_pos rfl] at hVV ⊢
    rw [hlamv] at hVV
    linear_combination cN A n j ^ 2 * hVV + hc
  · rw [if_neg hii] at hVV ⊢
    rw [mul_zero] at hVV
    have hf := fA_ne hg (n := n) (p := p) (a := amin + i') (by omega) (by omega)
    apply mul_left_cancel₀ hf
    linear_combination (fA A n p (amin + i) * cN A n j ^ 2) * hVV

end Assembly

/-- **Orthogonality of the engine's 6j table**, for `A` generic to order `6(2n + j) + 8`. -/
theorem sixj_orth (A : K) {L : ℕ} (hA : A ≠ 0) (hg : Generic (A ^ 2) L) (n j : ℕ)
    (hL : 6 * (2 * n + j) + 8 ≤ L) :
    ∀ i i' : Fin (Engine.dim n j),
      (∑ k, Engine.sixjDirect A n j i k * Engine.normG A n j k * Engine.sixjDirect A n j i' k)
        * Engine.normD A n j i' = if i = i' then 1 else 0 := by
  intro i i'
  rcases Nat.mod_two_eq_zero_or_one (n + j) with hj | hj
  · have hp : n + j = 2 * Engine.pOf n j := by unfold Engine.pOf; omega
    have hamin : Engine.amin n j = n - Engine.pOf n j ∨ Engine.amin n j = Engine.pOf n j - n := by
      unfold Engine.amin; omega
    have hlo1 : n ≤ Engine.pOf n j + Engine.amin n j := by unfold Engine.amin; omega
    have hlo2 : Engine.pOf n j ≤ n + Engine.amin n j := by unfold Engine.amin; omega
    have hd : Engine.dimc n j = min n (Engine.pOf n j) + 1 - Engine.amin n j := rfl
    have hdim : Engine.dim n j = Engine.dimc n j := Engine.dim_eq n j hj
    have hget := Engine.channels_get n j hj
    have hpL : Engine.pOf n j ≤ n + j := by unfold Engine.pOf; omega
    generalize Engine.pOf n j = p at *
    generalize Engine.amin n j = amin at *
    generalize Engine.dimc n j = d at *
    have hi := i.isLt
    have hi' := i'.isLt
    have hd' : amin + Engine.dim n j = min n p + 1 := by omega
    have hent : ∀ (k a : Fin (Engine.dim n j)),
        Engine.recouple A n n (2 * (amin + a)) n j (2 * (amin + k))
          = fA A n p (amin + a) * gB A n j p (amin + k) * racS (A ^ 2) n p (amin + a) (amin + k) := by
      intro k a
      have ha := a.isLt
      have hk := k.isLt
      exact entry_eq A hp (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    simp only [Engine.sixjDirect, Matrix.of_apply, hget, Engine.normG, Engine.normD, hent]
    exact orth_sum hA hg hp hamin hlo1 hlo2 hd' (by omega) i i'
  · have hnil := channels_nil n j hj
    have hdim : Engine.dim n j = 0 := by unfold Engine.dim; rw [hnil]; rfl
    have h := i.isLt
    omega

/-- **Layer 4(a): `SixJFacts` holds for every `A` generic to order `6(2n + j) + 8`.** -/
theorem sixjFacts_of_generic [DecidableEq K] (A : K) {L : ℕ} (hA : A ≠ 0) (hg : Generic (A ^ 2) L) (n j : ℕ)
    (hL : 6 * (2 * n + j) + 8 ≤ L) : Engine.SixJFacts A n j :=
  ⟨sixj_orth A hA hg n j hL, sixj_poly A hA hg n j (by omega)⟩

/-- **The row recurrence is exact** for every `A` generic to order `6(2n + j) + 8`. -/
theorem sixjRec_eq_generic [DecidableEq K] (A : K) {L : ℕ} (hA : A ≠ 0) (hg : Generic (A ^ 2) L) (n j : ℕ)
    (hL : 6 * (2 * n + j) + 8 ≤ L) : Engine.sixjRec A n j = Engine.sixjDirect A n j :=
  Engine.sixjRec_eq_of_facts A n j (sixjFacts_of_generic A hA hg n j hL)

/-- **The engine's inverse relation at every generic `A`**: `Uᵀ D U G = 1` for `U = sixjRec`, `D = normD`,
`G = normG` — the hypothesis of `SigmaPower.sigma_pow`, which `Bridge.lean` derives from the recoupling axioms; here
it is proved from the explicit formulas alone. -/
theorem sixj_inverse_generic [DecidableEq K] (A : K) {L : ℕ} (hA : A ≠ 0) (hg : Generic (A ^ 2) L) (n j : ℕ)
    (hL : 6 * (2 * n + j) + 8 ≤ L) :
    (Engine.sixjRec A n j)ᵀ * diagonal (Engine.normD A n j) * Engine.sixjRec A n j
      * diagonal (Engine.normG A n j) = 1 := by
  rw [sixjRec_eq_generic A hA hg n j hL]
  have h1 : Engine.sixjDirect A n j * diagonal (Engine.normG A n j) * (Engine.sixjDirect A n j)ᵀ
      * diagonal (Engine.normD A n j) = 1 := by
    ext i i'
    have := sixj_orth A hA hg n j hL i i'
    rw [mul_diagonal, mul_apply, one_apply]
    simp only [mul_diagonal, transpose_apply]
    exact this
  have h2 : (Engine.sixjDirect A n j * diagonal (Engine.normG A n j))
      * ((Engine.sixjDirect A n j)ᵀ * diagonal (Engine.normD A n j)) = 1 := by
    rw [← h1]; simp only [Matrix.mul_assoc]
  have h3 := mul_eq_one_comm.1 h2
  simpa only [Matrix.mul_assoc] using h3

end Table
end JonesRec

-- No `sorry`: each prints only Lean's three standard axioms.
#print axioms JonesRec.Table.VV_scalar
#print axioms JonesRec.Table.VV_last
#print axioms JonesRec.Table.sixj_orth
#print axioms JonesRec.Table.sixjFacts_of_generic
#print axioms JonesRec.Table.sixjRec_eq_generic
#print axioms JonesRec.Table.sixj_inverse_generic
