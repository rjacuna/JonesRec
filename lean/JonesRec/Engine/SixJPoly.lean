import JonesRec.Engine.SixJTable
import JonesRec.Engine.Tridiagonal

/-!
# Polynomiality of the 6j table (layer-4 fact (P))

From the three-term recurrence of Racah's sum (`QSeries/Racah.lean`): with `R 0 = 1`, `R 1 = (X - β) / α` and
`R (r+2) = ((X - β) R (r+1) - γ R r) / α`, the rows of the sum are `S(amin + r, b) = S(amin, b) · R_r(x(b))`
(`racS_poly`), and `R r` has degree exactly `r` because `α ≠ 0` (`Rpoly_natDegree`).  Through `entry_eq` this is
`SixJFacts.poly` for the engine's table: `U[i, k] = φ(k) · P_i(x_k)` with `P_i = fA(aᵢ) R_i` (`sixj_poly`).
The first row's two-term relation is `racah_rec0` when `amin = 0` and `racah_rec` with `racS_below` otherwise.
-/

namespace JonesRec
namespace Table

open QSeries Polynomial

variable {K : Type*} [Field K]

/-- The row coefficients, with the `a = 0` row's explicit ones. -/
noncomputable def alC (v N P : K) (a : ℕ) : K := if a = 0 then racAl0 v else racAl v N P (v ^ a)
noncomputable def beC (v N P : K) (a : ℕ) : K := if a = 0 then racBe0 v N else racBe v N P (v ^ a)
noncomputable def gaC (v N P : K) (a : ℕ) : K := racGa v N P (v ^ a)

/-- The recurrence polynomials from row `amin`: `R 0 = 1`, `R 1 = (X - β(amin)) / α(amin)`,
`R (r+2) = ((X - β(a)) R (r+1) - γ(a) R r) / α(a)` with `a = amin + r + 1`. -/
noncomputable def Rpoly (v N P : K) (amin : ℕ) : ℕ → K[X]
  | 0 => 1
  | 1 => C (alC v N P amin)⁻¹ * (X - C (beC v N P amin))
  | r + 2 => C (alC v N P (amin + r + 1))⁻¹
      * ((X - C (beC v N P (amin + r + 1))) * Rpoly v N P amin (r + 1) - C (gaC v N P (amin + r + 1)) * Rpoly v N P amin r)

/-! ### Nonvanishing of `α` -/

theorem qn_int_ne {v : K} {L : ℕ} (hg : Generic v L) {m : ℤ} (h1 : 1 ≤ m) (hL : m ≤ L) : qn v m ≠ 0 := by
  have := hg m.toNat (by omega) (by omega)
  rwa [show ((m.toNat : ℕ) : ℤ) = m by omega] at this

theorem alC_ne {v : K} {L : ℕ} (hv : v ≠ 0) (hg : Generic v L) {n p a : ℕ} (ha1 : n ≤ p + a) (ha2 : p ≤ n + a)
    (hL : 2 * a + 2 ≤ L) (hL' : a + 1 + p + n ≤ L) : alC v (v ^ n) (v ^ p) a ≠ 0 := by
  have hd : v - v⁻¹ ≠ 0 := by
    have := hg 1 le_rfl (by omega); intro h0; apply this; simp [qn, h0]
  unfold alC
  split_ifs with h0
  · unfold racAl0
    exact div_ne_zero (pow_ne_zero _ hd) (by rw [Q_pow_eq]; exact hg 2 (by omega) (by omega))
  · unfold racAl
    have hN : v ^ n ≠ 0 := pow_ne_zero _ hv
    have hP : v ^ p ≠ 0 := pow_ne_zero _ hv
    have q1 : Q v (v * v ^ a) = qn v (a + 1) := by rw [show v * v ^ a = v ^ (a + 1) by ring, Q_pow_eq]; push_cast; rfl
    have q2 : Q v (v * v ^ a * v ^ p / v ^ n) = qn v ((a : ℤ) + 1 + p - n) := by
      rw [qn_eq_Q, zpow_sub₀ hv, zpow_add₀ hv, zpow_add₀ hv, zpow_natCast, zpow_natCast, zpow_natCast, zpow_one]
      congr 1; ring
    have q3 : Q v (v * v ^ a * v ^ n / v ^ p) = qn v ((a : ℤ) + 1 + n - p) := by
      rw [qn_eq_Q, zpow_sub₀ hv, zpow_add₀ hv, zpow_add₀ hv, zpow_natCast, zpow_natCast, zpow_natCast, zpow_one]
      congr 1; ring
    rw [q1, q2, q3]
    refine div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hd) (pow_ne_zero _ ?_)) ?_) ?_)
      (mul_ne_zero ?_ ?_)
    · exact hg (a + 1) (by omega) (by omega)
    · exact qn_int_ne hg (by omega) (by omega)
    · exact qn_int_ne hg (by omega) (by omega)
    · exact Q_two_a_one_ne hg (by omega)
    · exact Q_two_a_two_ne hg (by omega)

/-! ### The rows are the first row times a polynomial in the Casimir eigenvalue -/

/-- **Polynomiality of Racah's sum in the row label**: for `amin = |n - p|`,
`S(amin + r, b) = S(amin, b) · R_r(x(b))` as long as `amin + r ≤ min n p`. -/
theorem racS_poly {A : K} {L : ℕ} (hA : A ≠ 0) (hg : Generic (A ^ 2) L) {n p amin : ℕ}
    (hamin : amin = n - p ∨ amin = p - n) (hlo1 : n ≤ p + amin) (hlo2 : p ≤ n + amin)
    (hL : 5 * (n + p) + 8 ≤ L) :
    ∀ r, amin + r ≤ min n p → ∀ b, b ≤ min n p →
      racS (A ^ 2) n p (amin + r) b = racS (A ^ 2) n p amin b * (Rpoly (A ^ 2) ((A ^ 2) ^ n) ((A ^ 2) ^ p) amin r).eval
        (racX (A ^ 2) ((A ^ 2) ^ b)) := by
  set v : K := A ^ 2 with hv_def
  have hv : v ≠ 0 := pow_ne_zero _ hA
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro hr b hb
    match r, ih with
    | 0, _ => simp [Rpoly]
    | 1, _ =>
      have hal : alC v (v ^ n) (v ^ p) amin ≠ 0 := alC_ne hv hg hlo1 hlo2 (by omega) (by omega)
      simp only [Rpoly, eval_mul, eval_C, eval_sub, eval_X]
      -- the two-term relation at the first row
      have hrel : racX v (v ^ b) * racS v n p amin b
          = alC v (v ^ n) (v ^ p) amin * racS v n p (amin + 1) b + beC v (v ^ n) (v ^ p) amin * racS v n p amin b := by
        rcases Nat.eq_zero_or_pos amin with h0 | h0
        · subst h0
          have hnp : n = p := by omega
          subst hnp
          simp only [alC, beC, if_true]
          exact racah_rec0 hv hg (by omega) (by omega)
        · simp only [alC, beC, if_neg (by omega : amin ≠ 0)]
          have h := racah_rec hv hg (n := n) (p := p) (a := amin) (b := b) h0 (by omega)
          rw [racS_below (a := amin - 1) (by omega), mul_zero, add_zero] at h
          exact h
      have hrel' : alC v (v ^ n) (v ^ p) amin * racS v n p (amin + 1) b
          = racX v (v ^ b) * racS v n p amin b - beC v (v ^ n) (v ^ p) amin * racS v n p amin b := by
        linear_combination -hrel
      calc racS v n p (amin + 1) b
          = (alC v (v ^ n) (v ^ p) amin)⁻¹ * (alC v (v ^ n) (v ^ p) amin * racS v n p (amin + 1) b) := by
            rw [← mul_assoc, inv_mul_cancel₀ hal, one_mul]
        _ = _ := by rw [hrel']; ring
    | r + 2, ih =>
      have hal : alC v (v ^ n) (v ^ p) (amin + r + 1) ≠ 0 := alC_ne hv hg (by omega) (by omega) (by omega) (by omega)
      have ih1 := ih (r + 1) (by omega) (by omega) b hb
      have ih0 := ih r (by omega) (by omega) b hb
      have h := racah_rec hv hg (n := n) (p := p) (a := amin + r + 1) (b := b) (by omega) (by omega)
      rw [show amin + r + 1 - 1 = amin + r by omega, show amin + r + 1 + 1 = amin + (r + 2) by ring,
        show amin + r + 1 = amin + (r + 1) by ring, ih1, ih0] at h
      simp only [alC, beC, gaC, if_neg (by omega : amin + r + 1 ≠ 0)] at h hal
      simp only [Rpoly, eval_mul, eval_C, eval_sub, eval_X]
      simp only [alC, beC, gaC, if_neg (by omega : amin + r + 1 ≠ 0)]
      set al := racAl v (v ^ n) (v ^ p) (v ^ (amin + r + 1))
      set be := racBe v (v ^ n) (v ^ p) (v ^ (amin + r + 1))
      set ga := racGa v (v ^ n) (v ^ p) (v ^ (amin + r + 1))
      set S0 := racS v n p amin b
      set R1 := (Rpoly v (v ^ n) (v ^ p) amin (r + 1)).eval (racX v (v ^ b))
      set R0 := (Rpoly v (v ^ n) (v ^ p) amin r).eval (racX v (v ^ b))
      have h' : al * racS v n p (amin + (r + 2)) b = racX v (v ^ b) * (S0 * R1) - be * (S0 * R1) - ga * (S0 * R0) := by
        linear_combination -h
      calc racS v n p (amin + (r + 2)) b = al⁻¹ * (al * racS v n p (amin + (r + 2)) b) := by
            rw [← mul_assoc, inv_mul_cancel₀ hal, one_mul]
        _ = _ := by rw [h']; ring

/-! ### Degrees -/

/-- `R r` has degree exactly `r`, given `α ≠ 0` along the way. -/
theorem Rpoly_natDegree (v N P : K) (amin : ℕ) (d : ℕ) (hal : ∀ a, amin ≤ a → a < amin + d → alC v N P a ≠ 0) :
    ∀ r, r ≤ d → (Rpoly v N P amin r).natDegree = r ∧ Rpoly v N P amin r ≠ 0 := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro hr
    match r, ih with
    | 0, _ => exact ⟨natDegree_one, one_ne_zero⟩
    | 1, _ =>
      have h0 : alC v N P amin ≠ 0 := hal amin le_rfl (by omega)
      refine ⟨?_, mul_ne_zero (by simpa using h0) (X_sub_C_ne_zero _)⟩
      simp only [Rpoly]
      rw [natDegree_C_mul (inv_ne_zero h0), natDegree_X_sub_C]
    | r + 2, ih =>
      have h0 : alC v N P (amin + r + 1) ≠ 0 := hal _ (by omega) (by omega)
      obtain ⟨d1, n1⟩ := ih (r + 1) (by omega) (by omega)
      obtain ⟨d0, n0⟩ := ih r (by omega) (by omega)
      have hlead : ((X - C (beC v N P (amin + r + 1))) * Rpoly v N P amin (r + 1)).natDegree = r + 2 := by
        rw [natDegree_mul (X_sub_C_ne_zero _) n1, natDegree_X_sub_C, d1]; ring
      have hlow : (C (gaC v N P (amin + r + 1)) * Rpoly v N P amin r).natDegree < r + 2 := by
        calc (C (gaC v N P (amin + r + 1)) * Rpoly v N P amin r).natDegree ≤ (Rpoly v N P amin r).natDegree :=
              natDegree_C_mul_le _ _
          _ = r := d0
          _ < r + 2 := by omega
      have hdiff : ((X - C (beC v N P (amin + r + 1))) * Rpoly v N P amin (r + 1)
          - C (gaC v N P (amin + r + 1)) * Rpoly v N P amin r).natDegree = r + 2 := by
        rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [hlead]; exact hlow), hlead]
      refine ⟨?_, ?_⟩
      · simp only [Rpoly]; rw [natDegree_C_mul (inv_ne_zero h0), hdiff]
      · simp only [Rpoly]
        refine mul_ne_zero (by simpa using h0) ?_
        exact ne_zero_of_natDegree_gt (n := 0) (by rw [hdiff]; omega)

/-! ### Assembly: `SixJFacts.poly` -/

theorem engine_qfact_ne {A : K} {L : ℕ} (hg : Generic (A ^ 2) L) {m : ℕ} (hm : m ≤ L) : Engine.qfact A m ≠ 0 := by
  rw [engine_qfact_eq_sq]; exact qfac_ne_zero hg m hm

theorem fA_ne {A : K} {L : ℕ} (hg : Generic (A ^ 2) L) {n p a : ℕ} (ha : a ≤ n + p) (hL : 2 * (n + p) ≤ L) :
    fA A n p a ≠ 0 := by
  unfold fA hpref
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_) ?_) ?_)
    (inv_ne_zero ?_) <;> apply engine_qfact_ne hg <;> omega

/-- When `n + j` is odd there are no channels. -/
theorem channels_nil (n j : ℕ) (hj : (n + j) % 2 = 1) : Engine.channels n j = [] := by
  unfold Engine.channels
  rw [List.filter_eq_nil_iff]
  intro c hc h
  simp only [List.mem_map, List.mem_range] at hc
  obtain ⟨a, _, rfl⟩ := hc
  rw [Engine.adm_iff] at h
  omega

/-- **(P): the table's rows are `φ · P_i(x)` with `deg P_i = i`**, at a point generic up to `5 (2n + j) + 8`. -/
theorem sixj_poly (A : K) {L : ℕ} (hA : A ≠ 0) (hg : Generic (A ^ 2) L) (n j : ℕ) (hL : 5 * (2 * n + j) + 8 ≤ L) :
    ∃ (φ : Fin (Engine.dim n j) → K) (P : ℕ → K[X]), (∀ r, (P r).natDegree = r ∧ P r ≠ 0) ∧
      ∀ i k : Fin (Engine.dim n j), Engine.sixjDirect A n j i k = φ k * (P i).eval (Engine.casimirVec A n j k) := by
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
    have hL' : 5 * (n + p) + 8 ≤ L := by omega
    refine ⟨fun k => gB A n j p (amin + k) * racS (A ^ 2) n p amin (amin + k),
      fun i => if i < d then C (fA A n p (amin + i)) * Rpoly (A ^ 2) ((A ^ 2) ^ n) ((A ^ 2) ^ p) amin i else X ^ i,
      ?_, ?_⟩
    · intro r
      dsimp only
      split_ifs with hr
      · have hv : (A ^ 2 : K) ≠ 0 := pow_ne_zero _ hA
        have hdeg := Rpoly_natDegree (A ^ 2) ((A ^ 2) ^ n) ((A ^ 2) ^ p) amin d
          (fun a ha1 ha2 => alC_ne hv hg (by omega) (by omega) (by omega) (by omega)) r (by omega)
        refine ⟨?_, mul_ne_zero (by simpa using fA_ne hg (n := n) (p := p) (a := amin + r) (by omega) (by omega)) hdeg.2⟩
        rw [natDegree_C_mul (fA_ne hg (by omega) (by omega)), hdeg.1]
      · exact ⟨natDegree_X_pow r, pow_ne_zero _ X_ne_zero⟩
    · intro i k
      have hi : i.val < d := hdim ▸ i.isLt
      have hk : k.val < d := hdim ▸ k.isLt
      simp only [if_pos hi, Engine.sixjDirect, Matrix.of_apply, hget, Engine.casimirVec]
      rw [entry_eq A hp (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        racS_poly hA hg hamin hlo1 hlo2 hL' i (by omega) (amin + k) (by omega), casimir_eq_racX]
      simp only [eval_mul, eval_C]
      ring
  · have hnil := channels_nil n j hj
    have hdim : Engine.dim n j = 0 := by unfold Engine.dim; rw [hnil]; rfl
    refine ⟨fun k => 0, fun r => X ^ r, fun r => ⟨natDegree_X_pow r, pow_ne_zero _ X_ne_zero⟩, fun i => ?_⟩
    have h := i.isLt
    omega

end Table
end JonesRec

#print axioms JonesRec.Table.Rpoly_natDegree

#print axioms JonesRec.Table.racS_poly
#print axioms JonesRec.Table.sixj_poly
