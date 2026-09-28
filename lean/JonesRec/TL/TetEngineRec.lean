import JonesRec.TL.TetEngine

/-!
# The engine's tetrahedron satisfies the three inner-face recursions (plan §5, E5)

`engine_Rf`, `engine_Ra`, `engine_Rd` (and their zero variants) are the recursions of `Engine.tet` in the colour
patterns of `HX_Rf`, `HX_Ra`, `HX_Rd`: `tet_eq_tetZ` (E1), a permutation of the `a`'s (E2) into the Masbaum–Vogel
labels of the face edge, and the telescoped certificate (E3/E4).

**Genericity.** The certificate `QSeries.tet_cert_step` / `QSeries.tetZ_rec` (`TetCert.lean`) is stated with
support-restricted bounds (`b_j - a_i + 1 ≤ L`, edges `≤ L`), not the cruder `b1 + b2 + b3 + 2 ≤ L` of
`tetZ_rec_total`, which is far more than the net side can supply (`Moves` gives `[j] ≠ 0` only up to `3n + 1`).
The E5 lemmas then only need `[j] ≠ 0` for `j ≤ N`, where `N` is any bound with `edge + 1 ≤ N` for the six edges
of the left-hand tetrahedron.
-/

namespace JonesRec
namespace TLC

open QSeries

variable {K : Type*} [Field K]

/-- E1 with the `(a; b)` labels given as integers by their defining equations. -/
theorem tet_eq_tetZ_int (A : K) (a b e c d f : ℕ) {P Q R S B0 B1 B2 : ℤ} (h1 : Engine.adm a d e = true)
    (h2 : Engine.adm b c e = true) (h3 : Engine.adm a b f = true) (h4 : Engine.adm c d f = true)
    (hP : 2 * P = a + d + e) (hQ : 2 * Q = b + c + e) (hR : 2 * R = a + b + f) (hS : 2 * S = c + d + f)
    (hB0 : 2 * B0 = b + d + e + f) (hB1 : 2 * B1 = a + c + e + f) (hB2 : 2 * B2 = a + b + c + d) :
    Engine.tet A a b e c d f = tetZ (A ^ 2) P Q R S B2 B0 B1 := by
  rw [tet_eq_tetZ A a b e c d f h1 h2 h3 h4]
  rw [Engine.adm_iff] at h1 h2 h3 h4
  rw [show (((a + d + e) / 2 : ℕ) : ℤ) = P by omega, show (((b + c + e) / 2 : ℕ) : ℤ) = Q by omega,
    show (((a + b + f) / 2 : ℕ) : ℤ) = R by omega, show (((c + d + f) / 2 : ℕ) : ℤ) = S by omega,
    show (((a + b + c + d) / 2 : ℕ) : ℤ) = B2 by omega, show (((b + d + e + f) / 2 : ℕ) : ℤ) = B0 by omega,
    show (((a + c + e + f) / 2 : ℕ) : ℤ) = B1 by omega]

theorem generic_of_qint (A : K) {N : ℕ} (hq : ∀ j, 1 ≤ j → j ≤ N → Engine.qint A j ≠ 0) : Generic (A ^ 2) N :=
  fun k h1 h2 => by rw [← Table.engine_qint_eq']; exact hq k h1 h2

/-- Admissibility side goals. -/
macro "tet_adm" : tactic => `(tactic| (simp only [Engine.adm_iff]; omega))

/-- The list side goals of `tetZ_rec`. -/
macro "tet_lists" : tactic =>
  `(tactic| (simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]; omega))

/-! ### The three recursions at the level of `tetZ` (the labels as integers) -/

/-- The recursion on `f`, as `tetZ` in the Masbaum–Vogel labels `(R, S, P, Q; B2, B0, B1)`. -/
theorem engine_Rf_core (A : K) (hA : A ≠ 0) (a b e c d f : ℕ) {P Q R S B0 B1 B2 : ℤ}
    (h1 : Engine.adm a d e = true) (h2 : Engine.adm b c e = true) (h3 : Engine.adm a b f = true)
    (h4 : Engine.adm c d f = true)
    (hP : 2 * P = a + d + e) (hQ : 2 * Q = b + c + e) (hR : 2 * R = a + b + f) (hS : 2 * S = c + d + f)
    (hB0 : 2 * B0 = b + d + e + f) (hB1 : 2 * B1 = a + c + e + f) (hB2 : 2 * B2 = a + b + c + d)
    (hj : Q + 1 ≤ B1) (hβ : Q + 1 ≤ B0) (hf : 1 ≤ f) {N : ℕ}
    (hN : a + 1 ≤ N ∧ b + 1 ≤ N ∧ e + 1 ≤ N ∧ c + 1 ≤ N ∧ d + 1 ≤ N ∧ f + 1 ≤ N)
    (hq : ∀ j, 1 ≤ j → j ≤ N → Engine.qint A j ≠ 0) :
    Engine.tet A a b e c d f =
      tetC1 (A ^ 2) R S P Q B2 B0 B1 * tetZ (A ^ 2) (R - 1) (S - 1) (P - 1) Q (B2 - 1) (B0 - 1) (B1 - 1)
        + tetC2 (A ^ 2) R S P Q B2 B0 B1 * tetZ (A ^ 2) (R - 1) (S - 1) P Q B2 (B0 - 1) (B1 - 1) := by
  rw [tet_eq_tetZ_int A a b e c d f h1 h2 h3 h4 hP hQ hR hS hB0 hB1 hB2, tetZ_swap_pairs (A ^ 2) R S P Q B2 B0 B1]
  rw [Engine.adm_iff] at h1 h2 h3 h4
  exact tetZ_rec (A ^ 2) (pow_ne_zero 2 hA) (generic_of_qint A hq) R S P Q B2 B0 B1 (by omega) (by omega)
    (by omega) (by omega) (by tet_lists) (by tet_lists) (by tet_lists) (by omega)

/-- The recursion on `a`, as `tetZ` in the Masbaum–Vogel labels `(P, R, S, Q; B0, B1, B2)`. -/
theorem engine_Ra_core (A : K) (hA : A ≠ 0) (a b e c d f : ℕ) {P Q R S B0 B1 B2 : ℤ}
    (h1 : Engine.adm a d e = true) (h2 : Engine.adm b c e = true) (h3 : Engine.adm a b f = true)
    (h4 : Engine.adm c d f = true)
    (hP : 2 * P = a + d + e) (hQ : 2 * Q = b + c + e) (hR : 2 * R = a + b + f) (hS : 2 * S = c + d + f)
    (hB0 : 2 * B0 = b + d + e + f) (hB1 : 2 * B1 = a + c + e + f) (hB2 : 2 * B2 = a + b + c + d)
    (hj : Q + 1 ≤ B2) (hβ : Q + 1 ≤ B1) (ha : 1 ≤ a) {N : ℕ}
    (hN : a + 1 ≤ N ∧ b + 1 ≤ N ∧ e + 1 ≤ N ∧ c + 1 ≤ N ∧ d + 1 ≤ N ∧ f + 1 ≤ N)
    (hq : ∀ j, 1 ≤ j → j ≤ N → Engine.qint A j ≠ 0) :
    Engine.tet A a b e c d f =
      tetC1 (A ^ 2) P R S Q B0 B1 B2 * tetZ (A ^ 2) (P - 1) (R - 1) (S - 1) Q (B0 - 1) (B1 - 1) (B2 - 1)
        + tetC2 (A ^ 2) P R S Q B0 B1 B2 * tetZ (A ^ 2) (P - 1) (R - 1) S Q B0 (B1 - 1) (B2 - 1) := by
  rw [tet_eq_tetZ_int A a b e c d f h1 h2 h3 h4 hP hQ hR hS hB0 hB1 hB2, tetZ_swap_a23 (A ^ 2) P R Q S B0 B2 B1,
    tetZ_swap_a34 (A ^ 2) P R S Q B0 B1 B2]
  rw [Engine.adm_iff] at h1 h2 h3 h4
  exact tetZ_rec (A ^ 2) (pow_ne_zero 2 hA) (generic_of_qint A hq) P R S Q B0 B1 B2 (by omega) (by omega)
    (by omega) (by omega) (by tet_lists) (by tet_lists) (by tet_lists) (by omega)

/-- The recursion on `d`, as `tetZ` in the Masbaum–Vogel labels `(P, S, R, Q; B1, B0, B2)`. -/
theorem engine_Rd_core (A : K) (hA : A ≠ 0) (a b e c d f : ℕ) {P Q R S B0 B1 B2 : ℤ}
    (h1 : Engine.adm a d e = true) (h2 : Engine.adm b c e = true) (h3 : Engine.adm a b f = true)
    (h4 : Engine.adm c d f = true)
    (hP : 2 * P = a + d + e) (hQ : 2 * Q = b + c + e) (hR : 2 * R = a + b + f) (hS : 2 * S = c + d + f)
    (hB0 : 2 * B0 = b + d + e + f) (hB1 : 2 * B1 = a + c + e + f) (hB2 : 2 * B2 = a + b + c + d)
    (hj : Q + 1 ≤ B2) (hβ : Q + 1 ≤ B0) (hd : 1 ≤ d) {N : ℕ}
    (hN : a + 1 ≤ N ∧ b + 1 ≤ N ∧ e + 1 ≤ N ∧ c + 1 ≤ N ∧ d + 1 ≤ N ∧ f + 1 ≤ N)
    (hq : ∀ j, 1 ≤ j → j ≤ N → Engine.qint A j ≠ 0) :
    Engine.tet A a b e c d f =
      tetC1 (A ^ 2) P S R Q B1 B0 B2 * tetZ (A ^ 2) (P - 1) (S - 1) (R - 1) Q (B1 - 1) (B0 - 1) (B2 - 1)
        + tetC2 (A ^ 2) P S R Q B1 B0 B2 * tetZ (A ^ 2) (P - 1) (S - 1) R Q B1 (B0 - 1) (B2 - 1) := by
  rw [tet_eq_tetZ_int A a b e c d f h1 h2 h3 h4 hP hQ hR hS hB0 hB1 hB2, tetZ_swap_a23 (A ^ 2) P R Q S B0 B2 B1,
    tetZ_swap_a34 (A ^ 2) P R S Q B0 B1 B2, tetZ_swap_a23 (A ^ 2) P S R Q B1 B0 B2]
  rw [Engine.adm_iff] at h1 h2 h3 h4
  exact tetZ_rec (A ^ 2) (pow_ne_zero 2 hA) (generic_of_qint A hq) P S R Q B1 B0 B2 (by omega) (by omega)
    (by omega) (by omega) (by tet_lists) (by tet_lists) (by tet_lists) (by omega)

theorem engine_qint_zero (A : K) : Engine.qint A 0 = 0 := by simp [Engine.qint]

/-! ### The three recursions in free colours (every zero variant included) -/

set_option maxHeartbeats 1600000 in
/-- **E5, recursion on `f`, all colours free.** Vertices `X = (mX, nX, pX)`, `R = (mR, nR, pR)`,
`S = (mS, nS, pS)` of the inner face, with `nR, mS ≥ 1`. A vanishing `mX` kills the first term, a vanishing `mR` or
`pS` the second (their `Engine.tet` then carries truncated labels, multiplied by `0`). -/
theorem engine_Rf_gen (A : K) (hA : A ≠ 0) (mX nX pX mR nR pR mS nS pS : ℕ)
    (ha : pX + mX = nR + pR) (hd : nX + mX = nS + mS) (hf : nR + mR = pS + mS) (hj : 1 ≤ nR) (hβ : 1 ≤ mS)
    (hY : Engine.adm (pR + mR) (nS + pS) (nX + pX) = true) (N : ℕ)
    (hN : pX + mX + 1 ≤ N ∧ pR + mR + 1 ≤ N ∧ nX + pX + 1 ≤ N ∧ nS + pS + 1 ≤ N ∧ nX + mX + 1 ≤ N ∧
      nR + mR + 1 ≤ N)
    (hq : ∀ j, 1 ≤ j → j ≤ N → Engine.qint A j ≠ 0) :
    Engine.tet A (pX + mX) (pR + mR) (nX + pX) (nS + pS) (nX + mX) (nR + mR) =
      -(Engine.qint A mX * Engine.qint A (mX + nX + pX + 1)) / (Engine.qint A (pX + mX) * Engine.qint A (nX + mX)) *
        Engine.tet A (pX + mX - 1) (pR + mR) (nX + pX) (nS + pS) (nX + mX - 1) (nR + mR - 1) +
      Engine.qint A mR * Engine.qint A pS / (Engine.qint A (nR + mR) * Engine.qint A (nR + mR - 1)) *
        Engine.tet A (pX + mX) (pR + mR) (nX + pX) (nS + pS) (nX + mX) (nR + mR - 2) := by
  have hY' := (Engine.adm_iff _ _ _).1 hY
  obtain ⟨P, hP⟩ : ∃ P : ℤ, P = nX + pX + mX := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : ℤ, R = nR + pR + mR := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : ℤ, S = nS + pS + mS := ⟨_, rfl⟩
  obtain ⟨B0, hB0⟩ : ∃ B0 : ℤ, B0 = P + mR := ⟨_, rfl⟩
  obtain ⟨B1, hB1⟩ : ∃ B1 : ℤ, B1 = P + pS := ⟨_, rfl⟩
  obtain ⟨B2, hB2⟩ : ∃ B2 : ℤ, B2 = R + nS := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℤ, Q = B2 - mX := ⟨_, rfl⟩
  rw [engine_Rf_core A hA _ _ _ _ _ _ (P := P) (Q := Q) (R := R) (S := S) (B0 := B0) (B1 := B1) (B2 := B2)
    (by tet_adm) (by tet_adm) (by tet_adm) (by tet_adm) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) hN hq]
  congr 1
  · rcases Nat.eq_zero_or_pos mX with h0 | h0
    · have c0 : tetC1 (A ^ 2) R S P Q B2 B0 B1 = 0 := by
        unfold tetC1; rw [show B2 - Q = 0 by omega, qn_zero]; simp
      rw [c0, h0, engine_qint_zero]; simp
    · rw [tet_eq_tetZ_int A _ _ _ _ _ _ (P := P - 1) (Q := Q) (R := R - 1) (S := S - 1) (B0 := B0 - 1)
          (B1 := B1 - 1) (B2 := B2 - 1) (by tet_adm) (by tet_adm) (by tet_adm) (by tet_adm) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega),
        tetZ_swap_pairs (A ^ 2) (R - 1) (S - 1) (P - 1) Q (B2 - 1) (B0 - 1) (B1 - 1)]
      congr 1
      unfold tetC1
      simp only [Table.engine_qint_eq']
      rw [mul_comm (qn _ (S + P - B1)), mul_comm (qn _ (P + 1))]
      congr <;> omega
  · by_cases h0 : mR = 0 ∨ pS = 0
    · have c0 : tetC2 (A ^ 2) R S P Q B2 B0 B1 = 0 := by
        unfold tetC2
        rcases h0 with h0 | h0
        · rw [show B0 - P = 0 by omega, qn_zero]; simp
        · rw [show B1 - P = 0 by omega, qn_zero]; simp
      rw [c0]
      rcases h0 with h0 | h0 <;> rw [h0, engine_qint_zero] <;> simp
    · have hmR : 1 ≤ mR := by omega
      have hpS : 1 ≤ pS := by omega
      clear h0
      obtain ⟨f', hf'⟩ : ∃ f', nR + mR = f' + 2 := ⟨nR + mR - 2, by omega⟩
      rw [show nR + mR - 2 = f' by omega, show nR + mR - 1 = f' + 1 by omega]
      rw [tet_eq_tetZ_int A (pX + mX) (pR + mR) (nX + pX) (nS + pS) (nX + mX) f' (P := P) (Q := Q)
          (R := R - 1) (S := S - 1) (B0 := B0 - 1) (B1 := B1 - 1) (B2 := B2) (by tet_adm) (by tet_adm) (by tet_adm) (by tet_adm) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega),
        tetZ_swap_pairs (A ^ 2) (R - 1) (S - 1) P Q B2 (B0 - 1) (B1 - 1)]
      congr 1
      unfold tetC2
      simp only [Table.engine_qint_eq']
      congr <;> omega

set_option maxHeartbeats 1600000 in
/-- **E5, recursion on `a` at `mS = 0`, colours free.** Vertices `X = (mX, nX, pX)`, `R = (mR, nR, pR)`,
`S = (0, nS, pS)`, with `mX, nR ≥ 1`. The first term is absent (`[mS] = [0]`); a vanishing `pX` or `pR` kills
the second, so then `Tet = 0`. -/
theorem engine_Ra_gen (A : K) (hA : A ≠ 0) (mX nX pX mR nR pR nS pS : ℕ)
    (ha : pX + mX = nR + pR) (hd : nX + mX = nS) (hf : nR + mR = pS) (hj : 1 ≤ mX) (hβ : 1 ≤ nR)
    (hY : Engine.adm (pR + mR) (nS + pS) (nX + pX) = true) (N : ℕ)
    (hN : pX + mX + 1 ≤ N ∧ pR + mR + 1 ≤ N ∧ nX + pX + 1 ≤ N ∧ nS + pS + 1 ≤ N ∧ nX + mX + 1 ≤ N ∧
      nR + mR + 1 ≤ N)
    (hq : ∀ j, 1 ≤ j → j ≤ N → Engine.qint A j ≠ 0) :
    Engine.tet A (pX + mX) (pR + mR) (nX + pX) (nS + pS) (nX + mX) (nR + mR) =
      Engine.qint A pX * Engine.qint A pR / (Engine.qint A (pX + mX) * Engine.qint A (pX + mX - 1)) *
        Engine.tet A (pX + mX - 2) (pR + mR) (nX + pX) (nS + pS) (nX + mX) (nR + mR) := by
  have hY' := (Engine.adm_iff _ _ _).1 hY
  obtain ⟨P, hP⟩ : ∃ P : ℤ, P = nX + pX + mX := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : ℤ, R = nR + pR + mR := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : ℤ, S = nS + pS := ⟨_, rfl⟩
  obtain ⟨B0, hB0⟩ : ∃ B0 : ℤ, B0 = P + mR := ⟨_, rfl⟩
  obtain ⟨B1, hB1⟩ : ∃ B1 : ℤ, B1 = P + pS := ⟨_, rfl⟩
  obtain ⟨B2, hB2⟩ : ∃ B2 : ℤ, B2 = R + nS := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℤ, Q = B0 := ⟨_, rfl⟩
  rw [engine_Ra_core A hA _ _ _ _ _ _ (P := P) (Q := Q) (R := R) (S := S) (B0 := B0) (B1 := B1) (B2 := B2)
    (by tet_adm) (by tet_adm) (by tet_adm) (by tet_adm) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) hN hq, tetZ_T1_zero (A ^ 2) (show B0 = Q by omega),
    mul_zero, zero_add]
  by_cases h0 : pX = 0 ∨ pR = 0
  · have c0 : tetC2 (A ^ 2) P R S Q B0 B1 B2 = 0 := by
      unfold tetC2
      rcases h0 with h0 | h0
      · rw [show B1 - S = 0 by omega, qn_zero]; simp
      · rw [show B2 - S = 0 by omega, qn_zero]; simp
    rw [c0]
    rcases h0 with h0 | h0 <;> rw [h0, engine_qint_zero] <;> simp
  · have hpX : 1 ≤ pX := by omega
    have hpR : 1 ≤ pR := by omega
    clear h0
    obtain ⟨a', ha'⟩ : ∃ a', pX + mX = a' + 2 := ⟨pX + mX - 2, by omega⟩
    rw [show pX + mX - 2 = a' by omega, show pX + mX - 1 = a' + 1 by omega]
    rw [tet_eq_tetZ_int A a' (pR + mR) (nX + pX) (nS + pS) (nX + mX) (nR + mR) (P := P - 1) (Q := Q)
        (R := R - 1) (S := S) (B0 := B0) (B1 := B1 - 1) (B2 := B2 - 1) (by tet_adm) (by tet_adm) (by tet_adm)
        (by tet_adm) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      tetZ_swap_a23 (A ^ 2) (P - 1) (R - 1) Q S B0 (B2 - 1) (B1 - 1),
      tetZ_swap_a34 (A ^ 2) (P - 1) (R - 1) S Q B0 (B1 - 1) (B2 - 1)]
    congr 1
    unfold tetC2
    simp only [Table.engine_qint_eq']
    congr <;> omega

set_option maxHeartbeats 1600000 in
/-- **E5, recursion on `d` at `nR = 0`, colours free.** Vertices `X = (mX, nX, pX)`, `R = (mR, 0, pR)`,
`S = (mS, nS, pS)`, with `mX, mS ≥ 1`. The first term is absent (`[nR] = [0]`); a vanishing `nX` or `nS` kills
the second, so then `Tet = 0`. -/
theorem engine_Rd_gen (A : K) (hA : A ≠ 0) (mX nX pX mR pR mS nS pS : ℕ)
    (ha : pX + mX = pR) (hd : nX + mX = nS + mS) (hf : mR = pS + mS) (hj : 1 ≤ mX) (hβ : 1 ≤ mS)
    (hY : Engine.adm (pR + mR) (nS + pS) (nX + pX) = true) (N : ℕ)
    (hN : pX + mX + 1 ≤ N ∧ pR + mR + 1 ≤ N ∧ nX + pX + 1 ≤ N ∧ nS + pS + 1 ≤ N ∧ nX + mX + 1 ≤ N ∧
      mR + 1 ≤ N)
    (hq : ∀ j, 1 ≤ j → j ≤ N → Engine.qint A j ≠ 0) :
    Engine.tet A (pX + mX) (pR + mR) (nX + pX) (nS + pS) (nX + mX) mR =
      Engine.qint A nX * Engine.qint A nS / (Engine.qint A (nX + mX) * Engine.qint A (nX + mX - 1)) *
        Engine.tet A (pX + mX) (pR + mR) (nX + pX) (nS + pS) (nX + mX - 2) mR := by
  have hY' := (Engine.adm_iff _ _ _).1 hY
  obtain ⟨P, hP⟩ : ∃ P : ℤ, P = nX + pX + mX := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : ℤ, R = pR + mR := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : ℤ, S = nS + pS + mS := ⟨_, rfl⟩
  obtain ⟨B0, hB0⟩ : ∃ B0 : ℤ, B0 = P + mR := ⟨_, rfl⟩
  obtain ⟨B1, hB1⟩ : ∃ B1 : ℤ, B1 = P + pS := ⟨_, rfl⟩
  obtain ⟨B2, hB2⟩ : ∃ B2 : ℤ, B2 = R + nS := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℤ, Q = B1 := ⟨_, rfl⟩
  rw [engine_Rd_core A hA _ _ _ _ _ _ (P := P) (Q := Q) (R := R) (S := S) (B0 := B0) (B1 := B1) (B2 := B2)
    (by tet_adm) (by tet_adm) (by tet_adm) (by tet_adm) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) hN hq, tetZ_T1_zero (A ^ 2) (show B1 = Q by omega),
    mul_zero, zero_add]
  by_cases h0 : nX = 0 ∨ nS = 0
  · have c0 : tetC2 (A ^ 2) P S R Q B1 B0 B2 = 0 := by
      unfold tetC2
      rcases h0 with h0 | h0
      · rw [show B0 - R = 0 by omega, qn_zero]; simp
      · rw [show B2 - R = 0 by omega, qn_zero]; simp
    rw [c0]
    rcases h0 with h0 | h0 <;> rw [h0, engine_qint_zero] <;> simp
  · have hnX : 1 ≤ nX := by omega
    have hnS : 1 ≤ nS := by omega
    clear h0
    obtain ⟨d', hd'⟩ : ∃ d', nX + mX = d' + 2 := ⟨nX + mX - 2, by omega⟩
    rw [show nX + mX - 2 = d' by omega, show nX + mX - 1 = d' + 1 by omega]
    rw [tet_eq_tetZ_int A (pX + mX) (pR + mR) (nX + pX) (nS + pS) d' mR (P := P - 1) (Q := Q)
        (R := R) (S := S - 1) (B0 := B0 - 1) (B1 := B1) (B2 := B2 - 1) (by tet_adm) (by tet_adm) (by tet_adm)
        (by tet_adm) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      tetZ_swap_a23 (A ^ 2) (P - 1) R Q (S - 1) (B0 - 1) (B2 - 1) B1,
      tetZ_swap_a34 (A ^ 2) (P - 1) R (S - 1) Q (B0 - 1) B1 (B2 - 1),
      tetZ_swap_a23 (A ^ 2) (P - 1) (S - 1) R Q B1 (B0 - 1) (B2 - 1)]
    congr 1
    unfold tetC2
    simp only [Table.engine_qint_eq']
    congr <;> omega

/-- **E5, the recursion on the edge `f`** (colour pattern of `HX_Rf`). -/
theorem engine_Rf (A : K) (hA : A ≠ 0) (n1 p1 m1 n2 p2 m2 n3 p3 m3 : ℕ)
    (hd : n1 + m1 = n3 + m3) (ha : p1 + m1 = n2 + p2) (hf : n2 + m2 = p3 + m3)
    (hY : Engine.adm (p2 + m2 + 1) (n3 + p3 + 1) (n1 + p1) = true) (N : ℕ)
    (hN : p1 + m1 + 2 ≤ N ∧ p2 + m2 + 2 ≤ N ∧ n1 + p1 + 1 ≤ N ∧ n3 + p3 + 2 ≤ N ∧ n1 + m1 + 2 ≤ N ∧
      n2 + m2 + 3 ≤ N)
    (hq : ∀ j, 1 ≤ j → j ≤ N → Engine.qint A j ≠ 0) :
    Engine.tet A (p1 + m1 + 1) (p2 + m2 + 1) (n1 + p1) (n3 + p3 + 1) (n1 + m1 + 1) (n2 + m2 + 2) =
      -(Engine.qint A (m1 + 1) * Engine.qint A (m1 + n1 + p1 + 1 + 1)) /
          (Engine.qint A (m1 + p1 + 1) * Engine.qint A (m1 + n1 + 1)) *
        Engine.tet A (p1 + m1) (p2 + m2 + 1) (n1 + p1) (n3 + p3 + 1) (n1 + m1) (n2 + m2 + 1) +
      Engine.qint A (m2 + 1) * Engine.qint A (p3 + 1) / (Engine.qint A (n2 + m2 + 2) * Engine.qint A (n2 + m2 + 1)) *
        Engine.tet A (p1 + m1 + 1) (p2 + m2 + 1) (n1 + p1) (n3 + p3 + 1) (n1 + m1 + 1) (n2 + m2) := by
  have hY' := (Engine.adm_iff _ _ _).1 hY
  obtain ⟨P, hP⟩ : ∃ P : ℤ, P = n1 + p1 + m1 + 1 := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℤ, Q = n1 + p1 + m1 + p3 + 1 - n2 := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : ℤ, R = n2 + p2 + m2 + 2 := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : ℤ, S = n3 + p3 + m3 + 2 := ⟨_, rfl⟩
  obtain ⟨B0, hB0⟩ : ∃ B0 : ℤ, B0 = n1 + p1 + m1 + m2 + 2 := ⟨_, rfl⟩
  obtain ⟨B1, hB1⟩ : ∃ B1 : ℤ, B1 = n1 + p1 + m1 + p3 + 2 := ⟨_, rfl⟩
  obtain ⟨B2, hB2⟩ : ∃ B2 : ℤ, B2 = n2 + p2 + m2 + n3 + 2 := ⟨_, rfl⟩
  rw [tet_eq_tetZ_int A _ _ _ _ _ _ (P := P) (Q := Q) (R := R) (S := S) (B0 := B0) (B1 := B1) (B2 := B2)
      (by tet_adm) (by tet_adm) (by tet_adm) (by tet_adm) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega),
    tetZ_swap_pairs (A ^ 2) R S P Q B2 B0 B1,
    tetZ_rec (A ^ 2) (pow_ne_zero 2 hA) (generic_of_qint A hq) R S P Q B2 B0 B1 (by omega) (by omega)
      (by omega) (by omega) (by tet_lists) (by tet_lists) (by tet_lists) (by omega),
    tet_eq_tetZ_int A _ _ _ _ _ _ (P := P - 1) (Q := Q) (R := R - 1) (S := S - 1) (B0 := B0 - 1) (B1 := B1 - 1)
      (B2 := B2 - 1) (by tet_adm) (by tet_adm) (by tet_adm) (by tet_adm) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega),
    tetZ_swap_pairs (A ^ 2) (R - 1) (S - 1) (P - 1) Q (B2 - 1) (B0 - 1) (B1 - 1),
    tet_eq_tetZ_int A _ _ _ _ _ _ (P := P) (Q := Q) (R := R - 1) (S := S - 1) (B0 := B0 - 1) (B1 := B1 - 1)
      (B2 := B2) (by tet_adm) (by tet_adm) (by tet_adm) (by tet_adm) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega),
    tetZ_swap_pairs (A ^ 2) (R - 1) (S - 1) P Q B2 (B0 - 1) (B1 - 1)]
  congr 2
  · unfold tetC1
    simp only [Table.engine_qint_eq']
    rw [mul_comm (qn _ (S + P - B1)), mul_comm (qn _ (P + 1))]
    congr <;> omega
  · unfold tetC2
    simp only [Table.engine_qint_eq']
    congr <;> omega

/-- **E5, the recursion on the edge `a`** (colour pattern of `HX_Ra`: `X = (m1+1, n1, p1+1)`,
`R = (m2, n2+1, p2+1)`, `S = (0, n3, p3)`). -/
theorem engine_Ra (A : K) (hA : A ≠ 0) (n1 p1 m1 n2 p2 m2 n3 p3 : ℕ)
    (ha : p1 + m1 = n2 + p2) (hd : n1 + m1 + 1 = n3) (hf : n2 + m2 + 1 = p3)
    (hY : Engine.adm (p2 + m2 + 1) (n3 + p3) (n1 + p1 + 1) = true) (N : ℕ)
    (hN : p1 + m1 + 3 ≤ N ∧ p2 + m2 + 2 ≤ N ∧ n1 + p1 + 2 ≤ N ∧ n3 + p3 + 1 ≤ N ∧ n1 + m1 + 2 ≤ N ∧
      n2 + m2 + 2 ≤ N)
    (hq : ∀ j, 1 ≤ j → j ≤ N → Engine.qint A j ≠ 0) :
    Engine.tet A (p1 + m1 + 2) (p2 + m2 + 1) (n1 + p1 + 1) (n3 + p3) (n1 + m1 + 1) (n2 + m2 + 1) =
      Engine.qint A (p1 + 1) * Engine.qint A (p2 + 1) / (Engine.qint A (p1 + m1 + 2) * Engine.qint A (p1 + m1 + 1)) *
        Engine.tet A (p1 + m1) (p2 + m2 + 1) (n1 + p1 + 1) (n3 + p3) (n1 + m1 + 1) (n2 + m2 + 1) := by
  have h := engine_Ra_gen A hA (m1 + 1) n1 (p1 + 1) m2 (n2 + 1) (p2 + 1) n3 p3 (by omega) (by omega) (by omega)
    (by omega) (by omega) (by rw [Engine.adm_iff] at hY ⊢; omega) N (by omega) hq
  simp only [show p1 + 1 + (m1 + 1) - 2 = p1 + m1 by omega, show p1 + 1 + (m1 + 1) - 1 = p1 + m1 + 1 by omega] at h
  ring_nf at h ⊢
  exact h

/-- **E5, the recursion on the edge `d`** (colour pattern of `HX_Rd`: `X = (m1+1, n1+1, p1)`,
`R = (m2, 0, p2)`, `S = (m3+1, n3+1, p3)`). -/
theorem engine_Rd (A : K) (hA : A ≠ 0) (n1 p1 m1 p2 m2 n3 p3 m3 : ℕ)
    (ha : p1 + m1 + 1 = p2) (hd : n1 + m1 = n3 + m3) (hf : m2 = p3 + m3 + 1)
    (hY : Engine.adm (p2 + m2) (n3 + p3 + 1) (n1 + p1 + 1) = true) (N : ℕ)
    (hN : p1 + m1 + 2 ≤ N ∧ p2 + m2 + 1 ≤ N ∧ n1 + p1 + 2 ≤ N ∧ n3 + p3 + 2 ≤ N ∧ n1 + m1 + 3 ≤ N ∧
      m2 + 1 ≤ N)
    (hq : ∀ j, 1 ≤ j → j ≤ N → Engine.qint A j ≠ 0) :
    Engine.tet A (p1 + m1 + 1) (p2 + m2) (n1 + p1 + 1) (n3 + p3 + 1) (n1 + m1 + 2) m2 =
      Engine.qint A (n1 + 1) * Engine.qint A (n3 + 1) / (Engine.qint A (n1 + m1 + 2) * Engine.qint A (n1 + m1 + 1)) *
        Engine.tet A (p1 + m1 + 1) (p2 + m2) (n1 + p1 + 1) (n3 + p3 + 1) (n1 + m1) m2 := by
  have h := engine_Rd_gen A hA (m1 + 1) (n1 + 1) p1 m2 p2 (m3 + 1) (n3 + 1) p3 (by omega) (by omega) (by omega)
    (by omega) (by omega) (by rw [Engine.adm_iff] at hY ⊢; omega) N (by omega) hq
  simp only [show n1 + 1 + (m1 + 1) - 2 = n1 + m1 by omega, show n1 + 1 + (m1 + 1) - 1 = n1 + m1 + 1 by omega] at h
  ring_nf at h ⊢
  exact h

/-! ### The zero variants in the colour patterns of `HX_Rf`, `HX_Ra`, `HX_Rd` -/

/-- `R_f` with `X`'s colour `m` equal to `0`: the `kappa` term is absent. -/
theorem engine_Rf_m1zero (A : K) (hA : A ≠ 0) (n1 p1 n2 p2 m2 n3 p3 m3 : ℕ)
    (hd : n1 = n3 + m3 + 1) (ha : p1 = n2 + p2 + 1) (hf : n2 + m2 = p3 + m3)
    (hY : Engine.adm (p2 + m2 + 1) (n3 + p3 + 1) (n1 + p1) = true) (N : ℕ)
    (hN : p1 + 1 ≤ N ∧ p2 + m2 + 2 ≤ N ∧ n1 + p1 + 1 ≤ N ∧ n3 + p3 + 2 ≤ N ∧ n1 + 1 ≤ N ∧ n2 + m2 + 3 ≤ N)
    (hq : ∀ j, 1 ≤ j → j ≤ N → Engine.qint A j ≠ 0) :
    Engine.tet A p1 (p2 + m2 + 1) (n1 + p1) (n3 + p3 + 1) n1 (n2 + m2 + 2) =
      Engine.qint A (m2 + 1) * Engine.qint A (p3 + 1) / (Engine.qint A (n2 + m2 + 2) * Engine.qint A (n2 + m2 + 1)) *
        Engine.tet A p1 (p2 + m2 + 1) (n1 + p1) (n3 + p3 + 1) n1 (n2 + m2) := by
  have h := engine_Rf_gen A hA 0 n1 p1 (m2 + 1) (n2 + 1) p2 (m3 + 1) n3 (p3 + 1) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by rw [Engine.adm_iff] at hY ⊢; omega) N (by omega) hq
  simp only [show n2 + 1 + (m2 + 1) - 2 = n2 + m2 by omega, show n2 + 1 + (m2 + 1) - 1 = n2 + m2 + 1 by omega,
    engine_qint_zero, zero_mul, neg_zero, zero_div, zero_add] at h
  ring_nf at h ⊢
  exact h

/-- `R_f` with `R`'s colour `m` equal to `0`: the second term is absent. -/
theorem engine_Rf_m2zero (A : K) (hA : A ≠ 0) (n1 p1 m1 n2 p2 n3 p3 m3 : ℕ)
    (hd : n1 + m1 = n3 + m3) (ha : p1 + m1 = n2 + p2) (hf : n2 = p3 + m3 + 1)
    (hY : Engine.adm p2 (n3 + p3 + 1) (n1 + p1) = true) (N : ℕ)
    (hN : p1 + m1 + 2 ≤ N ∧ p2 + 1 ≤ N ∧ n1 + p1 + 1 ≤ N ∧ n3 + p3 + 2 ≤ N ∧ n1 + m1 + 2 ≤ N ∧ n2 + 2 ≤ N)
    (hq : ∀ j, 1 ≤ j → j ≤ N → Engine.qint A j ≠ 0) :
    Engine.tet A (p1 + m1 + 1) p2 (n1 + p1) (n3 + p3 + 1) (n1 + m1 + 1) (n2 + 1) =
      -(Engine.qint A (m1 + 1) * Engine.qint A (m1 + n1 + p1 + 1 + 1)) /
          (Engine.qint A (m1 + p1 + 1) * Engine.qint A (m1 + n1 + 1)) *
        Engine.tet A (p1 + m1) p2 (n1 + p1) (n3 + p3 + 1) (n1 + m1) n2 := by
  have h := engine_Rf_gen A hA (m1 + 1) n1 p1 0 (n2 + 1) p2 (m3 + 1) n3 (p3 + 1) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by rw [Engine.adm_iff] at hY ⊢; omega) N (by omega) hq
  simp only [show p1 + (m1 + 1) - 1 = p1 + m1 by omega, show n1 + (m1 + 1) - 1 = n1 + m1 by omega,
    show n2 + 1 + 0 - 1 = n2 by omega, engine_qint_zero, zero_mul, zero_div, add_zero] at h
  ring_nf at h ⊢
  exact h

/-- `R_f` with `S`'s colour `p` equal to `0`: the second term is absent. -/
theorem engine_Rf_p3zero (A : K) (hA : A ≠ 0) (n1 p1 m1 n2 p2 m2 n3 m3 : ℕ)
    (hd : n1 + m1 = n3 + m3) (ha : p1 + m1 = n2 + p2) (hf : n2 + m2 + 1 = m3)
    (hY : Engine.adm (p2 + m2 + 1) n3 (n1 + p1) = true) (N : ℕ)
    (hN : p1 + m1 + 2 ≤ N ∧ p2 + m2 + 2 ≤ N ∧ n1 + p1 + 1 ≤ N ∧ n3 + 1 ≤ N ∧ n1 + m1 + 2 ≤ N ∧ n2 + m2 + 3 ≤ N)
    (hq : ∀ j, 1 ≤ j → j ≤ N → Engine.qint A j ≠ 0) :
    Engine.tet A (p1 + m1 + 1) (p2 + m2 + 1) (n1 + p1) n3 (n1 + m1 + 1) (n2 + m2 + 2) =
      -(Engine.qint A (m1 + 1) * Engine.qint A (m1 + n1 + p1 + 1 + 1)) /
          (Engine.qint A (m1 + p1 + 1) * Engine.qint A (m1 + n1 + 1)) *
        Engine.tet A (p1 + m1) (p2 + m2 + 1) (n1 + p1) n3 (n1 + m1) (n2 + m2 + 1) := by
  have h := engine_Rf_gen A hA (m1 + 1) n1 p1 (m2 + 1) (n2 + 1) p2 (m3 + 1) n3 0 (by omega) (by omega) (by omega)
    (by omega) (by omega) (by rw [Engine.adm_iff] at hY ⊢; omega) N (by omega) hq
  simp only [show p1 + (m1 + 1) - 1 = p1 + m1 by omega, show n1 + (m1 + 1) - 1 = n1 + m1 by omega,
    show n2 + 1 + (m2 + 1) - 1 = n2 + m2 + 1 by omega, engine_qint_zero, mul_zero, zero_mul, zero_div,
    add_zero] at h
  ring_nf at h ⊢
  exact h

/-- `R_a` with `X`'s colour `p` equal to `0`: `Tet = 0`. -/
theorem engine_Ra_p1zero (A : K) (hA : A ≠ 0) (n1 m1 n2 p2 m2 n3 p3 : ℕ)
    (ha : m1 = n2 + p2 + 1) (hd : n1 + m1 + 1 = n3) (hf : n2 + m2 + 1 = p3)
    (hY : Engine.adm (p2 + m2 + 1) (n3 + p3) n1 = true) (N : ℕ)
    (hN : m1 + 2 ≤ N ∧ p2 + m2 + 2 ≤ N ∧ n1 + 1 ≤ N ∧ n3 + p3 + 1 ≤ N ∧ n1 + m1 + 2 ≤ N ∧ n2 + m2 + 2 ≤ N)
    (hq : ∀ j, 1 ≤ j → j ≤ N → Engine.qint A j ≠ 0) :
    Engine.tet A (m1 + 1) (p2 + m2 + 1) n1 (n3 + p3) (n1 + m1 + 1) (n2 + m2 + 1) = 0 := by
  have h := engine_Ra_gen A hA (m1 + 1) n1 0 m2 (n2 + 1) (p2 + 1) n3 p3 (by omega) (by omega) (by omega)
    (by omega) (by omega) (by rw [Engine.adm_iff] at hY ⊢; omega) N (by omega) hq
  simp only [engine_qint_zero, zero_mul, zero_div, zero_add, add_zero] at h
  ring_nf at h ⊢
  exact h

/-- `R_a` with `R`'s colour `p` equal to `0`: `Tet = 0`. -/
theorem engine_Ra_p2zero (A : K) (hA : A ≠ 0) (n1 p1 m1 n2 m2 n3 p3 : ℕ)
    (ha : p1 + m1 + 1 = n2) (hd : n1 + m1 + 1 = n3) (hf : n2 + m2 + 1 = p3)
    (hY : Engine.adm m2 (n3 + p3) (n1 + p1 + 1) = true) (N : ℕ)
    (hN : p1 + m1 + 3 ≤ N ∧ m2 + 1 ≤ N ∧ n1 + p1 + 2 ≤ N ∧ n3 + p3 + 1 ≤ N ∧ n1 + m1 + 2 ≤ N ∧ n2 + m2 + 2 ≤ N)
    (hq : ∀ j, 1 ≤ j → j ≤ N → Engine.qint A j ≠ 0) :
    Engine.tet A (p1 + m1 + 2) m2 (n1 + p1 + 1) (n3 + p3) (n1 + m1 + 1) (n2 + m2 + 1) = 0 := by
  have h := engine_Ra_gen A hA (m1 + 1) n1 (p1 + 1) m2 (n2 + 1) 0 n3 p3 (by omega) (by omega) (by omega)
    (by omega) (by omega) (by rw [Engine.adm_iff] at hY ⊢; omega) N (by omega) hq
  simp only [engine_qint_zero, mul_zero, zero_mul, zero_div, zero_add] at h
  ring_nf at h ⊢
  exact h

/-- `R_d` with `X`'s colour `n` equal to `0`: `Tet = 0`. -/
theorem engine_Rd_n1zero (A : K) (hA : A ≠ 0) (p1 m1 p2 m2 n3 p3 m3 : ℕ)
    (ha : p1 + m1 + 1 = p2) (hd : m1 = n3 + m3 + 1) (hf : m2 = p3 + m3 + 1)
    (hY : Engine.adm (p2 + m2) (n3 + p3 + 1) p1 = true) (N : ℕ)
    (hN : p1 + m1 + 2 ≤ N ∧ p2 + m2 + 1 ≤ N ∧ p1 + 1 ≤ N ∧ n3 + p3 + 2 ≤ N ∧ m1 + 2 ≤ N ∧ m2 + 1 ≤ N)
    (hq : ∀ j, 1 ≤ j → j ≤ N → Engine.qint A j ≠ 0) :
    Engine.tet A (p1 + m1 + 1) (p2 + m2) p1 (n3 + p3 + 1) (m1 + 1) m2 = 0 := by
  have h := engine_Rd_gen A hA (m1 + 1) 0 p1 m2 p2 (m3 + 1) (n3 + 1) p3 (by omega) (by omega) (by omega)
    (by omega) (by omega) (by rw [Engine.adm_iff] at hY ⊢; omega) N (by omega) hq
  simp only [engine_qint_zero, zero_mul, zero_div, zero_add] at h
  ring_nf at h ⊢
  exact h

/-- `R_d` with `S`'s colour `n` equal to `0`: `Tet = 0`. -/
theorem engine_Rd_n3zero (A : K) (hA : A ≠ 0) (n1 p1 m1 p2 m2 p3 m3 : ℕ)
    (ha : p1 + m1 + 1 = p2) (hd : m3 = n1 + m1 + 1) (hf : m2 = p3 + m3 + 1)
    (hY : Engine.adm (p2 + m2) p3 (n1 + p1 + 1) = true) (N : ℕ)
    (hN : p1 + m1 + 2 ≤ N ∧ p2 + m2 + 1 ≤ N ∧ n1 + p1 + 2 ≤ N ∧ p3 + 1 ≤ N ∧ n1 + m1 + 3 ≤ N ∧ m2 + 1 ≤ N)
    (hq : ∀ j, 1 ≤ j → j ≤ N → Engine.qint A j ≠ 0) :
    Engine.tet A (p1 + m1 + 1) (p2 + m2) (n1 + p1 + 1) p3 (n1 + m1 + 2) m2 = 0 := by
  have h := engine_Rd_gen A hA (m1 + 1) (n1 + 1) p1 m2 p2 (m3 + 1) 0 p3 (by omega) (by omega) (by omega)
    (by omega) (by omega) (by rw [Engine.adm_iff] at hY ⊢; omega) N (by omega) hq
  simp only [engine_qint_zero, mul_zero, zero_mul, zero_div, zero_add] at h
  ring_nf at h ⊢
  exact h

end TLC
end JonesRec

#print axioms JonesRec.TLC.engine_Rf_gen
#print axioms JonesRec.TLC.engine_Ra_gen
#print axioms JonesRec.TLC.engine_Rd_gen
#print axioms JonesRec.TLC.engine_Rf
#print axioms JonesRec.TLC.engine_Ra
#print axioms JonesRec.TLC.engine_Rd
#print axioms JonesRec.TLC.engine_Rf_m1zero
#print axioms JonesRec.TLC.engine_Rf_m2zero
#print axioms JonesRec.TLC.engine_Rf_p3zero
#print axioms JonesRec.TLC.engine_Ra_p1zero
#print axioms JonesRec.TLC.engine_Ra_p2zero
#print axioms JonesRec.TLC.engine_Rd_n1zero
#print axioms JonesRec.TLC.engine_Rd_n3zero
