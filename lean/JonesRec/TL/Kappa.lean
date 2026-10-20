import Mathlib.Tactic.LinearCombination
import JonesRec.JonesWenzl

/-!
# The scalars of the theta recursion: `rho`, `kappa`, and the engine's `q`-lemmas

The theta net `theta m n p` (vertex labels `a = p + m`, `b = n + m`, `c = n + p`) is computed in `Theta.lean` by
capping off the innermost cup of the vertex one level at a time: `cap ∘ V (m + 1) = kappa (m + 1) • V m`. This file
holds the scalar side of that recursion, with no diagrams in it.

* `rho k = Δ (k - 1) / Δ k` (`rho 0 = 0`) is the Wenzl coefficient of `f (k + 1) = f k - rho k • f k e_k f k`;
* `kappa` is the cap coefficient, `kappa (m + 1) = δ - rho (p + m) - rho (n + m) + rho (p + m) rho (n + m) kappa m`,
  the two `rho`'s being those of the labels `a = p + m`, `b = n + m` of the vertex being landed on;
* the Chebyshev product identity `Δ (x + 1) Δ (y + 1) - Δ x Δ y = Δ (x + y + 2)` gives the closed form
  `kappa (m + 1) Δ (p + m) Δ (n + m) = Δ m Δ (m + 1 + n + p)` (`kappa_succ_mul`);
* in the engine's variable (`Δ k = (-1)^k [k + 1]`, `Δ_eq_loop'`) this is
  `kappa (m + 1) = -[m + 1][m + n + p + 2] / ([m + p + 1][m + n + 1])` (`kappa_engine`), which is exactly the ratio
  `Engine.theta A (m + 1 + p) (m + 1 + n) (n + p) / Engine.theta A (m + p) (m + n) (n + p)` (`theta_engine_succ`),
  with `Engine.theta A p n (n + p) = loop A (n + p)` at the bottom (`theta_engine_zero`).

Everything is stated with `Engine.qint`/`Engine.qfact` as atoms: `qfact (k + 1) = qfact k * qint (k + 1)` is peeled by
`simp only [Engine.qfact]` and `field_simp`/`ring` finish; no expansion in `v = A²` is needed. The only hypotheses are
the nonvanishing of the relevant `Δ`'s (equivalently of the quantum integers), `A ≠ 0`, and `A² - A⁻² ≠ 0`.
-/

namespace JonesRec
namespace TLC

variable {K : Type*} [Field K]

open JW

/-! ### The coefficients -/

/-- `rho k = Δ (k - 1) / Δ k`, with `rho 0 = 0` (`Δ (-1) = 0`): the Wenzl coefficient of `f (k + 1)`. -/
noncomputable def rho (δ : K) : ℕ → K
  | 0 => 0
  | k + 1 => JW.Δ δ k / JW.Δ δ (k + 1)

/-- `kappa (m + 1) = δ - rho (p + m) - rho (n + m) + rho (p + m) rho (n + m) kappa m`, `kappa 0 = 0`. -/
noncomputable def kappa (δ : K) (n p : ℕ) : ℕ → K
  | 0 => 0
  | m + 1 => δ - rho δ (p + m) - rho δ (n + m) + rho δ (p + m) * rho δ (n + m) * kappa δ n p m

@[simp] theorem rho_zero (δ : K) : rho δ 0 = 0 := rfl

theorem rho_succ (δ : K) (k : ℕ) : rho δ (k + 1) = JW.Δ δ k / JW.Δ δ (k + 1) := rfl

@[simp] theorem kappa_zero (δ : K) (n p : ℕ) : kappa δ n p 0 = 0 := rfl

theorem kappa_succ (δ : K) (n p m : ℕ) : kappa δ n p (m + 1)
    = δ - rho δ (p + m) - rho δ (n + m) + rho δ (p + m) * rho δ (n + m) * kappa δ n p m := rfl

/-! ### The Chebyshev product identity -/

/-- `Δ (x + 1) Δ (y + 1) - Δ x Δ y = Δ (x + y + 2)`. -/
theorem Δ_prod (δ : K) (x y : ℕ) : Δ δ (x + 1) * Δ δ (y + 1) - Δ δ x * Δ δ y = Δ δ (x + y + 2) := by
  induction y generalizing x with
  | zero => rw [Δ_one, Δ_zero, Δ_add_two]; ring
  | succ y ih =>
    have h := ih (x + 1)
    have h1 : Δ δ (x + 1 + 1) = δ * Δ δ (x + 1) - Δ δ x := Δ_add_two δ x
    have h2 : Δ δ (y + 1 + 1) = δ * Δ δ (y + 1) - Δ δ y := Δ_add_two δ y
    rw [h1, show x + 1 + y + 2 = x + (y + 1) + 2 by omega] at h
    rw [h2]
    linear_combination h

/-! ### The closed form of `kappa` -/

/-- `kappa (m + 1) Δ (p + m) Δ (n + m) = Δ m Δ (m + 1 + n + p)`. -/
theorem kappa_succ_mul (δ : K) (n p m : ℕ) (hp : ∀ k, k ≤ p + m → Δ δ k ≠ 0)
    (hn : ∀ k, k ≤ n + m → Δ δ k ≠ 0) :
    kappa δ n p (m + 1) * (Δ δ (p + m) * Δ δ (n + m)) = Δ δ m * Δ δ (m + 1 + n + p) := by
  induction m with
  | zero =>
    show (δ - rho δ (p + 0) - rho δ (n + 0) + rho δ (p + 0) * rho δ (n + 0) * 0) *
      (Δ δ (p + 0) * Δ δ (n + 0)) = Δ δ 0 * Δ δ (0 + 1 + n + p)
    simp only [mul_zero, add_zero, Δ_zero, one_mul, Nat.zero_add]
    match p, n, hp, hn with
    | 0, 0, _, _ => simp [rho]
    | p + 1, 0, hp, _ =>
      have h := hp (p + 1) (by omega)
      simp only [rho, Δ_zero, sub_zero, mul_one, show 1 + 0 + (p + 1) = p + 2 by omega, Δ_add_two]
      field_simp
    | 0, n + 1, _, hn =>
      have h := hn (n + 1) (by omega)
      simp only [rho, Δ_zero, sub_zero, one_mul, show 1 + (n + 1) + 0 = n + 2 by omega, Δ_add_two]
      field_simp
    | p + 1, n + 1, hp, hn =>
      have h1 := hp (p + 1) (by omega)
      have h2 := hn (n + 1) (by omega)
      simp only [rho]
      have e : (δ - Δ δ p / Δ δ (p + 1) - Δ δ n / Δ δ (n + 1)) * (Δ δ (p + 1) * Δ δ (n + 1)) =
          δ * Δ δ (p + 1) * Δ δ (n + 1) - Δ δ p * Δ δ (n + 1) - Δ δ n * Δ δ (p + 1) := by
        field_simp
      rw [e, show 1 + (n + 1) + (p + 1) = p + 1 + n + 2 by omega]
      have h3 : Δ δ (p + 1 + 1) = δ * Δ δ (p + 1) - Δ δ p := Δ_add_two δ p
      have h4 := Δ_prod δ (p + 1) n
      linear_combination -(Δ δ (n + 1)) * h3 + h4
  | succ m ih =>
    have ih' := ih (fun k hk => hp k (by omega)) (fun k hk => hn k (by omega))
    have hpm : Δ δ (p + m + 1) ≠ 0 := hp _ (by omega)
    have hnm : Δ δ (n + m + 1) ≠ 0 := hn _ (by omega)
    show (δ - rho δ (p + (m + 1)) - rho δ (n + (m + 1)) +
        rho δ (p + (m + 1)) * rho δ (n + (m + 1)) * kappa δ n p (m + 1)) *
      (Δ δ (p + (m + 1)) * Δ δ (n + (m + 1))) = Δ δ (m + 1) * Δ δ (m + 1 + 1 + n + p)
    have r1 : rho δ (p + (m + 1)) = Δ δ (p + m) / Δ δ (p + m + 1) := rfl
    have r2 : rho δ (n + (m + 1)) = Δ δ (n + m) / Δ δ (n + m + 1) := rfl
    rw [r1, r2, show p + (m + 1) = p + m + 1 by omega, show n + (m + 1) = n + m + 1 by omega]
    have e : (δ - Δ δ (p + m) / Δ δ (p + m + 1) - Δ δ (n + m) / Δ δ (n + m + 1) +
        Δ δ (p + m) / Δ δ (p + m + 1) * (Δ δ (n + m) / Δ δ (n + m + 1)) * kappa δ n p (m + 1)) *
        (Δ δ (p + m + 1) * Δ δ (n + m + 1)) =
      δ * Δ δ (p + m + 1) * Δ δ (n + m + 1) - Δ δ (p + m) * Δ δ (n + m + 1) - Δ δ (n + m) * Δ δ (p + m + 1)
        + kappa δ n p (m + 1) * (Δ δ (p + m) * Δ δ (n + m)) := by
      field_simp
    rw [e, ih']
    have h1 : Δ δ (p + m + 2) = δ * Δ δ (p + m + 1) - Δ δ (p + m) := Δ_add_two δ (p + m)
    have h2 := Δ_prod δ (p + m + 1) (n + m)
    have h3 := Δ_prod δ m (m + 1 + n + p)
    rw [show p + m + 1 + (n + m) + 2 = m + (m + 1 + n + p) + 2 by omega] at h2
    rw [show m + 1 + 1 + n + p = m + 1 + n + p + 1 by omega]
    linear_combination -(Δ δ (n + m + 1)) * h1 + h2 - h3

/-! ### In the engine's variable -/

section Engine

/-- `JW.Δ_eq_loop` with the loop value as a hypothesis, and without `DecidableEq`. -/
theorem Δ_eq_loop' (A : K) (hA : A ≠ 0) (h4 : A ^ (2 : ℤ) - A ^ (-2 : ℤ) ≠ 0) {δ : K}
    (hδ : δ = -(A ^ (2 : ℤ) + A ^ (-2 : ℤ))) (k : ℕ) : Δ δ k = Engine.loop A k := by
  classical
  subst hδ
  exact JW.Δ_eq_loop A hA h4 k

/-- Nonvanishing of the loop values below `L` is nonvanishing of the quantum integers `[1], …, [L]`. -/
theorem qint_ne_zero_of_Δ (A : K) (hA : A ≠ 0) (h4 : A ^ (2 : ℤ) - A ^ (-2 : ℤ) ≠ 0) {δ : K}
    (hδ : δ = -(A ^ (2 : ℤ) + A ^ (-2 : ℤ))) {L : ℕ} (hΔ : ∀ k, k < L → Δ δ k ≠ 0) :
    ∀ j, 1 ≤ j → j ≤ L → Engine.qint A j ≠ 0 := by
  intro j hj1 hj2
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  have h := hΔ k (by omega)
  rw [Δ_eq_loop' A hA h4 hδ k, Engine.loop] at h
  intro h0
  exact h (by rw [h0, mul_zero])

/-- Nonvanishing of `[1], …, [L]` is nonvanishing of `[k]!` for `k ≤ L`. -/
theorem qfact_ne_zero_of (A : K) {L : ℕ} (hq : ∀ j, 1 ≤ j → j ≤ L → Engine.qint A j ≠ 0) :
    ∀ k, k ≤ L → Engine.qfact A k ≠ 0
  | 0, _ => one_ne_zero
  | k + 1, hk => mul_ne_zero (qfact_ne_zero_of A hq k (by omega)) (hq (k + 1) (by omega) hk)

/-- **`kappa` in the engine's variable**: `kappa (m + 1) = -[m + 1][m + n + p + 2] / ([m + p + 1][m + n + 1])`. -/
theorem kappa_engine (A : K) (hA : A ≠ 0) (h4 : A ^ (2 : ℤ) - A ^ (-2 : ℤ) ≠ 0) {δ : K}
    (hδ : δ = -(A ^ (2 : ℤ) + A ^ (-2 : ℤ))) (n p m : ℕ)
    (hp : ∀ k, k ≤ p + m → Δ δ k ≠ 0) (hn : ∀ k, k ≤ n + m → Δ δ k ≠ 0) :
    kappa δ n p (m + 1) = -(Engine.qint A (m + 1) * Engine.qint A (m + n + p + 1 + 1)) /
      (Engine.qint A (m + p + 1) * Engine.qint A (m + n + 1)) := by
  have h := kappa_succ_mul δ n p m hp hn
  have hP := hp _ le_rfl
  have hN := hn _ le_rfl
  simp only [Δ_eq_loop' A hA h4 hδ, Engine.loop] at h hP hN
  rw [show p + m + 1 = m + p + 1 by omega, show m + 1 + n + p + 1 = m + n + p + 1 + 1 by omega] at h
  rw [show p + m + 1 = m + p + 1 by omega] at hP
  rw [show n + m + 1 = m + n + 1 by omega] at hN h
  have hX1 : Engine.qint A (m + p + 1) ≠ 0 := fun h0 => hP (by rw [h0, mul_zero])
  have hX2 : Engine.qint A (m + n + 1) ≠ 0 := fun h0 => hN (by rw [h0, mul_zero])
  have hs : ((-1 : K) ^ (p + m) * (-1) ^ (n + m)) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num))
  have hsign : (-1 : K) ^ m * (-1) ^ (m + 1 + n + p) = -((-1) ^ (p + m) * (-1) ^ (n + m)) := by
    rw [← pow_add, ← pow_add, show m + (m + 1 + n + p) = p + m + (n + m) + 1 by ring, pow_succ]
    ring
  rw [eq_div_iff (mul_ne_zero hX1 hX2)]
  apply mul_left_cancel₀ hs
  linear_combination h + (Engine.qint A (m + 1) * Engine.qint A (m + n + p + 1 + 1)) * hsign

/-- The engine's theta at `m = 0` is the loop value. -/
theorem theta_engine_zero (A : K) (n p : ℕ) (hFn : Engine.qfact A n ≠ 0) (hFp : Engine.qfact A p ≠ 0)
    (hFc : Engine.qfact A (n + p) ≠ 0) : Engine.theta A p n (n + p) = Engine.loop A (n + p) := by
  simp only [Engine.theta, show (p + n - (n + p)) / 2 = 0 by omega, show (n + (n + p) - p) / 2 = n by omega,
    show (p + (n + p) - n) / 2 = p by omega, Nat.zero_add, Engine.qfact, Engine.loop]
  field_simp

/-- **The engine's theta telescopes**:
`theta (p + m + 1, n + m + 1, n + p) = kappa (m + 1) theta (p + m, n + m, n + p)`. -/
theorem theta_engine_succ (A : K) (m n p : ℕ)
    (hF1 : Engine.qfact A (m + n) ≠ 0) (hF2 : Engine.qfact A (n + p) ≠ 0) (hF3 : Engine.qfact A (m + p) ≠ 0)
    (hX1 : Engine.qint A (m + p + 1) ≠ 0) (hX2 : Engine.qint A (m + n + 1) ≠ 0) :
    Engine.theta A (m + 1 + p) (m + 1 + n) (n + p) =
      (-(Engine.qint A (m + 1) * Engine.qint A (m + n + p + 1 + 1)) /
        (Engine.qint A (m + p + 1) * Engine.qint A (m + n + 1))) * Engine.theta A (m + p) (m + n) (n + p) := by
  simp only [Engine.theta, show (m + 1 + p + (m + 1 + n) - (n + p)) / 2 = m + 1 by omega,
    show (m + 1 + n + (n + p) - (m + 1 + p)) / 2 = n by omega,
    show (m + 1 + p + (n + p) - (m + 1 + n)) / 2 = p by omega,
    show (m + p + (m + n) - (n + p)) / 2 = m by omega, show (m + n + (n + p) - (m + p)) / 2 = n by omega,
    show (m + p + (n + p) - (m + n)) / 2 = p by omega]
  rw [show m + 1 + n + p + 1 = m + n + p + 1 + 1 by omega, show m + 1 + n + p = m + n + p + 1 by omega,
    show m + 1 + n = m + n + 1 by omega, show m + 1 + p = m + p + 1 by omega]
  simp only [Engine.qfact]
  field_simp
  ring

end Engine

end TLC
end JonesRec

-- No `sorry`: each prints only Lean's three standard axioms.
#print axioms JonesRec.TLC.kappa_succ_mul
#print axioms JonesRec.TLC.kappa_engine
#print axioms JonesRec.TLC.theta_engine_succ
