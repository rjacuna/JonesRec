import JonesRec.TL.Key
import JonesRec.TL.Vertex
import JonesRec.TL.Kappa

/-!
# The theta net against an arbitrary Temperley–Lieb category

The theta net `theta m n p = tr c (Vs ∘ V)` of `Vertex.lean` (vertex labels `a = p + m`, `b = n + m`, `c = n + p`)
is computed here by capping off the innermost cup of the vertex one level at a time.

* `cap_V`, **the cap recursion**: `cap₀ ∘ V (m + 1) = kappa (m + 1) • V m`, with `kappa` the scalar of
  `Kappa.lean`. By the absorption `V (m + 1) = F ∘ cup₀ ∘ V m` (`V_succ`) the left side is the sandwich
  `(cap₀ ∘ F ∘ cup₀) ∘ V m`, which the key computation `sand_F` of `Key.lean` expands into
  `(δ - rho a - rho b) • ff + (rho a rho b) • (ff e_a ff)`; `ff ∘ V = V` kills the outer idempotents, and the
  remaining term `e_a ∘ V m` is `0` at level `0` (`e_V_zero`) and, at level `m' + 1`, is `cup₁ ∘ (cap₁ ∘ V (m' + 1))`
  with `cap₁` the previous innermost cap, so the induction hypothesis applies and `F' ∘ cup₁ ∘ V m' = V (m' + 1)`
  closes it. No `δ⁻¹` is needed.
* `theta_succ`: `theta (m + 1) = kappa (m + 1) * theta m`, from `Vs_succ` and `cap_V`.
* `theta_eq`, **the theta net is the engine's**: with `T.δ = -(A² + A⁻²)`, `theta m n p` equals
  `Engine.theta A (m + p) (m + n) (n + p)`. Induction on `m`: `theta_zero` and `theta_engine_zero` at the bottom,
  then `theta_succ`, the closed form `kappa_engine`, and the telescoping `theta_engine_succ`.

The nonvanishing hypotheses are the precise ones: `Good` of the two labels being landed on and of `c` for the
recursion, and for the final theorem `Δ k ≠ 0` for `k < max (m + p) (max (m + n) (n + p))` — exactly the
nonvanishing of `[m + n]! [n + p]! [m + p]!` — together with `A ≠ 0`, `A² - A⁻² ≠ 0` (for `Δ_eq_loop'`) and
`T.δ ≠ 0` (for `theta_zero` only).
-/

namespace JonesRec
namespace TLC

universe u

namespace TLCat

variable {K : Type*} [Field K] (T : TLCat.{u} K)

/-! ### The cap recursion -/

/-- **The cap recursion**: `cap₀ ∘ V (m + 1) = kappa (m + 1) • V m`. -/
theorem cap_V (n p m : ℕ) (hΔa : JW.Good (T.tl (n + p + 2 * m + 2)) (p + m + 1))
    (hΔb : JW.Good (T.tl (n + p + 2 * m + 2)) (n + m + 1)) (hΔc : JW.Good (T.tl (n + p)) (n + p)) :
    T.comp (T.cap (n + p + 2 * m) (p + m)) (T.V (m + 1) n p) = kappa T.δ n p (m + 1) • T.V m n p := by
  induction m with
  | zero =>
    have h0 : T.comp (T.e (n + p + 2 * 0) (p + 0)) (T.V 0 n p) = 0 := T.e_V_zero n p hΔc
    rw [T.V_succ n p 0 hΔa hΔb, ← T.comp_assoc (T.ff _ _ _), ← T.comp_assoc, ← T.sand_apply,
      T.sand_F (n + p + 2 * 0) (p + 0) (n + 0) (by omega) hΔa hΔb,
      T.comp_add_left, T.comp_smul_left, T.comp_smul_left,
      T.ff_V n p 0 (hΔa.mono _ (by omega)) (hΔb.mono _ (by omega)),
      T.mul_def, T.mul_def, T.comp_assoc, T.comp_assoc,
      T.ff_V n p 0 (hΔa.mono _ (by omega)) (hΔb.mono _ (by omega)),
      h0, T.comp_zero, smul_zero, add_zero]
    show _ = (T.δ - rho T.δ (p + 0) - rho T.δ (n + 0) + rho T.δ (p + 0) * rho T.δ (n + 0) * 0) • T.V 0 n p
    congr 1; ring
  | succ m ih =>
    have hΔa' : JW.Good (T.tl (n + p + 2 * m + 2)) (p + m + 1) := hΔa.mono _ (by omega)
    have hΔb' : JW.Good (T.tl (n + p + 2 * m + 2)) (n + m + 1) := hΔb.mono _ (by omega)
    have hV : T.comp (T.ff (n + p + 2 * (m + 1)) (p + (m + 1)) (n + (m + 1)))
        (T.comp (T.cup (n + p + 2 * m) (p + m)) (T.V m n p)) = T.V (m + 1) n p :=
      (T.V_succ n p m hΔa' hΔb').symm
    rw [T.V_succ n p (m + 1) hΔa hΔb, ← T.comp_assoc (T.ff _ _ _), ← T.comp_assoc, ← T.sand_apply,
      T.sand_F (n + p + 2 * (m + 1)) (p + (m + 1)) (n + (m + 1)) (by omega) hΔa hΔb,
      T.comp_add_left, T.comp_smul_left, T.comp_smul_left,
      T.ff_V n p (m + 1) (hΔa.mono _ (by omega)) (hΔb.mono _ (by omega)),
      T.mul_def, T.mul_def, T.comp_assoc, T.comp_assoc,
      T.ff_V n p (m + 1) (hΔa.mono _ (by omega)) (hΔb.mono _ (by omega))]
    -- `e ∘ V (m + 1) = cup₁ ∘ (cap₁ ∘ V (m + 1)) = kappa (m + 1) • cup₁ ∘ V m`
    rw [show T.e (n + p + 2 * (m + 1)) (p + (m + 1)) =
        T.comp (T.cup (n + p + 2 * m) (p + m)) (T.cap (n + p + 2 * m) (p + m)) from
        T.e_eq (n + p + 2 * m) (p + m) (by omega),
      T.comp_assoc, ih hΔa' hΔb', T.comp_smul_right, T.comp_smul_right, hV, smul_smul]
    show _ = (T.δ - rho T.δ (p + (m + 1)) - rho T.δ (n + (m + 1)) +
      rho T.δ (p + (m + 1)) * rho T.δ (n + (m + 1)) * kappa T.δ n p (m + 1)) • T.V (m + 1) n p
    rw [add_smul]

/-- `theta (m + 1) = kappa (m + 1) * theta m`. -/
theorem theta_succ (n p m : ℕ) (hΔa : JW.Good (T.tl (n + p + 2 * m + 2)) (p + m + 1))
    (hΔb : JW.Good (T.tl (n + p + 2 * m + 2)) (n + m + 1)) (hΔc : JW.Good (T.tl (n + p)) (n + p)) :
    T.theta (m + 1) n p = kappa T.δ n p (m + 1) * T.theta m n p := by
  unfold theta
  have hV : T.comp (T.ff (n + p + 2 * m + 2) (p + m + 1) (n + m + 1)) (T.V (m + 1) n p) = T.V (m + 1) n p :=
    T.ff_V n p (m + 1) hΔa hΔb
  rw [T.Vs_succ n p m hΔa hΔb, T.comp_assoc, T.comp_assoc, hV, T.cap_V n p m hΔa hΔb hΔc,
    T.comp_smul_right, map_smul, smul_eq_mul]

/-! ### The theta net is the engine's -/

/-- **The theta net is the engine's**: when `T.δ = -(A² + A⁻²)`, the net `theta m n p` (labels `a = p + m`,
`b = n + m`, `c = n + p`) is `Engine.theta A (m + p) (m + n) (n + p)`. The hypothesis `hΔ` is exactly the
nonvanishing of `[m + n]! [n + p]! [m + p]!`. -/
theorem theta_eq (A : K) (hA : A ≠ 0) (h4 : A ^ (2 : ℤ) - A ^ (-2 : ℤ) ≠ 0)
    (hδ : T.δ = -(A ^ (2 : ℤ) + A ^ (-2 : ℤ))) (hδ0 : T.δ ≠ 0) (m n p : ℕ)
    (hΔ : ∀ k, k < max (m + p) (max (m + n) (n + p)) → JW.Δ T.δ k ≠ 0) :
    T.theta m n p = Engine.theta A (m + p) (m + n) (n + p) := by
  induction m with
  | zero =>
    have hq := qint_ne_zero_of_Δ A hA h4 hδ (L := n + p) (fun k hk => hΔ k (by omega))
    rw [Nat.zero_add, Nat.zero_add, T.theta_zero n p hδ0 (fun k hk => hΔ k (by omega)), Δ_eq_loop' A hA h4 hδ,
      theta_engine_zero A n p (qfact_ne_zero_of A hq n (by omega)) (qfact_ne_zero_of A hq p (by omega))
        (qfact_ne_zero_of A hq (n + p) le_rfl)]
  | succ m ih =>
    have ih' := ih (fun k hk => hΔ k (by omega))
    have hq := qint_ne_zero_of_Δ A hA h4 hδ (L := max (m + 1 + p) (max (m + 1 + n) (n + p))) hΔ
    rw [T.theta_succ n p m (fun k hk => hΔ k (by omega)) (fun k hk => hΔ k (by omega)) (fun k hk => hΔ k (by omega)),
      ih', kappa_engine A hA h4 hδ n p m (fun k hk => hΔ k (by omega)) (fun k hk => hΔ k (by omega)),
      theta_engine_succ A m n p (qfact_ne_zero_of A hq (m + n) (by omega)) (qfact_ne_zero_of A hq (n + p) (by omega))
        (qfact_ne_zero_of A hq (m + p) (by omega)) (hq (m + p + 1) (by omega) (by omega))
        (hq (m + n + 1) (by omega) (by omega))]

end TLCat
end TLC
end JonesRec

-- No `sorry`: each prints only Lean's three standard axioms.
#print axioms JonesRec.TLC.TLCat.cap_V
#print axioms JonesRec.TLC.TLCat.theta_succ
#print axioms JonesRec.TLC.TLCat.theta_eq
