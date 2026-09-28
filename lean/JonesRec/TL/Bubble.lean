import JonesRec.TL.Closure
import JonesRec.TL.Theta

/-!
# The bubble move

The bubble move of layer 2: a vertex followed by its dual, `Vs m n p ∘ V m n p` (labels `a = p + m`, `b = n + m`,
`c = n + p`), is a scalar multiple of the Jones–Wenzl idempotent `f c`, and the scalar is the theta net divided by
the loop value, `theta m n p / Δ c`.

The proof is the one `JonesWenzl.lean` was written for. Since `ff = f_a ⊗ f_b` is idempotent (`ff_idem`),

    Vs ∘ V = f_c ∘ (capsN ∘ ff ∘ cupsN) ∘ f_c = f_c ∘ bub ∘ f_c,

and the bubble `bub = capsN ∘ ff ∘ cupsN` lies in the Temperley–Lieb algebra `A (tl c) c` of the `c` strands, by
the partial-closure lemma of `Closure.lean` (`capsN_A_cupsN_mem`, `ff_mem_A`). The algebra acts on `f_c` by
scalars (`JW.A_mul_f`): `bub ∘ f_c = λ • f_c`, so `Vs ∘ V = λ • f_c` (`bubble_scalar`). Closing both sides,
`theta m n p = λ * tr (f_c) = λ * Δ c` (`tr_f`), which identifies `λ` when `Δ c ≠ 0` (`bubble`).

Corollaries: the move in the shape the 6j recoupling uses, `Vs ∘ V ∘ Y = (theta / Δ c) • (f_c ∘ Y)` for every
`Y` into the `c` strands (`bubble_comp`; its instance `Vs ∘ V ∘ (f_c ∘ Y) = (theta / Δ c) • (f_c ∘ Y)` is
`bubble_comp_f`), and, at the engine's loop value `δ = -(A² + A⁻²)`, the scalar is
`Engine.theta A (m + p) (m + n) (n + p) / Engine.loop A (n + p)` (`bubble_engine`, from `theta_eq`).

The hypotheses are the precise ones: `Good` of the two labels `a`, `b` (for `ff_idem`), `Good c` and `Δ c ≠ 0`
(for `A_mul_f`, `idem`, `tr_f` and the division), and `δ ≠ 0` (for `tr_f` only); `bubble_scalar` needs neither
`δ ≠ 0` nor `Δ c ≠ 0`.
-/

namespace JonesRec
namespace TLC

universe u

namespace TLCat

variable {K : Type*} [Field K] (T : TLCat.{u} K)

/-! ### The bubble -/

/-- The bubble `capsN ∘ (f_a ⊗ f_b) ∘ cupsN`: an endomorphism of the `c = n + p` strands. -/
noncomputable def bub (m n p : ℕ) : T.End (n + p) :=
  T.comp (T.capsN n p m) (T.comp (T.ff (n + p + 2 * m) (p + m) (n + m)) (T.cupsN n p m))

/-- The bubble lies in the Temperley–Lieb algebra of the `c` strands. -/
theorem bub_mem_A (m n p : ℕ) : T.bub m n p ∈ JW.A (T.tl (n + p)) (n + p) :=
  T.capsN_A_cupsN_mem n p m _ (T.ff_mem_A (n + p + 2 * m) (p + m) (n + m) (by omega))

/-- `Vs ∘ V = f_c ∘ bub ∘ f_c`: the two copies of `f_a ⊗ f_b` merge. -/
theorem Vs_comp_V (m n p : ℕ) (hΔa : JW.Good (T.tl (n + p + 2 * m)) (p + m))
    (hΔb : JW.Good (T.tl (n + p + 2 * m)) (n + m)) :
    T.comp (T.Vs m n p) (T.V m n p) = T.f (n + p) (n + p) * (T.bub m n p * T.f (n + p) (n + p)) := by
  show T.comp (T.comp (T.f (n + p) (n + p)) (T.comp (T.capsN n p m) (T.ff (n + p + 2 * m) (p + m) (n + m))))
      (T.comp (T.ff (n + p + 2 * m) (p + m) (n + m)) (T.comp (T.cupsN n p m) (T.f (n + p) (n + p)))) =
    T.comp (T.f (n + p) (n + p)) (T.comp (T.comp (T.capsN n p m)
      (T.comp (T.ff (n + p + 2 * m) (p + m) (n + m)) (T.cupsN n p m))) (T.f (n + p) (n + p)))
  simp only [T.comp_assoc]
  rw [T.ff_comp_ff (n + p + 2 * m) (p + m) (n + m) (by omega) hΔa hΔb]

/-! ### The bubble move -/

/-- **The bubble move, up to a scalar**: `Vs ∘ V` is a multiple of `f_c`. -/
theorem bubble_scalar (m n p : ℕ) (hΔ : JW.Good (T.tl (n + p)) (n + p))
    (hΔa : JW.Good (T.tl (n + p + 2 * m)) (p + m)) (hΔb : JW.Good (T.tl (n + p + 2 * m)) (n + m)) :
    ∃ c : K, T.comp (T.Vs m n p) (T.V m n p) = c • T.f (n + p) (n + p) := by
  obtain ⟨c, hc, -⟩ := JW.A_mul_f (T.tl (n + p)) (n := n + p) le_rfl hΔ (T.bub_mem_A m n p)
  exact ⟨c, by rw [T.Vs_comp_V m n p hΔa hΔb, hc, mul_smul_comm, JW.idem (T.tl (n + p)) (n + p) le_rfl hΔ]⟩

/-- Closing `Vs ∘ V = c • f_c` gives `theta = c * Δ c`. -/
theorem theta_of_scalar (m n p : ℕ) (hδ : T.δ ≠ 0) (hΔ : JW.Good (T.tl (n + p)) (n + p)) {c : K}
    (h : T.comp (T.Vs m n p) (T.V m n p) = c • T.f (n + p) (n + p)) :
    T.theta m n p = c * JW.Δ T.δ (n + p) := by
  rw [theta, h, map_smul, smul_eq_mul, T.tr_f (n + p) (n + p) hδ le_rfl hΔ, Nat.sub_self, pow_zero, one_mul]

/-- **The bubble move**: `Vs m n p ∘ V m n p = (theta m n p / Δ (n + p)) • f (n + p)`. -/
theorem bubble (m n p : ℕ) (hδ : T.δ ≠ 0) (hΔ : JW.Good (T.tl (n + p)) (n + p)) (hΔc : JW.Δ T.δ (n + p) ≠ 0)
    (hΔa : JW.Good (T.tl (n + p + 2 * m)) (p + m)) (hΔb : JW.Good (T.tl (n + p + 2 * m)) (n + m)) :
    T.comp (T.Vs m n p) (T.V m n p) = (T.theta m n p / JW.Δ T.δ (n + p)) • T.f (n + p) (n + p) := by
  obtain ⟨c, hc⟩ := T.bubble_scalar m n p hΔ hΔa hΔb
  rw [T.theta_of_scalar m n p hδ hΔ hc, mul_div_cancel_right₀ _ hΔc, hc]

/-- The bubble move in the 6j shape: `Vs ∘ V ∘ Y = (theta / Δ c) • (f_c ∘ Y)` for every `Y` into the `c`
strands (a vertex, a cup, ...); no idempotence is needed. -/
theorem bubble_comp (m n p : ℕ) (hδ : T.δ ≠ 0) (hΔ : JW.Good (T.tl (n + p)) (n + p))
    (hΔc : JW.Δ T.δ (n + p) ≠ 0) (hΔa : JW.Good (T.tl (n + p + 2 * m)) (p + m))
    (hΔb : JW.Good (T.tl (n + p + 2 * m)) (n + m)) {k : ℕ} (Y : T.Hom k (n + p)) :
    T.comp (T.Vs m n p) (T.comp (T.V m n p) Y) =
      (T.theta m n p / JW.Δ T.δ (n + p)) • T.comp (T.f (n + p) (n + p)) Y := by
  rw [← T.comp_assoc, T.bubble m n p hδ hΔ hΔc hΔa hΔb, T.comp_smul_left]

/-- The special case of `bubble_comp` on `f_c ∘ Y`: the extra `f_c` is absorbed (`JW.idem`). -/
theorem bubble_comp_f (m n p : ℕ) (hδ : T.δ ≠ 0) (hΔ : JW.Good (T.tl (n + p)) (n + p))
    (hΔc : JW.Δ T.δ (n + p) ≠ 0) (hΔa : JW.Good (T.tl (n + p + 2 * m)) (p + m))
    (hΔb : JW.Good (T.tl (n + p + 2 * m)) (n + m)) {k : ℕ} (Y : T.Hom k (n + p)) :
    T.comp (T.Vs m n p) (T.comp (T.V m n p) (T.comp (T.f (n + p) (n + p)) Y)) =
      (T.theta m n p / JW.Δ T.δ (n + p)) • T.comp (T.f (n + p) (n + p)) Y := by
  rw [T.bubble_comp m n p hδ hΔ hΔc hΔa hΔb, ← T.comp_assoc, ← T.mul_def,
    JW.idem (T.tl (n + p)) (n + p) le_rfl hΔ]

/-- **The bubble move at the engine's loop value**: with `T.δ = -(A² + A⁻²)`, the scalar is
`Engine.theta A (m + p) (m + n) (n + p) / Engine.loop A (n + p)`. The hypothesis `hΔ` is the nonvanishing of
`[m + n + 1]! [n + p + 1]! [m + p + 1]!`. -/
theorem bubble_engine (A : K) (hA : A ≠ 0) (h4 : A ^ (2 : ℤ) - A ^ (-2 : ℤ) ≠ 0)
    (hδ : T.δ = -(A ^ (2 : ℤ) + A ^ (-2 : ℤ))) (hδ0 : T.δ ≠ 0) (m n p : ℕ)
    (hΔ : ∀ k, k ≤ max (m + p) (max (m + n) (n + p)) → JW.Δ T.δ k ≠ 0) :
    T.comp (T.Vs m n p) (T.V m n p) =
      (Engine.theta A (m + p) (m + n) (n + p) / Engine.loop A (n + p)) • T.f (n + p) (n + p) := by
  rw [T.bubble m n p hδ0 (fun k hk => hΔ k (by omega)) (hΔ (n + p) (by omega)) (fun k hk => hΔ k (by omega))
      (fun k hk => hΔ k (by omega)),
    T.theta_eq A hA h4 hδ hδ0 m n p (fun k hk => hΔ k (by omega)), Δ_eq_loop' A hA h4 hδ]

end TLCat
end TLC
end JonesRec

-- No `sorry`: each prints only Lean's three standard axioms.
#print axioms JonesRec.TLC.TLCat.bubble_scalar
#print axioms JonesRec.TLC.TLCat.bubble
#print axioms JonesRec.TLC.TLCat.bubble_comp
#print axioms JonesRec.TLC.TLCat.bubble_comp_f
#print axioms JonesRec.TLC.TLCat.bubble_engine
