import JonesRec.TL.Idempotents

/-!
# The trivalent vertex and the theta net

The theta net of layer 3(a) is built from a vertex `(a, b; c)` with `a = p + m`, `b = n + m`, `c = n + p`: the
Jones–Wenzl idempotent `f c` on `c = n + p` strands, `m` nested cups inserted at position `p` (so that `m` strands
turn back on each side), and the idempotents `f_a ⊗ f_b` (`ff N a b` of `Idempotents.lean`) on the resulting
`N = n + p + 2 m` strands:

* `cupsN n p m : Hom (n + p) (n + p + 2 m)` are the nested cups, the innermost `cup (n + p + 2 m) (p + m)`
  inserted last (definitionally), and `capsN` is the mirror image;
* `V m n p = ff ∘ cupsN ∘ f c` is the vertex, `Vs m n p = f c ∘ capsN ∘ ff` its dual, and
  `theta m n p = tr c (Vs ∘ V)` the theta net.

This file proves what the cap recursion of `Theta.lean` needs about them and nothing more: `theta 0 n p = Δ (n + p)`
(`theta_zero`, the closure of `f c` — the only place `δ ≠ 0` enters); the absorption `V (m + 1) = F ∘ cup₀ ∘ V m`
and its mirror (`V_succ`, `Vs_succ`), where `F = f_{a+1} ⊗ f_{b+1}` swallows the inner idempotents by `ff_mul_G`;
`ff ∘ V = V` (`ff_V`); and `e c p ∘ V 0 = 0` (`e_V_zero`), the innermost cap–cup of level `0` meeting two strands of
`f c`. The nonvanishing hypotheses are the precise ones (`Good` of the two labels being landed on), not a blanket
`Good` of the whole strand count.
-/

namespace JonesRec
namespace TLC

universe u

namespace TLCat

variable {K : Type*} [Field K] (T : TLCat.{u} K)

/-! ### Nested cups and caps -/

/-- `m` nested cups at position `p` on `n + p` strands; the innermost, `cup (n + p + 2 m) (p + m)`, is inserted
last. -/
noncomputable def cupsN (n p : ℕ) : (m : ℕ) → T.Hom (n + p) (n + p + 2 * m)
  | 0 => T.id (n + p)
  | m + 1 => T.comp (T.cup (n + p + 2 * m) (p + m)) (cupsN n p m)

/-- The mirror image: `m` nested caps at position `p`, the innermost removed first. -/
noncomputable def capsN (n p : ℕ) : (m : ℕ) → T.Hom (n + p + 2 * m) (n + p)
  | 0 => T.id (n + p)
  | m + 1 => T.comp (capsN n p m) (T.cap (n + p + 2 * m) (p + m))

@[simp] theorem cupsN_zero (n p : ℕ) : T.cupsN n p 0 = T.id (n + p) := rfl
@[simp] theorem capsN_zero (n p : ℕ) : T.capsN n p 0 = T.id (n + p) := rfl

/-- The innermost cup is `cup (n + p + 2 m) (p + m)`, composed after the others: definitional. -/
theorem cupsN_succ (n p m : ℕ) :
    T.cupsN n p (m + 1) = T.comp (T.cup (n + p + 2 * m) (p + m)) (T.cupsN n p m) := rfl

theorem capsN_succ (n p m : ℕ) :
    T.capsN n p (m + 1) = T.comp (T.capsN n p m) (T.cap (n + p + 2 * m) (p + m)) := rfl

/-! ### The vertex and the theta net -/

/-- The vertex `(a, b; c)`, `a = p + m`, `b = n + m`, `c = n + p`. -/
noncomputable def V (m n p : ℕ) : T.Hom (n + p) (n + p + 2 * m) :=
  T.comp (T.ff (n + p + 2 * m) (p + m) (n + m)) (T.comp (T.cupsN n p m) (T.f (n + p) (n + p)))

/-- The dual vertex. -/
noncomputable def Vs (m n p : ℕ) : T.Hom (n + p + 2 * m) (n + p) :=
  T.comp (T.f (n + p) (n + p)) (T.comp (T.capsN n p m) (T.ff (n + p + 2 * m) (p + m) (n + m)))

/-- The theta net. -/
noncomputable def theta (m n p : ℕ) : K := T.tr (n + p) (T.comp (T.Vs m n p) (T.V m n p))

/-- `theta 0 n p = Δ (n + p)`: with no cups the net is the closure of `f (n + p)`. -/
theorem theta_zero (n p : ℕ) (hδ : T.δ ≠ 0) (hΔ : JW.Good (T.tl (n + p)) (n + p)) :
    T.theta 0 n p = JW.Δ T.δ (n + p) := by
  show T.tr (n + p) (T.comp (T.comp (T.f (n + p) (n + p)) (T.comp (T.id (n + p)) (T.ff (n + p) p n)))
    (T.comp (T.ff (n + p) p n) (T.comp (T.id (n + p)) (T.f (n + p) (n + p))))) = JW.Δ T.δ (n + p)
  simp only [T.id_comp, ← T.mul_def, ff, mul_assoc]
  have h1 := T.f_mul_fsh (n + p) p n (n + p) (by omega) le_rfl hΔ
  have h2 := JW.absorb (T.tl (n + p)) (m := p) (n := n + p) (by omega) le_rfl hΔ
  rw [h1.2, h2.2, h1.2, h2.2, JW.idem (T.tl (n + p)) (n + p) le_rfl hΔ, T.tr_f (n + p) (n + p) hδ le_rfl hΔ,
    Nat.sub_self, pow_zero, one_mul]

/-! ### Absorption -/

/-- `V (m + 1) = F ∘ cup₀ ∘ V m`: the inner `f_a ⊗ f_b` is absorbed by `F = f_{a+1} ⊗ f_{b+1}`. -/
theorem V_succ (n p m : ℕ) (hΔa : JW.Good (T.tl (n + p + 2 * m + 2)) (p + m + 1))
    (hΔb : JW.Good (T.tl (n + p + 2 * m + 2)) (n + m + 1)) :
    T.V (m + 1) n p = T.comp (T.ff (n + p + 2 * m + 2) (p + m + 1) (n + m + 1))
      (T.comp (T.cup (n + p + 2 * m) (p + m)) (T.V m n p)) := by
  show T.comp (T.ff (n + p + 2 * m + 2) (p + m + 1) (n + m + 1))
      (T.comp (T.comp (T.cup (n + p + 2 * m) (p + m)) (T.cupsN n p m)) (T.f (n + p) (n + p))) =
    T.comp (T.ff (n + p + 2 * m + 2) (p + m + 1) (n + m + 1)) (T.comp (T.cup (n + p + 2 * m) (p + m))
      (T.comp (T.ff (n + p + 2 * m) (p + m) (n + m)) (T.comp (T.cupsN n p m) (T.f (n + p) (n + p)))))
  rw [T.comp_assoc (T.cup _ _) (T.cupsN n p m), ← T.comp_assoc (T.cup _ _) (T.ff _ _ _), T.cup_ff _ _ _ (by omega),
    T.comp_assoc (T.f _ _ * T.fsh _ _ _) (T.cup _ _),
    ← T.comp_assoc (T.ff _ _ _) (T.f _ _ * T.fsh _ _ _), ← T.mul_def,
    T.ff_mul_G (n + p + 2 * m) (p + m) (n + m) (by omega) hΔa hΔb]

/-- `Vs (m + 1) = Vs m ∘ cap₀ ∘ F`, the mirror of `V_succ`. -/
theorem Vs_succ (n p m : ℕ) (hΔa : JW.Good (T.tl (n + p + 2 * m + 2)) (p + m + 1))
    (hΔb : JW.Good (T.tl (n + p + 2 * m + 2)) (n + m + 1)) :
    T.Vs (m + 1) n p = T.comp (T.Vs m n p) (T.comp (T.cap (n + p + 2 * m) (p + m))
      (T.ff (n + p + 2 * m + 2) (p + m + 1) (n + m + 1))) := by
  show T.comp (T.f (n + p) (n + p)) (T.comp (T.comp (T.capsN n p m) (T.cap (n + p + 2 * m) (p + m)))
      (T.ff (n + p + 2 * m + 2) (p + m + 1) (n + m + 1))) =
    T.comp (T.comp (T.f (n + p) (n + p)) (T.comp (T.capsN n p m) (T.ff (n + p + 2 * m) (p + m) (n + m))))
      (T.comp (T.cap (n + p + 2 * m) (p + m)) (T.ff (n + p + 2 * m + 2) (p + m + 1) (n + m + 1)))
  simp only [T.comp_assoc]
  rw [← T.comp_assoc (T.ff (n + p + 2 * m) _ _) (T.cap _ _), T.ff_cap _ _ _ (by omega), T.comp_assoc,
    show T.comp (T.f (n + p + 2 * m + 2) (p + m) * T.fsh (n + p + 2 * m + 2) (p + m + 2) (n + m))
      (T.ff (n + p + 2 * m + 2) (p + m + 1) (n + m + 1)) = _ from
      T.G_mul_ff (n + p + 2 * m) (p + m) (n + m) (by omega) hΔa hΔb]

/-- `ff ∘ V = V`: the outer idempotent of the vertex is idempotent. -/
theorem ff_V (n p m : ℕ) (hΔa : JW.Good (T.tl (n + p + 2 * m)) (p + m))
    (hΔb : JW.Good (T.tl (n + p + 2 * m)) (n + m)) :
    T.comp (T.ff (n + p + 2 * m) (p + m) (n + m)) (T.V m n p) = T.V m n p :=
  T.ff_comp_ff (n + p + 2 * m) (p + m) (n + m) (by omega) hΔa hΔb _

/-- The innermost cap–cup of level `0` meets two strands of `f_c`: `e c p ∘ V 0 = 0`. -/
theorem e_V_zero (n p : ℕ) (hΔ : JW.Good (T.tl (n + p)) (n + p)) : T.comp (T.e (n + p) p) (T.V 0 n p) = 0 := by
  show T.comp (T.e (n + p) p) (T.comp (T.ff (n + p) p n) (T.comp (T.id (n + p)) (T.f (n + p) (n + p)))) = 0
  rw [T.id_comp]
  simp only [← T.mul_def, ff, mul_assoc]
  rw [(T.f_mul_fsh (n + p) p n (n + p) (by omega) le_rfl hΔ).2,
    (JW.absorb (T.tl (n + p)) (m := p) (n := n + p) (by omega) le_rfl hΔ).2]
  match p, n, hΔ with
  | 0, _, _ => rw [T.e_zero, zero_mul]
  | p + 1, 0, _ => rw [T.e_of_ge _ _ (by omega), zero_mul]
  | p + 1, n + 1, hΔ =>
    have h := JW.e_mul_f (T.tl (n + 1 + (p + 1))) (n + 1 + (p + 1)) le_rfl hΔ (i := p + 1) (by omega) (by omega)
    rw [tl_e] at h
    exact h

end TLCat
end TLC
end JonesRec

#print axioms JonesRec.TLC.TLCat.theta_zero
#print axioms JonesRec.TLC.TLCat.V_succ
#print axioms JonesRec.TLC.TLCat.e_V_zero
