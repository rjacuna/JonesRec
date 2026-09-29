import JonesRec.TL.Arc
import JonesRec.TL.KLArith

/-! # Masbaum–Vogel Theorem 3 (the half twist), at labels

`twist_VgM`: the `x`-block crossing over the `y`-block, stacked on the vertex `(x, y; z)`, is
`Engine.twist B x y z true` times the vertex `(y, x; z)`. The proof is Viro's argument, one arc at a time:
induction on the number `m` of arcs of the vertex, with base case the absorption of the block crossing into the
JW box `f_{x+y}` (`B^{xy}`), and inductive step the arc lemma `arc` (one kink `-B⁻³`) followed by absorption of
the within-block crossings into `f_{y+1} ⊗ f_{x+1}` (`B^{x+y}`). `twist_VgM'` drops the arc count. -/

namespace JonesRec
namespace TLC
universe u
namespace TLCat

variable {K : Type*} [Field K] (T : TLCat.{u} K)

section Twist
variable {B : K}

theorem comp_Xab_ff (hB : B ≠ 0) (hδ : HδB T B) (M x y : ℕ) (hxy : x + y = M) {z : ℕ} (w : T.Hom z M) :
    T.comp (T.Xab B M 0 x y) (T.comp (T.ff M x y) w) = T.comp (T.ff M y x) (T.comp (T.Xab B M 0 x y) w) := by
  rw [← T.comp_assoc, ← T.comp_assoc, ← T.mul_def, ← T.mul_def, T.Xab_ff hB hδ M x y hxy]

/-- **Masbaum–Vogel Theorem 3 at labels**: the `x`-block crossing over the `y`-block on top of the vertex
`(x, y; z)` is `twist B x y z` times the vertex `(y, x; z)`.  Induction on the number `m` of arcs. -/
theorem twist_VgM (hB : B ≠ 0) (hδ : HδB T B) :
    ∀ (m M x y z : ℕ), x + y = M → z + 2 * m = M → (∀ k ≤ M, JW.Δ T.δ k ≠ 0) →
      T.comp (T.Xab B M 0 x y) (T.VgM M x y z) = Engine.twist B x y z true • T.VgM M y x z := by
  intro m
  induction m with
  | zero =>
    intro M x y z hxy hz hΔ
    have hzM : z = M := by omega
    subst hzM
    rw [T.VgM_of_adm 0 y x (by omega) (by omega) (by omega) (by omega),
      T.VgM_of_adm 0 x y (by omega) (by omega) (by omega) (by omega),
      T.castV_zero y x _ _ (fun k hk => hΔ k (by omega)), T.castV_zero x y _ _ (fun k hk => hΔ k (by omega)),
      ← T.mul_def, T.f_eq_fsh_zero,
      T.Xab_mul_fsh hB z 0 x y z (by omega) (by omega) (fun k hk => hΔ k (by omega)), ← hxy,
      Engine.twist_top x y]
  | succ m ih =>
    intro M x y z hxy hz hΔ
    by_cases hadm : m + 1 ≤ x ∧ m + 1 ≤ y
    · obtain ⟨x', rfl⟩ : ∃ x', x = x' + 1 := ⟨x - 1, by omega⟩
      obtain ⟨y', rfl⟩ : ∃ y', y = y' + 1 := ⟨y - 1, by omega⟩
      obtain ⟨M', rfl⟩ : ∃ M', M = M' + 2 := ⟨M - 2, by omega⟩
      have hΔ' : ∀ k ≤ M', JW.Δ T.δ k ≠ 0 := fun k hk => hΔ k (by omega)
      have hVx := T.VgM_succ M' x' y' z (by omega) (by omega) hΔ'
      have hVy := T.VgM_succ M' y' x' z (by omega) (by omega) hΔ'
      have hR := T.ff_mul_R (B := B) M' x' y' (by omega) hΔ
      have hBxy : (B ^ (x' + y') : K) ≠ 0 := pow_ne_zero _ hB
      -- F' = (B^(x'+y'))⁻¹ • (F' * R)
      have hF : T.ff (M' + 2) (y' + 1) (x' + 1) = (B ^ (x' + y'))⁻¹ •
          (T.ff (M' + 2) (y' + 1) (x' + 1) * (T.sOver B (M' + 2) 0 y' * T.sLeft B (M' + 2) (y' + 1) x')) := by
        rw [hR, smul_smul, inv_mul_cancel₀ hBxy, one_smul]
      have harc := T.arc hB hδ M' 0 x' y' (by omega)
      simp only [Nat.zero_add] at harc
      have key : T.comp (T.sOver B (M' + 2) 0 y' * T.sLeft B (M' + 2) (y' + 1) x')
          (T.comp (T.Xab B (M' + 2) 0 (x' + 1) (y' + 1)) (T.comp (T.cup M' x') (T.VgM M' x' y' z)))
          = (-B ^ (-3 : ℤ)) • T.comp (T.cup M' y') (T.comp (T.Xab B M' 0 x' y') (T.VgM M' x' y' z)) := by
        rw [← T.comp_assoc, ← T.mul_def, ← T.comp_assoc, harc, T.comp_smul_left, T.comp_assoc]
      rw [← hVx, T.comp_Xab_ff hB hδ _ _ _ (by omega), hF, T.comp_smul_left, T.mul_def, T.comp_assoc, key,
        ih M' x' y' z (by omega) (by omega) hΔ', T.comp_smul_right, T.comp_smul_right, T.comp_smul_right, hVy,
        smul_smul, smul_smul, Engine.twist_succ hB x' y' z (by omega) (by omega)]
      congr 1
      ring
    · -- non-admissible: both vertices vanish
      have h1 : T.VgM M x y z = 0 := T.VgM_not_adm (by rintro ⟨m', n, p, h1, h2, h3, h4⟩; omega)
      have h2 : T.VgM M y x z = 0 := T.VgM_not_adm (by rintro ⟨m', n, p, h1, h2, h3, h4⟩; omega)
      rw [h1, h2, T.comp_zero, smul_zero]

/-- **Masbaum–Vogel Theorem 3**, without the arc count: for every `z`. -/
theorem twist_VgM' (hB : B ≠ 0) (hδ : HδB T B) (M x y z : ℕ) (hxy : x + y = M)
    (hΔ : ∀ k ≤ M, JW.Δ T.δ k ≠ 0) :
    T.comp (T.Xab B M 0 x y) (T.VgM M x y z) = Engine.twist B x y z true • T.VgM M y x z := by
  by_cases h : z ≤ M ∧ (M - z) % 2 = 0
  · exact T.twist_VgM hB hδ ((M - z) / 2) M x y z hxy (by omega) hΔ
  · have h1 : T.VgM M x y z = 0 := T.VgM_not_adm (by rintro ⟨m', n, p, h1, h2, h3, h4⟩; omega)
    have h2 : T.VgM M y x z = 0 := T.VgM_not_adm (by rintro ⟨m', n, p, h1, h2, h3, h4⟩; omega)
    rw [h1, h2, T.comp_zero, smul_zero]

end Twist
end TLCat
end TLC
end JonesRec

#print axioms JonesRec.TLC.TLCat.comp_Xab_ff
#print axioms JonesRec.TLC.TLCat.twist_VgM
#print axioms JonesRec.TLC.TLCat.twist_VgM'
