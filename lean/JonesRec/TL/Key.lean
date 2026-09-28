import JonesRec.TL.Idempotents
import JonesRec.TL.FirstStrand

/-!
# The key computation of the theta recursion

The cap recursion of the theta net (`Theta.lean`) lands the innermost cap `cap₀ = cap N a` on the vertex
`V (m + 1) = F ∘ cup₀ ∘ V m` with `F = f_{a+1} ⊗ f_{b+1}` on `N + 2` strands, so everything reduces to the
**sandwich** `cap₀ ∘ F ∘ cup₀`, an endomorphism of `N` strands. This file computes it:

`cap₀ ∘ (f_{a+1} ⊗ f_{b+1}) ∘ cup₀ = (δ - rho a - rho b) • (f_a ⊗ f_b) + rho a rho b • (f_a ⊗ f_b) e_a (f_a ⊗ f_b)`

(`sand_F`), for all `a, b` with `a + b ≤ N`. The route: Wenzl on the last strand of the first block
(`f_succ_rho`) and on the first strand of the second block (`fsh_succ_rho`, the reflected recursion of
`FirstStrand.lean`) write `F` as a product of two binomials in `G = f_a ⊗ 1 ⊗ 1 ⊗ f_b` and the two cap–cups
`e_{a+1}`, `e_{a+2}` of the `N + 2` strands; the sandwich is linear (`sand`), so it is evaluated on the four
terms separately. Each term is a planar fact of `Planar.lean` once the idempotents are slid past the cap and cup
(`Idempotents.lean`) and commuted past each other: the loop (`sand_G`), the two zigzags (`sand_E1`, `sand_E2`) and
the `e_a e_{a+2}` sandwich that is the cap–cup `e_a` of the `N` strands (`sand_E1E2`).

The cases `a = 0` and `b = 0` need no separate treatment: `rho 0 = 0` and `e _ 0 = 0` kill the absent Wenzl
terms, so the statement is uniform and only the proofs of the three weighted sandwiches split on `a`, `b`.
-/

namespace JonesRec
namespace TLC

universe u

namespace TLCat

variable {K : Type*} [Field K] (T : TLCat.{u} K)

/-! ### The sandwich -/

/-- The sandwich `X ↦ cap₀ ∘ X ∘ cup₀`, as a linear map. -/
noncomputable def sand (N a : ℕ) : T.End (N + 2) →ₗ[K] T.End N where
  toFun X := T.comp (T.cap N a) (T.comp X (T.cup N a))
  map_add' x y := by simp only [T.comp_add_left, T.comp_add_right]
  map_smul' c x := by simp only [T.comp_smul_left, T.comp_smul_right, RingHom.id_apply]

theorem sand_apply (N a : ℕ) (X : T.End (N + 2)) :
    T.sand N a X = T.comp (T.cap N a) (T.comp X (T.cup N a)) := rfl

section Key

variable (N a b : ℕ)

/-! ### Sliding the two blocks of `G` past the cap and the cup -/

theorem cap_g1 (haN : a ≤ N) (X : T.Hom N (N + 2)) :
    T.comp (T.cap N a) (T.comp (T.f (N + 2) a) X) = T.comp (T.f N a) (T.comp (T.cap N a) X) := by
  rw [← T.comp_assoc, T.cap_f N a a le_rfl haN, T.comp_assoc]

theorem cap_g2 (hab : a + b ≤ N) (X : T.Hom N (N + 2)) :
    T.comp (T.cap N a) (T.comp (T.fsh (N + 2) (a + 2) b) X) = T.comp (T.fsh N a b) (T.comp (T.cap N a) X) := by
  rw [← T.comp_assoc, T.cap_fsh N a a b le_rfl hab, T.comp_assoc]

theorem g1_cup (haN : a ≤ N) (Y : T.Hom N N) :
    T.comp (T.f (N + 2) a) (T.comp (T.cup N a) Y) = T.comp (T.cup N a) (T.comp (T.f N a) Y) := by
  rw [← T.comp_assoc, T.f_cup N a a le_rfl haN, T.comp_assoc]

theorem g2_cup (hab : a + b ≤ N) (Y : T.Hom N N) :
    T.comp (T.fsh (N + 2) (a + 2) b) (T.comp (T.cup N a) Y) = T.comp (T.cup N a) (T.comp (T.fsh N a b) Y) := by
  rw [← T.comp_assoc, T.fsh_cup N a a b le_rfl hab, T.comp_assoc]

/-! ### The four sandwiches -/

/-- `cap₀ ∘ (f_a ⊗ 1 ⊗ 1 ⊗ f_b) ∘ cup₀ = δ (f_a ⊗ f_b)`: the loop. -/
theorem sand_G (hab : a + b ≤ N) :
    T.sand N a (T.f (N + 2) a * T.fsh (N + 2) (a + 2) b) = T.δ • (T.f N a * T.fsh N a b) := by
  rw [sand_apply, T.mul_def, T.mul_def, T.comp_assoc, ← T.comp_id (T.cup N a), T.g2_cup N a b hab,
    T.g1_cup N a (by omega), ← T.comp_assoc, T.loop N a (by omega), T.comp_smul_left, T.id_comp,
    ← T.comp_assoc, T.comp_id]

/-- `cap₀ ∘ (f_a e_a f_a ⊗ f_b) ∘ cup₀ = f_a ⊗ f_b` (`a ≥ 1`): the zigzag on the left strand. -/
theorem sand_E1 (hab : a + 1 + b ≤ N) (hΔa : JW.Good (T.tl N) (a + 1)) :
    T.sand N (a + 1) (T.f (N + 2) (a + 1) * T.e (N + 2) (a + 1) * T.f (N + 2) (a + 1) * T.fsh (N + 2) (a + 3) b) =
      T.f N (a + 1) * T.fsh N (a + 1) b := by
  obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
  have hp : T.comp (T.cap (N' + 1) (a + 1)) (T.comp (T.e (N' + 1 + 2) (a + 1)) (T.cup (N' + 1) (a + 1))) =
      T.id (N' + 1) := T.planar_e_left N' a (by omega)
  have hidem : T.f (N' + 1) (a + 1) * T.f (N' + 1) (a + 1) = T.f (N' + 1) (a + 1) :=
    JW.idem (T.tl (N' + 1)) (a + 1) (by show a + 1 ≤ N' + 1; omega) hΔa
  rw [sand_apply]
  simp only [T.mul_def, T.comp_assoc]
  rw [← T.comp_id (T.cup (N' + 1) (a + 1)), T.g2_cup (N' + 1) (a + 1) b (by omega),
    T.g1_cup (N' + 1) (a + 1) (by omega), T.cap_g1 (N' + 1) (a + 1) (by omega),
    ← T.comp_assoc (T.e _ _), ← T.comp_assoc (T.cap _ _), hp, T.id_comp, T.comp_id, ← T.comp_assoc,
    show T.comp (T.f (N' + 1) (a + 1)) (T.f (N' + 1) (a + 1)) = T.f (N' + 1) (a + 1) from hidem]

/-- `cap₀ ∘ (f_a ⊗ f_b e_{a+2} f_b) ∘ cup₀ = f_a ⊗ f_b` (`b ≥ 1`): the zigzag on the right strand. -/
theorem sand_E2 (hab : a + (b + 1) ≤ N) (hΔb : JW.Good (T.tl N) (b + 1)) :
    T.sand N a (T.f (N + 2) a * (T.fsh (N + 2) (a + 2) (b + 1) * T.e (N + 2) (a + 2) * T.fsh (N + 2) (a + 2) (b + 1))) =
      T.f N a * T.fsh N a (b + 1) := by
  obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
  have hp : T.comp (T.cap (N' + 1) a) (T.comp (T.e (N' + 1 + 2) (a + 2)) (T.cup (N' + 1) a)) = T.id (N' + 1) :=
    T.planar_e_right N' a (by omega)
  have hidem : T.fsh (N' + 1) a (b + 1) * T.fsh (N' + 1) a (b + 1) = T.fsh (N' + 1) a (b + 1) :=
    JW.idem (T.tlShift (N' + 1) a) (b + 1) (by show b + 1 ≤ N' + 1 - a; omega) hΔb
  rw [sand_apply]
  simp only [T.mul_def, T.comp_assoc]
  rw [← T.comp_id (T.cup (N' + 1) a), T.g2_cup (N' + 1) a (b + 1) (by omega),
    T.cap_g1 (N' + 1) a (by omega), T.cap_g2 (N' + 1) a (b + 1) (by omega),
    ← T.comp_assoc (T.e _ _), ← T.comp_assoc (T.cap _ _), hp, T.id_comp, T.comp_id,
    show T.comp (T.fsh (N' + 1) a (b + 1)) (T.fsh (N' + 1) a (b + 1)) = T.fsh (N' + 1) a (b + 1) from hidem]

/-- `cap₀ ∘ (f_a e_a f_a ⊗ f_b e_{a+2} f_b) ∘ cup₀ = (f_a ⊗ f_b) e_a (f_a ⊗ f_b)` (`a, b ≥ 1`): the cap–cup
sandwiched between `e_a` and `e_{a+2}` is the cap–cup `e_a` of the `N` strands. -/
theorem sand_E1E2 (hab : a + 1 + (b + 1) ≤ N) (hΔa : JW.Good (T.tl N) (a + 1)) (hΔb : JW.Good (T.tl N) (b + 1)) :
    T.sand N (a + 1) (T.f (N + 2) (a + 1) * T.e (N + 2) (a + 1) * T.f (N + 2) (a + 1) *
        (T.fsh (N + 2) (a + 3) (b + 1) * T.e (N + 2) (a + 3) * T.fsh (N + 2) (a + 3) (b + 1))) =
      T.f N (a + 1) * T.fsh N (a + 1) (b + 1) * T.e N (a + 1) * (T.f N (a + 1) * T.fsh N (a + 1) (b + 1)) := by
  obtain ⟨N', rfl⟩ : ∃ N', N = N' + 2 := ⟨N - 2, by omega⟩
  have hp : T.comp (T.cap (N' + 2) (a + 1))
      (T.comp (T.e (N' + 2 + 2) (a + 1)) (T.comp (T.e (N' + 2 + 2) (a + 3)) (T.cup (N' + 2) (a + 1)))) =
      T.e (N' + 2) (a + 1) := T.planar_e_both N' a (by omega)
  -- the commutations inside `N' + 4` strands
  have c12 : T.f (N' + 2 + 2) (a + 1) * T.fsh (N' + 2 + 2) (a + 3) (b + 1) =
      T.fsh (N' + 2 + 2) (a + 3) (b + 1) * T.f (N' + 2 + 2) (a + 1) :=
    T.f_comm_fsh (N' + 2 + 2) (a + 1) (a + 3) (b + 1) (by omega) (by omega)
  have cE1 : T.e (N' + 2 + 2) (a + 1) * T.fsh (N' + 2 + 2) (a + 3) (b + 1) =
      T.fsh (N' + 2 + 2) (a + 3) (b + 1) * T.e (N' + 2 + 2) (a + 1) :=
    T.e_comm_fsh (N' + 2 + 2) (a + 1) (a + 3) (b + 1) (by omega) (by omega)
  have cE2 : T.f (N' + 2 + 2) (a + 1) * T.e (N' + 2 + 2) (a + 3) =
      T.e (N' + 2 + 2) (a + 3) * T.f (N' + 2 + 2) (a + 1) :=
    JW.f_comm (T.tl (N' + 2 + 2)) (a + 1) (a + 3) (by omega) (by show a + 3 < N' + 2 + 2; omega)
  rw [sand_apply]
  simp only [T.mul_def, T.comp_assoc]
  rw [← T.comp_id (T.cup (N' + 2) (a + 1)), T.g2_cup (N' + 2) (a + 1) (b + 1) (by omega),
    T.cap_g1 (N' + 2) (a + 1) (by omega),
    T.comp_swap _ _ c12, T.comp_swap _ _ cE1, T.cap_g2 (N' + 2) (a + 1) (b + 1) (by omega),
    T.comp_swap _ _ cE2, T.g1_cup (N' + 2) (a + 1) (by omega),
    ← T.comp_assoc (T.e _ (a + 3)), ← T.comp_assoc (T.e _ (a + 1)), ← T.comp_assoc (T.cap _ _), hp, T.comp_id]

/-! ### The key computation -/

/-- **The key computation**: the sandwich of `f_{a+1} ⊗ f_{b+1}` between `cap N a` and `cup N a`, uniformly in
`a, b` (`rho 0 = 0`). -/
theorem sand_F (hab : a + b ≤ N) (hΔa : JW.Good (T.tl N) (a + 1)) (hΔb : JW.Good (T.tl N) (b + 1)) :
    T.sand N a (T.ff (N + 2) (a + 1) (b + 1)) =
      (T.δ - rho T.δ a - rho T.δ b) • T.ff N a b + (rho T.δ a * rho T.δ b) • (T.ff N a b * T.e N a * T.ff N a b) := by
  have hF : T.ff (N + 2) (a + 1) (b + 1) =
      (T.f (N + 2) a - rho T.δ a • (T.f (N + 2) a * T.e (N + 2) a * T.f (N + 2) a)) *
        (T.fsh (N + 2) (a + 2) b -
          rho T.δ b • (T.fsh (N + 2) (a + 2) b * T.e (N + 2) (a + 2) * T.fsh (N + 2) (a + 2) b)) := by
    rw [ff, T.f_succ_rho, T.fsh_succ_rho (N + 2) (a + 1) b (by omega) hΔb]
  have hexp : ∀ (g₁ g₂ E₁ E₂ : T.End (N + 2)) (r s : K),
      (g₁ - r • (g₁ * E₁ * g₁)) * (g₂ - s • (g₂ * E₂ * g₂)) =
        g₁ * g₂ - s • (g₁ * (g₂ * E₂ * g₂)) - r • (g₁ * E₁ * g₁ * g₂) +
          (r * s) • (g₁ * E₁ * g₁ * (g₂ * E₂ * g₂)) := by
    intro g₁ g₂ E₁ E₂ r s
    simp only [mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, smul_sub, smul_smul, mul_comm s r]
    abel
  rw [hF, hexp, map_add, map_sub, map_sub, map_smul, map_smul, map_smul, T.sand_G N a b hab]
  -- the three `rho`-weighted sandwiches, uniformly in `a`, `b`
  have h1 : rho T.δ a • T.sand N a (T.f (N + 2) a * T.e (N + 2) a * T.f (N + 2) a * T.fsh (N + 2) (a + 2) b) =
      rho T.δ a • T.ff N a b := by
    match a, hab, hΔa with
    | 0, _, _ => simp [rho]
    | a + 1, hab, hΔa => rw [T.sand_E1 N a b (by omega) (hΔa.mono _ (by omega))]
  have h2 : rho T.δ b •
        T.sand N a (T.f (N + 2) a * (T.fsh (N + 2) (a + 2) b * T.e (N + 2) (a + 2) * T.fsh (N + 2) (a + 2) b)) =
      rho T.δ b • T.ff N a b := by
    match b, hab, hΔb with
    | 0, _, _ => simp [rho]
    | b + 1, hab, hΔb => rw [T.sand_E2 N a b (by omega) (hΔb.mono _ (by omega))]
  have h3 : (rho T.δ a * rho T.δ b) • T.sand N a (T.f (N + 2) a * T.e (N + 2) a * T.f (N + 2) a *
        (T.fsh (N + 2) (a + 2) b * T.e (N + 2) (a + 2) * T.fsh (N + 2) (a + 2) b)) =
      (rho T.δ a * rho T.δ b) • (T.ff N a b * T.e N a * T.ff N a b) := by
    match a, b, hab, hΔa, hΔb with
    | 0, _, _, _, _ => simp [rho]
    | _, 0, _, _, _ => simp [rho]
    | a + 1, b + 1, hab, hΔa, hΔb =>
      rw [T.sand_E1E2 N a b (by omega) (hΔa.mono _ (by omega)) (hΔb.mono _ (by omega))]
  rw [h1, h2, h3, ff, sub_smul, sub_smul]
  abel

end Key

end TLCat
end TLC
end JonesRec

-- No `sorry`: prints only Lean's three standard axioms (or fewer).
#print axioms JonesRec.TLC.TLCat.sand_F
