import JonesRec.TL.KLPlat

/-!
# The cup state of an insertion plan, and the caps as its dagger

The plat bracket (`TL/KLPlat.lean`) closes the cabled word between the bare cabled cups `cupsOfK n bot L` and caps
`capsOfK n top L` of two insertion plans, with the projectors `PoutC n L` (`f_n` on every cable) on both sides.  The
engine (`Engine/Plat/Algorithm.lean`) starts from the cup vector `cupVec A n bot` on the admissible label paths.
This file proves that the two starts agree, and that the caps are the dagger of the cups.

* **Projectors.**  `PoutC` fixes every comb whose labels are generic (`PoutC_combT`, from `fsh_Vg`), hence every
  state (`PoutC_st`), and is self-adjoint (`dag_PoutC`).
* **One cup.**  The projectors turn a bare cabled cup into the projected one: `PoutC ∘ insC = insP ∘ PoutC`
  (`PoutC_insC`, from the exchange laws `cupE_exch`, `Pnew_exch` of `TL/Plat/Comb.lean`); typed by the number of
  cables, `PoutC_insCK`.  A projected cup inserted after cable `m` maps the state of the cup vector of `plan` to the
  state of the cup vector of `m :: plan` (`insP_st_cupVec`, `insPK_st`: `Comb.insP_st` read on `cupVec`).
* **The cup state** (`PoutC_cupsOfK`): for a valid plan (`PlanOK`, each cup after an existing cable), by induction
  on the plan from the empty state (`st_zero`),
  `PoutC ∘ cupsOfK n plan (2 · length) = st n (2 · length) (cupVec A n plan)`, the engine's starting vector.
  Genericity: `Δ_k ≠ 0` for `k ≤ 2 · length · n`, `δ ≠ 0`, `A² ≠ A⁻²`, `δ = −(A² + A⁻²)`.
* **Caps.**  The dagger of a cup stack `cupsG` is the cap stack `capsG` (`dag_cupsG`), so the bare cabled cap is the
  dagger of the bare cabled cup (`dag_insC`, `dag_insCK`) and the caps of a valid plan are the dagger of its cups
  (`dag_cupsOfK`).

The comb basis, the states `st`, `insP_st` and the exchange laws are `TL/Plat/Comb.lean`; `cupVec`, the paths and
`PlanOK` are `Engine/Plat/Algorithm.lean` and `Engine/Plat/Data.lean`; `fsh_Vg`, `wrn_fsh`, the dagger axioms and
the Jones–Wenzl recursions are the project's TL library.
-/

namespace JonesRec
namespace TLC
universe u
namespace TLCat
variable {K : Type*} [Field K] (T : TLCat.{u} K)
open Engine.Plat

/-! ### The projectors on the cables -/

/-- `PoutC` fixes a comb whose labels are generic. -/
theorem PoutC_combT (n : ℕ) (c : ℕ → ℕ) : ∀ L z, (∀ i < L, ∀ k ≤ c i + n, JW.Δ T.δ k ≠ 0) →
    T.comp (T.PoutC n L) (T.combT n c L z) = T.combT n c L z
  | 0, z, _ => T.id_comp _
  | L + 1, z, hΔ => by
    show T.comp (T.comp (T.wrn n (T.PoutC n L)) (T.fsh (tgtN n L + n) (tgtN n L) n))
      (T.comp (T.wrn n (T.combT n c L (c L))) (T.Vg (c L) n z)) = T.comp (T.wrn n (T.combT n c L (c L))) (T.Vg (c L) n z)
    rw [T.comp_assoc, ← T.comp_assoc (T.fsh _ _ _), ← T.wrn_fsh n (T.combT_mem_gen n c L (c L)), T.comp_assoc,
      T.fsh_Vg (c L) n z (hΔ L (by omega)), ← T.comp_assoc, ← T.wrn_comp,
      PoutC_combT n c L (c L) (fun i hi => hΔ i (by omega))]

/-- `PoutC` is self-adjoint. -/
theorem dag_PoutC (D : Dagger T) (n : ℕ) : ∀ L, D.dag (T.PoutC n L) = T.PoutC n L
  | 0 => D.dag_one _
  | L + 1 => by
    show D.dag (T.wrn n (T.PoutC n L) * T.fsh (tgtN n L + n) (tgtN n L) n) = _
    rw [D.dag_mul, D.dag_fsh, Dagger.dag_wrn, dag_PoutC D n L]
    exact (T.wrn_fsh n (T.PoutC_mem_gen n L)).symm

/-! ### Caps are the dagger of cups -/

/-- The dagger of a stack of cups is the stack of caps. -/
theorem dag_cupsG (D : Dagger T) (C q : ℕ) (hq : q ≤ C) : ∀ m, D.dag (T.cupsG C q m) = T.capsG C q m
  | 0 => D.dag_id _
  | m + 1 => by
    show D.dag (T.comp (T.cup (C + 2 * m) (q + m)) (T.cupsG C q m)) = T.comp (T.capsG C q m) (T.cap (C + 2 * m) (q + m))
    rw [D.dag_comp, D.dag_cup _ _ (by omega), dag_cupsG D C q hq m]

/-- The bare cabled cap is the dagger of the bare cabled cup. -/
theorem dag_insC (D : Dagger T) (n m : ℕ) : ∀ j, D.dag (T.insC n m j) = T.insCap n m j
  | 0 => by
    show D.dag (T.comp (T.eqH _) (T.cupsG (tgtN n m) (tgtN n m) n)) = _
    rw [D.dag_comp, Dagger.dag_eqH, T.dag_cupsG D _ _ le_rfl]
    rfl
  | j + 1 => by
    show D.dag (T.wrn n (T.insC n m j)) = T.wrn n (T.insCap n m j)
    rw [Dagger.dag_wrn, dag_insC D n m j]

theorem dag_insCK (D : Dagger T) (n m L : ℕ) (hm : m ≤ L) : D.dag (T.insCK n m L) = T.insCapK n m L := by
  obtain ⟨j, rfl⟩ : ∃ j, L = m + j := ⟨L - m, by omega⟩
  rw [T.insCK_eq, T.insCapK_eq]
  exact T.dag_insC D n m j

/-- **The caps of a valid plan are the dagger of its cups.** -/
theorem dag_cupsOfK (D : Dagger T) (n : ℕ) :
    ∀ plan : List ℕ, PlanOK plan → D.dag (T.cupsOfK n plan (2 * plan.length)) = T.capsOfK n plan (2 * plan.length)
  | [], _ => D.dag_id _
  | m :: plan, h => by
    show D.dag (T.comp (T.insCK n m (2 * plan.length)) (T.cupsOfK n plan (2 * plan.length))) =
      T.comp (T.capsOfK n plan (2 * plan.length)) (T.insCapK n m (2 * plan.length))
    rw [D.dag_comp, T.dag_insCK D n m _ h.1, dag_cupsOfK D n plan h.2]

/-! ### One cup under the projectors -/

/-- The projectors turn a bare cabled cup into the projected one. -/
theorem PoutC_insC (n m : ℕ) : ∀ j,
    T.comp (T.PoutC n (m + j + 2)) (T.insC n m j) = T.comp (T.insP n m j) (T.PoutC n (m + j))
  | 0 => by
    have hP := T.PoutC_mem_gen n m
    have hx := T.Pnew_exch n hP
    have he := T.cupE_exch n hP
    simp only [Pnew, T.mul_def, T.comp_assoc] at hx
    show T.comp (T.wrn n (T.wrn n (T.PoutC n m) * T.fsh (tgtN n m + n) (tgtN n m) n) *
        T.fsh (tgtN n m + n + n) (tgtN n m + n) n) (T.cupE n (tgtN n m)) =
      T.comp (T.comp (T.Pnew n (tgtN n m)) (T.cupE n (tgtN n m))) (T.PoutC n m)
    simp only [Pnew, T.mul_def, T.wrn_comp, T.wrn_fsh' _ _ _ _ le_rfl, T.comp_assoc]
    conv_rhs => rw [he, ← T.comp_assoc (T.fsh _ (tgtN n m + n) n), ← T.comp_assoc (T.fsh _ (tgtN n m) n), hx]
    simp only [T.comp_assoc]
  | j + 1 => by
    show T.comp (T.wrn n (T.PoutC n (m + j + 2)) * T.fsh (tgtN n (m + j + 2) + n) (tgtN n (m + j + 2)) n)
        (T.wrn n (T.insC n m j)) =
      T.comp (T.wrn n (T.insP n m j)) (T.wrn n (T.PoutC n (m + j)) * T.fsh (tgtN n (m + j) + n) (tgtN n (m + j)) n)
    rw [T.mul_def, T.mul_def, T.comp_assoc, ← T.wrn_fsh n (T.insC_mem_gen n m j), ← T.comp_assoc, ← T.wrn_comp,
      PoutC_insC n m j, T.wrn_comp, T.comp_assoc]

theorem PoutC_insCK (n m L : ℕ) (hm : m ≤ L) :
    T.comp (T.PoutC n (L + 2)) (T.insCK n m L) = T.comp (T.insPK n m L) (T.PoutC n L) := by
  obtain ⟨j, rfl⟩ : ∃ j, L = m + j := ⟨L - m, by omega⟩
  rw [T.insCK_eq, T.insPK_eq]
  exact T.PoutC_insC n m j

/-! ### States of cup vectors -/

/-- The empty plan: the state of the empty cup vector is the identity of the empty object. -/
theorem st_zero (A : K) (n : ℕ) : T.st n 0 (cupVec A n []) = T.id 0 := by
  have hp : (paths n 0).toFinset = {[0]} := by simp [paths, ext]
  unfold st
  rw [hp, Finset.sum_singleton]
  show (if [0] = [0] then (1 : K) else 0) • T.Vg 0 0 (0 : ℕ) = T.id 0
  rw [if_pos rfl, one_smul, T.Vg_self_zero 0 (fun _ h => absurd h (Nat.not_lt_zero _))]
  exact JW.f_zero _

/-- A projected cup after cable `m` maps the state of `cupVec plan` to the state of `cupVec (m :: plan)`. -/
theorem insP_st_cupVec (D : Dagger T) (hδ0 : T.δ ≠ 0) (A : K) (hA : A ≠ 0)
    (h4 : A ^ (2 : ℤ) - A ^ (-2 : ℤ) ≠ 0) (hδA : T.δ = -(A ^ (2 : ℤ) + A ^ (-2 : ℤ)))
    (n m j : ℕ) (hΔ : ∀ k ≤ (m + j + 2) * n, JW.Δ T.δ k ≠ 0) (plan : List ℕ) :
    T.comp (T.insP n m j) (T.st n (m + j) (cupVec A n plan)) = T.st n (m + j + 2) (cupVec A n (m :: plan)) :=
  T.insP_st D hδ0 A hA h4 hδA n m j hΔ _

theorem insPK_st (D : Dagger T) (hδ0 : T.δ ≠ 0) (A : K) (hA : A ≠ 0)
    (h4 : A ^ (2 : ℤ) - A ^ (-2 : ℤ) ≠ 0) (hδA : T.δ = -(A ^ (2 : ℤ) + A ^ (-2 : ℤ)))
    (n m L : ℕ) (hm : m ≤ L) (hΔ : ∀ k ≤ (L + 2) * n, JW.Δ T.δ k ≠ 0) (plan : List ℕ) :
    T.comp (T.insPK n m L) (T.st n L (cupVec A n plan)) = T.st n (L + 2) (cupVec A n (m :: plan)) := by
  obtain ⟨j, rfl⟩ : ∃ j, L = m + j := ⟨L - m, by omega⟩
  rw [T.insPK_eq]
  exact T.insP_st_cupVec D hδ0 A hA h4 hδA n m j hΔ plan

/-- `PoutC` fixes every state on generic labels. -/
theorem PoutC_st (n L : ℕ) (hΔ : ∀ k ≤ L * n, JW.Δ T.δ k ≠ 0) (V : List ℕ → K) :
    T.comp (T.PoutC n L) (T.st n L V) = T.st n L V := by
  unfold st
  rw [T.comp_fsum]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hP := mem_paths'.1 hp
  rw [T.comp_smul_right, T.PoutC_combT n (lab p) L 0 (fun i hi k hk => hΔ k (by
    have := hP.lab_le i (by omega)
    have : (i + 1) * n ≤ L * n := Nat.mul_le_mul_right n hi
    rw [Nat.succ_mul] at this; omega))]

/-- **The cup state of a valid plan**: the projected bare cups of `plan` are the state of the engine's starting
vector `cupVec A n plan`. -/
theorem PoutC_cupsOfK (D : Dagger T) (hδ0 : T.δ ≠ 0) (A : K) (hA : A ≠ 0)
    (h4 : A ^ (2 : ℤ) - A ^ (-2 : ℤ) ≠ 0) (hδA : T.δ = -(A ^ (2 : ℤ) + A ^ (-2 : ℤ))) (n B : ℕ)
    (hΔ : ∀ k ≤ B, JW.Δ T.δ k ≠ 0) :
    ∀ plan : List ℕ, PlanOK plan → 2 * plan.length * n ≤ B →
      T.comp (T.PoutC n (2 * plan.length)) (T.cupsOfK n plan (2 * plan.length)) =
        T.st n (2 * plan.length) (cupVec A n plan)
  | [], _, _ => by
    show T.comp (1 : T.End 0) (T.id 0) = T.st n 0 (cupVec A n [])
    rw [T.st_zero, T.one_def, T.id_comp]
  | m :: plan, h, hB => by
    show T.comp (T.PoutC n (2 * plan.length + 2))
        (T.comp (T.insCK n m (2 * plan.length)) (T.cupsOfK n plan (2 * plan.length))) =
      T.st n (2 * plan.length + 2) (cupVec A n (m :: plan))
    have hB' : (2 * plan.length + 2) * n ≤ B := by
      have : 2 * (m :: plan).length = 2 * plan.length + 2 := by simp; ring
      rw [← this]; exact hB
    rw [← T.comp_assoc, T.PoutC_insCK n m _ h.1, T.comp_assoc,
      PoutC_cupsOfK D hδ0 A hA h4 hδA n B hΔ plan h.2 (le_trans (Nat.mul_le_mul_right n (by omega)) hB'),
      T.insPK_st D hδ0 A hA h4 hδA n m _ h.1 (fun k hk => hΔ k (le_trans hk hB'))]

end TLCat
end TLC
end JonesRec

#print axioms JonesRec.TLC.TLCat.PoutC_combT
#print axioms JonesRec.TLC.TLCat.dag_PoutC
#print axioms JonesRec.TLC.TLCat.dag_cupsOfK
#print axioms JonesRec.TLC.TLCat.PoutC_st
#print axioms JonesRec.TLC.TLCat.PoutC_cupsOfK
