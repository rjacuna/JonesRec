import JonesRec.TL.Moves
import JonesRec.TL.TetMain
import JonesRec.TL.BraidRep
import JonesRec.Engine.Plat.Algorithm

/-!
# Recoupling at general outer labels: the plat engine's letter and cup blocks

The plat engine (`Engine/Plat/Algorithm.lean`) acts on the left comb basis of `2b` cables.  A letter `±j` changes
one label, `c j`, inside the block `(x, n, n; z)` with `x = c (j − 1)`, `z = c (j + 1)` ARBITRARY labels, and a cup
adds two labels inside the block `(x, n, n; x)`.  The 3-strand engine only meets `x = n` (`Moves.moves`).  This file
is `Moves.moves` with `x, z` free, and it identifies the engine's block formulas with the categorical ones.

* **Channels.**  The y-channels `chY x n z` (labels `y` with `(x, n, y)` and `(y, n, z)` admissible) and the
  e-channels `chE x n z` (even `e ≤ 2n` with `(x, e, z)` admissible) are the engine's lists
  (`Engine.Plat.chY`, `Engine.Plat.chE`); the trees outside them vanish (`vY_chY_zero`, `vE_chE_zero`).
* **`movesG`, `recoupleG`.**  The two tree bases of the block space `Vsand x n z`, with the pairings computed by the
  theta and tetrahedral nets (`pair_vY_vY`, `pair_vE_vE`, `tetNet_eq`), form a `KL.Moves` structure; hence every
  y-tree is `∑_e Engine.recouple A x n y n z e • vE e` — the direct 6j family `F[y, e]` of `skein/modjones.py`'s
  `sixj_family`.  Genericity: `Δ_k ≠ 0` for `k ≤ x + 2n + z`.
* **The letter.**  `genBlock` is the Python `generator_block`
  `R[y, y'] = ∑_e F[y,e] tw_e wE_e F[y',e] Dy[y']` on the channel indices.  The inverse recoupling coefficient is
  `wE_e F[y,e] Dy[y]` (`sixj'_movesG`, from `KL.expand'`, so no new q-series identity is needed).  The cabled
  crossing at left label `x` is diagonal on the e-trees with the twist eigenvalues (`sigmaX_vE`, Theorem 3 of the
  twist in `shiftL x`), so it acts on the y-trees by `genBlock` (`diagE_vY`, `crossX_vY`: the generalisation of
  `BraidRep.cross_vY` from `x = n` to any left label).  `genBlock_eq_blk`: at the labels it is the engine's `blk`.
* **The cup.**  The channel-`0` e-tree (two new colour-`n` cables capped off after the label `x`, with their
  projectors) is `∑_y A(x, y) • vY x n x y` with `A(x, y) = F[y, 0] w0 Dy[y]` (`cup_vE0`), which is the engine's
  `cupAmp` (`cup_vE0_lab`, the Python `cup_amplitudes`).

The tree spaces, the pairings of trees and nets, `KL.Moves` / `KL.expand` / `KL.expand'`, the twist
`twist_VgM'` and the engine's theta, tet and loop values are the project's TL library (`TL/Moves.lean`,
`TL/TetMain.lean`, `TL/BraidRep.lean`).
-/

namespace JonesRec
namespace TLC
universe u
namespace TLCat
variable {K : Type*} [Field K] (T : TLCat.{u} K)
open Engine.Plat (chY chE chY_nodup chE_nodup mem_chY mem_chE blk cupAmp wE dY)

/-! ### Channels -/

theorem vY_chY_zero (x n z y : ℕ) (hc : y ∉ chY x n z) : T.vY x n z y = 0 := by
  by_cases h1 : Adm x n y
  · by_cases h2 : Adm y n z
    · exact absurd (mem_chY.2 ⟨h1, h2⟩) hc
    · rw [vY, T.Vg_eq_zero h2, T.comp_zero]
  · rw [vY, T.Vg_eq_zero h1, T.wrn_zero, T.zero_comp]

theorem vE_chE_zero (hδ : T.δ ≠ 0) (x n z e : ℕ) (hc : e ∉ chE x n z) : T.vE hδ x n z e = 0 := by
  by_cases h1 : Adm n n e
  · by_cases h2 : Adm x e z
    · exact absurd (mem_chE.2 ⟨by omega, by omega, h2⟩) hc
    · rw [vE, T.Vg_eq_zero h2, T.comp_zero, T.comp_zero]
  · have h0 : ((T.shiftL x hδ).Vg n n e : T.Hom (x + e) (x + (n + n))) = 0 := (T.shiftL x hδ).Vg_eq_zero h1
    rw [vE, h0]
    exact (congrArg (T.comp _) (T.zero_comp (T.Vg x e z))).trans (T.comp_zero _)

theorem chY_le {x n z : ℕ} (i : Fin (chY x n z).length) : (chY x n z).get i ≤ x + n := by
  have := mem_chY.1 (List.get_mem (chY x n z) i); omega

theorem chE_le {x n z : ℕ} (i : Fin (chE x n z).length) : (chE x n z).get i ≤ n + n := by
  have := mem_chE.1 (List.get_mem (chE x n z) i); omega

/-- **`Moves.moves` at general outer labels.** Genericity: `Δ_k ≠ 0` for `k ≤ x + n + n + z`. -/
noncomputable def movesG (D : Dagger T) (hδ : T.δ ≠ 0) (A : K) (hA : A ≠ 0)
    (h4 : A ^ (2 : ℤ) - A ^ (-2 : ℤ) ≠ 0) (hδA : T.δ = -(A ^ (2 : ℤ) + A ^ (-2 : ℤ)))
    (x n z : ℕ) (hΔ : ∀ k ≤ x + n + n + z, JW.Δ T.δ k ≠ 0) :
    KL.Moves K ℕ (T.Vsand x n z) (Fin (chY x n z).length) (Fin (chE x n z).length) where
  θ := Engine.theta A
  Δ := Engine.loop A
  tet y e := Engine.tet A x z y n n e
  x := x
  n := n
  z := z
  yl i := (chY x n z).get i
  el i := (chE x n z).get i
  yl_inj := List.nodup_iff_injective_get.1 (chY_nodup x n z)
  el_inj := List.nodup_iff_injective_get.1 (chE_nodup x n z)
  pair := (T.pairH D z (x + n + n)).compl₁₂ (T.Vsand x n z).subtype (T.Vsand x n z).subtype
  vY i := ⟨T.vY x n z ((chY x n z).get i),
    T.vY_mem x n z _ (fun k hk => hΔ k (by omega)) (fun k hk => hΔ k (by omega)) (chY_le i)⟩
  vE i := ⟨T.vE hδ x n z ((chE x n z).get i),
    T.vE_mem hδ x n z _ (fun k hk => hΔ k (by omega)) (fun k hk => hΔ k (by omega)) (chE_le i)⟩
  pairY y y' := by
    have hY := mem_chY.1 (List.get_mem (chY x n z) y)
    show T.pairH D z (x + n + n) (T.vY x n z _) (T.vY x n z _) = _
    rw [T.pair_vY_vY D hδ x n z _ _ (fun k hk => hΔ k (by omega)) (chY_le y) (chY_le y')]
    split_ifs with h
    · rw [T.θg_engine A hA h4 hδA hδ hY.1 (fun k hk => hΔ k (by omega)),
        T.θg_engine A hA h4 hδA hδ hY.2 (fun k hk => hΔ k (by omega)), Δ_eq_loop' A hA h4 hδA,
        engine_theta_cyc A _ n z]
      ring
    · simp
  pairE e e' := by
    have hE := mem_chE.1 (List.get_mem (chE x n z) e)
    show T.pairH D z (x + n + n) (T.vE hδ x n z _) (T.vE hδ x n z _) = _
    rw [T.pair_vE_vE D hδ x n z _ _ (fun k hk => hΔ k (by omega)) (chE_le e) (chE_le e')]
    split_ifs with h
    · rw [(T.shiftL x hδ).θg_engine A hA h4 hδA hδ (a := n) (b := n) ⟨by omega, by omega, by omega, by omega⟩
        (fun k hk => hΔ k (by omega)), T.θg_engine A hA h4 hδA hδ hE.2.2 (fun k hk => hΔ k (by omega)),
        Δ_eq_loop' A hA h4 hδA]
    · simp
  pairYE y e := by
    have hY := mem_chY.1 (List.get_mem (chY x n z) y)
    have hE := mem_chE.1 (List.get_mem (chE x n z) e)
    show T.pairH D z (x + n + n) (T.vY x n z _) (T.vE hδ x n z _) = _
    rw [T.pair_vY_vE hδ D, T.tetNet_eq A hA h4 hδA hδ _ _ _ _ _ _ (by rw [Engine.adm_iff]; omega)
      (by rw [Engine.adm_iff]; omega) (by rw [Engine.adm_iff]; omega) (by rw [Engine.adm_iff]; omega)
      (fun k hk => hΔ k (by omega)), Engine.tet_rot]
  spanE := by
    rintro ⟨_, w, hw, rfl⟩
    apply mem_span_subtype
    obtain ⟨c, hc⟩ := T.spanE_core hδ x n z (fun k hk => hΔ k (by omega)) hw
    show T.sw x n z w ∈ _
    rw [hc]
    refine Submodule.sum_mem _ (fun e _ => Submodule.smul_mem _ _ ?_)
    by_cases hm : e ∈ chE x n z
    · obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hm
      exact Submodule.subset_span ⟨i, rfl⟩
    · rw [T.vE_chE_zero hδ x n z e hm]; exact Submodule.zero_mem _
  spanY := by
    rintro ⟨_, w, hw, rfl⟩
    apply mem_span_subtype
    obtain ⟨c, hc⟩ := T.spanY_core hδ x n z (fun k hk => hΔ k (by omega)) hw
    show T.sw x n z w ∈ _
    rw [hc]
    refine Submodule.sum_mem _ (fun y _ => Submodule.smul_mem _ _ ?_)
    by_cases hm : y ∈ chY x n z
    · obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hm
      exact Submodule.subset_span ⟨i, rfl⟩
    · rw [T.vY_chY_zero x n z y hm]; exact Submodule.zero_mem _
  normY_ne y := by
    have hY := mem_chY.1 (List.get_mem (chY x n z) y)
    have hq := qint_ne_zero_of_Δ A hA h4 hδA (L := x + n + n + z + 1) (fun k hk => hΔ k (by omega))
    refine div_ne_zero (mul_ne_zero (engine_theta_ne_zero A hq hY.1 (by omega))
      (engine_theta_ne_zero A hq ⟨by omega, by omega, by omega, by omega⟩ (by omega))) ?_
    rw [← Δ_eq_loop' A hA h4 hδA]; exact hΔ _ (by omega)
  normE_ne e := by
    have hE := mem_chE.1 (List.get_mem (chE x n z) e)
    have hq := qint_ne_zero_of_Δ A hA h4 hδA (L := x + n + n + z + 1) (fun k hk => hΔ k (by omega))
    refine div_ne_zero (mul_ne_zero (engine_theta_ne_zero A hq ⟨by omega, by omega, by omega, by omega⟩
      (by omega)) (engine_theta_ne_zero A hq hE.2.2 (by omega))) ?_
    rw [← Δ_eq_loop' A hA h4 hδA]; exact hΔ _ (by omega)

/-- **General recoupling**: at every y-channel of the block `(x, n, n; z)`, the y-tree is the combination of the
e-trees with the engine's coefficients `recouple(x, n, y, n, z, e)` — the family `sixj_family(x, z, n)`. -/
theorem recoupleG (D : Dagger T) (hδ : T.δ ≠ 0) (A : K) (hA : A ≠ 0)
    (h4 : A ^ (2 : ℤ) - A ^ (-2 : ℤ) ≠ 0) (hδA : T.δ = -(A ^ (2 : ℤ) + A ^ (-2 : ℤ)))
    (x n z : ℕ) (hΔ : ∀ k ≤ x + n + n + z, JW.Δ T.δ k ≠ 0) (i : Fin (chY x n z).length) :
    T.vY x n z ((chY x n z).get i)
      = ∑ k, Engine.recouple A x n ((chY x n z).get i) n z ((chE x n z).get k) •
          T.vE hδ x n z ((chE x n z).get k) := by
  have h := congrArg Subtype.val (KL.expand (T.movesG D hδ A hA h4 hδA x n z hΔ) i)
  refine h.trans ?_
  rw [Submodule.coe_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hY := mem_chY.1 (List.get_mem (chY x n z) i)
  have hE := mem_chE.1 (List.get_mem (chE x n z) k)
  show KL.sixj (T.movesG D hδ A hA h4 hδA x n z hΔ) i k • _ = _
  congr 1
  simp only [KL.sixj, movesG]
  unfold Engine.recouple
  rw [if_pos (by simp only [Bool.and_eq_true, Engine.adm_iff]; omega), Table.engine_theta_swap A n n _,
    Table.engine_theta_swap A x ((chE x n z).get k) z]
  ring

/-! ### The letter `σ_k` on the block `(x, n, n; z)`: the engine's `generator_block` -/

section Letter

/-- `U[y, e] = recouple(x, n, y, n, z, e)` (`sixj_family`). -/
def famU (A : K) (x n z : ℕ) (i : Fin (chY x n z).length) (k : Fin (chE x n z).length) : K :=
  Engine.recouple A x n ((chY x n z).get i) n z ((chE x n z).get k)

/-- `wE[e] = θ(x,e,z) θ(n,n,e) / Δ_e`. -/
def famG (A : K) (x n z : ℕ) (k : Fin (chE x n z).length) : K :=
  Engine.theta A x ((chE x n z).get k) z * Engine.theta A n n ((chE x n z).get k) / Engine.loop A ((chE x n z).get k)

/-- `Dy[y] = Δ_y / (θ(x,n,y) θ(y,n,z))`. -/
def famD (A : K) (x n z : ℕ) (i : Fin (chY x n z).length) : K :=
  Engine.loop A ((chY x n z).get i) /
    (Engine.theta A x n ((chY x n z).get i) * Engine.theta A ((chY x n z).get i) n z)

/-- **`generator_block`**: `R[y, y'] = ∑_e U[y,e] tw[e] wE[e] U[y',e] · Dy[y']`. -/
def genBlock (A : K) (x n z : ℕ) (pos : Bool) :
    Matrix (Fin (chY x n z).length) (Fin (chY x n z).length) K :=
  fun i i' => ∑ k, famU A x n z i k * Engine.twist A n n ((chE x n z).get k) pos * famG A x n z k *
    famU A x n z i' k * famD A x n z i'

/-- The pairing is symmetric (`tr_dag`). -/
theorem pairH_symm (D : Dagger T) (z N : ℕ) (v w : T.Hom z N) : T.pairH D z N v w = T.pairH D z N w v := by
  show T.tr z (T.comp (D.dag w) v) = T.tr z (T.comp (D.dag v) w)
  rw [← D.tr_dag, D.dag_comp, D.dag_dag]

/-- The inverse recoupling coefficient `⟨vE e, vY y⟩ / ‖vY y‖²` is `wE[e] U[y,e] Dy[y]` (what the engine uses). -/
theorem sixj'_movesG (D : Dagger T) (hδ : T.δ ≠ 0) (A : K) (hA : A ≠ 0)
    (h4 : A ^ (2 : ℤ) - A ^ (-2 : ℤ) ≠ 0) (hδA : T.δ = -(A ^ (2 : ℤ) + A ^ (-2 : ℤ)))
    (x n z : ℕ) (hΔ : ∀ k ≤ x + n + n + z, JW.Δ T.δ k ≠ 0) (k : Fin (chE x n z).length)
    (i : Fin (chY x n z).length) :
    KL.sixj' (T.movesG D hδ A hA h4 hδA x n z hΔ) k i = famG A x n z k * famU A x n z i k * famD A x n z i := by
  have hY := mem_chY.1 (List.get_mem (chY x n z) i)
  have hE := mem_chE.1 (List.get_mem (chE x n z) k)
  have hsym : (T.movesG D hδ A hA h4 hδA x n z hΔ).pair ((T.movesG D hδ A hA h4 hδA x n z hΔ).vE k)
      ((T.movesG D hδ A hA h4 hδA x n z hΔ).vY i) = (T.movesG D hδ A hA h4 hδA x n z hΔ).pair
      ((T.movesG D hδ A hA h4 hδA x n z hΔ).vY i) ((T.movesG D hδ A hA h4 hδA x n z hΔ).vE k) :=
    T.pairH_symm D z (x + n + n) _ _
  have hq := qint_ne_zero_of_Δ A hA h4 hδA (L := x + n + n + z + 1) (fun k hk => hΔ k (by omega))
  have t1 := engine_theta_ne_zero A hq hY.1 (by omega)
  have t2 := engine_theta_ne_zero A hq (a := (chY x n z).get i) (b := n) (c := z) hY.2 (by omega)
  have t3 := engine_theta_ne_zero A hq (a := x) (b := z) (c := (chE x n z).get k)
    ⟨by omega, by omega, by omega, by omega⟩ (by omega)
  have t4 := engine_theta_ne_zero A hq (a := n) (b := n) (c := (chE x n z).get k)
    ⟨by omega, by omega, by omega, by omega⟩ (by omega)
  have l1 : Engine.loop A ((chY x n z).get i) ≠ 0 := by rw [← Δ_eq_loop' A hA h4 hδA]; exact hΔ _ (by omega)
  have l2 : Engine.loop A ((chE x n z).get k) ≠ 0 := by rw [← Δ_eq_loop' A hA h4 hδA]; exact hΔ _ (by omega)
  rw [KL.sixj', hsym, (T.movesG D hδ A hA h4 hδA x n z hΔ).pairYE]
  simp only [KL.nY, movesG, famG, famU, famD]
  unfold Engine.recouple
  rw [if_pos (by simp only [Bool.and_eq_true, Engine.adm_iff]; omega), Table.engine_theta_swap A x _ z,
    ← engine_theta_cyc A ((chY x n z).get i) n z]
  field_simp

/-- **`σ` on the e-trees at a general left label `x`**: diagonal, the twist of the channel (Theorem 3 in
`shiftL x`). The 3-strand `sigma2_vE` is `x = n`. -/
theorem sigmaX_vE {B : K} (hB : B ≠ 0) (hδ : HδB T B) (hδ0 : T.δ ≠ 0) (x n z e : ℕ)
    (hΔ : ∀ k ≤ n + n, JW.Δ T.δ k ≠ 0) :
    T.comp (T.Xab B (x + n + n) x n n) (T.vE hδ0 x n z e) = Engine.twist B n n e true • T.vE hδ0 x n z e := by
  have hL := (T.shiftL x hδ0).twist_VgM' hB hδ (n + n) n n e rfl hΔ
  rw [T.shiftL_Xab hδ0 x (n + n) 0 n n (by omega)] at hL
  rw [vE, ← T.comp_assoc, T.Xab_eqH, T.comp_assoc, ← T.comp_assoc (T.Xab B (x + (n + n)) x n n)]
  erw [hL, T.comp_smul_left, T.comp_smul_right]

/-- **A map diagonal on the e-trees acts on the y-trees by `genBlock`'s formula** (row convention). -/
theorem diagE_vY (D : Dagger T) (hδ0 : T.δ ≠ 0) (A : K) (hA : A ≠ 0)
    (h4 : A ^ (2 : ℤ) - A ^ (-2 : ℤ) ≠ 0) (hδA : T.δ = -(A ^ (2 : ℤ) + A ^ (-2 : ℤ)))
    (x n z : ℕ) (hΔ : ∀ k ≤ x + n + n + z, JW.Δ T.δ k ≠ 0) (C : T.End (x + n + n))
    (t : Fin (chE x n z).length → K)
    (hC : ∀ k, T.comp C (T.vE hδ0 x n z ((chE x n z).get k)) = t k • T.vE hδ0 x n z ((chE x n z).get k))
    (i : Fin (chY x n z).length) :
    T.comp C (T.vY x n z ((chY x n z).get i)) = ∑ i', (∑ k, famU A x n z i k * t k * famG A x n z k *
      famU A x n z i' k * famD A x n z i') • T.vY x n z ((chY x n z).get i') := by
  have hE : ∀ k, T.vE hδ0 x n z ((chE x n z).get k) =
      ∑ i', (famG A x n z k * famU A x n z i' k * famD A x n z i') • T.vY x n z ((chY x n z).get i') := by
    intro k
    have h := congrArg Subtype.val (KL.expand' (T.movesG D hδ0 A hA h4 hδA x n z hΔ) k)
    rw [Submodule.coe_sum] at h
    refine h.trans (Finset.sum_congr rfl fun i' _ => ?_)
    rw [Submodule.coe_smul, T.sixj'_movesG D hδ0 A hA h4 hδA x n z hΔ k i']
    rfl
  have hlin : ∀ {ι : Type} [Fintype ι] (c : ι → K) (v : ι → T.Hom z (x + n + n)),
      T.comp C (∑ k, c k • v k) = ∑ k, c k • T.comp C (v k) := by
    intro ι _ c v
    have := map_sum (T.compL C) (fun k => c k • v k) Finset.univ
    simp only [compL, LinearMap.coe_mk, AddHom.coe_mk] at this
    rw [this]
    exact Finset.sum_congr rfl fun k _ => T.comp_smul_right _ _ _
  rw [T.recoupleG D hδ0 A hA h4 hδA x n z hΔ i, hlin]
  simp only [hC]
  simp only [hE, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i' _ => ?_
  rw [← Finset.sum_smul]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold famU
  ring

/-- **The cabled letter on the block `(x, n, n; z)` acts on the y-trees by `genBlock`** (row convention): the
generalisation of `BraidRep.cross_vY` from `x = n` to any left label. -/
theorem crossX_vY (D : Dagger T) (hδ0 : T.δ ≠ 0) (A : K) (hA : A ≠ 0)
    (h4 : A ^ (2 : ℤ) - A ^ (-2 : ℤ) ≠ 0) (hδA : HδB T A)
    (x n z : ℕ) (hΔ : ∀ k ≤ x + n + n + z, JW.Δ T.δ k ≠ 0) (pos : Bool) (i : Fin (chY x n z).length) :
    T.comp (T.Xab (if pos then A else A⁻¹) (x + n + n) x n n) (T.vY x n z ((chY x n z).get i)) =
      ∑ i', genBlock A x n z pos i i' • T.vY x n z ((chY x n z).get i') := by
  obtain ⟨B, hBdef⟩ : ∃ B : K, B = if pos then A else A⁻¹ := ⟨_, rfl⟩
  have hB : B ≠ 0 := by rw [hBdef]; split_ifs; exacts [hA, inv_ne_zero hA]
  have hδB : HδB T B := by rw [hBdef]; split_ifs; exacts [hδA, HδB.inv T hδA]
  have ht : ∀ c, Engine.twist B n n c true = Engine.twist A n n c pos := by
    intro c; cases pos
    · simp only [hBdef, Bool.false_eq_true, if_false, Engine.twist_inv]
    · simp only [hBdef, if_true]
  rw [← hBdef]
  refine (T.diagE_vY D hδ0 A hA h4 hδA x n z hΔ _ (fun k => Engine.twist A n n ((chE x n z).get k) pos)
    (fun k => ?_) i).trans ?_
  · rw [T.sigmaX_vE hB hδB hδ0 x n z _ (fun k hk => hΔ k (by omega)), ht]
  · rfl

/-- **The cup amplitudes of `plat_closure_general`**: the e-tree with channel `0` (two new colour-`n` strands
capped off after the label `x`, the cup with its projectors) is `∑_y A(x, y) • vY x n x y` with
`A(x, y) = F[y, 0] · w0 · Dy` — exactly `cup_amplitudes(mp, n, x, ys)`. -/
theorem cup_vE0 (D : Dagger T) (hδ0 : T.δ ≠ 0) (A : K) (hA : A ≠ 0)
    (h4 : A ^ (2 : ℤ) - A ^ (-2 : ℤ) ≠ 0) (hδA : T.δ = -(A ^ (2 : ℤ) + A ^ (-2 : ℤ)))
    (x n : ℕ) (hΔ : ∀ k ≤ x + n + n + x, JW.Δ T.δ k ≠ 0) (k0 : Fin (chE x n x).length)
    (h0 : (chE x n x).get k0 = 0) :
    T.vE hδ0 x n x 0 = ∑ i', (famG A x n x k0 * famU A x n x i' k0 * famD A x n x i') •
      T.vY x n x ((chY x n x).get i') := by
  have h := congrArg Subtype.val (KL.expand' (T.movesG D hδ0 A hA h4 hδA x n x hΔ) k0)
  rw [Submodule.coe_sum] at h
  have hv : ((T.movesG D hδ0 A hA h4 hδA x n x hΔ).vE k0 : T.Hom x (x + n + n)) = T.vE hδ0 x n x 0 := by
    show T.vE hδ0 x n x ((chE x n x).get k0) = _
    rw [h0]
  rw [← hv]
  refine h.trans (Finset.sum_congr rfl fun i' _ => ?_)
  rw [Submodule.coe_smul, T.sixj'_movesG D hδ0 A hA h4 hδA x n x hΔ k0 i']
  rfl

/-- `genBlock` at the channel indices is the engine's `blk` at the labels. -/
theorem genBlock_eq_blk (A : K) (x n z : ℕ) (pos : Bool) (i i' : Fin (chY x n z).length) :
    genBlock A x n z pos i i' = blk A x n z pos ((chY x n z).get i) ((chY x n z).get i') := by
  unfold genBlock blk
  rw [← Fin.sum_univ_fun_getElem]
  rfl

theorem fin_sum_toFinset {M : Type*} [AddCommMonoid M] (l : List ℕ) (hl : l.Nodup) (f : ℕ → M) :
    ∑ i : Fin l.length, f (l.get i) = ∑ y ∈ l.toFinset, f y := by
  rw [List.sum_toFinset f hl, ← Fin.sum_univ_fun_getElem]
  rfl

/-- **The cup amplitudes at labels**: the channel-`0` e-tree is `∑_y cupAmp(x, y) • vY x n x y`. -/
theorem cup_vE0_lab (D : Dagger T) (hδ0 : T.δ ≠ 0) (A : K) (hA : A ≠ 0)
    (h4 : A ^ (2 : ℤ) - A ^ (-2 : ℤ) ≠ 0) (hδA : T.δ = -(A ^ (2 : ℤ) + A ^ (-2 : ℤ)))
    (x n : ℕ) (hΔ : ∀ k ≤ x + n + n + x, JW.Δ T.δ k ≠ 0) :
    T.vE hδ0 x n x 0 = ∑ y ∈ (chY x n x).toFinset, cupAmp A n x y • T.vY x n x y := by
  have h0 : 0 ∈ chE x n x := mem_chE.2 ⟨rfl, by omega, ⟨by omega, by omega, by omega, by omega⟩⟩
  obtain ⟨k0, hk0⟩ := List.mem_iff_get.1 h0
  rw [T.cup_vE0 D hδ0 A hA h4 hδA x n hΔ k0 hk0]
  rw [← fin_sum_toFinset (chY x n x) (chY_nodup x n x) (fun y => cupAmp A n x y • T.vY x n x y)]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  simp only [famG, famU, famD, cupAmp, wE, dY, hk0]

end Letter

end TLCat
end TLC
end JonesRec

#print axioms JonesRec.TLC.TLCat.recoupleG
#print axioms JonesRec.TLC.TLCat.crossX_vY
#print axioms JonesRec.TLC.TLCat.cup_vE0_lab
#print axioms JonesRec.TLC.TLCat.genBlock_eq_blk
