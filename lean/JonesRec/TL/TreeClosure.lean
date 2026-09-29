import JonesRec.TL.TetMain
import JonesRec.Engine.SixJFacts

/-! F7 (plan §3.7): the closure `tr (Pout * C)` of an endomorphism with known matrices on the y-trees.
Contents: `vYs`, `Pout_fusion`, `vYs_vY`, `channel_collapse` (step 4), `tr_Pout_of_matrices`. -/

namespace JonesRec
namespace TLC
universe u
namespace TLCat
variable {K : Type*} [Field K] (T : TLCat.{u} K)

noncomputable def vYs (n j y : ℕ) : T.Hom (n + n + n) j := T.comp (T.Vsg y n j) (T.wrn n (T.Vsg n n y))

theorem Pout_fusion (hδ0 : T.δ ≠ 0) (n : ℕ) (hΔ : ∀ k ≤ 3 * n, JW.Δ T.δ k ≠ 0) :
    T.Pout n n = ∑ y ∈ Finset.range (n + n + 1), ∑ j ∈ Finset.range (y + n + 1),
      (JW.Δ T.δ y / T.θg n n y * (JW.Δ T.δ j / T.θg y n j)) • T.comp (T.vY n n j y) (T.vYs n j y) := by
  have hterm : ∀ y ∈ Finset.range (n + n + 1),
      T.comp (T.wrn n (T.comp (T.Vg n n y) (T.Vsg n n y))) (T.fsh (n + n + n) (n + n) n) =
      ∑ j ∈ Finset.range (y + n + 1), (JW.Δ T.δ j / T.θg y n j) • T.comp (T.vY n n j y) (T.vYs n j y) := by
    intro y hy
    have hy' : y ≤ n + n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hy)
    have hVf : T.wrn n (T.Vg n n y) = T.comp (T.wrn n (T.Vg n n y)) (T.f (y + n) y) := by
      rw [← T.wrn_f y y n le_rfl, ← T.wrn_comp, T.VgM_f (fun k hk => hΔ k (by omega))]
    have hI1 := T.wrn_fsh n (T.VsgM_mem_gen (n + n) n n y)
    have hfus := T.fusion hδ0 y n (fun k hk => hΔ k (by omega))
    calc T.comp (T.wrn n (T.comp (T.Vg n n y) (T.Vsg n n y))) (T.fsh (n + n + n) (n + n) n)
        = T.comp (T.wrn n (T.Vg n n y))
            (T.comp (T.wrn n (T.Vsg n n y)) (T.fsh (n + n + n) (n + n) n)) := by
          rw [T.wrn_comp, T.comp_assoc]
      _ = T.comp (T.comp (T.wrn n (T.Vg n n y)) (T.f (y + n) y))
            (T.comp (T.fsh (y + n) y n) (T.wrn n (T.Vsg n n y))) := by
          rw [hI1, ← hVf]
      _ = T.compL (T.wrn n (T.Vg n n y)) (T.compR (T.wrn n (T.Vsg n n y)) (T.ff (y + n) y n)) := by
          show _ = T.comp (T.wrn n (T.Vg n n y)) (T.comp (T.ff (y + n) y n) (T.wrn n (T.Vsg n n y)))
          simp only [ff, T.mul_def, T.comp_assoc]
      _ = _ := by
          rw [hfus, map_sum, map_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_smul, map_smul]
          simp only [compL, compR, LinearMap.coe_mk, AddHom.coe_mk, vY, vYs, T.comp_assoc]
  have hfus := T.fusion hδ0 n n (fun k hk => hΔ k (by omega))
  let Φ : T.Hom (n + n) (n + n) →ₗ[K] T.End (n + n + n) :=
    (T.compR (T.fsh (n + n + n) (n + n) n)).comp (T.wrnL n)
  have hΦ : ∀ x, Φ x = T.comp (T.wrn n x) (T.fsh (n + n + n) (n + n) n) := fun x => rfl
  have hP : T.Pout n n = Φ (T.ff (n + n) n n) := by rw [hΦ, Pout, T.mul_def]
  rw [hP, hfus, map_sum]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [map_smul, hΦ, hterm y hy, Finset.smul_sum]
  simp only [smul_smul]

theorem vYs_vY (hδ0 : T.δ ≠ 0) (n j y y' : ℕ) (hΔ : ∀ k ≤ 3 * n, JW.Δ T.δ k ≠ 0) (hy : y ≤ n + n)
    (hy' : y' ≤ n + n) : T.comp (T.vYs n j y) (T.vY n n j y') =
      if y = y' then (T.θg n n y / JW.Δ T.δ y * (T.θg y n j / JW.Δ T.δ j)) • T.f j j else 0 := by
  rw [vYs, vY, T.comp_assoc, ← T.comp_assoc (T.wrn n _), ← T.wrn_comp]
  split_ifs with h
  · subst h
    rw [T.bubbleM hδ0 (fun k hk => hΔ k (by omega)), T.wrn_smul, T.wrn_f _ _ _ le_rfl, T.comp_smul_left,
      T.comp_smul_right, T.f_Vg y n j (fun k hk => hΔ k (by omega)),
      T.bubbleM hδ0 (fun k hk => hΔ k (by omega)), smul_smul]
  · rw [T.Vsg_Vg_ne hδ0 hy' hy (fun k hk => hΔ k (by omega)) (Ne.symm h), T.wrn_zero, T.zero_comp,
      T.comp_zero]

/-- Step 4 (per channel): the summand at channel `c_i` is `Δ_j · M j i i`. -/
theorem channel_collapse [DecidableEq K] (hδ0 : T.δ ≠ 0) (A : K) (hA : A ≠ 0)
    (h4 : A ^ (2 : ℤ) - A ^ (-2 : ℤ) ≠ 0) (hδA : T.δ = -(A ^ (2 : ℤ) + A ^ (-2 : ℤ))) (n : ℕ)
    (hΔ : ∀ k ≤ 3 * n, JW.Δ T.δ k ≠ 0) (C : T.End (n + n + n))
    (M : ∀ j : ℕ, Matrix (Fin (Engine.dim n j)) (Fin (Engine.dim n j)) K)
    (hC : ∀ j ≤ 3 * n, ∀ i : Fin (Engine.dim n j), T.comp C (T.vY n n j ((Engine.channels n j).get i)) =
      ∑ i', M j i i' • T.vY n n j ((Engine.channels n j).get i'))
    (j : ℕ) (hj : j ≤ 3 * n) (i : Fin (Engine.dim n j)) :
    (JW.Δ T.δ ((Engine.channels n j).get i) / T.θg n n ((Engine.channels n j).get i) *
      (JW.Δ T.δ j / T.θg ((Engine.channels n j).get i) n j)) *
      T.tr j (T.comp (T.comp (T.vYs n j ((Engine.channels n j).get i)) C)
        (T.vY n n j ((Engine.channels n j).get i))) = JW.Δ T.δ j * M j i i := by
  have hmem := Table.mem_channels (List.get_mem (Engine.channels n j) i)
  have hlin : T.comp (T.vYs n j ((Engine.channels n j).get i))
      (∑ i', M j i i' • T.vY n n j ((Engine.channels n j).get i')) =
      ∑ i', M j i i' • T.comp (T.vYs n j ((Engine.channels n j).get i))
        (T.vY n n j ((Engine.channels n j).get i')) :=
    (map_sum (T.compL (T.vYs n j ((Engine.channels n j).get i))) _ _).trans
      (Finset.sum_congr rfl fun i' _ => map_smul _ _ _)
  rw [T.comp_assoc, hC j hj i, hlin]
  simp only [fun i' => T.vYs_vY hδ0 n j ((Engine.channels n j).get i) ((Engine.channels n j).get i') hΔ
    (chan_le i) (chan_le i'), (channels_nodup n j).get_inj_iff, smul_ite, smul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, if_true, map_smul, smul_eq_mul]
  rw [T.tr_f j j hδ0 le_rfl (fun k hk => hΔ k (by omega)), Nat.sub_self, pow_zero, one_mul]
  have hq := qint_ne_zero_of_Δ A hA h4 hδA (L := 3 * n + 1) (fun k hk => hΔ k (by omega))
  have hΔc : JW.Δ T.δ ((Engine.channels n j).get i) ≠ 0 := hΔ _ (by omega)
  have hΔj : JW.Δ T.δ j ≠ 0 := hΔ _ hj
  have hθ1 : T.θg n n ((Engine.channels n j).get i) ≠ 0 := by
    rw [T.θg_engine A hA h4 hδA hδ0 ⟨by omega, by omega, by omega, by omega⟩ (fun k hk => hΔ k (by omega))]
    exact engine_theta_ne_zero A hq ⟨by omega, by omega, by omega, by omega⟩ (by omega)
  have hθ2 : T.θg ((Engine.channels n j).get i) n j ≠ 0 := by
    rw [T.θg_engine A hA h4 hδA hδ0 ⟨by omega, by omega, by omega, by omega⟩ (fun k hk => hΔ k (by omega))]
    exact engine_theta_ne_zero A hq ⟨by omega, by omega, by omega, by omega⟩ (by omega)
  field_simp

/-- **The closure of any endomorphism with known matrices on the y-trees.** -/
theorem tr_Pout_of_matrices [DecidableEq K] (hδ0 : T.δ ≠ 0) (A : K) (hA : A ≠ 0)
    (h4 : A ^ (2 : ℤ) - A ^ (-2 : ℤ) ≠ 0) (hδA : T.δ = -(A ^ (2 : ℤ) + A ^ (-2 : ℤ))) (n : ℕ)
    (hΔ : ∀ k ≤ 3 * n, JW.Δ T.δ k ≠ 0) (C : T.End (n + n + n))
    (M : ∀ j : ℕ, Matrix (Fin (Engine.dim n j)) (Fin (Engine.dim n j)) K)
    (hC : ∀ j ≤ 3 * n, ∀ i : Fin (Engine.dim n j), T.comp C (T.vY n n j ((Engine.channels n j).get i)) =
      ∑ i', M j i i' • T.vY n n j ((Engine.channels n j).get i')) :
    T.tr (n + n + n) (T.Pout n n * C) =
      ((Engine.totals n).map fun j => Engine.loop A j * Matrix.trace (M j)).sum := by
  -- the summand
  let g : ℕ → ℕ → K := fun y j => (JW.Δ T.δ y / T.θg n n y * (JW.Δ T.δ j / T.θg y n j)) *
    T.tr j (T.comp (T.comp (T.vYs n j y) C) (T.vY n n j y))
  -- step 1: expand `Pout`, cycle the trace
  have h1 : T.tr (n + n + n) (T.Pout n n * C) =
      ∑ y ∈ Finset.range (n + n + 1), ∑ j ∈ Finset.range (y + n + 1), g y j := by
    rw [T.Pout_fusion hδ0 n hΔ]
    simp only [Finset.sum_mul, smul_mul_assoc, map_sum, map_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun j _ => ?_
    rw [T.mul_def, T.comp_assoc, T.tr_comp]
  -- step 2: rectangularise the inner range to `range (3n+1)`, then swap
  have h2 : ∑ y ∈ Finset.range (n + n + 1), ∑ j ∈ Finset.range (y + n + 1), g y j =
      ∑ j ∈ Finset.range (3 * n + 1), ∑ y ∈ Finset.range (n + n + 1), g y j := by
    have hext : ∀ y ∈ Finset.range (n + n + 1),
        ∑ j ∈ Finset.range (y + n + 1), g y j = ∑ j ∈ Finset.range (3 * n + 1), g y j := by
      intro y hy
      rw [Finset.mem_range] at hy
      apply Finset.sum_subset
      · intro j hj
        rw [Finset.mem_range] at hj ⊢
        omega
      · intro j _ hj
        rw [Finset.mem_range] at hj
        have hna : ¬ Adm y n j := fun h => hj (by omega)
        simp only [g, vY, T.Vg_eq_zero hna, T.comp_zero, map_zero, mul_zero]
    rw [Finset.sum_congr rfl hext, Finset.sum_comm]
  -- step 3: restrict `y` to the channels, index them by `Fin (dim n j)`
  have h3 : ∀ j ∈ Finset.range (3 * n + 1), ∑ y ∈ Finset.range (n + n + 1), g y j =
      ∑ i : Fin (Engine.dim n j), g ((Engine.channels n j).get i) j := by
    intro j _
    have hsub : (Engine.channels n j).toFinset ⊆ Finset.range (n + n + 1) := by
      intro y hy
      rw [List.mem_toFinset] at hy
      have := Table.mem_channels hy
      rw [Finset.mem_range]
      omega
    rw [← Finset.sum_subset hsub ?_, List.sum_toFinset _ (channels_nodup n j)]
    · simp only [List.get_eq_getElem]
      exact (Fin.sum_univ_fun_getElem (Engine.channels n j) (fun y => g y j)).symm
    · intro y _ hy
      rw [List.mem_toFinset] at hy
      simp only [g, T.vY_chan_zero n j y hy, T.comp_zero, map_zero, mul_zero]
  -- steps 4, 5: per channel `Δ_j · M j i i`, then `Δ_j = loop A j`
  have h45 : ∀ j ∈ Finset.range (3 * n + 1),
      ∑ i : Fin (Engine.dim n j), g ((Engine.channels n j).get i) j = Engine.loop A j * Matrix.trace (M j) := by
    intro j hj
    rw [Finset.mem_range] at hj
    rw [Matrix.trace, Finset.mul_sum, ← Δ_eq_loop' A hA h4 hδA j]
    exact Finset.sum_congr rfl fun i _ =>
      T.channel_collapse hδ0 A hA h4 hδA n hΔ C M hC j (by omega) i
  -- step 6: the totals
  have h6 : ∑ j ∈ Finset.range (3 * n + 1), Engine.loop A j * Matrix.trace (M j) =
      ((Engine.totals n).map fun j => Engine.loop A j * Matrix.trace (M j)).sum := by
    unfold Engine.totals
    rw [← List.sum_toFinset _ (List.nodup_range.filter _), List.toFinset_filter, List.toFinset_range,
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hp
    · rfl
    · have hnil := Table.channels_nil n j (by simp only [decide_eq_true_eq] at hp; omega)
      haveI : IsEmpty (Fin (Engine.dim n j)) := by rw [Engine.dim, hnil, List.length_nil]; infer_instance
      rw [Matrix.trace, Finset.univ_eq_empty, Finset.sum_empty, mul_zero]
  rw [h1, h2, Finset.sum_congr rfl fun j hj => (h3 j hj).trans (h45 j hj), h6]

end TLCat
end TLC
end JonesRec

#print axioms JonesRec.TLC.TLCat.tr_Pout_of_matrices
#print axioms JonesRec.TLC.TLCat.Pout_fusion
#print axioms JonesRec.TLC.TLCat.vYs_vY
