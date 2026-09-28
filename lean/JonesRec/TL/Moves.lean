import JonesRec.TL.Trees
import JonesRec.TL.EngineFacts
import JonesRec.TL.Kappa

/-!
# The `KL.Moves` instance of a TL calculus with a dagger (the assembly)

At the table's labels (outer labels `x = n`, `z = j`, colour `n`, object `n + n + n`):

* the space is `Vsand n n j` (generated maps sandwiched by `f_n ⊗ f_n ⊗ f_n` and `f_j`);
* the y-basis and e-basis are the trees `vY`, `vE` at the labels of `Engine.channels n j`;
* the pairing is `pairH D j (n + n + n)` restricted to `Vsand`.

`vY_chan_zero`, `vE_chan_zero`: a tree at a label outside the channel list vanishes, so the span statements of
`spanY_core`, `spanE_core` restrict to the channels. `moves` assembles the instance; its only non-standard input
is `hTet`, the evaluation of the tetrahedral network `tetNet` that the Tet workflow supplies.

`sixjDirect_of_TL`: the engine's 6j table `Engine.sixjDirect A n j` is `KL.sixj` of `moves`. Since `KL.sixj`
reads only the scalar fields of `moves` (engine data by definition), that equation is bookkeeping; the TL
content is in `moves` itself. With `KL.expand` it becomes the headline `recouple_of_TL`: in `T`, each y-tree
`vY` at a channel is the combination of the e-trees `vE` with coefficients `Engine.sixjDirect A n j`.
-/

namespace JonesRec
namespace TLC
universe u
namespace TLCat
variable {K : Type*} [Field K] (T : TLCat.{u} K)

theorem vY_chan_zero (n j y : ℕ) (hc : y ∉ Engine.channels n j) : T.vY n n j y = 0 := by
  by_cases h1 : (n + n + y) % 2 = 0 ∧ n ≤ n + y ∧ n ≤ n + y ∧ y ≤ n + n
  · by_cases h2 : (y + n + j) % 2 = 0 ∧ y ≤ n + j ∧ n ≤ y + j ∧ j ≤ y + n
    · exact absurd (mem_channels_of (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) hc
    · rw [vY, T.Vg_eq_zero h2, T.comp_zero]
  · rw [vY, T.Vg_eq_zero h1, T.wrn_zero, T.zero_comp]

theorem vE_chan_zero (hδ : T.δ ≠ 0) (n j e : ℕ) (hc : e ∉ Engine.channels n j) : T.vE hδ n n j e = 0 := by
  by_cases h1 : (n + n + e) % 2 = 0 ∧ n ≤ n + e ∧ n ≤ n + e ∧ e ≤ n + n
  · by_cases h2 : (n + e + j) % 2 = 0 ∧ n ≤ e + j ∧ e ≤ n + j ∧ j ≤ n + e
    · exact absurd (mem_channels_of (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) hc
    · rw [vE, T.Vg_eq_zero h2, T.comp_zero, T.comp_zero]
  · have h0 : ((T.shiftL n hδ).Vg n n e : T.Hom (n + e) (n + (n + n))) = 0 := (T.shiftL n hδ).Vg_eq_zero h1
    rw [vE, h0]
    exact (congrArg (T.comp _) (T.zero_comp (T.Vg n e j))).trans (T.comp_zero _)

theorem mem_span_subtype {M : Type*} [AddCommGroup M] [Module K M] (p : Submodule K M) {ι : Type*}
    (f : ι → p) (v : p) (hv : (v : M) ∈ Submodule.span K (Set.range fun i => (f i : M))) :
    v ∈ Submodule.span K (Set.range f) := by
  have : (v : M) ∈ (Submodule.span K (Set.range f)).map p.subtype := by
    rw [Submodule.map_span, ← Set.range_comp]; exact hv
  obtain ⟨s, hs, hs'⟩ := this
  rwa [show v = s from Subtype.ext hs'.symm]

theorem chan_le {n j : ℕ} (i : Fin (Engine.dim n j)) : (Engine.channels n j).get i ≤ n + n := by
  have := Table.mem_channels (List.get_mem (Engine.channels n j) i); omega


/-- **The assembled `KL.Moves`** at the table's labels `x = n`, `z = j`. -/
noncomputable def moves (D : Dagger T) (hδ : T.δ ≠ 0) (A : K) (hA : A ≠ 0)
    (h4 : A ^ (2 : ℤ) - A ^ (-2 : ℤ) ≠ 0) (hδA : T.δ = -(A ^ (2 : ℤ) + A ^ (-2 : ℤ)))
    (n j : ℕ) (hj : j ≤ 3 * n) (hΔ : ∀ k ≤ 3 * n, JW.Δ T.δ k ≠ 0)
    (hTet : ∀ y e, y ∈ Engine.channels n j → e ∈ Engine.channels n j →
      T.tetNet hδ y n j e n n = Engine.tet A y n j e n n) :
    KL.Moves K ℕ (T.Vsand n n j) (Fin (Engine.dim n j)) (Fin (Engine.dim n j)) where
  θ := Engine.theta A
  Δ := Engine.loop A
  tet y e := Engine.tet A n j y n n e
  x := n
  n := n
  z := j
  yl i := (Engine.channels n j).get i
  el i := (Engine.channels n j).get i
  yl_inj := List.nodup_iff_injective_get.1 (channels_nodup n j)
  el_inj := List.nodup_iff_injective_get.1 (channels_nodup n j)
  pair := (T.pairH D j (n + n + n)).compl₁₂ (T.Vsand n n j).subtype (T.Vsand n n j).subtype
  vY i := ⟨T.vY n n j ((Engine.channels n j).get i),
    T.vY_mem n n j _ (fun k hk => hΔ k (by omega)) (fun k hk => hΔ k (by omega)) (chan_le i)⟩
  vE i := ⟨T.vE hδ n n j ((Engine.channels n j).get i),
    T.vE_mem hδ n n j _ (fun k hk => hΔ k (by omega)) (fun k hk => hΔ k (by omega)) (chan_le i)⟩
  pairY y y' := by
    have hY := Table.mem_channels (List.get_mem (Engine.channels n j) y)
    have hY' := chan_le y'
    show T.pairH D j (n + n + n) (T.vY n n j _) (T.vY n n j _) = _
    rw [T.pair_vY_vY D hδ n n j _ _ (fun k hk => hΔ k (by omega)) (chan_le y) hY']
    split_ifs with h
    · rw [T.θg_engine A hA h4 hδA hδ (a := n) (b := n) ⟨by omega, by omega, by omega, by omega⟩
        (fun k hk => hΔ k (by omega)), T.θg_engine A hA h4 hδA hδ (b := n) (c := j)
        ⟨by omega, by omega, by omega, by omega⟩ (fun k hk => hΔ k (by omega)), Δ_eq_loop' A hA h4 hδA,
        engine_theta_cyc A _ n j]
      ring
    · simp
  pairE e e' := by
    have hE := Table.mem_channels (List.get_mem (Engine.channels n j) e)
    show T.pairH D j (n + n + n) (T.vE hδ n n j _) (T.vE hδ n n j _) = _
    rw [T.pair_vE_vE D hδ n n j _ _ (fun k hk => hΔ k (by omega)) (chan_le e) (chan_le e')]
    split_ifs with h
    · rw [(T.shiftL n hδ).θg_engine A hA h4 hδA hδ (a := n) (b := n) ⟨by omega, by omega, by omega, by omega⟩
        (fun k hk => hΔ k (by omega)), T.θg_engine A hA h4 hδA hδ (a := n) (c := j)
        ⟨by omega, by omega, by omega, by omega⟩ (fun k hk => hΔ k (by omega)), Δ_eq_loop' A hA h4 hδA]
    · simp
  pairYE y e := by
    show T.pairH D j (n + n + n) (T.vY n n j _) (T.vE hδ n n j _) = _
    rw [T.pair_vY_vE hδ D, hTet _ _ (List.get_mem _ y) (List.get_mem _ e), Engine.tet_rot]
  spanE := by
    rintro ⟨_, w, hw, rfl⟩
    apply mem_span_subtype
    obtain ⟨c, hc⟩ := T.spanE_core hδ n n j (fun k hk => hΔ k (by omega)) hw
    show T.sw n n j w ∈ _
    rw [hc]
    refine Submodule.sum_mem _ (fun e _ => Submodule.smul_mem _ _ ?_)
    by_cases hm : e ∈ Engine.channels n j
    · obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hm
      exact Submodule.subset_span ⟨i, rfl⟩
    · rw [T.vE_chan_zero hδ n j e hm]; exact Submodule.zero_mem _
  spanY := by
    rintro ⟨_, w, hw, rfl⟩
    apply mem_span_subtype
    obtain ⟨c, hc⟩ := T.spanY_core hδ n n j (fun k hk => hΔ k (by omega)) hw
    show T.sw n n j w ∈ _
    rw [hc]
    refine Submodule.sum_mem _ (fun y _ => Submodule.smul_mem _ _ ?_)
    by_cases hm : y ∈ Engine.channels n j
    · obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hm
      exact Submodule.subset_span ⟨i, rfl⟩
    · rw [T.vY_chan_zero n j y hm]; exact Submodule.zero_mem _
  normY_ne y := by
    have hY := Table.mem_channels (List.get_mem (Engine.channels n j) y)
    have hq := qint_ne_zero_of_Δ A hA h4 hδA (L := 3 * n + 1) (fun k hk => hΔ k (by omega))
    refine div_ne_zero (mul_ne_zero (engine_theta_ne_zero A hq ⟨by omega, by omega, by omega, by omega⟩
      (by omega)) (engine_theta_ne_zero A hq ⟨by omega, by omega, by omega, by omega⟩ (by omega))) ?_
    rw [← Δ_eq_loop' A hA h4 hδA]; exact hΔ _ (by omega)
  normE_ne e := by
    have hE := Table.mem_channels (List.get_mem (Engine.channels n j) e)
    have hq := qint_ne_zero_of_Δ A hA h4 hδA (L := 3 * n + 1) (fun k hk => hΔ k (by omega))
    refine div_ne_zero (mul_ne_zero (engine_theta_ne_zero A hq ⟨by omega, by omega, by omega, by omega⟩
      (by omega)) (engine_theta_ne_zero A hq ⟨by omega, by omega, by omega, by omega⟩ (by omega))) ?_
    rw [← Δ_eq_loop' A hA h4 hδA]; exact hΔ _ (by omega)

/-- The engine's table is `KL.sixj` of `moves` (given the tetrahedron evaluation `hTet` from the Tet workflow).
`KL.sixj` reads only the scalar fields of `moves`; with `KL.expand` this is `recouple_of_TL`. -/
theorem sixjDirect_of_TL (D : Dagger T) (hδ : T.δ ≠ 0) (A : K) (hA : A ≠ 0)
    (h4 : A ^ (2 : ℤ) - A ^ (-2 : ℤ) ≠ 0) (hδA : T.δ = -(A ^ (2 : ℤ) + A ^ (-2 : ℤ)))
    (n j : ℕ) (hj : j ≤ 3 * n) (hΔ : ∀ k ≤ 3 * n, JW.Δ T.δ k ≠ 0)
    (hTet : ∀ y e, y ∈ Engine.channels n j → e ∈ Engine.channels n j →
      T.tetNet hδ y n j e n n = Engine.tet A y n j e n n) :
    Engine.sixjDirect A n j = Matrix.of (KL.sixj (T.moves D hδ A hA h4 hδA n j hj hΔ hTet)) :=
  Table.sixjDirect_eq A n j _ rfl rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl)

/-- **End to end**: the engine's 6j table is the recoupling matrix of the TL calculus `T` (with a dagger), given
the tetrahedron evaluation `hTet` from the Tet workflow: at every channel, the y-tree `vY` is the combination of
the e-trees `vE` with coefficients `Engine.sixjDirect A n j`. -/
theorem recouple_of_TL (D : Dagger T) (hδ : T.δ ≠ 0) (A : K) (hA : A ≠ 0)
    (h4 : A ^ (2 : ℤ) - A ^ (-2 : ℤ) ≠ 0) (hδA : T.δ = -(A ^ (2 : ℤ) + A ^ (-2 : ℤ)))
    (n j : ℕ) (hj : j ≤ 3 * n) (hΔ : ∀ k ≤ 3 * n, JW.Δ T.δ k ≠ 0)
    (hTet : ∀ y e, y ∈ Engine.channels n j → e ∈ Engine.channels n j →
      T.tetNet hδ y n j e n n = Engine.tet A y n j e n n) (i : Fin (Engine.dim n j)) :
    T.vY n n j ((Engine.channels n j).get i)
      = ∑ k, Engine.sixjDirect A n j i k • T.vE hδ n n j ((Engine.channels n j).get k) := by
  have h := congrArg Subtype.val (KL.expand (T.moves D hδ A hA h4 hδA n j hj hΔ hTet) i)
  rw [T.sixjDirect_of_TL D hδ A hA h4 hδA n j hj hΔ hTet]
  refine h.trans ?_
  rw [Submodule.coe_sum]
  rfl

end TLCat
end TLC
end JonesRec

#print axioms JonesRec.TLC.TLCat.vY_chan_zero
#print axioms JonesRec.TLC.TLCat.vE_chan_zero
#print axioms JonesRec.TLC.TLCat.moves
#print axioms JonesRec.TLC.TLCat.sixjDirect_of_TL
#print axioms JonesRec.TLC.TLCat.recouple_of_TL
