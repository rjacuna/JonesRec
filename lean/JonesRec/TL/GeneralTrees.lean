import JonesRec.TL.Trees

/-! Fusion trees with independently coloured external strands x,b,c.
Unlike the earlier equal-colour table, these definitions allow b ≠ c. The
orthogonality and norms below are derived from the proved TL bubble identities,
not supplied as hypotheses about the finished trees.
-/
namespace JonesRec.TLC.TLCat
universe u
variable {K : Type*} [Field K] (T : TLCat.{u} K)

noncomputable def treeLeft (x b c z y : ℕ) : T.Hom z (x+b+c) :=
  T.comp (T.wrn c (T.Vg x b y)) (T.Vg y c z)

noncomputable def treeRight (hδ : T.δ ≠ 0) (x b c z e : ℕ) : T.Hom z (x+b+c) :=
  T.comp (T.eqH (Nat.add_assoc x b c).symm)
    (T.comp ((T.shiftL x hδ).Vg b c e) (T.Vg x e z))

theorem pair_treeLeft_treeRight (D : Dagger T) (hδ : T.δ ≠ 0)
    (x b c z y e : ℕ) :
    T.pairH D z (x+b+c) (T.treeLeft x b c z y) (T.treeRight hδ x b c z e) =
      T.tetNet hδ y x z e c b := by
  show T.tr z (T.comp (D.dag (T.treeRight hδ x b c z e)) (T.treeLeft x b c z y)) = _
  have hL : D.dag ((T.shiftL x hδ).Vg b c e) = (T.shiftL x hδ).Vsg b c e :=
    (D.shiftL x hδ).dag_VgM _ b c e
  rw [treeRight, D.dag_comp, D.dag_comp, D.dag_eqH, D.dag_VgM, hL, tetNet, treeLeft]
  simp only [T.comp_assoc]

/-- Orthogonality and the norm of a left-associated tree, for arbitrary x,b,c. -/
theorem pair_treeLeft (D : Dagger T) (hδ : T.δ ≠ 0)
    (x b c z y y' : ℕ) (hΔ : ∀ k ≤ x+b+c, JW.Δ T.δ k ≠ 0)
    (hy : y ≤ x+b) (hy' : y' ≤ x+b) :
    T.pairH D z (x+b+c) (T.treeLeft x b c z y) (T.treeLeft x b c z y') =
      if y=y' then T.θg x b y / JW.Δ T.δ y * T.θg y c z else 0 := by
  show T.tr z (T.comp (D.dag (T.treeLeft x b c z y')) (T.treeLeft x b c z y)) = _
  rw [treeLeft, treeLeft, D.dag_comp, D.dag_wrn, D.dag_VgM, D.dag_VgM,
    T.comp_assoc, ← T.comp_assoc (T.wrn c _), ← T.wrn_comp]
  split_ifs with h
  · subst h
    rw [T.bubbleM hδ (fun k hk => hΔ k (by omega)), T.wrn_smul,
      T.wrn_f _ _ _ le_rfl, T.comp_smul_left, T.comp_smul_right,
      T.f_Vg y c z (fun k hk => hΔ k (by omega)), map_smul, smul_eq_mul]
    rfl
  · rw [T.Vsg_Vg_ne hδ hy hy' (fun k hk => hΔ k (by omega)) h,
      T.wrn_zero, T.zero_comp, T.comp_zero, map_zero]

/-- Orthogonality and the norm of a right-associated tree, for arbitrary x,b,c. -/
theorem pair_treeRight (D : Dagger T) (hδ : T.δ ≠ 0)
    (x b c z e e' : ℕ) (hΔ : ∀ k ≤ x+b+c, JW.Δ T.δ k ≠ 0)
    (he : e ≤ b+c) (he' : e' ≤ b+c) :
    T.pairH D z (x+b+c) (T.treeRight hδ x b c z e) (T.treeRight hδ x b c z e') =
      if e=e' then (T.shiftL x hδ).θg b c e / JW.Δ T.δ e * T.θg x e z else 0 := by
  show T.tr z (T.comp (D.dag (T.treeRight hδ x b c z e')) (T.treeRight hδ x b c z e)) = _
  have hL : D.dag ((T.shiftL x hδ).Vg b c e') = (T.shiftL x hδ).Vsg b c e' :=
    (D.shiftL x hδ).dag_VgM _ b c e'
  rw [treeRight, treeRight, D.dag_comp, D.dag_comp, D.dag_eqH, D.dag_VgM, hL]
  have hcast : T.comp (T.eqH (Nat.add_assoc x b c).symm.symm)
      (T.eqH (Nat.add_assoc x b c).symm) = T.id (x+(b+c)) := by
    rw [T.eqH_comp_eqH]; rfl
  simp only [T.comp_assoc]
  rw [← T.comp_assoc (T.eqH _) (T.eqH _), hcast, T.id_comp,
    ← T.comp_assoc ((T.shiftL x hδ).Vsg b c e')]
  split_ifs with h
  · subst h
    have hb : T.comp ((T.shiftL x hδ).Vsg b c e) ((T.shiftL x hδ).Vg b c e) =
        ((T.shiftL x hδ).θg b c e / JW.Δ T.δ e) • (T.fsh (x+e) x e : T.Hom (x+e) (x+e)) := by
      rw [← T.shiftL_f x hδ e e le_rfl]
      exact (T.shiftL x hδ).bubbleM hδ (fun k hk => hΔ k (by omega))
    rw [hb, T.comp_smul_left, T.comp_smul_right,
      T.fsh_Vg x e z (fun k hk => hΔ k (by omega)), map_smul, smul_eq_mul]
    rfl
  · have h0 : T.comp ((T.shiftL x hδ).Vsg b c e') ((T.shiftL x hδ).Vg b c e) = 0 :=
      (T.shiftL x hδ).Vsg_Vg_ne hδ he he' (fun k hk => hΔ k (by omega)) h
    rw [h0, T.zero_comp, T.comp_zero, map_zero]

noncomputable def treePout (x b c : ℕ) : T.End (x+b+c) :=
  T.wrn c (T.ff (x+b) x b) * T.fsh (x+b+c) (x+b) c
noncomputable def treeSandwich (x b c z : ℕ) :
    T.Hom z (x+b+c) →ₗ[K] T.Hom z (x+b+c) :=
  (T.compL (T.treePout x b c)).comp (T.compR (T.f z z))
theorem treeLeft_mem_gen (x b c z y : ℕ) :
    T.treeLeft x b c z y ∈ T.Gen z (x+b+c) :=
  T.gen_comp (T.wrn_mem_gen (T.VgM_mem_gen _ _ _ _) c) (T.VgM_mem_gen _ _ _ _)
theorem treeLeft_fixed (x b c z y : ℕ)
    (hΔ : ∀ k ≤ x+b+c, JW.Δ T.δ k ≠ 0)
    (hz : ∀ k < z, JW.Δ T.δ k ≠ 0) (hy : y ≤ x+b) :
    T.treeSandwich x b c z (T.treeLeft x b c z y) = T.treeLeft x b c z y := by
  have hI1 := T.wrn_fsh c (T.VgM_mem_gen (x+b) x b y)
  show T.comp (T.treePout x b c) (T.comp (T.treeLeft x b c z y) (T.f z z)) = _
  rw [treeLeft, T.comp_assoc, T.VgM_f hz, treePout, T.mul_def, T.comp_assoc,
    ← T.comp_assoc (T.fsh _ _ _), ← hI1, T.comp_assoc,
    T.fsh_Vg y c z (fun k hk => hΔ k (by omega)), ← T.comp_assoc,
    ← T.wrn_comp, T.ff_VgM (fun k hk => hΔ k (by omega))]

theorem treeRight_span (hδ : T.δ ≠ 0) (x b c z : ℕ) (hΔ : ∀ k ≤ max (x + b + c) z, JW.Δ T.δ k ≠ 0)
    {w : T.Hom z (x + b + c)} (hw : w ∈ T.Gen z (x + b + c)) :
    ∃ coeff : ℕ → K, T.treeSandwich x b c z w = ∑ e ∈ Finset.range (b + c + 1), coeff e • T.treeRight hδ x b c z e := by
  have h : x + b + c = x + (b + c) := Nat.add_assoc x b c
  have hfus := (T.shiftL x hδ).fusion hδ b c (fun k hk => hΔ k (by omega))
  let w₁ : T.Hom z (x + (b + c)) := T.comp (T.eqH h) w
  have hw₁ : w₁ ∈ T.Gen z (x + (b + c)) := T.gen_comp (T.eqH_mem_gen h) hw
  let Y := T.comp w₁ (T.f z z)
  have hterm : ∀ e ∈ Finset.range (b + c + 1), ∃ μ : K,
      T.comp (T.eqH h.symm) (T.comp (T.f (x + (b + c)) x)
        (T.comp (T.comp ((T.shiftL x hδ).Vg b c e) ((T.shiftL x hδ).Vsg b c e)) Y)) = μ • T.treeRight hδ x b c z e := by
    intro e he
    have he' : e ≤ b + c := Nat.lt_succ_iff.1 (Finset.mem_range.1 he)
    have hSs := (T.shiftL x hδ).VsgM_mem_gen (b + c) b c e
    obtain ⟨μ, hμ⟩ := T.oneDim hδ (x := x) (y := e) (z := z) (fun k hk => hΔ k (by omega))
      (T.gen_comp (T.gen_shiftL x hδ hSs) hw₁)
    refine ⟨μ, ?_⟩
    have hI2 := T.f_gen_shiftL x hδ ((T.shiftL x hδ).VgM_mem_gen (b + c) b c e)
    have hfV : T.comp (T.fsh (x + e) x e) ((T.shiftL x hδ).Vsg b c e) = (T.shiftL x hδ).Vsg b c e := by
      have := (T.shiftL x hδ).f_VsgM (M := b + c) (x := b) (y := c) (z := e) (fun k hk => hΔ k (by omega))
      rw [T.shiftL_f x hδ e e le_rfl] at this
      exact this
    calc T.comp (T.eqH h.symm) (T.comp (T.f (x + (b + c)) x)
          (T.comp (T.comp ((T.shiftL x hδ).Vg b c e) ((T.shiftL x hδ).Vsg b c e)) Y))
        = T.comp (T.eqH h.symm) (T.comp (T.comp (T.f (x + (b + c)) x) ((T.shiftL x hδ).Vg b c e))
          (T.comp ((T.shiftL x hδ).Vsg b c e) Y)) := by simp only [T.comp_assoc]
      _ = T.comp (T.eqH h.symm) (T.comp ((T.shiftL x hδ).Vg b c e) (T.comp (T.f (x + e) x)
          (T.comp (T.comp (T.fsh (x + e) x e) ((T.shiftL x hδ).Vsg b c e)) Y))) := by
          rw [hI2, hfV]; simp only [T.comp_assoc]
      _ = T.comp (T.eqH h.symm) (T.comp ((T.shiftL x hδ).Vg b c e) (T.comp (T.ff (x + e) x e)
          (T.comp (T.comp ((T.shiftL x hδ).Vsg b c e) w₁) (T.f z z)))) := by
          simp only [ff, T.mul_def, T.comp_assoc, Y]
      _ = μ • T.treeRight hδ x b c z e := by
          rw [hμ, T.comp_smul_right, T.comp_smul_right, treeRight]
  choose! μ hμ using hterm
  refine ⟨fun e => JW.Δ T.δ e / (T.shiftL x hδ).θg b c e * μ e, ?_⟩
  let Φ : (T.shiftL x hδ).Hom (b + c) (b + c) →ₗ[K] T.Hom z (x + b + c) :=
    { toFun := fun v => T.comp (T.eqH h.symm) (T.comp (T.f (x + (b + c)) x) (T.comp v Y))
      map_add' := fun v v' => by
        have h1 : T.comp (v + v' : (T.shiftL x hδ).Hom (b + c) (b + c)) Y = T.comp v Y + T.comp v' Y :=
          T.comp_add_left v v' Y
        rw [h1, T.comp_add_right, T.comp_add_right]
      map_smul' := fun scalar v => by
        have h1 : T.comp (scalar • v : (T.shiftL x hδ).Hom (b + c) (b + c)) Y = scalar • T.comp v Y :=
          T.comp_smul_left scalar v Y
        rw [h1, T.comp_smul_right, T.comp_smul_right]; rfl }
  have hsw : T.treeSandwich x b c z w = Φ ((T.shiftL x hδ).ff (b + c) b c) := by
    have hff : ((T.shiftL x hδ).ff (b + c) b c : T.Hom (x + (b + c)) (x + (b + c)))
        = T.comp (T.fsh (x + (b + c)) x b) (T.fsh (x + (b + c)) (x + b) c) := by
      show T.comp ((T.shiftL x hδ).f (b + c) b) ((T.shiftL x hδ).fsh (b + c) b c) = _
      rw [T.shiftL_f x hδ _ _ (by omega), T.shiftL_fsh x hδ _ _ _ le_rfl]
    show T.comp (T.treePout x b c) (T.comp w (T.f z z)) = T.comp (T.eqH h.symm) (T.comp (T.f (x + (b + c)) x)
      (T.comp ((T.shiftL x hδ).ff (b + c) b c : T.Hom (x + (b + c)) (x + (b + c))) Y))
    rw [hff]
    rw [treePout, T.mul_def, T.wrn_ff _ _ _ _ le_rfl]
    simp only [ff, T.mul_def, T.comp_assoc, Y, w₁]
    exact (T.eqH_conj3 h x x b (x + b) c (T.comp w (T.f z z))).symm
  rw [hsw, hfus, map_sum]
  refine Finset.sum_congr rfl (fun e he => ?_)
  rw [map_smul, ← smul_smul, ← hμ e he]
  rfl

end JonesRec.TLC.TLCat
#print axioms JonesRec.TLC.TLCat.pair_treeLeft_treeRight
#print axioms JonesRec.TLC.TLCat.pair_treeLeft
#print axioms JonesRec.TLC.TLCat.pair_treeRight

#print axioms JonesRec.TLC.TLCat.treeRight_span
#print axioms JonesRec.TLC.TLCat.treeLeft_fixed
