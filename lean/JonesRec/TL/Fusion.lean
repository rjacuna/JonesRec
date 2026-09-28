import JonesRec.TL.OneDim

/-!
# The fusion identity (N2)

The user-facing labelled vertices `Vg a b c = VgM (a + b) a b c`, `Vsg`, and the labelled theta
`θg a b c = tr_c (Vsg ∘ Vg)`. `fusion_span`/`ff_mem_chan`: `f_a ⊗ f_b` lies in the span of the channel
projectors `Vg ∘ Vsg` (triangular induction on the middle strand count). With the labelled bubble `bubbleM`
and Schur for two vertices (`Vsg_Vg_ne`) the coefficients are identified:

    f_a ⊗ f_b = ∑_{c ≤ a + b} (Δ_c / θg a b c) • Vg a b c ∘ Vsg a b c        (`fusion`).

Non-admissible terms vanish because `Vg = 0` there (`Vg_eq_zero`). At admissible labels `θg` is the engine's
theta (`θg_eq_theta`, `θg_engine`).
-/

namespace JonesRec
namespace TLC
universe u
namespace TLCat
variable {K : Type*} [Field K] (T : TLCat.{u} K)

/-- Admissibility of a triple of labels. -/
abbrev Adm (a b c : ℕ) : Prop := (a + b + c) % 2 = 0 ∧ a ≤ b + c ∧ b ≤ a + c ∧ c ≤ a + b

/-- The user-facing labelled vertices and theta. -/
noncomputable abbrev Vg (a b c : ℕ) : T.Hom c (a + b) := T.VgM (a + b) a b c
noncomputable abbrev Vsg (a b c : ℕ) : T.Hom (a + b) c := T.VsgM (a + b) a b c
noncomputable def θg (a b c : ℕ) : K := T.tr c (T.comp (T.Vsg a b c) (T.Vg a b c))

/-! ### Spanning: `f_a ⊗ f_b` lies in the span of the channel projectors -/

noncomputable def chan (a b : ℕ) : Submodule K (T.End (a + b)) :=
  Submodule.span K (Set.range fun c : Fin (a + b + 1) => T.comp (T.Vg a b c) (T.Vsg a b c))

/-- A nonempty word in the cap–cups factors through two fewer strands. -/
theorem word_factor (j : ℕ) {l : List ℕ} (hne : l ≠ []) (hl : JW.InRange (j + 2) l) :
    ∃ (X : T.Hom j (j + 2)) (Y : T.Hom (j + 2) j), X ∈ T.Gen j (j + 2) ∧ Y ∈ T.Gen (j + 2) j ∧
      JW.word (T.tl (j + 2)) l = T.comp X Y := by
  obtain ⟨i, t, rfl⟩ := List.exists_cons_of_ne_nil hne
  have hi := hl i List.mem_cons_self
  obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
  refine ⟨T.cup j i', T.comp (T.cap j i') (JW.word (T.tl (j + 2)) t), T.cup_mem_gen j i' (by omega),
    T.gen_comp (T.cap_mem_gen j i' (by omega)) (T.word_mem_gen _ t), ?_⟩
  rw [JW.word_cons, tl_e, T.e_eq j i' (by omega), T.mul_def, T.comp_assoc]

/-- **The spanning step** (triangular induction on the middle strand count `j`). -/
theorem fusion_span (hδ : T.δ ≠ 0) (a b : ℕ) (hΔ : ∀ k ≤ a + b, JW.Δ T.δ k ≠ 0) :
    ∀ j, j ≤ a + b → ∀ X ∈ T.Gen j (a + b), ∀ Y ∈ T.Gen (a + b) j,
      T.comp (T.ff (a + b) a b) (T.comp X (T.comp Y (T.ff (a + b) a b))) ∈ T.chan a b := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro hj X hX Y hY
  have hsplit : T.comp X (T.comp Y (T.ff (a + b) a b)) =
      T.comp X (T.comp (T.f j j) (T.comp Y (T.ff (a + b) a b))) -
        T.comp X (T.comp (T.f j j - 1) (T.comp Y (T.ff (a + b) a b))) := by
    rw [← T.comp_sub_right, ← T.comp_sub_left, sub_sub_cancel, T.one_def, T.id_comp]
  rw [hsplit, T.comp_sub_right]
  refine Submodule.sub_mem _ ?_ ?_
  · -- the channel `j` itself: one-dimensionality on both sides
    obtain ⟨α, hα⟩ := T.oneDim hδ (x := a) (y := b) (z := j) (fun k hk => hΔ k (by omega)) hX
    obtain ⟨β, hβ⟩ := T.oneDim_s hδ (x := a) (y := b) (z := j) (fun k hk => hΔ k (by omega)) hY
    have hidem : T.f j j = T.comp (T.f j j) (T.f j j) :=
      (JW.idem (T.tl j) j le_rfl (fun k hk => hΔ k (by omega))).symm
    rw [hidem, T.comp_assoc (T.f j j), ← T.comp_assoc X (T.f j j), ← T.comp_assoc (T.ff (a + b) a b), hα, hβ,
      T.comp_smul_left, T.comp_smul_right, smul_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j, by omega⟩, rfl⟩)
  · -- `f_j - 1` is in the ideal: every word in it factors through `j - 2` strands
    have key : ∀ y ∈ JW.I (T.tl j) j,
        T.comp (T.ff (a + b) a b) (T.comp X (T.comp y (T.comp Y (T.ff (a + b) a b)))) ∈ T.chan a b := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨l, hne, hl, rfl⟩ := hy
        obtain ⟨i, t, rfl⟩ := List.exists_cons_of_ne_nil hne
        have hi := hl i List.mem_cons_self
        obtain ⟨j', rfl⟩ : ∃ j', j = j' + 2 := ⟨j - 2, by have := hi.1; have := hi.2; omega⟩
        obtain ⟨X', Y', hX', hY', hw⟩ := T.word_factor j' hne hl
        rw [hw, T.comp_assoc X', ← T.comp_assoc X X', ← T.comp_assoc Y']
        exact ih j' (by omega) (by omega) _ (T.gen_comp hX hX') _ (T.gen_comp hY' hY)
      | zero => rw [T.zero_comp, T.comp_zero, T.comp_zero]; exact Submodule.zero_mem _
      | add y z _ _ hy hz =>
        rw [T.comp_add_left, T.comp_add_right, T.comp_add_right]; exact Submodule.add_mem _ hy hz
      | smul c y _ hy =>
        rw [T.comp_smul_left, T.comp_smul_right, T.comp_smul_right]; exact Submodule.smul_mem _ c hy
    exact key _ (JW.f_sub_one_mem (T.tl j) j)

/-- `f_a ⊗ f_b ∈ span {V_c ∘ Vs_c}`. -/
theorem ff_mem_chan (hδ : T.δ ≠ 0) (a b : ℕ) (hΔ : ∀ k ≤ a + b, JW.Δ T.δ k ≠ 0) :
    T.ff (a + b) a b ∈ T.chan a b := by
  have h := T.fusion_span hδ a b hΔ (a + b) le_rfl _ (T.id_mem_gen _) _ (T.id_mem_gen _)
  rwa [T.id_comp, T.id_comp, ← T.mul_def,
    T.ff_idem (a + b) a b le_rfl (fun k hk => hΔ k (by omega)) (fun k hk => hΔ k (by omega))] at h

theorem castV_f {z M m n p : ℕ} (hz : n + p = z) (hM : n + p + 2 * m = M) (hΔ : ∀ k < z, JW.Δ T.δ k ≠ 0) :
    T.comp (T.castV m n p hz hM) (T.f z z) = T.castV m n p hz hM := by
  subst hz hM
  show T.comp (T.comp (T.ff _ _ _) (T.comp (T.cupsN n p m) (T.f _ _))) (T.f _ _) =
    T.comp (T.ff _ _ _) (T.comp (T.cupsN n p m) (T.f _ _))
  rw [T.comp_assoc, T.comp_assoc, ← T.mul_def (T.f _ _), JW.idem (T.tl (n + p)) (n + p) le_rfl hΔ]

/-- `Vertex.V` ends in `f c` (`JW.idem`). -/
theorem VgM_f {M x y z : ℕ} (hΔ : ∀ k < z, JW.Δ T.δ k ≠ 0) :
    T.comp (T.VgM M x y z) (T.f z z) = T.VgM M x y z := by
  unfold VgM; split_ifs with h
  · exact T.castV_f _ _ hΔ
  · exact T.zero_comp _
theorem f_castVs {z M m n p : ℕ} (hz : n + p = z) (hM : n + p + 2 * m = M) (hΔ : ∀ k < z, JW.Δ T.δ k ≠ 0) :
    T.comp (T.f z z) (T.castVs m n p hz hM) = T.castVs m n p hz hM := by
  subst hz hM
  show T.comp (T.f _ _) (T.comp (T.f _ _) (T.comp (T.capsN n p m) (T.ff _ _ _))) =
    T.comp (T.f _ _) (T.comp (T.capsN n p m) (T.ff _ _ _))
  rw [← T.comp_assoc, ← T.mul_def, JW.idem (T.tl (n + p)) (n + p) le_rfl hΔ]

theorem f_VsgM {M x y z : ℕ} (hΔ : ∀ k < z, JW.Δ T.δ k ≠ 0) :
    T.comp (T.f z z) (T.VsgM M x y z) = T.VsgM M x y z := by
  unfold VsgM; split_ifs with h
  · exact T.f_castVs _ _ hΔ
  · exact T.comp_zero _

theorem castV_ff {z M x y m n p : ℕ} (hz : n + p = z) (hM : n + p + 2 * m = M) (hx : x = p + m) (hy : y = n + m)
    (hΔ : ∀ k ≤ M, JW.Δ T.δ k ≠ 0) :
    T.comp (T.ff M x y) (T.castV m n p hz hM) = T.castV m n p hz hM := by
  subst hz hM hx hy
  exact T.ff_V n p m (fun k hk => hΔ k (by omega)) (fun k hk => hΔ k (by omega))

/-- `Vertex.ff_V`. -/
theorem ff_VgM {x y z : ℕ} (hΔ : ∀ k ≤ x + y, JW.Δ T.δ k ≠ 0) :
    T.comp (T.ff (x + y) x y) (T.VgM (x + y) x y z) = T.VgM (x + y) x y z := by
  unfold VgM; split_ifs with h
  · exact T.castV_ff h.1 h.2.1 h.2.2.1 h.2.2.2 hΔ
  · exact T.comp_zero _

theorem castV_bubble (hδ : T.δ ≠ 0) {z M m n p : ℕ} (hz : n + p = z) (hM : n + p + 2 * m = M)
    (hΔ : ∀ k ≤ M, JW.Δ T.δ k ≠ 0) :
    T.comp (T.castVs m n p hz hM) (T.castV m n p hz hM) =
      (T.tr z (T.comp (T.castVs m n p hz hM) (T.castV m n p hz hM)) / JW.Δ T.δ z) • T.f z z := by
  subst hz hM
  exact T.bubble m n p hδ (fun k hk => hΔ k (by omega)) (hΔ _ (by omega)) (fun k hk => hΔ k (by omega))
    (fun k hk => hΔ k (by omega))

/-- `Bubble.bubble` at labels (both sides `0` when not admissible, `tr 0 = 0`). -/
theorem bubbleM (hδ : T.δ ≠ 0) {x y z : ℕ} (hΔ : ∀ k ≤ x + y, JW.Δ T.δ k ≠ 0) :
    T.comp (T.Vsg x y z) (T.Vg x y z) = (T.θg x y z / JW.Δ T.δ z) • T.f z z := by
  unfold θg Vsg Vg VsgM VgM; split_ifs with h
  · exact T.castV_bubble hδ _ _ hΔ
  · rw [T.comp_zero, map_zero, zero_div, zero_smul]

/-- Schur for two labelled vertices. -/
theorem Vsg_Vg_ne (hδ : T.δ ≠ 0) {a b c c' : ℕ} (hc : c ≤ a + b) (hc' : c' ≤ a + b)
    (hΔ : ∀ k ≤ a + b, JW.Δ T.δ k ≠ 0) (hne : c ≠ c') : T.comp (T.Vsg a b c') (T.Vg a b c) = 0 := by
  show T.comp (T.VsgM (a + b) a b c') (T.VgM (a + b) a b c) = 0
  rw [← T.f_VsgM (fun k hk => hΔ k (by omega)), ← T.VgM_f (fun k hk => hΔ k (by omega)), T.comp_assoc,
    ← T.comp_assoc (T.VsgM _ _ _ _)]
  exact T.schur_ne hδ (fun k hk => hΔ k (by omega)) hne (T.gen_comp (T.VsgM_mem_gen _ _ _ _) (T.VgM_mem_gen _ _ _ _))

/-- Composition on the right, as a linear map. -/
noncomputable def compR {n m k : ℕ} (z : T.Hom n m) : T.Hom m k →ₗ[K] T.Hom n k where
  toFun x := T.comp x z
  map_add' x y := T.comp_add_left x y z
  map_smul' c x := T.comp_smul_left c x z

theorem castV_theta {z M m n p : ℕ} (hz : n + p = z) (hM : n + p + 2 * m = M) :
    T.tr z (T.comp (T.castVs m n p hz hM) (T.castV m n p hz hM)) = T.theta m n p := by
  subst hz hM; rfl

/-- The labelled theta is the positional one (hence `Engine.theta` by `Theta.theta_eq`). -/
theorem θg_eq_theta (m n p : ℕ) : T.θg (p + m) (n + m) (n + p) = T.theta m n p := by
  unfold θg Vsg Vg
  rw [T.VsgM_of_adm m n p rfl (show n + p + 2 * m = p + m + (n + m) by omega) rfl rfl,
    T.VgM_of_adm m n p rfl (show n + p + 2 * m = p + m + (n + m) by omega) rfl rfl, T.castV_theta]

/-- **THE FUSION IDENTITY** `f_a ⊗ f_b = ∑_c (Δ_c / θ(a, b, c)) V(a, b; c) ∘ Vs(a, b; c)`; the sum runs over all
`c ≤ a + b` (non-admissible `c` contribute `0`), and a channel with `θ = 0` has `V = 0` (Lean's `x / 0 = 0`
makes the statement hypothesis-free in `θ`). -/
theorem fusion (hδ : T.δ ≠ 0) (a b : ℕ) (hΔ : ∀ k ≤ a + b, JW.Δ T.δ k ≠ 0) :
    T.ff (a + b) a b = ∑ c ∈ Finset.range (a + b + 1),
      (JW.Δ T.δ c / T.θg a b c) • T.comp (T.Vg a b c) (T.Vsg a b c) := by
  obtain ⟨lam, hlam⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 (T.ff_mem_chan hδ a b hΔ)
  let L : ℕ → K := fun c => if h : c < a + b + 1 then lam ⟨c, h⟩ else 0
  have hP : T.ff (a + b) a b = ∑ c ∈ Finset.range (a + b + 1), L c • T.comp (T.Vg a b c) (T.Vsg a b c) := by
    rw [← hlam, ← Fin.sum_univ_eq_sum_range (fun c => L c • T.comp (T.Vg a b c) (T.Vsg a b c))]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [L, dif_pos i.2]
  rw [hP]
  refine Finset.sum_congr rfl fun c hc => ?_
  have hc' : c ≤ a + b := Nat.lt_succ_iff.1 (Finset.mem_range.1 hc)
  -- `P ∘ V_c = V_c`, expanded with `hP`: only the `c` term survives (Schur), and it is the bubble
  have hV : T.Vg a b c = (L c * (T.θg a b c / JW.Δ T.δ c)) • T.Vg a b c := by
    have h1 := T.ff_VgM (z := c) hΔ
    rw [hP] at h1
    have h2 : T.compR (T.Vg a b c)
        (∑ c' ∈ Finset.range (a + b + 1), L c' • T.comp (T.Vg a b c') (T.Vsg a b c')) = T.Vg a b c := h1
    rw [map_sum, Finset.sum_eq_single c] at h2
    · have h3 : T.compR (T.Vg a b c) (L c • T.comp (T.Vg a b c) (T.Vsg a b c)) =
          (L c * (T.θg a b c / JW.Δ T.δ c)) • T.Vg a b c := by
        simp only [compR, LinearMap.coe_mk, AddHom.coe_mk, T.comp_smul_left, T.comp_assoc,
          T.bubbleM hδ hΔ, T.comp_smul_right, T.VgM_f (z := c) (fun k hk => hΔ k (by omega)), smul_smul]
      rw [h3] at h2; exact h2.symm
    · intro c' hc'' hne
      simp only [compR, LinearMap.coe_mk, AddHom.coe_mk, T.comp_smul_left, T.comp_assoc,
        T.Vsg_Vg_ne hδ hc' (Nat.lt_succ_iff.1 (Finset.mem_range.1 hc'')) hΔ (Ne.symm hne), T.comp_zero,
        smul_zero]
    · intro h; exact absurd hc h
  by_cases h0 : T.Vg a b c = 0
  · rw [h0, T.zero_comp, smul_zero, smul_zero]
  · have hk : L c * (T.θg a b c / JW.Δ T.δ c) = 1 := by
      by_contra hk
      apply h0
      have : (1 - L c * (T.θg a b c / JW.Δ T.δ c)) • T.Vg a b c = 0 := by
        rw [sub_smul, one_smul, ← hV, sub_self]
      exact (smul_eq_zero.1 this).resolve_left (sub_ne_zero.2 (Ne.symm hk))
    have hΔc := hΔ c hc'
    have hθ : T.θg a b c ≠ 0 := by intro h; rw [h, zero_div, mul_zero] at hk; exact zero_ne_one hk
    congr 1
    field_simp at hk ⊢
    linear_combination hk


/-- A vertex at non-admissible labels is zero. -/
theorem Vg_eq_zero {a b c : ℕ} (h : ¬ Adm a b c) : T.Vg a b c = 0 :=
  T.VgM_not_adm (by rintro ⟨m, n, p, h1, h2, h3, h4⟩; exact h ⟨by omega, by omega, by omega, by omega⟩)

/-- At admissible labels the labelled theta is the engine's theta. -/
theorem θg_engine (A : K) (hA : A ≠ 0) (h4 : A ^ (2 : ℤ) - A ^ (-2 : ℤ) ≠ 0)
    (hδA : T.δ = -(A ^ (2 : ℤ) + A ^ (-2 : ℤ))) (hδ : T.δ ≠ 0) {a b c : ℕ} (hadm : Adm a b c)
    (hΔ : ∀ k < max a (max b c), JW.Δ T.δ k ≠ 0) : T.θg a b c = Engine.theta A a b c := by
  obtain ⟨m, n, p, rfl, rfl, rfl⟩ : ∃ m n p, a = p + m ∧ b = n + m ∧ c = n + p :=
    ⟨(a + b - c) / 2, (b + c - a) / 2, (a + c - b) / 2, by omega, by omega, by omega⟩
  rw [T.θg_eq_theta, T.theta_eq A hA h4 hδA hδ m n p (fun k hk => hΔ k (by omega)), Nat.add_comm m p,
    Nat.add_comm m n]

end TLCat
end TLC
end JonesRec

#print axioms JonesRec.TLC.TLCat.fusion_span
#print axioms JonesRec.TLC.TLCat.ff_mem_chan
#print axioms JonesRec.TLC.TLCat.bubbleM
#print axioms JonesRec.TLC.TLCat.Vsg_Vg_ne
#print axioms JonesRec.TLC.TLCat.θg_eq_theta
#print axioms JonesRec.TLC.TLCat.fusion
#print axioms JonesRec.TLC.TLCat.Vg_eq_zero
#print axioms JonesRec.TLC.TLCat.θg_engine
