import JonesRec.TL.Schur

/-!
# One-dimensionality of the vertex spaces (N2)

The labelled vertex `VgM M x y z : Hom z M` is the positional vertex `V m n p` transported along the one cast
`castV` (labels `x = p + m`, `y = n + m`, `z = n + p`, `M = n + p + 2 m`), and zero off admissibility.
`oneDim`: for every generated `w : Hom z (x + y)`, the sandwich `(f_x ⊗ f_y) ∘ w ∘ f_z` is a scalar multiple
of `VgM (x + y) x y z`. The proof is an induction on the cup word of the normal form (`sandwich_cupW`): a cup
inside a block is killed (`fsh_cup_eq_zero`), a cup straddling the junction is peeled off with `VgM_succ`.
The mirror (`castVs`, `VsgM`, `cap_fsh_eq_zero`, `sandwich_capW`, `oneDim_s`) is proved the same way, and
both labelled vertices are generated (`VgM_mem_gen`, `VsgM_mem_gen`).
-/

namespace JonesRec
namespace TLC
universe u
namespace TLCat
variable {K : Type*} [Field K] (T : TLCat.{u} K)

/-- A cup on two strands of a block idempotent kills it (the shifted `f_cup_eq_zero`). -/
theorem fsh_cup_eq_zero (N i k b : ℕ) (hδ : T.δ ≠ 0) (hki : k ≤ i) (hib : i + 2 ≤ k + b) (hN : k + b ≤ N + 2)
    (hiN : i ≤ N) (hΔ : ∀ j < b, JW.Δ T.δ j ≠ 0) : T.comp (T.fsh (N + 2) k b) (T.cup N i) = 0 := by
  have h := JW.f_mul_e (T.tlShift (N + 2) k) b (by simp only [tlShift_N]; omega) hΔ (i := i + 1 - k)
    (by omega) (by omega)
  rw [tlShift_e, show k + (i + 1 - k) = i + 1 by omega, mul_def] at h
  rw [T.cup_eq_smul_e_cup N i hiN hδ, T.comp_smul_right, ← T.comp_assoc, h, T.zero_comp, smul_zero]

/-- `V 0 n p = f c` (absorption). -/
theorem V_zero (n p : ℕ) (hΔ : ∀ k < n + p, JW.Δ T.δ k ≠ 0) : T.V 0 n p = T.f (n + p) (n + p) := by
  show T.comp (T.ff (n + p) p n) (T.comp (T.id (n + p)) (T.f (n + p) (n + p))) = _
  have h1 := T.f_mul_fsh (n + p) p n (n + p) (by omega) le_rfl hΔ
  have h2 := JW.absorb (T.tl (n + p)) (m := p) (n := n + p) (by omega) le_rfl hΔ
  rw [T.id_comp, ← T.mul_def, ff, mul_assoc, h1.2, h2.2]

/-! ### The labelled vertex: the one cast -/

/-- `V m n p` transported to the labels `z = n + p`, `M = n + p + 2 m`. -/
noncomputable def castV : ∀ {z M : ℕ} (m n p : ℕ), n + p = z → n + p + 2 * m = M → T.Hom z M
  | _, _, m, n, p, rfl, rfl => T.V m n p

theorem castV_congr {z M m n p m' n' p' : ℕ} (h1 : n + p = z) (h2 : n + p + 2 * m = M) (h1' : n' + p' = z)
    (h2' : n' + p' + 2 * m' = M) (hm : m = m') (hn : n = n') (hp : p = p') :
    T.castV m n p h1 h2 = T.castV m' n' p' h1' h2' := by
  subst hm hn hp; rfl

theorem castV_zero (n p : ℕ) {z : ℕ} (h1 : n + p = z) (h2 : n + p + 2 * 0 = z)
    (hΔ : ∀ k < z, JW.Δ T.δ k ≠ 0) : T.castV 0 n p h1 h2 = T.f z z := by
  subst h1; exact T.V_zero n p hΔ

/-- The vertex `(x, y; z)` in `Hom z M` (`M = x + y`), zero unless admissible. -/
noncomputable def VgM (M x y z : ℕ) : T.Hom z M :=
  if h : (y - (x + y - z) / 2) + (x - (x + y - z) / 2) = z ∧
      (y - (x + y - z) / 2) + (x - (x + y - z) / 2) + 2 * ((x + y - z) / 2) = M ∧
      x = (x - (x + y - z) / 2) + (x + y - z) / 2 ∧ y = (y - (x + y - z) / 2) + (x + y - z) / 2
  then T.castV ((x + y - z) / 2) (y - (x + y - z) / 2) (x - (x + y - z) / 2) h.1 h.2.1 else 0

theorem VgM_of_adm (m n p : ℕ) {M x y z : ℕ} (hz : n + p = z) (hM : n + p + 2 * m = M) (hx : x = p + m)
    (hy : y = n + m) : T.VgM M x y z = T.castV m n p hz hM := by
  unfold VgM
  rw [dif_pos ⟨by omega, by omega, by omega, by omega⟩]
  exact T.castV_congr _ _ _ _ (by omega) (by omega) (by omega)

theorem VgM_eq (m n p : ℕ) : T.VgM (n + p + 2 * m) (p + m) (n + m) (n + p) = T.V m n p :=
  T.VgM_of_adm m n p rfl rfl rfl rfl

theorem VgM_not_adm {M x y z : ℕ}
    (h : ¬ ∃ m n p, n + p = z ∧ n + p + 2 * m = M ∧ x = p + m ∧ y = n + m) : T.VgM M x y z = 0 := by
  unfold VgM
  rw [dif_neg]
  rintro ⟨h1, h2, h3, h4⟩
  exact h ⟨_, _, _, h1, h2, h3, h4⟩

/-- **`V_succ` at labels**: `F ∘ cup₀ ∘ V(x, y; z) = V(x + 1, y + 1; z)`, `z ≤ M` excluding the one label
triple `(x + 1, y + 1, M + 2)` that is admissible while `(x, y, M + 2)` is not. -/
theorem VgM_succ (M x y z : ℕ) (hxy : x + y = M) (hz : z ≤ M) (hΔ : ∀ k ≤ M, JW.Δ T.δ k ≠ 0) :
    T.comp (T.ff (M + 2) (x + 1) (y + 1)) (T.comp (T.cup M x) (T.VgM M x y z)) =
      T.VgM (M + 2) (x + 1) (y + 1) z := by
  by_cases h : ∃ m n p, n + p = z ∧ n + p + 2 * m = M ∧ x = p + m ∧ y = n + m
  · obtain ⟨m, n, p, rfl, rfl, rfl, rfl⟩ := h
    rw [T.VgM_eq, T.VgM_of_adm (M := n + p + 2 * m + 2) (x := p + m + 1) (y := n + m + 1) (z := n + p) (m + 1) n p
      rfl rfl rfl rfl]
    exact (T.V_succ n p m (fun k hk => hΔ k (by omega)) (fun k hk => hΔ k (by omega))).symm
  · rw [T.VgM_not_adm h, T.comp_zero, T.comp_zero, T.VgM_not_adm]
    rintro ⟨m', n, p, h1, h2, h3, h4⟩
    rcases m' with _ | m''
    · omega
    · exact h ⟨m'', n, p, h1, by omega, by omega, by omega⟩

/-- **THE INDUCTION STEP of one-dimensionality**, on cup words. -/
theorem sandwich_cupW (hδ : T.δ ≠ 0) {z M : ℕ} {U : T.Hom z M} (hU : T.CupW z M U) :
    ∀ x y, x + y = M → (∀ k ≤ M, JW.Δ T.δ k ≠ 0) →
      ∃ c : K, T.comp (T.ff M x y) (T.comp U (T.f z z)) = c • T.VgM M x y z := by
  induction hU with
  | id =>
    intro x y hxy hΔ
    refine ⟨1, ?_⟩
    rw [T.VgM_of_adm 0 y x (by omega) (by omega) (by omega) (by omega),
      T.castV_zero y x _ _ (fun k hk => hΔ k (by omega)), one_smul, T.id_comp, ← T.mul_def, ff, mul_assoc,
      (T.f_mul_fsh z x y z (by omega) le_rfl (fun k hk => hΔ k (by omega))).2,
      (JW.absorb (T.tl z) (m := x) (n := z) (by omega) le_rfl (fun k hk => hΔ k (by omega))).2]
  | @cup M₀ i hi U₀ hU₀ ih =>
    intro x y hxy hΔ
    obtain h | h | h : i + 2 ≤ x ∨ x ≤ i ∨ i + 1 = x := by omega
    · -- the cup is inside the `x`-block: `f_x` kills it
      refine ⟨0, ?_⟩
      rw [zero_smul, T.comp_assoc (T.cup M₀ i) U₀ (T.f z z), ff,
        T.f_comm_fsh (M₀ + 2) x x y le_rfl (by omega), T.mul_def, T.comp_assoc (T.fsh _ _ _),
        ← T.comp_assoc (T.f _ _) (T.cup _ _),
        T.f_cup_eq_zero M₀ i x hδ h (by omega) hi (fun k hk => hΔ k (by omega)), T.zero_comp, T.comp_zero]
    · -- the cup is inside the `y`-block: `f_y` kills it
      refine ⟨0, ?_⟩
      rw [zero_smul, T.comp_assoc (T.cup M₀ i) U₀ (T.f z z), ff, T.mul_def, T.comp_assoc (T.f _ _),
        ← T.comp_assoc (T.fsh _ _ _) (T.cup _ _),
        T.fsh_cup_eq_zero M₀ i x y hδ h (by omega) (by omega) hi (fun k hk => hΔ k (by omega)), T.zero_comp,
        T.comp_zero]
    · -- the cup straddles the junction: peel it off
      subst h
      obtain ⟨y', rfl⟩ : ∃ y', y = y' + 1 := ⟨y - 1, by omega⟩
      have hM₀ : i + y' = M₀ := by omega
      obtain ⟨c, hc⟩ := ih i y' hM₀ (fun k hk => hΔ k (by omega))
      refine ⟨c, ?_⟩
      have hF := T.ff_mul_G M₀ i y' (by omega) (fun k hk => hΔ k (by omega)) (fun k hk => hΔ k (by omega))
      rw [T.comp_assoc (T.cup M₀ i) U₀ (T.f z z)]
      have key : T.comp (T.ff (M₀ + 2) (i + 1) (y' + 1))
          (T.comp (T.cup M₀ i) (T.comp (T.ff M₀ i y') (T.comp U₀ (T.f z z)))) =
          T.comp (T.ff (M₀ + 2) (i + 1) (y' + 1)) (T.comp (T.cup M₀ i) (T.comp U₀ (T.f z z))) := by
        rw [← T.comp_assoc (T.cup M₀ i) (T.ff M₀ i y'), T.cup_ff M₀ i y' (by omega),
          T.comp_assoc (T.f (M₀ + 2) i * T.fsh (M₀ + 2) (i + 2) y') (T.cup M₀ i),
          ← T.comp_assoc (T.ff (M₀ + 2) (i + 1) (y' + 1)), ← T.mul_def, hF]
      rw [← key, hc, T.comp_smul_right, T.comp_smul_right,
        T.VgM_succ M₀ i y' z hM₀ (CupW.le T hU₀) (fun k hk => hΔ k (by omega))]

/-- **One-dimensionality**: `(f_x ⊗ f_y) ∘ w ∘ f_z ∈ K · V(x, y; z)` for every generated `w`. -/
theorem oneDim (hδ : T.δ ≠ 0) {x y z : ℕ} (hΔ : ∀ k ≤ max (x + y) z, JW.Δ T.δ k ≠ 0) {w : T.Hom z (x + y)}
    (hw : w ∈ T.Gen z (x + y)) : ∃ c : K, T.comp (T.ff (x + y) x y) (T.comp w (T.f z z)) = c • T.VgM (x + y) x y z := by
  have hw' := T.gen_le_NFs z (x + y) hw
  clear hw
  induction hw' using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨l, U, D, hU, hD, rfl⟩ := hw
    rcases T.capW_f hδ hD (fun k hk => hΔ k (by omega)) with h | rfl
    · exact ⟨0, by rw [zero_smul, T.comp_assoc, h, T.comp_zero, T.comp_zero]⟩
    · rw [CapW.eq_id T hD, T.comp_id]
      exact T.sandwich_cupW hδ hU x y rfl (fun k hk => hΔ k (by omega))
  | zero => exact ⟨0, by rw [T.zero_comp, T.comp_zero, zero_smul]⟩
  | add a b _ _ ha hb =>
    obtain ⟨c, hc⟩ := ha; obtain ⟨d, hd⟩ := hb
    exact ⟨c + d, by rw [T.comp_add_left, T.comp_add_right, hc, hd, add_smul]⟩
  | smul a w _ hw =>
    obtain ⟨c, hc⟩ := hw
    exact ⟨a * c, by rw [T.comp_smul_left, T.comp_smul_right, hc, smul_smul]⟩

/-! ### The dual labelled vertex -/

noncomputable def castVs : ∀ {z M : ℕ} (m n p : ℕ), n + p = z → n + p + 2 * m = M → T.Hom M z
  | _, _, m, n, p, rfl, rfl => T.Vs m n p

noncomputable def VsgM (M x y z : ℕ) : T.Hom M z :=
  if h : (y - (x + y - z) / 2) + (x - (x + y - z) / 2) = z ∧
      (y - (x + y - z) / 2) + (x - (x + y - z) / 2) + 2 * ((x + y - z) / 2) = M ∧
      x = (x - (x + y - z) / 2) + (x + y - z) / 2 ∧ y = (y - (x + y - z) / 2) + (x + y - z) / 2
  then T.castVs ((x + y - z) / 2) (y - (x + y - z) / 2) (x - (x + y - z) / 2) h.1 h.2.1 else 0


/-! ### The mirror of one-dimensionality -/

theorem cap_fsh_eq_zero (N i k b : ℕ) (hδ : T.δ ≠ 0) (hki : k ≤ i) (hib : i + 2 ≤ k + b) (hN : k + b ≤ N + 2)
    (hiN : i ≤ N) (hΔ : ∀ j < b, JW.Δ T.δ j ≠ 0) : T.comp (T.cap N i) (T.fsh (N + 2) k b) = 0 := by
  have h := JW.e_mul_f (T.tlShift (N + 2) k) b (by simp only [tlShift_N]; omega) hΔ (i := i + 1 - k)
    (by omega) (by omega)
  rw [tlShift_e, show k + (i + 1 - k) = i + 1 by omega, mul_def] at h
  rw [T.cap_eq_smul_cap_e N i hiN hδ, T.comp_smul_left, T.comp_assoc, h, T.comp_zero, smul_zero]

theorem Vs_zero (n p : ℕ) (hΔ : ∀ k < n + p, JW.Δ T.δ k ≠ 0) : T.Vs 0 n p = T.f (n + p) (n + p) := by
  show T.comp (T.f (n + p) (n + p)) (T.comp (T.id (n + p)) (T.ff (n + p) p n)) = _
  have h1 := T.f_mul_fsh (n + p) p n (n + p) (by omega) le_rfl hΔ
  have h2 := JW.absorb (T.tl (n + p)) (m := p) (n := n + p) (by omega) le_rfl hΔ
  rw [T.id_comp, ← T.mul_def, ff, ← mul_assoc, h2.1, h1.1]

theorem castVs_congr {z M m n p m' n' p' : ℕ} (h1 : n + p = z) (h2 : n + p + 2 * m = M) (h1' : n' + p' = z)
    (h2' : n' + p' + 2 * m' = M) (hm : m = m') (hn : n = n') (hp : p = p') :
    T.castVs m n p h1 h2 = T.castVs m' n' p' h1' h2' := by
  subst hm hn hp; rfl

theorem castVs_zero (n p : ℕ) {z : ℕ} (h1 : n + p = z) (h2 : n + p + 2 * 0 = z)
    (hΔ : ∀ k < z, JW.Δ T.δ k ≠ 0) : T.castVs 0 n p h1 h2 = T.f z z := by
  subst h1; exact T.Vs_zero n p hΔ

theorem VsgM_of_adm (m n p : ℕ) {M x y z : ℕ} (hz : n + p = z) (hM : n + p + 2 * m = M) (hx : x = p + m)
    (hy : y = n + m) : T.VsgM M x y z = T.castVs m n p hz hM := by
  unfold VsgM
  rw [dif_pos ⟨by omega, by omega, by omega, by omega⟩]
  exact T.castVs_congr _ _ _ _ (by omega) (by omega) (by omega)

theorem VsgM_eq (m n p : ℕ) : T.VsgM (n + p + 2 * m) (p + m) (n + m) (n + p) = T.Vs m n p :=
  T.VsgM_of_adm m n p rfl rfl rfl rfl

theorem VsgM_not_adm {M x y z : ℕ}
    (h : ¬ ∃ m n p, n + p = z ∧ n + p + 2 * m = M ∧ x = p + m ∧ y = n + m) : T.VsgM M x y z = 0 := by
  unfold VsgM
  rw [dif_neg]
  rintro ⟨h1, h2, h3, h4⟩
  exact h ⟨_, _, _, h1, h2, h3, h4⟩

theorem VsgM_succ (M x y z : ℕ) (hxy : x + y = M) (hz : z ≤ M) (hΔ : ∀ k ≤ M, JW.Δ T.δ k ≠ 0) :
    T.comp (T.VsgM M x y z) (T.comp (T.cap M x) (T.ff (M + 2) (x + 1) (y + 1))) =
      T.VsgM (M + 2) (x + 1) (y + 1) z := by
  by_cases h : ∃ m n p, n + p = z ∧ n + p + 2 * m = M ∧ x = p + m ∧ y = n + m
  · obtain ⟨m, n, p, rfl, rfl, rfl, rfl⟩ := h
    rw [T.VsgM_eq, T.VsgM_of_adm (M := n + p + 2 * m + 2) (x := p + m + 1) (y := n + m + 1) (z := n + p)
      (m + 1) n p rfl rfl rfl rfl]
    exact (T.Vs_succ n p m (fun k hk => hΔ k (by omega)) (fun k hk => hΔ k (by omega))).symm
  · rw [T.VsgM_not_adm h, T.zero_comp, T.VsgM_not_adm]
    rintro ⟨m', n, p, h1, h2, h3, h4⟩
    rcases m' with _ | m''
    · omega
    · exact h ⟨m'', n, p, h1, by omega, by omega, by omega⟩

/-- The mirror induction step, on right-structured cap words (the FIRST cap is innermost). -/
theorem sandwich_capW (hδ : T.δ ≠ 0) {M z : ℕ} {D : T.Hom M z} (hD : T.CapW M z D) :
    ∀ x y, x + y = M → (∀ k ≤ M, JW.Δ T.δ k ≠ 0) →
      ∃ c : K, T.comp (T.f z z) (T.comp D (T.ff M x y)) = c • T.VsgM M x y z := by
  induction hD with
  | id n =>
    intro x y hxy hΔ
    refine ⟨1, ?_⟩
    rw [T.VsgM_of_adm 0 y x (by omega) (by omega) (by omega) (by omega),
      T.castVs_zero y x _ _ (fun k hk => hΔ k (by omega)), one_smul, T.id_comp, ← T.mul_def, ff, ← mul_assoc,
      (JW.absorb (T.tl n) (m := x) (n := n) (by omega) le_rfl (fun k hk => hΔ k (by omega))).1,
      (T.f_mul_fsh n x y n (by omega) le_rfl (fun k hk => hΔ k (by omega))).1]
  | @cap m' k i hi x₀ hx₀ ih =>
    intro x y hxy hΔ
    obtain h | h | h : i + 2 ≤ x ∨ x ≤ i ∨ i + 1 = x := by omega
    · refine ⟨0, ?_⟩
      rw [zero_smul, T.comp_assoc x₀, ff, T.mul_def, ← T.comp_assoc (T.cap m' i) (T.f _ _),
        T.cap_f_eq_zero m' i x hδ h (by omega) hi (fun k hk => hΔ k (by omega)), T.zero_comp, T.comp_zero,
        T.comp_zero]
    · refine ⟨0, ?_⟩
      rw [zero_smul, T.comp_assoc x₀, ff, T.f_comm_fsh (m' + 2) x x y le_rfl (by omega), T.mul_def,
        ← T.comp_assoc (T.cap m' i) (T.fsh _ _ _),
        T.cap_fsh_eq_zero m' i x y hδ h (by omega) (by omega) hi (fun k hk => hΔ k (by omega)), T.zero_comp,
        T.comp_zero, T.comp_zero]
    · subst h
      obtain ⟨y', rfl⟩ : ∃ y', y = y' + 1 := ⟨y - 1, by omega⟩
      have hm' : i + y' = m' := by omega
      obtain ⟨c, hc⟩ := ih i y' hm' (fun k hk => hΔ k (by omega))
      refine ⟨c, ?_⟩
      have hGF := T.G_mul_ff m' i y' (by omega) (fun k hk => hΔ k (by omega)) (fun k hk => hΔ k (by omega))
      have key : T.comp (T.cap m' i) (T.ff (m' + 2) (i + 1) (y' + 1)) =
          T.comp (T.ff m' i y') (T.comp (T.cap m' i) (T.ff (m' + 2) (i + 1) (y' + 1))) := by
        rw [← T.comp_assoc (T.ff m' i y') (T.cap m' i), T.ff_cap m' i y' (by omega),
          T.comp_assoc (T.cap m' i) (T.f (m' + 2) i * T.fsh (m' + 2) (i + 2) y'), ← T.mul_def, hGF]
      rw [T.comp_assoc x₀, key, ← T.comp_assoc x₀ (T.ff m' i y'), ← T.comp_assoc (T.f k k), hc,
        T.comp_smul_left, T.VsgM_succ m' i y' k hm' (CapW.le T hx₀) (fun k hk => hΔ k (by omega))]

/-- **One-dimensionality, mirrored**: `f_z ∘ w ∘ (f_x ⊗ f_y) ∈ K · Vs(x, y; z)`. -/
theorem oneDim_s (hδ : T.δ ≠ 0) {x y z : ℕ} (hΔ : ∀ k ≤ max (x + y) z, JW.Δ T.δ k ≠ 0)
    {w : T.Hom (x + y) z} (hw : w ∈ T.Gen (x + y) z) :
    ∃ c : K, T.comp (T.f z z) (T.comp w (T.ff (x + y) x y)) = c • T.VsgM (x + y) x y z := by
  have hw' := T.gen_le_NFs (x + y) z hw
  clear hw
  induction hw' using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨l, U, D, hU, hD, rfl⟩ := hw
    rcases T.f_cupW hδ hU (fun k hk => hΔ k (by omega)) with h | rfl
    · exact ⟨0, by rw [zero_smul, T.comp_assoc U D, ← T.comp_assoc (T.f z z) U, h, T.zero_comp]⟩
    · rw [CupW.eq_id T hU, T.id_comp]
      exact T.sandwich_capW hδ hD x y rfl (fun k hk => hΔ k (by omega))
  | zero => exact ⟨0, by rw [T.zero_comp, T.comp_zero, zero_smul]⟩
  | add a b _ _ ha hb =>
    obtain ⟨c, hc⟩ := ha; obtain ⟨d, hd⟩ := hb
    exact ⟨c + d, by rw [T.comp_add_left, T.comp_add_right, hc, hd, add_smul]⟩
  | smul a w _ hw =>
    obtain ⟨c, hc⟩ := hw
    exact ⟨a * c, by rw [T.comp_smul_left, T.comp_smul_right, hc, smul_smul]⟩


/-! ### Both labelled vertices are generated -/

theorem castV_mem_gen {z M m n p : ℕ} (hz : n + p = z) (hM : n + p + 2 * m = M) :
    T.castV m n p hz hM ∈ T.Gen z M := by
  subst hz hM; exact T.V_mem_gen m n p

theorem VgM_mem_gen (M x y z : ℕ) : T.VgM M x y z ∈ T.Gen z M := by
  unfold VgM; split_ifs
  · exact T.castV_mem_gen _ _
  · exact Submodule.zero_mem _

theorem castVs_mem_gen {z M m n p : ℕ} (hz : n + p = z) (hM : n + p + 2 * m = M) :
    T.castVs m n p hz hM ∈ T.Gen M z := by
  subst hz hM
  exact T.gen_comp (T.A_le_gen _ (T.f_mem_A _ _ le_rfl))
    (T.gen_comp (T.capsN_mem_gen n p m) (T.A_le_gen _ (T.ff_mem_A _ _ _ (by omega))))

theorem VsgM_mem_gen (M x y z : ℕ) : T.VsgM M x y z ∈ T.Gen M z := by
  unfold VsgM; split_ifs
  · exact T.castVs_mem_gen _ _
  · exact Submodule.zero_mem _

end TLCat
end TLC
end JonesRec

#print axioms JonesRec.TLC.TLCat.VgM_succ
#print axioms JonesRec.TLC.TLCat.sandwich_cupW
#print axioms JonesRec.TLC.TLCat.oneDim
#print axioms JonesRec.TLC.TLCat.oneDim_s
#print axioms JonesRec.TLC.TLCat.VgM_mem_gen
#print axioms JonesRec.TLC.TLCat.VsgM_mem_gen
