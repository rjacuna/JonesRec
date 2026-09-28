import JonesRec.TL.Interchange
import JonesRec.TL.Dagger

/-!
# Fusion trees on `x + n + n` strands (N4)

Outer labels `x, z`, colour `n`, object `N = x + n + n`.

* The dagger at labelled data: `Dagger.dag_eqH`, `Dagger.dag_castV`, `Dagger.dag_VgM`, `Dagger.dag_wrn`, and the
  dagger `Dagger.shiftL` of the left-shifted category.
* **y-tree** `vY x n z y = (V(x,n;y) ⊗ id_n) ∘ V(y,n;z)` and **e-tree** `vE x n z e = (id_x ⊗ V(n,n;e)) ∘ V(x,e;z)`.
* **`tetNet`** : the tetrahedral network `tr_e (Y ∘ H ∘ X)`; this is THE definition the Tet workflow evaluates.
* **Pairing** `pairH D z N v w = tr_z (†w ∘ v)`, with `pair_vY_vE` (= `tetNet`, no isotopy), `pair_vY_vY`
  (orthogonality, bubble then θ) and `pair_vE_vE`.
* **Space** `Vsand x n z` : generated maps sandwiched by `Pout = f_x ⊗ f_n ⊗ f_n` and `f_z`; the trees lie in it
  (`vY_mem`, `vE_mem`) and span its image (`spanY_core`, `spanE_core`).
-/

namespace JonesRec
namespace TLC

universe u

namespace TLCat

variable {K : Type*} [Field K] (T : TLCat.{u} K)

section TreesDefs

theorem Dagger.dag_eqH {T : TLCat.{u} K} (D : Dagger T) {n n' : ℕ} (h : n = n') :
    D.dag (T.eqH h) = T.eqH h.symm := by
  subst h; exact D.dag_id _

theorem Dagger.dag_castV {T : TLCat.{u} K} (D : Dagger T) {z M m n p : ℕ} (h1 : n + p = z)
    (h2 : n + p + 2 * m = M) : D.dag (T.castV m n p h1 h2) = T.castVs m n p h1 h2 := by
  subst h1; subst h2; exact D.dag_V m n p

theorem Dagger.dag_VgM {T : TLCat.{u} K} (D : Dagger T) (M x y z : ℕ) :
    D.dag (T.VgM M x y z) = T.VsgM M x y z := by
  unfold VgM VsgM
  split_ifs with h
  · exact D.dag_castV _ _
  · exact map_zero _

theorem Dagger.dag_wrn {T : TLCat.{u} K} (D : Dagger T) {a b : ℕ} :
    ∀ (j : ℕ) (x : T.Hom a b), D.dag (T.wrn j x) = T.wrn j (D.dag x)
  | 0, _ => rfl
  | j + 1, x => by rw [wrn, D.dag_wr, Dagger.dag_wrn D j x]; rfl

/-- The dagger of `T`, viewed on the left-shifted category `T.shiftL k hδ`. -/
def Dagger.shiftL {T : TLCat.{u} K} (D : Dagger T) (k : ℕ) (hδ : T.δ ≠ 0) : Dagger (T.shiftL k hδ) where
  dag := D.dag
  dag_comp x y := D.dag_comp x y
  dag_id n := D.dag_id (k + n)
  dag_wr x := D.dag_wr x
  dag_cup n i hi := D.dag_cup (k + n) (k + i) (by omega)
  dag_dag x := D.dag_dag x
  tr_dag n x := by
    show (T.δ ^ k)⁻¹ * T.tr (k + n) (D.dag x) = (T.δ ^ k)⁻¹ * T.tr (k + n) x
    rw [D.tr_dag]

variable (hδ : T.δ ≠ 0)

/-- y-tree `(V(x,n;y) ⊗ id_n) ∘ V(y,n;z)`. -/
noncomputable def vY (x n z y : ℕ) : T.Hom z (x + n + n) := T.comp (T.wrn n (T.Vg x n y)) (T.Vg y n z)

/-- e-tree `(id_x ⊗ V(n,n;e)) ∘ V(x,e;z)`. -/
noncomputable def vE (x n z e : ℕ) : T.Hom z (x + n + n) :=
  T.comp (T.eqH (Nat.add_assoc x n n).symm) (T.comp ((T.shiftL x hδ).Vg n n e) (T.Vg x e z))

/-- `Tet_net := tr_e (Y ∘ H ∘ X)` with `X = V(a,d;e)`, `H = (id_b ⊗ Vs(f,d;c)) ∘ (V(b,f;a) ⊗ id_d)`,
`Y = Vs(b,c;e)`. The tetrahedron evaluation (Tet workflow) is an equation about this network. -/
noncomputable def tetNet (a b e c d f : ℕ) : K :=
  T.tr e (T.comp (T.Vsg b c e) (T.comp ((T.shiftL b hδ).Vsg f d c)
    (T.comp (T.eqH (Nat.add_assoc b f d)) (T.comp (T.wrn d (T.Vg b f a)) (T.Vg a d e)))))

/-- The pairing `(v, w) ↦ tr_z (†w ∘ v)`. -/
noncomputable def pairH (D : Dagger T) (z N : ℕ) : T.Hom z N →ₗ[K] T.Hom z N →ₗ[K] K :=
  LinearMap.mk₂ K (fun v w => T.tr z (T.comp (D.dag w) v))
    (fun v v' w => by rw [T.comp_add_right, map_add])
    (fun c v w => by rw [T.comp_smul_right, map_smul, smul_eq_mul])
    (fun v w w' => by rw [map_add, T.comp_add_left, map_add])
    (fun c v w => by rw [map_smul, T.comp_smul_left, map_smul, smul_eq_mul])

/-- pairYE by relabelling alone: `pair(vY y, vE e) = tetNet y x z e n n`. -/
theorem pair_vY_vE (D : Dagger T) (x n z y e : ℕ) :
    T.pairH D z (x + n + n) (T.vY x n z y) (T.vE hδ x n z e) = T.tetNet hδ y x z e n n := by
  show T.tr z (T.comp (D.dag (T.vE hδ x n z e)) (T.vY x n z y)) = _
  have hL : D.dag ((T.shiftL x hδ).Vg n n e) = (T.shiftL x hδ).Vsg n n e := (D.shiftL x hδ).dag_VgM _ n n e
  rw [vE, D.dag_comp, D.dag_comp, D.dag_eqH, D.dag_VgM, hL, tetNet, vY]
  simp only [T.comp_assoc]

end TreesDefs

/-! ### Orthogonality of the trees -/

theorem pair_vY_vY (D : Dagger T) (hδ : T.δ ≠ 0) (x n z y y' : ℕ)
    (hΔ : ∀ k ≤ x + n + n, JW.Δ T.δ k ≠ 0) (hy : y ≤ x + n) (hy' : y' ≤ x + n) :
    T.pairH D z (x + n + n) (T.vY x n z y) (T.vY x n z y')
      = if y = y' then T.θg x n y / JW.Δ T.δ y * T.θg y n z else 0 := by
  show T.tr z (T.comp (D.dag (T.vY x n z y')) (T.vY x n z y)) = _
  rw [vY, vY, D.dag_comp, D.dag_wrn, D.dag_VgM, D.dag_VgM, T.comp_assoc, ← T.comp_assoc (T.wrn n _),
    ← T.wrn_comp]
  split_ifs with h
  · subst h
    rw [T.bubbleM hδ (fun k hk => hΔ k (by omega)), T.wrn_smul, T.wrn_f _ _ _ le_rfl, T.comp_smul_left,
      T.comp_smul_right, T.f_Vg y n z (fun k hk => hΔ k (by omega)), map_smul, smul_eq_mul]
    rfl
  · rw [T.Vsg_Vg_ne hδ hy hy' (fun k hk => hΔ k (by omega)) h, T.wrn_zero, T.zero_comp, T.comp_zero, map_zero]

theorem pair_vE_vE (D : Dagger T) (hδ : T.δ ≠ 0) (x n z e e' : ℕ)
    (hΔ : ∀ k ≤ x + n + n, JW.Δ T.δ k ≠ 0) (he : e ≤ n + n) (he' : e' ≤ n + n) :
    T.pairH D z (x + n + n) (T.vE hδ x n z e) (T.vE hδ x n z e')
      = if e = e' then (T.shiftL x hδ).θg n n e / JW.Δ T.δ e * T.θg x e z else 0 := by
  show T.tr z (T.comp (D.dag (T.vE hδ x n z e')) (T.vE hδ x n z e)) = _
  have hL : D.dag ((T.shiftL x hδ).Vg n n e') = (T.shiftL x hδ).Vsg n n e' := (D.shiftL x hδ).dag_VgM _ n n e'
  rw [vE, vE, D.dag_comp, D.dag_comp, D.dag_eqH, D.dag_VgM, hL]
  have hcast : T.comp (T.eqH (Nat.add_assoc x n n).symm.symm) (T.eqH (Nat.add_assoc x n n).symm)
      = T.id (x + (n + n)) := by rw [T.eqH_comp_eqH]; rfl
  simp only [T.comp_assoc]
  rw [← T.comp_assoc (T.eqH _) (T.eqH _), hcast, T.id_comp, ← T.comp_assoc ((T.shiftL x hδ).Vsg n n e')]
  split_ifs with h
  · subst h
    have hb : T.comp ((T.shiftL x hδ).Vsg n n e) ((T.shiftL x hδ).Vg n n e)
        = ((T.shiftL x hδ).θg n n e / JW.Δ T.δ e) • (T.fsh (x + e) x e : T.Hom (x + e) (x + e)) := by
      rw [← T.shiftL_f x hδ e e le_rfl]
      exact (T.shiftL x hδ).bubbleM hδ (fun k hk => hΔ k (by omega))
    rw [hb, T.comp_smul_left, T.comp_smul_right, T.fsh_Vg x e z (fun k hk => hΔ k (by omega)), map_smul, smul_eq_mul]
    rfl
  · have h0 : T.comp ((T.shiftL x hδ).Vsg n n e') ((T.shiftL x hδ).Vg n n e) = 0 :=
      (T.shiftL x hδ).Vsg_Vg_ne hδ he he' (fun k hk => hΔ k (by omega)) h
    rw [h0, T.zero_comp, T.comp_zero, map_zero]

/-! ### The sandwich space -/

/-- `f_x ⊗ f_n ⊗ f_n` on `x + n + n` strands. -/
noncomputable def Pout (x n : ℕ) : T.End (x + n + n) :=
  T.wrn n (T.ff (x + n) x n) * T.fsh (x + n + n) (x + n) n

/-- The sandwich `w ↦ Pout ∘ w ∘ f_z`. -/
noncomputable def sw (x n z : ℕ) : T.Hom z (x + n + n) →ₗ[K] T.Hom z (x + n + n) :=
  (T.compL (T.Pout x n)).comp (T.compR (T.f z z))

noncomputable def Vsand (x n z : ℕ) : Submodule K (T.Hom z (x + n + n)) :=
  (T.Gen z (x + n + n)).map (T.sw x n z)

/-! ### Spanning: the sandwich of a generated map is a combination of trees -/

theorem spanY_core (hδ : T.δ ≠ 0) (x n z : ℕ) (hΔ : ∀ k ≤ max (x + n + n) z, JW.Δ T.δ k ≠ 0)
    {w : T.Hom z (x + n + n)} (hw : w ∈ T.Gen z (x + n + n)) :
    ∃ c : ℕ → K, T.sw x n z w = ∑ y ∈ Finset.range (x + n + 1), c y • T.vY x n z y := by
  have hfus := T.fusion hδ x n (fun k hk => hΔ k (by omega))
  let X := T.comp (T.fsh (x + n + n) (x + n) n) (T.comp w (T.f z z))
  have hterm : ∀ y ∈ Finset.range (x + n + 1), ∃ μ : K,
      T.comp (T.wrn n (T.comp (T.Vg x n y) (T.Vsg x n y))) X = μ • T.vY x n z y := by
    intro y hy
    have hy' : y ≤ x + n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hy)
    obtain ⟨μ, hμ⟩ := T.oneDim hδ (x := y) (y := n) (z := z) (fun k hk => hΔ k (by omega))
      (T.gen_comp (T.wrn_mem_gen (T.VsgM_mem_gen (x + n) x n y) n) hw)
    refine ⟨μ, ?_⟩
    have hVf : T.wrn n (T.Vg x n y) = T.comp (T.wrn n (T.Vg x n y)) (T.f (y + n) y) := by
      rw [← T.wrn_f y y n le_rfl, ← T.wrn_comp, T.VgM_f (fun k hk => hΔ k (by omega))]
    have hI1 := T.wrn_fsh n (T.VsgM_mem_gen (x + n) x n y)
    calc T.comp (T.wrn n (T.comp (T.Vg x n y) (T.Vsg x n y))) X
        = T.comp (T.wrn n (T.Vg x n y)) (T.comp (T.comp (T.wrn n (T.Vsg x n y))
            (T.fsh (x + n + n) (x + n) n)) (T.comp w (T.f z z))) := by
          rw [T.wrn_comp]; simp only [X, T.comp_assoc]
      _ = T.comp (T.comp (T.wrn n (T.Vg x n y)) (T.f (y + n) y)) (T.comp (T.comp (T.fsh (y + n) y n)
            (T.wrn n (T.Vsg x n y))) (T.comp w (T.f z z))) := by
          rw [hI1, ← hVf]
      _ = T.comp (T.wrn n (T.Vg x n y)) (T.comp (T.ff (y + n) y n)
            (T.comp (T.comp (T.wrn n (T.Vsg x n y)) w) (T.f z z))) := by
          simp only [ff, T.mul_def, T.comp_assoc]
      _ = μ • T.vY x n z y := by rw [hμ, T.comp_smul_right, vY]
  choose! μ hμ using hterm
  refine ⟨fun y => JW.Δ T.δ y / T.θg x n y * μ y, ?_⟩
  let Φ : T.Hom (x + n) (x + n) →ₗ[K] T.Hom z (x + n + n) := (T.compR X).comp (T.wrnL n)
  have hsw : T.sw x n z w = Φ (T.ff (x + n) x n) := by
    show T.comp (T.Pout x n) (T.comp w (T.f z z)) = T.comp (T.wrn n (T.ff (x + n) x n)) X
    rw [Pout, T.mul_def, T.comp_assoc]
  rw [hsw, hfus, map_sum]
  refine Finset.sum_congr rfl (fun y hy => ?_)
  rw [map_smul, ← smul_smul, ← hμ y hy]
  rfl

theorem spanE_core (hδ : T.δ ≠ 0) (x n z : ℕ) (hΔ : ∀ k ≤ max (x + n + n) z, JW.Δ T.δ k ≠ 0)
    {w : T.Hom z (x + n + n)} (hw : w ∈ T.Gen z (x + n + n)) :
    ∃ c : ℕ → K, T.sw x n z w = ∑ e ∈ Finset.range (n + n + 1), c e • T.vE hδ x n z e := by
  have h : x + n + n = x + (n + n) := Nat.add_assoc x n n
  have hfus := (T.shiftL x hδ).fusion hδ n n (fun k hk => hΔ k (by omega))
  let w₁ : T.Hom z (x + (n + n)) := T.comp (T.eqH h) w
  have hw₁ : w₁ ∈ T.Gen z (x + (n + n)) := T.gen_comp (T.eqH_mem_gen h) hw
  let Y := T.comp w₁ (T.f z z)
  have hterm : ∀ e ∈ Finset.range (n + n + 1), ∃ μ : K,
      T.comp (T.eqH h.symm) (T.comp (T.f (x + (n + n)) x)
        (T.comp (T.comp ((T.shiftL x hδ).Vg n n e) ((T.shiftL x hδ).Vsg n n e)) Y)) = μ • T.vE hδ x n z e := by
    intro e he
    have he' : e ≤ n + n := Nat.lt_succ_iff.1 (Finset.mem_range.1 he)
    have hSs := (T.shiftL x hδ).VsgM_mem_gen (n + n) n n e
    obtain ⟨μ, hμ⟩ := T.oneDim hδ (x := x) (y := e) (z := z) (fun k hk => hΔ k (by omega))
      (T.gen_comp (T.gen_shiftL x hδ hSs) hw₁)
    refine ⟨μ, ?_⟩
    have hI2 := T.f_gen_shiftL x hδ ((T.shiftL x hδ).VgM_mem_gen (n + n) n n e)
    have hfV : T.comp (T.fsh (x + e) x e) ((T.shiftL x hδ).Vsg n n e) = (T.shiftL x hδ).Vsg n n e := by
      have := (T.shiftL x hδ).f_VsgM (M := n + n) (x := n) (y := n) (z := e) (fun k hk => hΔ k (by omega))
      rw [T.shiftL_f x hδ e e le_rfl] at this
      exact this
    calc T.comp (T.eqH h.symm) (T.comp (T.f (x + (n + n)) x)
          (T.comp (T.comp ((T.shiftL x hδ).Vg n n e) ((T.shiftL x hδ).Vsg n n e)) Y))
        = T.comp (T.eqH h.symm) (T.comp (T.comp (T.f (x + (n + n)) x) ((T.shiftL x hδ).Vg n n e))
          (T.comp ((T.shiftL x hδ).Vsg n n e) Y)) := by simp only [T.comp_assoc]
      _ = T.comp (T.eqH h.symm) (T.comp ((T.shiftL x hδ).Vg n n e) (T.comp (T.f (x + e) x)
          (T.comp (T.comp (T.fsh (x + e) x e) ((T.shiftL x hδ).Vsg n n e)) Y))) := by
          rw [hI2, hfV]; simp only [T.comp_assoc]
      _ = T.comp (T.eqH h.symm) (T.comp ((T.shiftL x hδ).Vg n n e) (T.comp (T.ff (x + e) x e)
          (T.comp (T.comp ((T.shiftL x hδ).Vsg n n e) w₁) (T.f z z)))) := by
          simp only [ff, T.mul_def, T.comp_assoc, Y]
      _ = μ • T.vE hδ x n z e := by
          rw [hμ, T.comp_smul_right, T.comp_smul_right, vE]
  choose! μ hμ using hterm
  refine ⟨fun e => JW.Δ T.δ e / (T.shiftL x hδ).θg n n e * μ e, ?_⟩
  let Φ : (T.shiftL x hδ).Hom (n + n) (n + n) →ₗ[K] T.Hom z (x + n + n) :=
    { toFun := fun v => T.comp (T.eqH h.symm) (T.comp (T.f (x + (n + n)) x) (T.comp v Y))
      map_add' := fun v v' => by
        have h1 : T.comp (v + v' : (T.shiftL x hδ).Hom (n + n) (n + n)) Y = T.comp v Y + T.comp v' Y :=
          T.comp_add_left v v' Y
        rw [h1, T.comp_add_right, T.comp_add_right]
      map_smul' := fun c v => by
        have h1 : T.comp (c • v : (T.shiftL x hδ).Hom (n + n) (n + n)) Y = c • T.comp v Y :=
          T.comp_smul_left c v Y
        rw [h1, T.comp_smul_right, T.comp_smul_right]; rfl }
  have hsw : T.sw x n z w = Φ ((T.shiftL x hδ).ff (n + n) n n) := by
    have hff : ((T.shiftL x hδ).ff (n + n) n n : T.Hom (x + (n + n)) (x + (n + n)))
        = T.comp (T.fsh (x + (n + n)) x n) (T.fsh (x + (n + n)) (x + n) n) := by
      show T.comp ((T.shiftL x hδ).f (n + n) n) ((T.shiftL x hδ).fsh (n + n) n n) = _
      rw [T.shiftL_f x hδ _ _ (by omega), T.shiftL_fsh x hδ _ _ _ le_rfl]
    show T.comp (T.Pout x n) (T.comp w (T.f z z)) = T.comp (T.eqH h.symm) (T.comp (T.f (x + (n + n)) x)
      (T.comp ((T.shiftL x hδ).ff (n + n) n n : T.Hom (x + (n + n)) (x + (n + n))) Y))
    rw [hff]
    rw [Pout, T.mul_def, T.wrn_ff _ _ _ _ le_rfl]
    simp only [ff, T.mul_def, T.comp_assoc, Y, w₁]
    exact (T.eqH_conj3 h x x n (x + n) n (T.comp w (T.f z z))).symm
  rw [hsw, hfus, map_sum]
  refine Finset.sum_congr rfl (fun e he => ?_)
  rw [map_smul, ← smul_smul, ← hμ e he]
  rfl

/-! ### The trees lie in the sandwich space -/

theorem vY_mem_gen (x n z y : ℕ) : T.vY x n z y ∈ T.Gen z (x + n + n) :=
  T.gen_comp (T.wrn_mem_gen (T.VgM_mem_gen _ _ _ _) n) (T.VgM_mem_gen _ _ _ _)

theorem sw_vY (x n z y : ℕ) (hΔ : ∀ k ≤ x + n + n, JW.Δ T.δ k ≠ 0) (hz : ∀ k < z, JW.Δ T.δ k ≠ 0)
    (hy : y ≤ x + n) : T.sw x n z (T.vY x n z y) = T.vY x n z y := by
  have hI1 := T.wrn_fsh n (T.VgM_mem_gen (x + n) x n y)
  show T.comp (T.Pout x n) (T.comp (T.vY x n z y) (T.f z z)) = T.vY x n z y
  rw [vY, T.comp_assoc, T.VgM_f hz, Pout, T.mul_def, T.comp_assoc, ← T.comp_assoc (T.fsh _ _ _), ← hI1,
    T.comp_assoc, T.fsh_Vg y n z (fun k hk => hΔ k (by omega)), ← T.comp_assoc, ← T.wrn_comp,
    T.ff_VgM (fun k hk => hΔ k (by omega))]

theorem vY_mem (x n z y : ℕ) (hΔ : ∀ k ≤ x + n + n, JW.Δ T.δ k ≠ 0) (hz : ∀ k < z, JW.Δ T.δ k ≠ 0)
    (hy : y ≤ x + n) : T.vY x n z y ∈ T.Vsand x n z :=
  ⟨T.vY x n z y, T.vY_mem_gen x n z y, T.sw_vY x n z y hΔ hz hy⟩

theorem vE_mem_gen (hδ : T.δ ≠ 0) (x n z e : ℕ) : T.vE hδ x n z e ∈ T.Gen z (x + n + n) :=
  T.gen_comp (T.eqH_mem_gen _) (T.gen_comp (T.gen_shiftL x hδ ((T.shiftL x hδ).VgM_mem_gen _ _ _ _))
    (T.VgM_mem_gen _ _ _ _))

theorem sw_vE (hδ : T.δ ≠ 0) (x n z e : ℕ) (hΔ : ∀ k ≤ x + n + n, JW.Δ T.δ k ≠ 0)
    (hz : ∀ k < z, JW.Δ T.δ k ≠ 0) (he : e ≤ n + n) : T.sw x n z (T.vE hδ x n z e) = T.vE hδ x n z e := by
  have h : x + n + n = x + (n + n) := Nat.add_assoc x n n
  have hI2 := T.f_gen_shiftL x hδ ((T.shiftL x hδ).VgM_mem_gen (n + n) n n e)
  have hSff : T.comp (T.fsh (x + (n + n)) x n) (T.comp (T.fsh (x + (n + n)) (x + n) n)
      ((T.shiftL x hδ).Vg n n e)) = (T.shiftL x hδ).Vg n n e := by
    have := (T.shiftL x hδ).ff_VgM (x := n) (y := n) (z := e) (fun k hk => hΔ k (by omega))
    have hff : ((T.shiftL x hδ).ff (n + n) n n : T.Hom (x + (n + n)) (x + (n + n)))
        = T.comp (T.fsh (x + (n + n)) x n) (T.fsh (x + (n + n)) (x + n) n) := by
      show T.comp ((T.shiftL x hδ).f (n + n) n) ((T.shiftL x hδ).fsh (n + n) n n) = _
      rw [T.shiftL_f x hδ _ _ (by omega), T.shiftL_fsh x hδ _ _ _ le_rfl]
    have h2 : T.comp ((T.shiftL x hδ).ff (n + n) n n : T.Hom (x + (n + n)) (x + (n + n)))
        ((T.shiftL x hδ).Vg n n e) = (T.shiftL x hδ).Vg n n e := this
    rw [hff, T.comp_assoc] at h2
    exact h2
  have key := T.eqH_conj3 h x x n (x + n) n (T.comp (T.eqH h.symm)
    (T.comp ((T.shiftL x hδ).Vg n n e) (T.Vg x e z)))
  show T.comp (T.Pout x n) (T.comp (T.vE hδ x n z e) (T.f z z)) = T.vE hδ x n z e
  rw [vE, T.comp_assoc, T.comp_assoc, T.VgM_f hz, Pout, T.mul_def, T.wrn_ff _ _ _ _ le_rfl]
  simp only [ff, T.mul_def, T.comp_assoc]
  rw [← key, ← T.comp_assoc (T.eqH h) (T.eqH h.symm), T.eqH_comp_eqH, T.eqH_self, T.id_comp,
    ← T.comp_assoc (T.fsh _ (x + n) n), ← T.comp_assoc (T.fsh _ x n), hSff, ← T.comp_assoc (T.f _ x), hI2,
    T.comp_assoc, T.f_Vg x e z (fun k hk => hΔ k (by omega))]

theorem vE_mem (hδ : T.δ ≠ 0) (x n z e : ℕ) (hΔ : ∀ k ≤ x + n + n, JW.Δ T.δ k ≠ 0)
    (hz : ∀ k < z, JW.Δ T.δ k ≠ 0) (he : e ≤ n + n) : T.vE hδ x n z e ∈ T.Vsand x n z :=
  ⟨T.vE hδ x n z e, T.vE_mem_gen hδ x n z e, T.sw_vE hδ x n z e hΔ hz he⟩

end TLCat
end TLC
end JonesRec

#print axioms JonesRec.TLC.TLCat.Dagger.dag_VgM
#print axioms JonesRec.TLC.TLCat.Dagger.shiftL
#print axioms JonesRec.TLC.TLCat.pair_vY_vE
#print axioms JonesRec.TLC.TLCat.pair_vY_vY
#print axioms JonesRec.TLC.TLCat.pair_vE_vE
#print axioms JonesRec.TLC.TLCat.spanY_core
#print axioms JonesRec.TLC.TLCat.spanE_core
#print axioms JonesRec.TLC.TLCat.vY_mem
#print axioms JonesRec.TLC.TLCat.vE_mem

