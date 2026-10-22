import JonesRec.SkeinUV.FuseLocalScalar
import JonesRec.SkeinUV.MorseWord

/-! Reverse association for the mixed-colour serial event kernel. -/
namespace JonesRec.TLC.TLCat
universe u
variable {K : Type*} [Field K] (T : TLCat.{u} K)

theorem treeLeft_span (hδ : T.δ ≠ 0) (x b c z : ℕ) (hΔ : ∀ k ≤ max (x + b + c) z, JW.Δ T.δ k ≠ 0)
    {w : T.Hom z (x + b + c)} (hw : w ∈ T.Gen z (x + b + c)) :
    ∃ coeff : ℕ → K, T.treeSandwich x b c z w = ∑ y ∈ Finset.range (x + b + 1), coeff y • T.treeLeft x b c z y := by
  have hfus := T.fusion hδ x b (fun k hk => hΔ k (by omega))
  let X := T.comp (T.fsh (x + b + c) (x + b) c) (T.comp w (T.f z z))
  have hterm : ∀ y ∈ Finset.range (x + b + 1), ∃ μ : K,
      T.comp (T.wrn c (T.comp (T.Vg x b y) (T.Vsg x b y))) X = μ • T.treeLeft x b c z y := by
    intro y hy
    have hy' : y ≤ x + b := Nat.lt_succ_iff.1 (Finset.mem_range.1 hy)
    obtain ⟨μ, hμ⟩ := T.oneDim hδ (x := y) (y := c) (z := z) (fun k hk => hΔ k (by omega))
      (T.gen_comp (T.wrn_mem_gen (T.VsgM_mem_gen (x + b) x b y) c) hw)
    refine ⟨μ, ?_⟩
    have hVf : T.wrn c (T.Vg x b y) = T.comp (T.wrn c (T.Vg x b y)) (T.f (y + c) y) := by
      rw [← T.wrn_f y y c le_rfl, ← T.wrn_comp, T.VgM_f (fun k hk => hΔ k (by omega))]
    have hI1 := T.wrn_fsh c (T.VsgM_mem_gen (x + b) x b y)
    calc T.comp (T.wrn c (T.comp (T.Vg x b y) (T.Vsg x b y))) X
        = T.comp (T.wrn c (T.Vg x b y)) (T.comp (T.comp (T.wrn c (T.Vsg x b y))
            (T.fsh (x + b + c) (x + b) c)) (T.comp w (T.f z z))) := by
          rw [T.wrn_comp]; simp only [X, T.comp_assoc]
      _ = T.comp (T.comp (T.wrn c (T.Vg x b y)) (T.f (y + c) y)) (T.comp (T.comp (T.fsh (y + c) y c)
            (T.wrn c (T.Vsg x b y))) (T.comp w (T.f z z))) := by
          rw [hI1, ← hVf]
      _ = T.comp (T.wrn c (T.Vg x b y)) (T.comp (T.ff (y + c) y c)
            (T.comp (T.comp (T.wrn c (T.Vsg x b y)) w) (T.f z z))) := by
          simp only [ff, T.mul_def, T.comp_assoc]
      _ = μ • T.treeLeft x b c z y := by rw [hμ, T.comp_smul_right, treeLeft]
  choose! μ hμ using hterm
  refine ⟨fun y => JW.Δ T.δ y / T.θg x b y * μ y, ?_⟩
  let Φ : T.Hom (x + b) (x + b) →ₗ[K] T.Hom z (x + b + c) := (T.compR X).comp (T.wrnL c)
  have hsw : T.treeSandwich x b c z w = Φ (T.ff (x + b) x b) := by
    show T.comp (T.treePout x b c) (T.comp w (T.f z z)) = T.comp (T.wrn c (T.ff (x + b) x b)) X
    rw [treePout, T.mul_def, T.comp_assoc]
  rw [hsw, hfus, map_sum]
  refine Finset.sum_congr rfl (fun y hy => ?_)
  rw [map_smul, ← smul_smul, ← hμ y hy]
  rfl

theorem treeRight_fixed (hδ : T.δ ≠ 0) (x b c z e : ℕ) (hΔ : ∀ k ≤ x + b + c, JW.Δ T.δ k ≠ 0)
    (hz : ∀ k < z, JW.Δ T.δ k ≠ 0) (he : e ≤ b + c) : T.treeSandwich x b c z (T.treeRight hδ x b c z e) = T.treeRight hδ x b c z e := by
  have h : x + b + c = x + (b + c) := Nat.add_assoc x b c
  have hI2 := T.f_gen_shiftL x hδ ((T.shiftL x hδ).VgM_mem_gen (b + c) b c e)
  have hSff : T.comp (T.fsh (x + (b + c)) x b) (T.comp (T.fsh (x + (b + c)) (x + b) c)
      ((T.shiftL x hδ).Vg b c e)) = (T.shiftL x hδ).Vg b c e := by
    have := (T.shiftL x hδ).ff_VgM (x := b) (y := c) (z := e) (fun k hk => hΔ k (by omega))
    have hff : ((T.shiftL x hδ).ff (b + c) b c : T.Hom (x + (b + c)) (x + (b + c)))
        = T.comp (T.fsh (x + (b + c)) x b) (T.fsh (x + (b + c)) (x + b) c) := by
      show T.comp ((T.shiftL x hδ).f (b + c) b) ((T.shiftL x hδ).fsh (b + c) b c) = _
      rw [T.shiftL_f x hδ _ _ (by omega), T.shiftL_fsh x hδ _ _ _ le_rfl]
    have h2 : T.comp ((T.shiftL x hδ).ff (b + c) b c : T.Hom (x + (b + c)) (x + (b + c)))
        ((T.shiftL x hδ).Vg b c e) = (T.shiftL x hδ).Vg b c e := this
    rw [hff, T.comp_assoc] at h2
    exact h2
  have key := T.eqH_conj3 h x x b (x + b) c (T.comp (T.eqH h.symm)
    (T.comp ((T.shiftL x hδ).Vg b c e) (T.Vg x e z)))
  show T.comp (T.treePout x b c) (T.comp (T.treeRight hδ x b c z e) (T.f z z)) = T.treeRight hδ x b c z e
  rw [treeRight, T.comp_assoc, T.comp_assoc, T.VgM_f hz, treePout, T.mul_def, T.wrn_ff _ _ _ _ le_rfl]
  simp only [ff, T.mul_def, T.comp_assoc]
  rw [← key, ← T.comp_assoc (T.eqH h) (T.eqH h.symm), T.eqH_comp_eqH, T.eqH_self, T.id_comp,
    ← T.comp_assoc (T.fsh _ (x + b) c), ← T.comp_assoc (T.fsh _ x b), hSff, ← T.comp_assoc (T.f _ x), hI2,
    T.comp_assoc, T.f_Vg x e z (fun k hk => hΔ k (by omega))]

noncomputable def leftTreeNorm (x b c z y : ℕ) : K :=
  T.θg x b y / JW.Δ T.δ y * T.θg y c z

theorem treeRight_mem_gen (hδ : T.δ ≠ 0) (x b c z e : ℕ) :
    T.treeRight hδ x b c z e ∈ T.Gen z (x+b+c) :=
  T.gen_comp (T.eqH_mem_gen _) (T.gen_comp
    (T.gen_shiftL x hδ ((T.shiftL x hδ).VgM_mem_gen _ _ _ _)) (T.VgM_mem_gen _ _ _ _))

theorem recouple_reverse (D : Dagger T) (hδ : T.δ ≠ 0) (x b c z e : ℕ)
    (hΔ : ∀ k, JW.Δ T.δ k ≠ 0) (he : e ≤ b+c)
    (hregular : ∀ y ≤ x+b, T.treeLeft x b c z y = 0 ∨ T.leftTreeNorm x b c z y ≠ 0) :
    T.treeRight hδ x b c z e = ∑ y ∈ Finset.range (x+b+1),
      (T.tetNet hδ y x z e c b / T.leftTreeNorm x b c z y) • T.treeLeft x b c z y := by
  have hs := T.treeLeft_span hδ x b c z (fun k _ => hΔ k) (T.treeRight_mem_gen hδ x b c z e)
  rw [T.treeRight_fixed hδ x b c z e (fun k _ => hΔ k) (fun k _ => hΔ k) he] at hs
  have hp : ∀ y, T.pairH D z (x+b+c) (T.treeRight hδ x b c z e) (T.treeLeft x b c z y) =
      T.tetNet hδ y x z e c b := by
    intro y
    rw [show T.pairH D z (x+b+c) (T.treeRight hδ x b c z e) (T.treeLeft x b c z y) =
      T.pairH D z (x+b+c) (T.treeLeft x b c z y) (T.treeRight hδ x b c z e) from by
        show T.tr z (T.comp (D.dag _) _) = T.tr z (T.comp (D.dag _) _)
        rw [← D.tr_dag,D.dag_comp,D.dag_dag]]
    exact T.pair_treeLeft_treeRight D hδ x b c z y e
  have h := JonesRec.TLC.expansion_from_diagonal_pairing (Finset.range (x+b+1))
    (T.treeLeft x b c z) (T.pairH D z (x+b+c)) (T.leftTreeNorm x b c z)
    (T.treeRight hδ x b c z e) hs
    (fun i hi j hj => T.pair_treeLeft D hδ x b c z i j (fun k _ => hΔ k)
      (by simpa using Finset.mem_range.mp hi) (by simpa using Finset.mem_range.mp hj))
    (fun i hi => hregular i (by simpa using Finset.mem_range.mp hi))
  simpa only [hp] using h

end JonesRec.TLC.TLCat

namespace JonesRec.Engine
variable {K : Type*} [Field K]
theorem tet_reverse (A : K) (a b e c d f : ℕ) :
    tet A a b e c d f = tet A f b c e d a := by
  classical
  simp only [tet, List.foldl, List.map, List.prod_cons, List.prod_nil, mul_one]
  have h1 : (f+d+c)/2=(c+d+f)/2 := by omega
  have h2 : (b+e+c)/2=(b+c+e)/2 := by omega
  have h3 : (f+b+a)/2=(a+b+f)/2 := by omega
  have h4 : (e+d+a)/2=(a+d+e)/2 := by omega
  have h5 : (b+d+c+a)/2=(a+b+c+d)/2 := by omega
  have h6 : (f+e+c+a)/2=(a+c+e+f)/2 := by omega
  have h7 : (f+b+e+d)/2=(b+d+e+f)/2 := by omega
  rw [h1,h2,h3,h4,h5,h6,h7]
  generalize (a+d+e)/2=u0, (b+c+e)/2=u1, (a+b+f)/2=u2, (c+d+f)/2=u3
  generalize (b+d+e+f)/2=v0, (a+c+e+f)/2=v1, (a+b+c+d)/2=v2
  have hm : max (max (max (max 0 u3) u1) u2) u0 = max (max (max (max 0 u0) u1) u2) u3 := by simp only [max_comm,max_left_comm]
  have hM : min (min (min v0 v2) v1) v0 = min (min (min v2 v0) v1) v2 := by simp [min_comm,min_left_comm]
  rw [hm,hM]
  generalize max (max (max (max 0 u0) u1) u2) u3=m
  generalize min (min (min v2 v0) v1) v2=M
  congr 1
  · ring
  · congr 2; funext t; ring

end JonesRec.Engine
#print axioms JonesRec.TLC.TLCat.recouple_reverse
#print axioms JonesRec.Engine.tet_reverse

namespace JonesRec.TLC.TLCat
universe u
variable {K : Type*} [Field K] (T : TLCat.{u} K)

theorem treeLeft_zero {x b c z y : ℕ} (h : ¬ (Adm x b y ∧ Adm y c z)) :
    T.treeLeft x b c z y = 0 := by
  by_cases h1 : Adm x b y
  · have h2 : ¬ Adm y c z := fun h2 => h ⟨h1,h2⟩
    rw [treeLeft,T.Vg_eq_zero h2,T.comp_zero]
  · rw [treeLeft,T.Vg_eq_zero h1,T.wrn_zero,T.zero_comp]

theorem leftTree_regular (hδ : T.δ ≠ 0) (A : K) (hA : A ≠ 0)
    (h4 : A^(2:ℤ)-A^(-2:ℤ) ≠ 0) (hδA : T.δ = -(A^(2:ℤ)+A^(-2:ℤ)))
    (hΔ : ∀ k, JW.Δ T.δ k ≠ 0) (x b c z y : ℕ) :
    T.treeLeft x b c z y = 0 ∨ T.leftTreeNorm x b c z y ≠ 0 := by
  by_cases h : Adm x b y ∧ Adm y c z
  · right
    have hq := qint_ne_zero_of_Δ A hA h4 hδA (L := x+b+c+z+y+1) (fun k _ => hΔ k)
    unfold leftTreeNorm
    rw [T.θg_engine A hA h4 hδA hδ h.1 (fun k _ => hΔ k),
      T.θg_engine A hA h4 hδA hδ h.2 (fun k _ => hΔ k)]
    exact mul_ne_zero (div_ne_zero (engine_theta_ne_zero A hq h.1 (by omega)) (hΔ y))
      (engine_theta_ne_zero A hq h.2 (by omega))
  · exact Or.inl (T.treeLeft_zero h)

theorem reverseCoefficient_eq_engine (hδ : T.δ ≠ 0) (A : K) (hA : A ≠ 0)
    (h4 : A^(2:ℤ)-A^(-2:ℤ) ≠ 0) (hδA : T.δ = -(A^(2:ℤ)+A^(-2:ℤ)))
    (hΔ : ∀ k, JW.Δ T.δ k ≠ 0) (x b c z e y : ℕ)
    (hs : Adm b c e ∧ Adm x e z) (ht : Adm x b y ∧ Adm y c z) :
    T.tetNet hδ y x z e c b / T.leftTreeNorm x b c z y =
      Engine.recouple A b c e z x y := by
  classical
  have htet := T.tetNet_eq A hA h4 hδA hδ y x z e c b
    (by rw [Engine.adm_iff]; dsimp [Adm] at *; omega)
    (by rw [Engine.adm_iff]; dsimp [Adm] at *; omega)
    (by rw [Engine.adm_iff]; dsimp [Adm] at *; omega)
    (by rw [Engine.adm_iff]; dsimp [Adm] at *; omega)
    (fun k _ => hΔ k)
  unfold leftTreeNorm
  rw [htet,Engine.tet_reverse,T.θg_engine A hA h4 hδA hδ ht.1 (fun k _ => hΔ k),
    T.θg_engine A hA h4 hδA hδ ht.2 (fun k _ => hΔ k),Δ_eq_loop' A hA h4 hδA]
  have hg : (Engine.adm b c e && Engine.adm z x e && Engine.adm b x y && Engine.adm c z y) = true := by
    simp only [Bool.and_eq_true,Engine.adm_iff]
    dsimp [Adm] at *
    omega
  rw [Engine.recouple,if_pos hg,engine_theta_swap12 A b x y,engine_theta_cyc A y c z]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring

theorem recouple_reverse_engine (D : Dagger T) (hδ : T.δ ≠ 0) (A : K) (hA : A ≠ 0)
    (h4 : A^(2:ℤ)-A^(-2:ℤ) ≠ 0) (hδA : T.δ = -(A^(2:ℤ)+A^(-2:ℤ)))
    (hΔ : ∀ k, JW.Δ T.δ k ≠ 0) (x b c z e : ℕ) (hs : Adm b c e ∧ Adm x e z) :
    T.treeRight hδ x b c z e = ∑ y ∈ Finset.range (x+b+1),
      Engine.recouple A b c e z x y • T.treeLeft x b c z y := by
  rw [T.recouple_reverse D hδ x b c z e hΔ hs.1.2.2.2
    (fun y _ => T.leftTree_regular hδ A hA h4 hδA hΔ x b c z y)]
  apply Finset.sum_congr rfl
  intro y hy
  by_cases ht : Adm x b y ∧ Adm y c z
  · rw [T.reverseCoefficient_eq_engine hδ A hA h4 hδA hΔ x b c z e y hs ht]
  · rw [T.treeLeft_zero ht,smul_zero,smul_zero]

end JonesRec.TLC.TLCat
#print axioms JonesRec.TLC.TLCat.recouple_reverse_engine
