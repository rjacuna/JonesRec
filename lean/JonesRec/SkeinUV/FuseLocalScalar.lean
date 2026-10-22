import JonesRec.SkeinUV.FuseLocal
import JonesRec.SkeinUV.IntegerRecoupling
import JonesRec.TL.TetMain

/-! Match the six integer-colour arguments in fuse_local to the actual TL
recoupling coefficient, using the existing general tetrahedral-net theorem.
-/
namespace JonesRec.SkeinUV.FuseLocal
open JonesRec.TLC
universe u
variable {K : Type*} [Field K]

/-- No equal-external-colour restriction: this is exactly
`recouple(u,prev,old,following,terminal,e)` in the production stage. -/
theorem nativeCoefficient_eq_engine (T : TLCat.{u} K) (hδ : T.δ ≠ 0)
    (A : K) (hA : A ≠ 0) (h4 : A^(2:ℤ)-A^(-2:ℤ) ≠ 0)
    (hδA : T.δ = -(A^(2:ℤ)+A^(-2:ℤ)))
    (hΔ : ∀ k, JW.Δ T.δ k ≠ 0) (x b y c z e : ℕ)
    (hxy : TLCat.Adm x b y) (hyz : TLCat.Adm c z y)
    (hxe : TLCat.Adm x z e) (hbc : TLCat.Adm b c e) :
    nativeCoefficient T hδ x b y c z e = Engine.recouple A x b y c z e := by
  classical
  have hxez : TLCat.Adm x e z := by dsimp [TLCat.Adm] at *; omega
  have ht := T.tetNet_eq A hA h4 hδA hδ y x z e c b
    (by rw [Engine.adm_iff]; dsimp [TLCat.Adm] at *; omega)
    (by rw [Engine.adm_iff]; exact hxez)
    (by rw [Engine.adm_iff]; dsimp [TLCat.Adm] at *; omega)
    (by rw [Engine.adm_iff]; dsimp [TLCat.Adm] at *; omega)
    (fun k _ => hΔ k)
  have htleft := (T.shiftL x hδ).θg_engine A hA h4 hδA hδ hbc (fun k _ => hΔ k)
  have htright := T.θg_engine A hA h4 hδA hδ hxez (fun k _ => hΔ k)
  have hs : Engine.theta A x e z = Engine.theta A x z e :=
    (engine_theta_cyc A x e z).trans ((engine_theta_swap12 A e z x).trans
      (engine_theta_cyc A x z e).symm)
  have b1 : Engine.adm x b y = true := by rw [Engine.adm_iff]; exact hxy
  have b2 : Engine.adm c z y = true := by rw [Engine.adm_iff]; exact hyz
  have b3 : Engine.adm x z e = true := by rw [Engine.adm_iff]; exact hxe
  have b4 : Engine.adm b c e = true := by rw [Engine.adm_iff]; exact hbc
  simp only [nativeCoefficient, TLCat.rightTreeNorm]
  rw [ht, htleft, htright, Engine.tet_rot, hs, Δ_eq_loop' A hA h4 hδA]
  simp only [Engine.recouple, b1, b2, b3, b4, Bool.true_and, ite_true,
    div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

/-- The literal integer form of generic.recouple has the same coefficient. -/
theorem runtimeCoefficient_eq_native (T : TLCat.{u} K) (hδ : T.δ ≠ 0)
    (A : K) (hA : A ≠ 0) (h4 : A^(2:ℤ)-A^(-2:ℤ) ≠ 0)
    (hδA : T.δ = -(A^(2:ℤ)+A^(-2:ℤ)))
    (hΔ : ∀ k, JW.Δ T.δ k ≠ 0) (x b y c z e : ℕ)
    (hxy : TLCat.Adm x b y) (hyz : TLCat.Adm c z y)
    (hxe : TLCat.Adm x z e) (hbc : TLCat.Adm b c e) :
    IntegerRecoupling.runtimeRecouple A x b y c z e = nativeCoefficient T hδ x b y c z e := by
  classical
  rw [IntegerRecoupling.runtimeRecouple_eq]
  exact (nativeCoefficient_eq_engine T hδ A hA h4 hδA hΔ x b y c z e hxy hyz hxe hbc).symm

/-- Invalid target channels vanish on both sides. This discharges the runtime
intersect/zero-coefficient filtering, not just the admissible-channel formula. -/
theorem nativeCoefficient_eq_runtime_all (T : TLCat.{u} K) (D : T.Dagger) (hδ : T.δ ≠ 0)
    (A : K) (hA : A ≠ 0) (h4 : A^(2:ℤ)-A^(-2:ℤ) ≠ 0)
    (hδA : T.δ = -(A^(2:ℤ)+A^(-2:ℤ)))
    (hΔ : ∀ k, JW.Δ T.δ k ≠ 0) (x b y c z e : ℕ)
    (hxy : TLCat.Adm x b y) (hyz : TLCat.Adm c z y) :
    nativeCoefficient T hδ x b y c z e = IntegerRecoupling.runtimeRecouple A x b y c z e := by
  classical
  by_cases ht : TLCat.Adm b c e ∧ TLCat.Adm x z e
  · exact (runtimeCoefficient_eq_native T hδ A hA h4 hδA hΔ x b y c z e hxy hyz ht.2 ht.1).symm
  · rw [nativeCoefficient_zero T D hδ x b y c z e ht, IntegerRecoupling.runtimeRecouple_eq]
    have hg : ¬ (Engine.adm x b y && Engine.adm c z y &&
        Engine.adm x z e && Engine.adm b c e) = true := by
      simp only [Bool.and_eq_true, Engine.adm_iff]
      tauto
    simp only [Engine.recouple, if_neg hg]

/-- The filtered integer runtime stage and full native recoupling stage have
identical sparse output coefficients in the production tuple coordinates. -/
theorem runtime_stage_eq_native (T : TLCat.{u} K) (D : T.Dagger) (hδ : T.δ ≠ 0)
    (A : K) (hA : A ≠ 0) (h4 : A^(2:ℤ)-A^(-2:ℤ) ≠ 0)
    (hδA : T.δ = -(A^(2:ℤ)+A^(-2:ℤ))) (hΔ : ∀ k, JW.Δ T.δ k ≠ 0)
    (fallback : ℕ) (block : List ℕ) (outside : Key ℕ) (stage : ℕ) (inner : List ℕ)
    (hxy : TLCat.Adm (parameters fallback block outside stage inner).u
      (parameters fallback block outside stage inner).previous (parameters fallback block outside stage inner).old)
    (hyz : TLCat.Adm (parameters fallback block outside stage inner).following
      (parameters fallback block outside stage inner).terminal (parameters fallback block outside stage inner).old) :
    stageKernel fallback block outside integerCandidates (IntegerRecoupling.runtimeRecouple A) stage inner =
    stageKernel fallback block outside (fun b c _ _ => List.range (b+c+1)) (nativeCoefficient T hδ) stage inner := by
  unfold stageKernel
  dsimp only
  rw [← native_candidates_filter T D hδ]
  congr 1
  apply List.map_congr_left
  intro e _
  congr 1
  exact (nativeCoefficient_eq_runtime_all T D hδ A hA h4 hδA hΔ _ _ _ _ _ e hxy hyz).symm

theorem native_target_regular (T : TLCat.{u} K) (hδ : T.δ ≠ 0)
    (A : K) (hA : A ≠ 0) (h4 : A^(2:ℤ)-A^(-2:ℤ) ≠ 0)
    (hδA : T.δ = -(A^(2:ℤ)+A^(-2:ℤ))) (hΔ : ∀ k, JW.Δ T.δ k ≠ 0)
    (x b c z e : ℕ) :
    T.treeRight hδ x b c z e = 0 ∨ T.rightTreeNorm hδ x b c z e ≠ 0 := by
  by_cases ht : TLCat.Adm b c e ∧ TLCat.Adm x z e
  · right
    have hxez : TLCat.Adm x e z := by dsimp [TLCat.Adm] at *; omega
    have hq := qint_ne_zero_of_Δ A hA h4 hδA (L := x+b+c+z+e+1) (fun k _ => hΔ k)
    have hn1 := engine_theta_ne_zero A hq ht.1 (by omega)
    have hn2 := engine_theta_ne_zero A hq hxez (by omega)
    have hd : Engine.loop A e ≠ 0 := by
      rw [← Δ_eq_loop' A hA h4 hδA]
      exact hΔ e
    unfold TLCat.rightTreeNorm
    rw [(T.shiftL x hδ).θg_engine A hA h4 hδA hδ ht.1 (fun k _ => hΔ k),
      T.θg_engine A hA h4 hδA hδ hxez (fun k _ => hΔ k), Δ_eq_loop' A hA h4 hδA]
    exact mul_ne_zero (div_ne_zero hn1 hd) hn2
  · exact Or.inl (treeRight_zero T hδ x b c z e ht)

/-- An accepted integer runtime stage is the native TL local move. Regularity
of its target family is derived from genericity, not assumed as a move axiom. -/
theorem runtime_stage_sound {M : Type*} [AddCommGroup M] [Module K M]
    (T : TLCat.{u} K) (D : T.Dagger) (hδ : T.δ ≠ 0)
    (A : K) (hA : A ≠ 0) (h4 : A^(2:ℤ)-A^(-2:ℤ) ≠ 0)
    (hδA : T.δ = -(A^(2:ℤ)+A^(-2:ℤ))) (hΔ : ∀ k, JW.Δ T.δ k ≠ 0)
    (fallback : ℕ) (block : List ℕ) (outside : Key ℕ) (stage : ℕ) (inner : List ℕ)
    (hstage : stage < inner.length) :
    let p := parameters fallback block outside stage inner
    ∀ (context : T.Hom p.terminal (p.u+p.previous+p.following) →ₗ[K] M),
    TLCat.Adm p.u p.previous p.old → TLCat.Adm p.following p.terminal p.old →
    Frontier.denote (fun result => context (T.treeRight hδ p.u p.previous p.following
      p.terminal (result.getD stage fallback)))
      (stageKernel fallback block outside integerCandidates (IntegerRecoupling.runtimeRecouple A) stage inner) =
      context (T.treeLeft p.u p.previous p.following p.terminal p.old) := by
  dsimp only
  intro context hxy hyz
  rw [runtime_stage_eq_native T D hδ A hA h4 hδA hΔ fallback block outside stage inner hxy hyz]
  apply native_stage_sound T D hδ fallback block outside stage inner hstage context
    (fun k _ => hΔ k)
  · exact hxy.2.2.2
  · intro e _
    exact native_target_regular T hδ A hA h4 hδA hΔ _ _ _ _ e

end JonesRec.SkeinUV.FuseLocal
#print axioms JonesRec.SkeinUV.FuseLocal.nativeCoefficient_eq_engine
#print axioms JonesRec.SkeinUV.FuseLocal.runtimeCoefficient_eq_native

#print axioms JonesRec.SkeinUV.FuseLocal.nativeCoefficient_eq_runtime_all
#print axioms JonesRec.SkeinUV.FuseLocal.runtime_stage_eq_native

#print axioms JonesRec.SkeinUV.FuseLocal.runtime_stage_sound
