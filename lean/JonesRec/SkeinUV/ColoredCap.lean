import JonesRec.SkeinUV.SerialCorrectness
import JonesRec.Engine.TerminalChannel

/-! Equal-color caps close a complete projected cable, not one strand.
The native map is the dagger of the independently constructed projected cup. -/
namespace JonesRec.TLC.TLCat
universe u
variable {K : Type*} [Field K] (T : TLCat.{u} K)

noncomputable def cableCap (D : Dagger T) (a x : ℕ) : T.Hom (x+a+a) x :=
  D.dag (T.cupRP a x)

theorem cableCap_one (D : Dagger T) (x : ℕ) : T.cableCap D 1 x=T.cap x x := by
  rw [cableCap,T.cupRP_one,D.dag_cup x x le_rfl]

theorem cupRP_zero (a : ℕ) : T.cupRP a 0=T.comp (T.eqH (by omega : a+a=0+a+a)) (T.Vg a a 0) := by
  change T.cupRP a 0=T.comp (T.eqH (by omega : a+a=0+a+a)) (T.VgM (a+a) a a 0)
  rw [T.VgM_of_adm a 0 0 (by omega) (by omega) (by omega) (by omega),
    T.castV_PV (x:=a) (y:=a) _ _ (by omega) (by omega)]
  unfold cupRP Pnew cupE PV
  have hf : T.f 0 0=T.id 0 := JW.f_zero _
  rw [hf,T.comp_id]
  rw [← T.comp_assoc (T.eqH _) (T.ff _ _ _),T.eqH_ff,T.comp_assoc]
  rw [← T.comp_assoc (T.eqH _) (T.ff _ _ _),T.eqH_ff,T.comp_assoc]
  simp only [← T.comp_assoc,T.eqH_comp_eqH]
  simp only [ff,T.f_eq_fsh_zero,Nat.zero_add]

theorem cableCap_zero (D : Dagger T) (a : ℕ) : T.cableCap D a 0=T.comp (T.Vsg a a 0) (T.eqH (by omega : 0+a+a=a+a)) := by
  rw [cableCap,T.cupRP_zero,D.dag_comp,D.dag_eqH,D.dag_VgM]


theorem cableCap_shift (D : Dagger T) (hδ : T.δ≠0) (a x : ℕ) :
    T.cableCap D a x=T.comp ((T.shiftL x hδ).Vsg a a 0)
      (T.eqH (Nat.add_assoc x a a)) := by
  rw [cableCap,← T.shiftL_Vg_zero hδ x a,D.dag_comp,D.dag_eqH]
  exact congrArg (fun v => T.comp v (T.eqH (Nat.add_assoc x a a)))
    ((D.shiftL x hδ).dag_VgM (a+a) a a 0)

theorem cableCap_treeRight_ne (D : Dagger T) (hδ : T.δ≠0) (a x y e : ℕ)
    (he : e≤a+a) (hne : e≠0) (hΔ : ∀ k, JW.Δ T.δ k≠0) :
    T.comp (T.cableCap D a x) (T.treeRight hδ x a a y e)=0 := by
  rw [T.cableCap_shift D hδ,treeRight]
  simp only [T.comp_assoc]
  rw [← T.comp_assoc (T.eqH _) (T.eqH _),T.eqH_comp_eqH,T.eqH_self,T.id_comp]
  rw [← T.comp_assoc]
  change T.comp ((T.shiftL x hδ).comp ((T.shiftL x hδ).Vsg a a 0)
    ((T.shiftL x hδ).Vg a a e)) (T.Vg x e y)=0
  rw [(T.shiftL x hδ).Vsg_Vg_ne hδ he (by omega) (fun k _ => hΔ k) hne]
  change T.comp (0 : T.Hom (x+e) x) (T.Vg x e y)=0
  rw [T.zero_comp]

theorem cableCap_treeRight_zero (D : Dagger T) (hδ : T.δ≠0)
    (A : K) (hA : A≠0) (h4 : A^(2:ℤ)-A^(-2:ℤ)≠0) (hδA : HδB T A)
    (hΔ : ∀ k, JW.Δ T.δ k≠0) (a x y : ℕ) :
    T.comp (T.cableCap D a x) (T.treeRight hδ x a a y 0)=
      Engine.loop A a • T.comp (T.eqH (Nat.add_zero x)) (T.Vg x 0 y) := by
  rw [T.cableCap_shift D hδ,treeRight]
  simp only [T.comp_assoc]
  rw [← T.comp_assoc (T.eqH _) (T.eqH _),T.eqH_comp_eqH,T.eqH_self,T.id_comp]
  rw [← T.comp_assoc]
  have hb := (T.shiftL x hδ).bubbleM hδ (x:=a) (y:=a) (z:=0) (fun k _ => hΔ k)
  have hs : (T.shiftL x hδ).θg a a 0=Engine.loop A a := by
    rw [(T.shiftL x hδ).θg_engine A hA h4 hδA hδ
      (by dsimp [Adm]; omega) (fun k _ => hΔ k)]
    exact Engine.theta_terminal A a (qfact_ne_zero_of A
      (qint_ne_zero_of_Δ A hA h4 hδA (L:=a+1) (fun k _ => hΔ k)) a (by omega))
  change T.comp ((T.shiftL x hδ).comp ((T.shiftL x hδ).Vsg a a 0)
    ((T.shiftL x hδ).Vg a a 0)) (T.Vg x 0 y)=_
  rw [hb,hs]
  simp only [JW.Δ_zero,div_one,T.comp_smul_left]
  have hf : ((T.shiftL x hδ).f 0 0 : T.Hom (x+0) (x+0))=T.id (x+0) := JW.f_zero _
  rw [hf]
  change T.comp (Engine.loop A a • T.id x) (T.Vg x 0 y)=
    Engine.loop A a • T.comp (T.eqH (Nat.add_zero x)) (T.Vg x 0 y)
  rw [T.comp_smul_left,T.id_comp,T.eqH_self,T.id_comp]

theorem cableCap_serial (D : Dagger T) (hδ : T.δ≠0)
    (A : K) (hA : A≠0) (h4 : A^(2:ℤ)-A^(-2:ℤ)≠0) (hδA : HδB T A)
    (hΔ : ∀ k, JW.Δ T.δ k≠0) (a x i : ℕ)
    (hi : Adm x a i ∧ Adm i a x) :
    T.comp (T.cableCap D a x) (T.treeLeft x a a x i)=
      (Engine.recouple A x a i a x 0*Engine.loop A a) • T.f x x := by
  rw [T.recouple_forward_engine D hδ A hA h4 hδA hΔ x a a x i hi]
  change (T.compL (T.cableCap D a x)) _=_
  rw [map_sum]
  simp only [map_smul]
  rw [Finset.sum_eq_single 0]
  · change Engine.recouple A x a i a x 0 • T.comp (T.cableCap D a x)
      (T.treeRight hδ x a a x 0)=_
    rw [T.cableCap_treeRight_zero D hδ A hA h4 hδA hΔ,
      T.Vg_self_zero x (fun k _ => hΔ k),T.eqH_self,T.id_comp,smul_smul]
  · intro e he hne
    change Engine.recouple A x a i a x e • T.comp (T.cableCap D a x)
      (T.treeRight hδ x a a x e)=0
    rw [T.cableCap_treeRight_ne D hδ a x x e (by have := Finset.mem_range.mp he; omega) hne hΔ,smul_zero]
  · simp

theorem cableCap_serial_rejected (D : Dagger T) (hδ : T.δ≠0)
    (A : K) (hA : A≠0) (h4 : A^(2:ℤ)-A^(-2:ℤ)≠0) (hδA : HδB T A)
    (hΔ : ∀ k, JW.Δ T.δ k≠0) (a x y i : ℕ)
    (hi : Adm x a i ∧ Adm i a y) (hne : y≠x) :
    T.comp (T.cableCap D a x) (T.treeLeft x a a y i)=0 := by
  rw [T.recouple_forward_engine D hδ A hA h4 hδA hΔ x a a y i hi]
  change (T.compL (T.cableCap D a x)) _=_
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro e he
  rw [map_smul]
  change Engine.recouple A x a i a y e • T.comp (T.cableCap D a x)
    (T.treeRight hδ x a a y e)=0
  by_cases hz : e=0
  · subst e
    rw [T.cableCap_treeRight_zero D hδ A hA h4 hδA hΔ]
    have hv : T.Vg x 0 y=0 := T.Vg_eq_zero (by dsimp [Adm]; omega)
    rw [hv,T.comp_zero,smul_zero,smul_zero]
  · rw [T.cableCap_treeRight_ne D hδ a x y e (by have := Finset.mem_range.mp he; omega) hz hΔ,smul_zero]

/-- The head-cap coefficient is Delta(a), for every cable color a. -/
theorem cableCap_head (D : Dagger T) (hδ : T.δ≠0)
    (A : K) (hA : A≠0) (h4 : A^(2:ℤ)-A^(-2:ℤ)≠0) (hδA : HδB T A)
    (hΔ : ∀ k, JW.Δ T.δ k≠0) (a : ℕ) :
    T.comp (T.cableCap D a 0)
      (T.comp (T.eqH (by omega : a+a=0+a+a)) (T.Vg a a 0))=Engine.loop A a • T.id 0 := by
  rw [T.cableCap_zero D,T.comp_assoc,← T.comp_assoc (T.eqH _) (T.eqH _),
    T.eqH_comp_eqH,T.eqH_self,T.id_comp,T.bubbleM hδ (fun k _ => hΔ k),
    T.θg_engine A hA h4 hδA hδ (by dsimp [Adm]; omega) (fun k _ => hΔ k)]
  rw [Engine.theta_terminal A a (qfact_ne_zero_of A
    (qint_ne_zero_of_Δ A hA h4 hδA (L:=a+1) (fun k _ => hΔ k)) a (by omega))]
  simp only [JW.Δ_zero,div_one]
  exact congrArg (fun f : T.End 0 => Engine.loop A a • f) (JW.f_zero _)

theorem cableCap_head_rejected (D : Dagger T) (hδ : T.δ≠0)
    (hΔ : ∀ k, JW.Δ T.δ k≠0) (a z : ℕ) (hz : z≠0) :
    T.comp (T.cableCap D a 0)
      (T.comp (T.eqH (by omega : a+a=0+a+a)) (T.Vg a a z))=0 := by
  rw [T.cableCap_zero D,T.comp_assoc,← T.comp_assoc (T.eqH _) (T.eqH _),
    T.eqH_comp_eqH,T.eqH_self,T.id_comp]
  by_cases h : z≤a+a
  · exact T.Vsg_Vg_ne hδ h (by omega) (fun k _ => hΔ k) hz
  · rw [T.Vg_eq_zero (by dsimp [Adm]; omega),T.comp_zero]


/-- The projected cable closure slides past every generated prefix. -/
theorem prefix_cableCap (D : Dagger T) (a : ℕ) {x N : ℕ} {P : T.Hom x N}
    (hP : P ∈ T.Gen x N) :
    T.comp (T.cableCap D a N) (T.wrn a (T.wrn a P))=
      T.comp P (T.cableCap D a x) := by
  have h := congrArg D.dag (T.cupRP_exch a (T.dagger_gen D hP))
  simpa only [D.dag_comp,D.dag_wrn,D.dag_dag,cableCap] using h.symm

/-- Returning rows in arbitrary prefix and suffix contexts. -/
theorem cableCap_context (D : Dagger T) (hδ : T.δ≠0)
    (A : K) (hA : A≠0) (h4 : A^(2:ℤ)-A^(-2:ℤ)≠0) (hδA : HδB T A)
    (hΔ : ∀ k, JW.Δ T.δ k≠0) (t : BinaryFusionTree) (es : List (ℕ × ℕ)) (a i : ℕ)
    (hi : Adm t.colour a i ∧ Adm i a t.colour) :
    T.comp (JonesRec.SkeinUV.Serial.Spine.liftMap T (T.cableCap D a t.width) es)
      ((JonesRec.SkeinUV.Serial.Spine.ofEdges t.colour (t.width+a+a) es).context T
        (T.comp (T.wrn a (T.wrn a (t.eval T hδ))) (T.treeLeft t.colour a a t.colour i)))=
      (Engine.recouple A t.colour a i a t.colour 0*Engine.loop A a) •
        (JonesRec.SkeinUV.Serial.Spine.ofEdges t.colour t.width es).context T (t.eval T hδ) := by
  rw [JonesRec.SkeinUV.Serial.Spine.context_naturality,← T.comp_assoc,
    T.prefix_cableCap D a (t.eval_gen T hδ),T.comp_assoc,
    T.cableCap_serial D hδ A hA h4 hδA hΔ a t.colour i hi,T.comp_smul_right,
    T.binaryTree_projected hδ t hΔ,map_smul]

/-- Nonreturning rows vanish in arbitrary prefix and suffix contexts. -/
theorem cableCap_context_rejected (D : Dagger T) (hδ : T.δ≠0)
    (A : K) (hA : A≠0) (h4 : A^(2:ℤ)-A^(-2:ℤ)≠0) (hδA : HδB T A)
    (hΔ : ∀ k, JW.Δ T.δ k≠0) (t : BinaryFusionTree) (es : List (ℕ × ℕ)) (a i y : ℕ)
    (hi : Adm t.colour a i ∧ Adm i a y) (hy : y≠t.colour) :
    T.comp (JonesRec.SkeinUV.Serial.Spine.liftMap T (T.cableCap D a t.width) es)
      ((JonesRec.SkeinUV.Serial.Spine.ofEdges y (t.width+a+a) es).context T
        (T.comp (T.wrn a (T.wrn a (t.eval T hδ))) (T.treeLeft t.colour a a y i)))=0 := by
  rw [JonesRec.SkeinUV.Serial.Spine.context_naturality,← T.comp_assoc,
    T.prefix_cableCap D a (t.eval_gen T hδ),T.comp_assoc,
    T.cableCap_serial_rejected D hδ A hA h4 hδA hΔ a t.colour y i hi hy,T.comp_zero,map_zero]

end JonesRec.TLC.TLCat
#print axioms JonesRec.TLC.TLCat.cableCap_serial
#print axioms JonesRec.TLC.TLCat.cableCap_serial_rejected

#print axioms JonesRec.TLC.TLCat.cableCap_context

#print axioms JonesRec.TLC.TLCat.cableCap_head
#print axioms JonesRec.TLC.TLCat.cableCap_head_rejected
