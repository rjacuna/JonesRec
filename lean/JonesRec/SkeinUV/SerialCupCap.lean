import JonesRec.SkeinUV.SerialCrossing
import JonesRec.TL.Plat.Comb

/-! Native fundamental cups and caps in the mixed-colour serial basis. -/
namespace JonesRec.TLC.TLCat
universe u
variable {K : Type*} [Field K] (T : TLCat.{u} K)

theorem cupRP_one (x : ℕ) : T.cupRP 1 x = T.cup x x := by
  unfold cupRP Pnew cupE
  simp only [fsh,JW.f_one,one_mul]
  change T.comp (T.id _) (T.comp (T.eqH _) (T.comp (T.cup x x) (T.id x))) = _
  rw [T.eqH_self,T.id_comp,T.id_comp,T.comp_id]

theorem cup_treeRight (hδ : T.δ ≠ 0) (x : ℕ) (hΔ : ∀ k, JW.Δ T.δ k ≠ 0) :
    T.treeRight hδ x 1 1 x 0 = T.comp (T.cup x x) (T.f x x) := by
  change T.vE hδ x 1 x 0 = _
  rw [T.vE_zero_eq hδ x 1 (fun k _ => hΔ k),T.cupRP_one]

/-- Exactly the recouple(1,1,0,x,x,i) amplitudes emitted by serial_step. -/
theorem cup_serial_local (D : Dagger T) (hδ : T.δ ≠ 0) (A : K) (hA : A ≠ 0)
    (h4 : A^(2:ℤ)-A^(-2:ℤ) ≠ 0) (hδA : HδB T A)
    (hΔ : ∀ k, JW.Δ T.δ k ≠ 0) (x : ℕ) :
    T.comp (T.cup x x) (T.f x x) = ∑ i ∈ Finset.range (x+1+1),
      Engine.recouple A 1 1 0 x x i • T.treeLeft x 1 1 x i := by
  rw [← T.cup_treeRight hδ x hΔ]
  exact T.recouple_reverse_engine D hδ A hA h4 hδA hΔ x 1 1 x 0
    ⟨by dsimp [Adm]; omega,by dsimp [Adm]; omega⟩

theorem shifted_cup_one (hδ : T.δ ≠ 0) (x : ℕ) :
    T.comp (T.eqH (Nat.add_assoc x 1 1).symm) ((T.shiftL x hδ).Vg 1 1 0) = T.cup x x := by
  rw [T.shiftL_Vg_zero hδ x 1,T.cupRP_one]

theorem cap_treeRight_zero (_D : Dagger T) (hδ : T.δ ≠ 0) (x y : ℕ) :
    T.comp (T.cap x x) (T.treeRight hδ x 1 1 y 0) =
      T.δ • T.comp (T.eqH (Nat.add_zero x)) (T.Vg x 0 y) := by
  unfold treeRight
  rw [← T.comp_assoc (T.eqH _) ((T.shiftL x hδ).Vg 1 1 0)]
  erw [T.shifted_cup_one hδ x]
  rw [← T.comp_assoc,T.loop x x le_rfl,T.comp_smul_left]
  rfl

theorem cap_treeRight_ne (D : Dagger T) (hδ : T.δ ≠ 0) (x y e : ℕ)
    (he : e ≤ 1+1) (hne : e ≠ 0) (hΔ : ∀ k, JW.Δ T.δ k ≠ 0) :
    T.comp (T.cap x x) (T.treeRight hδ x 1 1 y e) = 0 := by
  have hc := congrArg D.dag (T.shifted_cup_one hδ x)
  erw [D.dag_comp,D.dag_eqH,D.dag_cup x x le_rfl] at hc
  have hd : D.dag ((T.shiftL x hδ).Vg 1 1 0) = (T.shiftL x hδ).Vsg 1 1 0 :=
    (D.shiftL x hδ).dag_VgM _ _ _ _
  erw [hd] at hc
  rw [← hc,treeRight]
  simp only [T.comp_assoc]
  rw [← T.comp_assoc (T.eqH _) (T.eqH _),T.eqH_comp_eqH,T.eqH_self,T.id_comp]
  have hz := (T.shiftL x hδ).Vsg_Vg_ne hδ he (by omega : 0 ≤ 1+1)
    (fun k _ => hΔ k) hne
  rw [← T.comp_assoc]
  change T.comp ((T.shiftL x hδ).comp ((T.shiftL x hδ).Vsg 1 1 0)
    ((T.shiftL x hδ).Vg 1 1 e)) (T.Vg x e y) = 0
  erw [hz,T.zero_comp]

/-- The cap's returning-channel coefficient is recouple(x,1,i,1,x,0) times delta(1). -/
theorem cap_serial_local (D : Dagger T) (hδ : T.δ ≠ 0) (A : K) (hA : A ≠ 0)
    (h4 : A^(2:ℤ)-A^(-2:ℤ) ≠ 0) (hδA : HδB T A)
    (hΔ : ∀ k, JW.Δ T.δ k ≠ 0) (x i : ℕ) (hi : Adm x 1 i ∧ Adm i 1 x) :
    T.comp (T.cap x x) (T.treeLeft x 1 1 x i) =
      (Engine.recouple A x 1 i 1 x 0 * T.δ) • T.f x x := by
  rw [T.recouple_forward_engine D hδ A hA h4 hδA hΔ x 1 1 x i hi]
  change (T.compL (T.cap x x)) _ = _
  rw [map_sum]
  simp only [map_smul]
  rw [Finset.sum_eq_single 0]
  · change Engine.recouple A x 1 i 1 x 0 • T.comp (T.cap x x) (T.treeRight hδ x 1 1 x 0) = _
    rw [T.cap_treeRight_zero D hδ x x,T.Vg_self_zero x (fun k _ => hΔ k),T.eqH_self,T.id_comp,smul_smul]
  · intro e he hne
    change Engine.recouple A x 1 i 1 x e • T.comp (T.cap x x) (T.treeRight hδ x 1 1 x e) = 0
    rw [T.cap_treeRight_ne D hδ x x e (by have := Finset.mem_range.mp he; omega) hne hΔ,smul_zero]
  · simp

theorem cap_serial_nonreturning (D : Dagger T) (hδ : T.δ ≠ 0) (A : K) (hA : A ≠ 0)
    (h4 : A^(2:ℤ)-A^(-2:ℤ) ≠ 0) (hδA : HδB T A)
    (hΔ : ∀ k, JW.Δ T.δ k ≠ 0) (x y i : ℕ) (hi : Adm x 1 i ∧ Adm i 1 y) (hxy : y ≠ x) :
    T.comp (T.cap x x) (T.treeLeft x 1 1 y i) = 0 := by
  rw [T.recouple_forward_engine D hδ A hA h4 hδA hΔ x 1 1 y i hi]
  change (T.compL (T.cap x x)) _ = _
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro e he
  rw [map_smul]
  change Engine.recouple A x 1 i 1 y e • T.comp (T.cap x x) (T.treeRight hδ x 1 1 y e) = 0
  by_cases hz : e=0
  · subst e
    rw [T.cap_treeRight_zero D hδ x y]
    have hv : T.Vg x 0 y = 0 := T.Vg_eq_zero (by dsimp [Adm]; omega)
    rw [hv,T.comp_zero,smul_zero,smul_zero]
  · rw [T.cap_treeRight_ne D hδ x y e (by have := Finset.mem_range.mp he; omega) hz hΔ,smul_zero]

end JonesRec.TLC.TLCat
#print axioms JonesRec.TLC.TLCat.cup_serial_local
#print axioms JonesRec.TLC.TLCat.cap_serial_local
#print axioms JonesRec.TLC.TLCat.cap_serial_nonreturning
