import JonesRec.SkeinUV.SerialSparse

/-! First-position serial events: unit cup coefficient, cap selection, and twist. -/
namespace JonesRec.TLC.TLCat
universe u
variable {K : Type*} [Field K] (T : TLCat.{u} K)

theorem fundamental_vertex : T.Vg 1 1 0 = T.cup 0 0 := by
  change T.VgM 2 1 1 0 = _
  rw [T.VgM_of_adm 1 0 0 (by omega) (by omega) (by omega) (by omega)]
  rw [T.castV_PV (x := 1) (y := 1) _ _ (by omega) (by omega)]
  simp only [T.eqH_self,T.id_comp,PV,cupsG]
  change T.comp (T.ff 2 1 1) (T.comp (T.comp (T.cup 0 0) (T.id 0)) (T.f 0 0)) = _
  simp only [ff,f,fsh,JW.f_one,JW.f_zero,one_mul]
  change T.comp (T.id 2) (T.comp (T.comp (T.cup 0 0) (T.id 0)) (T.id 0)) = T.cup 0 0
  rw [T.id_comp,T.comp_id,T.comp_id]

theorem zero_left_vertex (c : ℕ) (hΔ : ∀ k < c, JW.Δ T.δ k ≠ 0) :
    T.comp (T.eqH (Nat.zero_add c)) (T.Vg 0 c c) = T.f c c := by
  have h : ∀ M (he : c=M), T.comp (T.eqH he.symm) (T.VgM M 0 c c) = T.f c c := by
    intro M he
    subst M
    rw [T.eqH_self,T.id_comp,T.VgM_of_adm 0 c 0 (by omega) (by omega) (by omega) (by omega)]
    exact T.castV_zero c 0 _ _ hΔ
  exact h (0+c) (Nat.zero_add c).symm

/-- The first-position insertion uses the unchanged remaining vertex and
unit weight on the new zero channel. -/
theorem first_cup (c : ℕ) (hΔ : ∀ k < c, JW.Δ T.δ k ≠ 0) :
    T.treeLeft 1 1 c c 0 = T.comp (T.wrn c (T.cup 0 0))
      (T.comp (T.eqH (Nat.zero_add c).symm) (T.f c c)) := by
  rw [treeLeft,T.fundamental_vertex]
  congr 1
  rw [← T.zero_left_vertex c hΔ,← T.comp_assoc,T.eqH_comp_eqH,T.eqH_self,T.id_comp]

theorem cap_fundamental_zero : T.comp (T.cap 0 0) (T.Vg 1 1 0) = T.δ • T.id 0 := by
  rw [T.fundamental_vertex,T.loop 0 0 le_rfl]

theorem cap_fundamental_ne (D : Dagger T) (hδ : T.δ ≠ 0)
    (hΔ : ∀ k, JW.Δ T.δ k ≠ 0) (z : ℕ) (hz : z ≠ 0) :
    T.comp (T.cap 0 0) (T.Vg 1 1 z) = 0 := by
  by_cases hle : z ≤ 1+1
  · have h := congrArg D.dag T.fundamental_vertex
    rw [D.dag_VgM,D.dag_cup 0 0 le_rfl] at h
    rw [← h]
    exact T.Vsg_Vg_ne hδ hle (by omega) (fun k _ => hΔ k) hz
  · have ha : ¬ Adm 1 1 z := by dsimp [Adm]; omega
    rw [T.Vg_eq_zero ha,T.comp_zero]

theorem first_crossing (_hδ : T.δ ≠ 0) (A : K) (hA : A ≠ 0) (hδA : HδB T A)
    (a b z : ℕ) (sign : Bool) (hΔ : ∀ k, JW.Δ T.δ k ≠ 0) :
    T.comp (T.Xab (if sign then A else A⁻¹) (a+b) 0 a b) (T.Vg a b z) =
      Engine.twist A a b z sign • T.comp (T.eqH (by omega : b+a=a+b)) (T.Vg b a z) := by
  have ht : Engine.twist (if sign then A else A⁻¹) a b z true = Engine.twist A a b z sign := by
    cases sign <;> simp [Engine.twist_inv]
  have hB : (if sign then A else A⁻¹) ≠ 0 := by
    cases sign
    · exact inv_ne_zero hA
    · exact hA
  have hd : HδB T (if sign then A else A⁻¹) := by
    cases sign
    · exact HδB.inv T hδA
    · exact hδA
  change T.comp (T.Xab (if sign then A else A⁻¹) (a+b) 0 a b) (T.VgM (a+b) a b z) = _
  rw [T.twist_VgM' hB hd (a+b) a b z rfl (fun k _ => hΔ k),ht,T.VgM_cast]

end JonesRec.TLC.TLCat
#print axioms JonesRec.TLC.TLCat.first_crossing
#print axioms JonesRec.TLC.TLCat.cap_fundamental_ne
#print axioms JonesRec.TLC.TLCat.first_cup
