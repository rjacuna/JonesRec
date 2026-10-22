import JonesRec.SkeinUV.SerialRecoupling
import JonesRec.TL.HalfTwist

/-! Mixed-colour native crossing amplitudes, in the runtime row convention. -/
namespace JonesRec.TLC.TLCat
universe u
variable {K : Type*} [Field K] (T : TLCat.{u} K)

theorem VgM_cast {M N : ℕ} (h : M=N) (a b z : ℕ) :
    T.comp (T.eqH h) (T.VgM M a b z) = T.VgM N a b z := by
  subst N
  rw [T.eqH_self,T.id_comp]

/-- Both cable orders are transported into the original physical width. -/
noncomputable def swappedLeft (x a b y j : ℕ) : T.Hom y (x+a+b) :=
  T.comp (T.eqH (by omega : x+b+a=x+a+b)) (T.treeLeft x b a y j)

noncomputable def swappedRight (hδ : T.δ ≠ 0) (x a b y e : ℕ) : T.Hom y (x+a+b) :=
  T.comp (T.eqH (by omega : x+b+a=x+a+b)) (T.treeRight hδ x b a y e)

theorem crossing_treeRight {B : K} (hB : B ≠ 0) (hδB : HδB T B) (hδ : T.δ ≠ 0)
    (x a b y e : ℕ) (hΔ : ∀ k, JW.Δ T.δ k ≠ 0) :
    T.comp (T.Xab B (x+a+b) x a b) (T.treeRight hδ x a b y e) =
      Engine.twist B a b e true • T.swappedRight hδ x a b y e := by
  have hL := (T.shiftL x hδ).twist_VgM' hB hδB (a+b) a b e rfl (fun k _ => hΔ k)
  rw [T.shiftL_Xab hδ x (a+b) 0 a b (by omega)] at hL
  rw [treeRight,← T.comp_assoc,T.Xab_eqH,T.comp_assoc,
    ← T.comp_assoc (T.Xab B (x+(a+b)) x a b)]
  simp only [Nat.add_zero] at hL
  erw [hL,T.comp_smul_left,T.comp_smul_right]
  congr 1
  unfold swappedRight treeRight
  simp only [T.eqH_comp_eqH_assoc]
  have hv := (T.shiftL x hδ).VgM_cast (by omega : b+a=a+b) b a e
  rw [T.shiftL_eqH' x hδ] at hv
  change T.comp (T.eqH (by omega : x+(b+a)=x+(a+b)))
    ((T.shiftL x hδ).VgM (b+a) b a e) = (T.shiftL x hδ).VgM (a+b) b a e at hv
  rw [← T.comp_assoc]
  have hcast : T.eqH (by omega : x+(b+a)=x+a+b) =
      T.comp (T.eqH (Nat.add_assoc x a b).symm) (T.eqH (by omega : x+(b+a)=x+(a+b))) := by
    rw [T.eqH_comp_eqH]
  rw [hcast]
  simp only [T.comp_assoc]
  erw [← hv]
  rw [T.comp_assoc]

theorem recouple_forward_engine (D : Dagger T) (hδ : T.δ ≠ 0) (A : K) (hA : A ≠ 0)
    (h4 : A^(2:ℤ)-A^(-2:ℤ) ≠ 0) (hδA : HδB T A)
    (hΔ : ∀ k, JW.Δ T.δ k ≠ 0) (x a b y i : ℕ) (hs : Adm x a i ∧ Adm i b y) :
    T.treeLeft x a b y i = ∑ e ∈ Finset.range (a+b+1),
      Engine.recouple A x a i b y e • T.treeRight hδ x a b y e := by
  rw [T.recouple_general D hδ x a b y i (fun k _ => hΔ k) hs.1.2.2.2
    (fun e _ => JonesRec.SkeinUV.FuseLocal.native_target_regular T hδ A hA h4 hδA hΔ x a b y e)]
  apply Finset.sum_congr rfl
  intro e he
  by_cases ht : Adm a b e ∧ Adm x y e
  · congr 1
    exact JonesRec.SkeinUV.FuseLocal.nativeCoefficient_eq_engine T hδ A hA h4 hδA hΔ x a i b y e
      hs.1 (by dsimp [Adm] at *; omega) ht.2 ht.1
  · rw [JonesRec.SkeinUV.FuseLocal.treeRight_zero T hδ x a b y e ht,smul_zero,smul_zero]

theorem crossing_treeRight_sign (hδ : T.δ ≠ 0) (A : K) (hA : A ≠ 0) (hδA : HδB T A)
    (x a b y e : ℕ) (sign : Bool) (hΔ : ∀ k, JW.Δ T.δ k ≠ 0) :
    T.comp (T.Xab (if sign then A else A⁻¹) (x+a+b) x a b) (T.treeRight hδ x a b y e) =
      Engine.twist A a b e sign • T.swappedRight hδ x a b y e := by
  cases sign with
  | false => simpa only [Bool.false_eq_true,if_false,Engine.twist_inv] using
      T.crossing_treeRight (inv_ne_zero hA) (HδB.inv T hδA) hδ x a b y e hΔ
  | true => exact T.crossing_treeRight hA hδA hδ x a b y e hΔ

theorem swappedRight_expansion (D : Dagger T) (hδ : T.δ ≠ 0) (A : K) (hA : A ≠ 0)
    (h4 : A^(2:ℤ)-A^(-2:ℤ) ≠ 0) (hδA : HδB T A)
    (hΔ : ∀ k, JW.Δ T.δ k ≠ 0) (x a b y e : ℕ) (hs : Adm a b e ∧ Adm x e y) :
    T.swappedRight hδ x a b y e = ∑ j ∈ Finset.range (x+b+1),
      Engine.recouple A b a e y x j • T.swappedLeft x a b y j := by
  unfold swappedRight
  rw [T.recouple_reverse_engine D hδ A hA h4 hδA hΔ x b a y e
    ⟨by dsimp [Adm] at *; omega,hs.2⟩]
  change (T.compL (T.eqH (by omega : x+b+a=x+a+b))) _ = _
  rw [map_sum]
  simp only [map_smul]
  rfl

end JonesRec.TLC.TLCat

namespace JonesRec.SkeinUV.Serial
variable {K : Type*} [Field K]
noncomputable def exchange (A : K) (x a b y : ℕ) (sign : Bool) (i j : ℕ) : K :=
  ∑ e ∈ Finset.range (a+b+1), Engine.recouple A x a i b y e *
    Engine.twist A a b e sign * Engine.recouple A b a e y x j
end JonesRec.SkeinUV.Serial

namespace JonesRec.TLC.TLCat
universe u
variable {K : Type*} [Field K] (T : TLCat.{u} K)
theorem crossing_treeLeft (D : Dagger T) (hδ : T.δ ≠ 0) (A : K) (hA : A ≠ 0)
    (h4 : A^(2:ℤ)-A^(-2:ℤ) ≠ 0) (hδA : HδB T A)
    (hΔ : ∀ k, JW.Δ T.δ k ≠ 0) (x a b y i : ℕ) (sign : Bool)
    (hs : Adm x a i ∧ Adm i b y) :
    T.comp (T.Xab (if sign then A else A⁻¹) (x+a+b) x a b) (T.treeLeft x a b y i) =
      ∑ j ∈ Finset.range (x+b+1),
        JonesRec.SkeinUV.Serial.exchange A x a b y sign i j • T.swappedLeft x a b y j := by
  rw [T.recouple_forward_engine D hδ A hA h4 hδA hΔ x a b y i hs]
  change (T.compL (T.Xab (if sign then A else A⁻¹) (x+a+b) x a b)) _ = _
  rw [map_sum]
  simp only [map_smul]
  change (∑ e ∈ Finset.range (a+b+1), Engine.recouple A x a i b y e •
    T.comp (T.Xab (if sign then A else A⁻¹) (x+a+b) x a b) (T.treeRight hδ x a b y e)) = _
  simp_rw [T.crossing_treeRight_sign hδ A hA hδA x a b y _ sign hΔ,smul_smul]
  have hterm : ∀ e ∈ Finset.range (a+b+1),
      (Engine.recouple A x a i b y e * Engine.twist A a b e sign) • T.swappedRight hδ x a b y e =
      ∑ j ∈ Finset.range (x+b+1),
        (Engine.recouple A x a i b y e * Engine.twist A a b e sign * Engine.recouple A b a e y x j) •
          T.swappedLeft x a b y j := by
    intro e he
    by_cases ht : Adm a b e ∧ Adm x e y
    · rw [T.swappedRight_expansion D hδ A hA h4 hδA hΔ x a b y e ht]
      simp only [Finset.smul_sum,smul_smul]
    · have hz : Engine.recouple A x a i b y e = 0 := by
        unfold Engine.recouple
        rw [if_neg]
        simp only [Bool.and_eq_true,Engine.adm_iff]
        dsimp [Adm] at ht
        omega
      simp [hz]
  rw [Finset.sum_congr rfl hterm,Finset.sum_comm]
  simp only [JonesRec.SkeinUV.Serial.exchange,Finset.sum_smul]

end JonesRec.TLC.TLCat
#print axioms JonesRec.TLC.TLCat.crossing_treeLeft
