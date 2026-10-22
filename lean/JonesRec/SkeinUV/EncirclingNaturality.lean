import JonesRec.SkeinUV.EncirclingEigen
import JonesRec.TL.CupSlide

namespace JonesRec.TLC.TLCat
universe u
variable {K : Type*} [Field K] (T : TLCat.{u} K)

/-- The opposite-side cup slide follows from the inverse crossing identity. -/
theorem meridian_left_cup (A : K) (hA : A≠0) (hδA : HδB T A) (n i : ℕ) (hi : i≤n) :
    T.comp (T.Xab A (n+3) 0 (n+2) 1) (T.cup (n+1) i) =
      T.comp (T.cup (n+1) (i+1)) (T.Xab A (n+1) 0 n 1) := by
  have h := T.Xab_cup (inv_ne_zero hA) (HδB.inv T hδA) (n+1) 0 1 n i (by omega) hi
  simp only [Nat.zero_add,Nat.add_comm 1 i] at h
  have hl := T.Xab_inv (inv_ne_zero hA) (HδB.inv T hδA) (n+3) 0 1 (n+2) (by omega)
  have hr := T.Xab_inv hA hδA (n+1) 0 n 1 (by omega)
  simp only [inv_inv] at hl hr
  have hh := congrArg (fun x => T.comp (T.Xab A (n+3) 0 (n+2) 1)
    (T.comp x (T.Xab A (n+1) 0 n 1))) h
  have hlc : T.comp (T.Xab A (n+3) 0 (n+2) 1) (T.Xab A⁻¹ (n+3) 0 1 (n+2))=T.id (n+3) := hl
  have hrc : T.comp (T.Xab A⁻¹ (n+1) 0 1 n) (T.Xab A (n+1) 0 n 1)=T.id (n+1) := hr
  simp only [T.comp_assoc] at hh
  rw [← T.comp_assoc (T.Xab A (n+3) 0 (n+2) 1) (T.Xab A⁻¹ (n+3) 0 1 (n+2)),
    hlc,T.id_comp,hrc,T.comp_id] at hh
  exact hh.symm

theorem meridianBraid_cup (A : K) (hA : A≠0) (hδA : HδB T A) (n i : ℕ) (hi : i≤n) :
    T.comp (T.meridianBraid A (n+2)) (T.cup (n+1) i) =
      T.comp (T.cup (n+1) i) (T.meridianBraid A n) := by
  have hr := T.Xab_cup hA hδA (n+1) 0 1 n i (by omega) hi
  simp only [Nat.zero_add,Nat.add_comm 1 i] at hr
  unfold meridianBraid
  rw [T.mul_def,T.comp_assoc,T.meridian_left_cup A hA hδA n i hi,
    ← T.comp_assoc,hr,T.comp_assoc,T.mul_def]

/-- A complete meridian slides past every elementary cup. -/
theorem rightPartial_meridian_cup (A : K) (hA : A≠0) (hδA : HδB T A) (n i : ℕ) (hi : i≤n) :
    T.comp (T.rightPartial (n+2) (T.meridianBraid A (n+2))) (T.cup n i) =
      T.comp (T.cup n i) (T.rightPartial n (T.meridianBraid A n)) := by
  have hc := T.cup_cup n i (n-i) (by omega)
  have hk := T.cap_cup n i (n-i) (by omega)
  simp only [show i+(n-i)=n by omega,show i+2+(n-i)=n+2 by omega] at hc hk
  have hb := congrArg (fun x => T.wr x) (T.meridianBraid_cup A hA hδA n i hi)
  simp only [T.wr_comp,T.wr_cup (n+1) i (by omega)] at hb
  unfold rightPartial
  simp only [T.comp_assoc]
  rw [hc,← T.comp_assoc (T.wr _),hb]
  simp only [T.comp_assoc]
  rw [← T.comp_assoc (T.cap (n+2) (n+2)) (T.cup (n+2) i),hk]
  simp only [T.comp_assoc]

namespace Dagger
variable {T} (D : Dagger T)

theorem dag_crossing (A : K) (n i : ℕ) : D.dag (T.X A n i)=T.X A n i := by
  simp only [X,map_add,map_smul,D.dag_one,D.dag_e]

theorem dag_sweep (A : K) (n k b : ℕ) : D.dag (T.sOver A n k b)=T.sLeft A n k b := by
  induction b with
  | zero => exact D.dag_one n
  | succ b ih => simp only [sOver,sLeft,D.dag_mul,ih,D.dag_crossing]

theorem dag_cable (A : K) (n k a b : ℕ) : D.dag (T.Xab A n k a b)=T.Xab A n k b a := by
  induction a with
  | zero => simpa only [Xab_zero,Xab_zero_right] using D.dag_one n
  | succ a ih =>
    rw [Xab_succ,D.dag_mul,D.dag_sweep,ih,T.sLeft_eq_Xab,← T.Xab_split_right]

theorem dag_meridianBraid (A : K) (n : ℕ) : D.dag (T.meridianBraid A n)=T.meridianBraid A n := by
  simp only [meridianBraid,D.dag_mul,D.dag_cable]

theorem dag_rightPartial_meridian (A : K) (n : ℕ) :
    D.dag (T.rightPartial n (T.meridianBraid A n))=T.rightPartial n (T.meridianBraid A n) := by
  simp only [rightPartial,D.dag_comp,D.dag_cup _ _ le_rfl,D.dag_cap _ _ le_rfl,
    D.dag_wr,D.dag_meridianBraid,T.comp_assoc]
end Dagger

theorem rightPartial_meridian_cap (D : Dagger T) (A : K) (hA : A≠0) (hδA : HδB T A)
    (n i : ℕ) (hi : i≤n) :
    T.comp (T.rightPartial n (T.meridianBraid A n)) (T.cap n i) =
      T.comp (T.cap n i) (T.rightPartial (n+2) (T.meridianBraid A (n+2))) := by
  have h := congrArg (fun x => D.dag x) (T.rightPartial_meridian_cup A hA hδA n i hi)
  simpa only [D.dag_comp,D.dag_cup _ _ hi,D.dag_rightPartial_meridian] using h.symm

/-- The native meridian is natural for every generated planar morphism. This
is derived from cup/cap slides, not assumed as a ribbon-category axiom. -/
theorem meridian_natural (D : Dagger T) (A : K) (hA : A≠0) (hδA : HδB T A)
    {n m : ℕ} {x : T.Hom n m} (hx : x∈T.Gen n m) :
    T.comp (T.rightPartial m (T.meridianBraid A m)) x =
      T.comp x (T.rightPartial n (T.meridianBraid A n)) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    induction hx with
    | id => rw [T.id_comp,T.comp_id]
    | @cup m i hi x hx ih =>
      rw [← T.comp_assoc,T.rightPartial_meridian_cup A hA hδA m i hi,T.comp_assoc,ih (x:=0),T.comp_assoc]
    | @cap m i hi x hx ih =>
      rw [← T.comp_assoc,T.rightPartial_meridian_cap D A hA hδA m i hi,T.comp_assoc,ih (x:=0),T.comp_assoc]
  | zero => rw [T.comp_zero,T.zero_comp]
  | add x y hx hy ihx ihy => rw [T.comp_add_right,T.comp_add_left,ihx,ihy]
  | smul c x hx ih => rw [T.comp_smul_right,T.comp_smul_left,ih]

end JonesRec.TLC.TLCat
#print axioms JonesRec.TLC.TLCat.meridian_natural
