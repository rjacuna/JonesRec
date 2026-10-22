import JonesRec.TL.HalfTwist
import JonesRec.TL.Interchange
import JonesRec.TL.Schur
import JonesRec.SkeinUV.IntegerRecoupling

/-! A fundamental meridian is an actual cup, two cable crossings, and cap.
The color-n projector is carried explicitly. No loop-eigenvalue identity is
assumed: Schur's lemma and a native fusion trace compute it. -/
namespace JonesRec.TLC.TLCat
universe u
variable {K : Type*} [Field K] (T : TLCat.{u} K)

noncomputable def meridianBraid (A : K) (n : ℕ) : T.End (n+1) :=
  T.Xab A (n+1) 0 1 n * T.Xab A (n+1) 0 n 1

noncomputable def rightPartial (n : ℕ) (x : T.End (n+1)) : T.End n :=
  T.comp (T.cap n n) (T.comp (T.wr x) (T.cup n n))

noncomputable def encircle (A : K) (n : ℕ) : T.End n :=
  T.f n n * T.rightPartial n (T.meridianBraid A n) * T.f n n

theorem tr_rightPartial (n : ℕ) (x : T.End (n+1)) :
    T.tr n (T.rightPartial n x)=T.tr (n+1) x := by
  unfold rightPartial
  rw [T.tr_comp,T.comp_assoc,T.tr_wr_e]

theorem rightPartial_mul_f (n : ℕ) (x : T.End (n+1)) :
    T.rightPartial n x * T.f n n = T.rightPartial n (x*T.f (n+1) n) := by
  unfold rightPartial
  simp only [T.mul_def,T.wr_comp,T.wr_f (n+1) n (by omega),T.comp_assoc]
  rw [← T.f_cup n n n le_rfl le_rfl]

theorem tr_sandwich_rightPartial (n : ℕ) (x : T.End (n+1))
    (hΔ : ∀ k, JW.Δ T.δ k≠0) :
    T.tr n (T.f n n*T.rightPartial n x*T.f n n)=T.tr (n+1) (x*T.f (n+1) n) := by
  have hf : T.f n n*T.f n n=T.f n n := JW.idem (T.tl n) n le_rfl (fun k _ => hΔ k)
  calc
    _ = T.tr n ((T.f n n*T.f n n)*T.rightPartial n x) := by
      rw [T.mul_def,T.tr_comp]
      simp only [T.mul_def,T.comp_assoc]
    _ = T.tr n (T.f n n*T.rightPartial n x) := by rw [hf]
    _ = T.tr n (T.rightPartial n x*T.f n n) := T.tr_comp _ _
    _ = _ := by rw [T.rightPartial_mul_f,T.tr_rightPartial]

theorem encircle_scalar (A : K) (n : ℕ) (hδ : T.δ≠0)
    (hΔ : ∀ k, JW.Δ T.δ k≠0) : ∃ c : K, T.encircle A n=c • T.f n n := by
  have hb := T.gen_comp (T.Xab_mem_gen (B:=A) (n+1) 0 1 n) (T.Xab_mem_gen (B:=A) (n+1) 0 n 1)
  have hp := T.gen_comp (T.cap_mem_gen n n le_rfl)
    (T.gen_comp (T.gen_wr hb) (T.cup_mem_gen n n le_rfl))
  simpa only [encircle,rightPartial,meridianBraid,T.mul_def,T.comp_assoc] using
    T.schur_eq hδ (fun k _ => hΔ k) hp

theorem meridianBraid_vertex (A : K) (hA : A≠0) (hδA : HδB T A)
    (n c : ℕ) (hΔ : ∀ k, JW.Δ T.δ k≠0) :
    T.comp (T.meridianBraid A n) (T.Vg n 1 c) =
      (Engine.twist A n 1 c true * Engine.twist A 1 n c true) • T.Vg n 1 c := by
  unfold meridianBraid
  rw [T.mul_def,T.comp_assoc]
  rw [T.twist_VgM' hA hδA (n+1) n 1 c rfl (fun k _ => hΔ k),T.comp_smul_right]
  rw [T.twist_VgM' hA hδA (n+1) 1 n c (by omega) (fun k _ => hΔ k),smul_smul]

/-- Native closure of the double crossing, expanded through the actual fusion
resolution of the n+1 strands. The theta denominators are not cancelled here. -/
theorem meridian_trace_fusion (A : K) (hA : A≠0) (hδA : HδB T A)
    (hδ : T.δ≠0) (n : ℕ) (hΔ : ∀ k, JW.Δ T.δ k≠0) :
    T.tr n (T.encircle A n) =
      ∑ c ∈ Finset.range (n+1+1),
        (JW.Δ T.δ c / T.θg n 1 c) *
          (Engine.twist A n 1 c true * Engine.twist A 1 n c true) * T.θg n 1 c := by
  rw [encircle,T.tr_sandwich_rightPartial n _ hΔ]
  have hf : T.f (n+1) n=T.ff (n+1) n 1 := by simp [ff,fsh]
  rw [hf,T.fusion hδ n 1 (fun k _ => hΔ k)]
  change T.tr (n+1) ((T.compL (T.meridianBraid A n)) _) = _
  rw [map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro c hc
  simp only [map_smul]
  change (JW.Δ T.δ c / T.θg n 1 c) * T.tr (n+1)
    (T.comp (T.meridianBraid A n) (T.comp (T.Vg n 1 c) (T.Vsg n 1 c))) = _
  rw [← T.comp_assoc,T.meridianBraid_vertex A hA hδA n c hΔ,T.comp_smul_left,map_smul]
  rw [T.tr_comp]
  simp only [smul_eq_mul,θg]
  ring

end JonesRec.TLC.TLCat
#print axioms JonesRec.TLC.TLCat.encircle_scalar
#print axioms JonesRec.TLC.TLCat.meridian_trace_fusion
