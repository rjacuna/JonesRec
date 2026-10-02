import JonesRec.Holonomic.StandardCupSource
/-! Arithmetic form of the actual 5_2 source. Recoupling metrics and
zero-channel tetrahedra cancel, leaving one Racah tetrahedron per pair
of admissible channels. No compact-sum equality is assumed. -/
namespace JonesRec.Holonomic.RacahSource52
open Engine Engine.Plat
open scoped Classical
set_option maxHeartbeats 1000000

private theorem channel_adm {n y : ℕ} (hy : y ∈ chY n n n) : adm n n y = true := by
  have h := (mem_chY.mp hy).1
  rw [adm_iff]
  exact h

private theorem terminal (n y : ℕ) (hy : y ∈ chY n n n) :
    recouple (RatFunc.X : RatFunc ℚ) n n y n n 0 =
      theta RatFunc.X n n y / (loop RatFunc.X n)^2 := by
  rw [recouple_terminal_guarded _ n y
    (fun m _ => StandardCup.qfact_ne m)
    (TLC.h4_of_qint _ (Recon.Specialise.qint_X_ne 1 (by omega))),
    if_pos (channel_adm hy)]

/-- Cancellation for a single actual source pair, before summing. -/
theorem channel_pair (n y e : ℕ) (hy : y ∈ chY n n n) (he : e ∈ chE n n n) :
    (loop (RatFunc.X : RatFunc ℚ) n)^2 *
      (recouple RatFunc.X n n 0 n n e * (twist RatFunc.X n n e true)^2 *
        wE RatFunc.X n n n e * recouple RatFunc.X n n y n n e *
        dY RatFunc.X n n n y) * recouple RatFunc.X n n y n n 0 =
    tet RatFunc.X n n y n n e * (twist RatFunc.X n n e true)^2 *
      loop RatFunc.X e * loop RatFunc.X y /
      (theta RatFunc.X n n e * theta RatFunc.X n n y) := by
  have h0 : adm n n 0 = true := by rw [adm_iff]; omega
  have he' := mem_chE.mp he
  have ha : adm n n e = true := by rw [adm_iff]; omega
  have hy' := (mem_chY.mp hy).1
  have htY : theta (RatFunc.X : RatFunc ℚ) n n y ≠ 0 :=
    engine_theta_ne_zero _ (L := 4*n+2)
      (fun k hk _ => Recon.Specialise.qint_X_ne k hk) hy' (by omega)
  have htE : theta (RatFunc.X : RatFunc ℚ) n n e ≠ 0 :=
    engine_theta_ne_zero _ (L := 4*n+2)
      (fun k hk _ => Recon.Specialise.qint_X_ne k hk)
      ⟨by omega,by omega,by omega,by omega⟩ (by omega)
  have ht : tet (RatFunc.X : RatFunc ℚ) n n e n n 0 = theta RatFunc.X n n e := by
    have hh : e = 2*(e/2) := by omega
    rw [hh]
    exact tet_terminal _ n (e/2) (by omega) (StandardCup.qfact_ne n)
      (StandardCup.qfact_ne _) (StandardCup.qfact_ne _) (StandardCup.qfact_ne _)
  rw [terminal n y hy]
  unfold wE dY recouple
  simp only [h0,ha,channel_adm hy,Bool.true_and,ite_true]
  rw [tet_equal_outer_swap _ n 0 e,ht,Table.engine_theta_swap _ n e n,
    engine_theta_cyc _ y n n]
  field_simp [htY,htE,StandardCup.loop_ne n,StandardCup.loop_ne e]

/-- The normalized summand uses only loop, theta, twist, and one tetrahedron. -/
noncomputable def summand (n y e : ℕ) : RatFunc ℚ :=
  (tet RatFunc.X n n y n n e * (twist RatFunc.X n n e true)^2 *
    loop RatFunc.X e * loop RatFunc.X y /
    (theta RatFunc.X n n e * theta RatFunc.X n n y)) /
    (twist RatFunc.X n n y true)^3

private theorem scale_sum {K : Type*} [Field K] {α : Type*}
    (l : List α) (f : α → K) (a b c : K) :
    a * (l.map f).sum * b / c = (l.map fun x => a * f x * b / c).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [← ih]
    ring

/-- A whole powered crossing, including the actual closing metric. -/
theorem square_terminal (n y : ℕ) (hy : y ∈ chY n n n) :
    (loop (RatFunc.X : RatFunc ℚ) n)^2 *
      DoubleCrossing.squareBlock RatFunc.X n n n true 0 y *
      recouple RatFunc.X n n y n n 0 / (twist RatFunc.X n n y true)^3 =
    ((chE n n n).map fun e => summand n y e).sum := by
  unfold DoubleCrossing.squareBlock
  rw [scale_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro e he
  unfold summand
  rw [channel_pair n y e hy he]

/-- The actual normalized Jones source, with all recoupling metrics canceled. -/
theorem jones_source (n : ℕ) :
    PlatSymbolic.jones Ore.Check.PlatSources.p52 n =
    ((chY n n n).map fun y =>
      ((chE n n n).map fun e => summand n y e).sum).sum *
      RatFunc.X^(-((5 : ℤ)*n*(n+2))) / qint RatFunc.X (n+1) := by
  rw [StandardCup.p52_jones_recoupling]
  congr 2
  have h := scale_sum (chY n n n)
    (fun y => DoubleCrossing.squareBlock RatFunc.X n n n true 0 y *
      recouple RatFunc.X n n y n n 0 / (twist RatFunc.X n n y true)^3)
    ((loop (RatFunc.X : RatFunc ℚ) n)^2) 1 1
  simp only [mul_one,div_one] at h
  rw [h]
  apply congrArg List.sum
  apply List.map_congr_left
  intro y hy
  have hh := square_terminal n y hy
  simpa only [mul_div_assoc,mul_assoc] using hh

#print axioms channel_pair
#print axioms square_terminal
#print axioms jones_source
end JonesRec.Holonomic.RacahSource52
