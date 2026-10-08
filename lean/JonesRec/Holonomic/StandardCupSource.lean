import JonesRec.Holonomic.DoubleCrossingSource
/-! Standard cup scalars for the explicit 8_11 recoupling formula. -/
namespace JonesRec.Engine
variable {K : Type*} [Field K]
set_option maxHeartbeats 1000000
/-- The zero outer-color tetrahedron needed by the standard cup vector. -/
theorem tet_standard_cup (A : K) (n : ℕ) (hn : qfact A n ≠ 0) :
    tet A 0 0 n n n 0 = loop A n := by
  have e : (n+n)/2=n := by omega
  have hm : max (max (max (max 0 n) n) 0) n = n := by omega
  unfold tet
  dsimp only
  simp only [Nat.zero_div,Nat.zero_add,Nat.add_zero,e,List.foldl,max_self,Nat.zero_max,
    Nat.max_zero,min_self,List.map,List.prod_cons,List.prod_nil,mul_one]
  simp only [Nat.sub_self,Nat.sub_zero,show n+1-n=1 by omega,
    List.range_succ,List.range_zero,List.nil_append,List.map,List.sum_cons,List.sum_nil,add_zero,qfact]
  unfold loop
  field_simp
  <;> ring
/-- Reversing a crossing inverts its scalar eigenvalue. -/
theorem twist_reverse (A : K) (n y : ℕ) :
    twist A n n y false = (twist A n n y true)⁻¹ := by
  dsimp only [twist]
  simp only [if_true,Bool.false_eq_true,if_false,zpow_neg,mul_inv_rev]
  rw [← inv_pow,inv_neg_one,mul_comm]
#print axioms twist_reverse
#print axioms tet_standard_cup
end JonesRec.Engine

namespace JonesRec.Holonomic.StandardCup
open Engine Engine.Plat
open scoped Classical

theorem qfact_ne (n : ℕ) : qfact (RatFunc.X : RatFunc ℚ) n ≠ 0 := by
  induction n with
  | zero => simp only [qfact]; exact one_ne_zero
  | succ n ih => exact mul_ne_zero ih (Recon.Specialise.qint_X_ne (n+1) (by omega))

theorem loop_ne (n : ℕ) : loop (RatFunc.X : RatFunc ℚ) n ≠ 0 := by
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    (Recon.Specialise.qint_X_ne (n+1) (by omega))

theorem loop_zero : loop (RatFunc.X : RatFunc ℚ) 0 = 1 := by
  have hd := TLC.h4_of_qint (RatFunc.X : RatFunc ℚ) (Recon.Specialise.qint_X_ne 1 (by omega))
  simp only [loop,pow_zero,Nat.zero_add,one_mul,qint,Nat.mul_one]
  exact div_self hd

theorem theta_standard (n : ℕ) : theta (RatFunc.X : RatFunc ℚ) n n 0 = loop RatFunc.X n :=
  theta_terminal _ n (qfact_ne n)

theorem theta_outer_zero (n : ℕ) : theta (RatFunc.X : RatFunc ℚ) 0 n n = loop RatFunc.X n := by
  rw [engine_theta_cyc,theta_standard]

theorem cupAmp_standard (n : ℕ) : cupAmp (RatFunc.X : RatFunc ℚ) n 0 n = 1 := by
  have h0 : adm 0 n n = true := by rw [adm_iff]; omega
  have h1 : adm n 0 n = true := by rw [adm_iff]; omega
  have h2 : adm n n 0 = true := by rw [adm_iff]; omega
  have h3 : adm 0 0 0 = true := by decide
  unfold cupAmp wE dY recouple
  simp only [h0,h1,h2,h3,Bool.true_and,ite_true]
  rw [tet_standard_cup _ n (qfact_ne n),theta_standard,theta_outer_zero,
    theta_standard,loop_zero]
  field_simp [loop_ne n]

/-- Actual cup vector coefficient on its only supported four-cable path. -/
theorem cupVec_standard (n : ℕ) : cupVec (RatFunc.X : RatFunc ℚ) n [0,0] [0,n,0,n,0] = 1 := by
  simp only [cupVec,lab,List.getD_cons_zero,List.getD_cons_succ,ite_true,
    delPath,List.take_succ_cons,List.take_zero,List.drop_succ_cons,List.drop_zero,
    List.nil_append,List.cons_append,cupAmp_standard,mul_one]

/-- Exact comb metric of the standard closing path. -/
theorem metric_standard (n : ℕ) : metric (RatFunc.X : RatFunc ℚ) n 4 [0,n,0,n,0] = (loop RatFunc.X n)^2 := by
  norm_num only [metric,List.range_succ,List.range_zero,List.nil_append,List.map_cons,List.map_nil,
    List.prod_cons,List.prod_nil,lab,List.getD_cons_zero,List.getD_cons_succ,List.cons_append,List.nil_append]
  rw [theta_outer_zero,theta_standard,loop_zero]
  field_simp [loop_ne n]
  <;> ring
#print axioms cupAmp_standard
#print axioms cupVec_standard
#print axioms metric_standard
end JonesRec.Holonomic.StandardCup
