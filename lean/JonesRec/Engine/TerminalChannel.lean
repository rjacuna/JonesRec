import JonesRec.Engine.SixJTable
/-! Exact closing-channel scalars for arbitrary colors. These identities
reduce the actual recoupling source; they do not assert the weighted terminal
crossing sum or identify a compact knot formula. -/
namespace JonesRec.Engine
variable {K : Type*} [Field K]
set_option maxHeartbeats 1000000
/-- The zero closing channel pins the Racah sum to one term. -/
theorem tet_terminal (A : K) (n c : ℕ) (hc : c ≤ n)
    (hn : qfact A n ≠ 0) (hc0 : qfact A c ≠ 0)
    (hd : qfact A (n-c) ≠ 0) (h2c : qfact A (2*c) ≠ 0) :
    tet A n n (2*c) n n 0 = theta A n n (2*c) := by
  have e1 : (n+n+2*c)/2 = n+c := by omega
  have e2 : (n+n+0)/2 = n := by omega
  have e3 : (n+n+2*c+0)/2 = n+c := by omega
  have e4 : (n+n+n+n)/2 = 2*n := by omega
  have hmax : max n (n+c) = n+c := max_eq_right (by omega)
  have hmin : min (2*n) (n+c) = n+c := min_eq_right (by omega)
  have hmax2 : max (n+c) n = n+c := max_eq_left (by omega)
  have hmin2 : min (n+c) (2*n) = n+c := min_eq_left (by omega)
  rw [Table.theta_nn A hc]
  simp only [tet,e1,e2,e3,e4,List.foldl,max_self,max_eq_right (Nat.zero_le _),hmax,
    min_self,hmin,hmax2,hmin2,List.map,List.prod_cons,List.prod_nil]
  simp only [show n+c+1-(n+c)=1 by omega,List.range_succ,List.range_zero,
    List.nil_append,List.map,List.sum_cons,List.sum_nil,Nat.add_zero,add_zero,mul_one,
    Nat.sub_self,show n+c-n=c by omega,show 2*n-(n+c)=n-c by omega,
    show 2*n-n=n by omega,qfact]
  field_simp [hn,hc0,hd,h2c]
  <;> ring
/-- The theta net with closing channel zero is the loop scalar. -/
theorem theta_terminal (A : K) (n : ℕ) (hn : qfact A n ≠ 0) :
    theta A n n 0 = loop A n := by
  have h := Table.theta_nn A (n := n) (b := 0) (Nat.zero_le n)
  simp only [Nat.mul_zero,Nat.add_zero,Nat.sub_zero,qfact,mul_one] at h
  rw [h]
  unfold loop
  field_simp [hn]
  <;> ring

/-- Exact zero-channel recoupling coefficient, before any braid summation. -/
theorem recouple_terminal (A : K) (n c : ℕ) (hc : c ≤ n)
    (hn : qfact A n ≠ 0) (hc0 : qfact A c ≠ 0)
    (hd : qfact A (n-c) ≠ 0) (h2c : qfact A (2*c) ≠ 0)
    (hden : A^(2 : ℤ)-A^(-2 : ℤ) ≠ 0) :
    recouple A n n (2*c) n n 0 = theta A n n (2*c)/(loop A n)^2 := by
  have ha : adm n n (2*c) = true := by
    simp only [adm,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
    omega
  have hz : adm n n 0 = true := by
    simp only [adm,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
    omega
  have hloop : loop A 0 = 1 := by
    simp only [loop,pow_zero,Nat.zero_add,one_mul,qint,Nat.mul_one]
    exact div_self hden
  simp only [recouple,ha,hz,Bool.true_and,ite_true]
  rw [tet_terminal A n c hc hn hc0 hd h2c,theta_terminal A n hn,hloop]
  simp only [mul_one,pow_two]

/-- Guarded form matching the source compiler, including rejected channels. -/
theorem recouple_terminal_guarded (A : K) (n i : ℕ)
    (hf : ∀ m : ℕ, m ≤ 2*n → qfact A m ≠ 0)
    (hden : A^(2 : ℤ)-A^(-2 : ℤ) ≠ 0) :
    recouple A n n i n n 0 =
      if adm n n i then theta A n n i/(loop A n)^2 else 0 := by
  by_cases h : adm n n i = true
  · have hi := h
    simp only [adm,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hi
    have he : i = 2*(i/2) := by omega
    have hc : i/2 ≤ n := by omega
    rw [if_pos h,he]
    exact recouple_terminal A n (i/2) hc
      (hf n (by omega)) (hf (i/2) (by omega))
      (hf (n-i/2) (by omega)) (hf (2*(i/2)) (by omega)) hden
  · simp [recouple,h]

#print axioms tet_terminal
#print axioms theta_terminal
#print axioms recouple_terminal
#print axioms recouple_terminal_guarded
end JonesRec.Engine
