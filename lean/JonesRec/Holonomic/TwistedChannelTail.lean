import JonesRec.Holonomic.TwistedSource52

/-! Normalize the short upper tails of the actual channel sums.
All identities are symbolic at every outer color; finite samples are not premises. -/
namespace JonesRec.Holonomic.TwistedChannelTail
open QSeries QSeries.RacahNewton QSeries.TwistedChannel
variable {K : Type*} [Field K]
set_option maxHeartbeats 4000000

noncomputable def rising (v X : K) (m : ℕ) : K :=
  ∏ i ∈ Finset.range m, Q v (v^(i+1)*X)

theorem factorial_shift (v : K) (a b : ℕ) :
    qfac v (a+b) = qfac v a*rising v (v^a) b := by
  rw [HabiroKernel.qfac_add_product]
  congr 1
  unfold rising
  apply Finset.prod_congr rfl
  intro i hi
  rw [qn_eq_Q]
  congr 1
  rw [show (a : ℤ)+i+1=((a+i+1 : ℕ) : ℤ) by push_cast; ring,zpow_natCast]
  rw [pow_add,pow_succ]
  ring

noncomputable def relativeWeight (positive : Bool) (v N : K) (l : ℕ) : K :=
  if positive then N^((4 : ℤ)*l)*v^((2 : ℤ)*l*(l+1))
  else (-1)^l*N^(-((6 : ℤ)*l))*v^(-((3 : ℤ)*l*(l+1)))

theorem weight_shift (positive : Bool) (v : K) (hv : v ≠ 0) (n l : ℕ) :
    weight positive v (n+l) = weight positive v n*relativeWeight positive v (v^n) l := by
  have hp (m : ℤ) : (v^n)^m = v^((n : ℤ)*m) := by
    rw [← zpow_natCast v n,zpow_mul]
  cases positive
  · simp only [TwistedChannel.weight,relativeWeight,Bool.false_eq_true,↓reduceIte,Nat.cast_add,pow_add]
    rw [hp]
    rw [show -((3 : ℤ)*(n+l)*(n+l+1)) =
      -((3 : ℤ)*n*(n+1))+((-6 : ℤ)*l*n)+ -((3 : ℤ)*l*(l+1)) by ring,
      zpow_add₀ hv,zpow_add₀ hv]
    rw [show (-6 : ℤ)*l*n=(n : ℤ)*(-((6 : ℤ)*l)) by ring]
    ring
  · simp only [TwistedChannel.weight,relativeWeight,↓reduceIte,Nat.cast_add]
    rw [hp]
    rw [show (2 : ℤ)*(n+l)*(n+l+1) =
      (2 : ℤ)*n*(n+1)+((4 : ℤ)*l*n)+(2 : ℤ)*l*(l+1) by ring,
      zpow_add₀ hv,zpow_add₀ hv]
    rw [show (4 : ℤ)*l*n=(n : ℤ)*((4 : ℤ)*l) by ring]
    ring

theorem quantum_shift (v : K) (hv : v ≠ 0) (n l : ℕ) :
    qn v (2*((n+l : ℕ) : ℤ)+1) = Q v (v^(2*l+1)*(v^n)^2) := by
  rw [qn_eq_Q]
  push_cast
  rw [show 2*((n : ℤ)+l)+1 = ((2*l+1 : ℕ) : ℤ)+2*(n : ℤ) by push_cast; ring,
    zpow_add₀ hv,zpow_natCast]
  congr 1
  rw [mul_comm (2 : ℤ),zpow_mul,zpow_natCast,zpow_ofNat]

/-- One upper-tail summand after removal of the outer-color weight and [2n]!. -/
theorem term_shift (positive : Bool) (v : K) [Ore.QGeneric v] (n l t : ℕ) (ht : t ≤ l) :
    term positive v (n+t) (n+l) = weight positive v n*qfac v (2*n) *
      (relativeWeight positive v (v^n) l * Q v (v^(2*l+1)*(v^n)^2) *
        rising v ((v^n)^2) (l+t)/qfac v (l-t)) := by
  have hv : v ≠ 0 := Ore.QGeneric.ne_zero
  rw [term_factorial positive v (n+t) (n+l) (by omega),weight_shift positive v hv,
    quantum_shift v hv]
  rw [show n+l+(n+t)=2*n+(l+t) by omega,
    show n+l-(n+t)=l-t by omega,factorial_shift v]
  rw [show v^(2*n)=(v^n)^2 by rw [mul_comm 2 n,pow_mul]]
  simp only [div_eq_mul_inv]
  ring

noncomputable def channelTail (positive : Bool) (v N : K) (d t : ℕ) : K :=
  ∑ i ∈ Finset.range (d-t+1), relativeWeight positive v N (t+i) *
    Q v (v^(2*(t+i)+1)*N^2)*rising v (N^2) (2*t+i)/qfac v i

/-- A tail with t<=d has d-t+1 terms at every outer color n. -/
theorem source_tail (positive : Bool) (v : K) [Ore.QGeneric v] (n d t : ℕ) (ht : t ≤ d) :
    source positive v (n+d) (n+t) =
      weight positive v n*qfac v (2*n)*channelTail positive v (v^n) d t := by
  unfold source
  rw [show n+d+1=(n+t)+(d-t+1) by omega,Finset.sum_range_add]
  have hz : (∑ j ∈ Finset.range (n+t), term positive v (n+t) j)=0 := by
    apply Finset.sum_eq_zero
    intro j hj
    exact term_support positive v (n+t) j (Finset.mem_range.mp hj)
  rw [hz,zero_add]
  unfold channelTail
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [show n+t+i=n+(t+i) by omega,term_shift positive v n (t+i) t (by omega)]
  rw [show t+i+t=2*t+i by omega,show t+i-t=i by omega]

noncomputable def outerTail (v N : K) (d t : ℕ) : K :=
  (-1)^t*N^(-((4 : ℤ)*d))*v^(-((2 : ℤ)*d*(d+2)))*qfac v (d-t) /
    (Q v (v^(d+1)*N)*(rising v N t)^2*rising v (N^2) (d+t+1))

noncomputable def outerBase (v : K) (n : ℕ) : K :=
  (-1)^n*v^(-((2 : ℤ)*n*(n+2))) / ((qfac v n)^2*qfac v (2*n))

theorem outer_tail (v : K) [Ore.QGeneric v] (n d t : ℕ) (ht : t ≤ d) :
    TwistedSource52.outer v (n+d) (n+t) = outerBase v n*outerTail v (v^n) d t := by
  have hv : v ≠ 0 := Ore.QGeneric.ne_zero
  have hp (m : ℤ) : (v^n)^m = v^((n : ℤ)*m) := by
    rw [← zpow_natCast v n,zpow_mul]
  have hq : qn v (((n+d : ℕ) : ℤ)+1) = Q v (v^(d+1)*v^n) := by
    rw [qn_eq_Q]
    congr 1
    rw [show ((n+d : ℕ) : ℤ)+1=((d+1+n : ℕ) : ℤ) by push_cast; ring,
      zpow_natCast,pow_add]
  unfold TwistedSource52.outer outerBase outerTail
  rw [show n+d-(n+t)=d-t by omega,
    show n+d+(n+t)+1=2*n+(d+t+1) by omega,hq,
    factorial_shift v n t,factorial_shift v (2*n) (d+t+1),
    show v^(2*n)=(v^n)^2 by rw [mul_comm 2 n,pow_mul],hp]
  simp only [pow_add,Nat.cast_add]
  rw [show -((2 : ℤ)*((n : ℤ)+d)*((n : ℤ)+d+2)) =
    -((2 : ℤ)*n*(n+2))+(n : ℤ)*(-((4 : ℤ)*d))+ -((2 : ℤ)*d*(d+2)) by ring,
    zpow_add₀ hv,zpow_add₀ hv]
  simp only [div_eq_mul_inv,mul_inv_rev,pow_two]
  ring

noncomputable def commonTail (v : K) (n : ℕ) : K :=
  v^(-((3 : ℤ)*n*n+5*n))*qfac v (2*n)/(qfac v n)^2

theorem common_tail (v : K) [Ore.QGeneric v] (n : ℕ) :
    outerBase v n*(TwistedChannel.weight false v n*qfac v (2*n))*
      (TwistedChannel.weight true v n*qfac v (2*n)) = commonTail v n := by
  have hv : v ≠ 0 := Ore.QGeneric.ne_zero
  have hf : qfac v (2*n) ≠ 0 := qfac_ne_zero (quantum_generic v (2*n)) (2*n) le_rfl
  unfold outerBase commonTail TwistedChannel.weight
  simp only [Bool.false_eq_true,↓reduceIte]
  rw [show -((3 : ℤ)*n*n+5*n) =
    -((2 : ℤ)*n*(n+2)) + -((3 : ℤ)*n*(n+1)) + (2 : ℤ)*n*(n+1) by ring,
    zpow_add₀ hv,zpow_add₀ hv]
  have hs : ((-1 : K)^n)^2=1 := by rw [← pow_mul,mul_comm n 2,pow_mul]; simp
  field_simp [hf]
  ring_nf
  rw [pow_mul,hs,mul_one]

noncomputable def windowTail (v N : K) (d t : ℕ) : K :=
  outerTail v N d t*channelTail false v N d t*channelTail true v N d t

/-- Every shifted tail cell is a rational function of v and N=v^n times one
common factor, for all outer colors. This is an identity of the actual source. -/
theorem window_tail (v : K) [Ore.QGeneric v] (n d t : ℕ) (ht : t ≤ d) :
    TwistedSource52.outer v (n+d) (n+t)*source false v (n+d) (n+t)*
      source true v (n+d) (n+t) = commonTail v n*windowTail v (v^n) d t := by
  rw [outer_tail v n d t ht,source_tail false v n d t ht,source_tail true v n d t ht]
  unfold windowTail
  rw [← common_tail v n]
  ring

#print axioms window_tail
#print axioms weight_shift
#print axioms factorial_shift
#print axioms term_shift
#print axioms source_tail
end JonesRec.Holonomic.TwistedChannelTail
