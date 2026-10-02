import JonesRec.Holonomic.TwistedChannelTail
import JonesRec.QSeries.TwoIndexChannel

/-! Short moving-support tails of the actual two-incident-index channels.
One incident index n+t forces the internal sum to start at n+t. At color
n+d the remaining d-t+1 terms are expressed in v, N=v^n and V=v^k, times
an explicit common factor. This is a source identity, not an Ann premise. -/
namespace JonesRec.Holonomic.TwoIndexChannelTail
open QSeries QSeries.RacahNewton
open TwistedChannelTail (rising)
variable {K : Type*} [Field K]
set_option maxHeartbeats 4000000

noncomputable def relativeWeight (positive : Bool) (v N : K) (l : ℕ) : K :=
  if positive then N^((4 : ℤ)*l)*v^((2 : ℤ)*l*(l+1))
  else (-1)^l*N^(-((2 : ℤ)*l))*v^(-((1 : ℤ)*l*(l+1)))

theorem weight_shift (positive : Bool) (v : K) (hv : v ≠ 0) (n l : ℕ) :
    TwoIndexChannel.weight positive v (n+l) =
      TwoIndexChannel.weight positive v n*relativeWeight positive v (v^n) l := by
  have hp (m : ℤ) : (v^n)^m = v^((n : ℤ)*m) := by
    rw [← zpow_natCast v n,zpow_mul]
  cases positive
  · simp only [TwoIndexChannel.weight,relativeWeight,Bool.false_eq_true,↓reduceIte,
      Nat.cast_add,pow_add]
    rw [hp]
    rw [show -((1 : ℤ)*(n+l)*(n+l+1)) =
      -((1 : ℤ)*n*(n+1))+((-2 : ℤ)*l*n)+ -((1 : ℤ)*l*(l+1)) by ring,
      zpow_add₀ hv,zpow_add₀ hv]
    rw [show (-2 : ℤ)*l*n=(n : ℤ)*(-((2 : ℤ)*l)) by ring]
    ring
  · simp only [TwoIndexChannel.weight,relativeWeight,↓reduceIte,Nat.cast_add]
    rw [hp]
    rw [show (2 : ℤ)*(n+l)*(n+l+1) =
      (2 : ℤ)*n*(n+1)+((4 : ℤ)*l*n)+(2 : ℤ)*l*(l+1) by ring,
      zpow_add₀ hv,zpow_add₀ hv]
    rw [show (4 : ℤ)*l*n=(n : ℤ)*((4 : ℤ)*l) by ring]
    ring

noncomputable def base (positive : Bool) (v : K) (n k : ℕ) : K :=
  TwoIndexChannel.weight positive v n*qfac v (2*n)*qfac v (n+k)/qfac v (n-k)

noncomputable def tailTerm (positive : Bool) (v N V : K) (l t : ℕ) : K :=
  relativeWeight positive v N l*Q v (v^(2*l+1)*N^2)*
    rising v (N^2) (l+t)*rising v (N*V) l/
      (qfac v (l-t)*rising v (N/V) l)

/-- The actual source term, with no growing factorial left in the tail. -/
theorem term_shift (positive : Bool) (v : K) [Ore.QGeneric v] (n k l t : ℕ)
    (hk : k ≤ n) (ht : t ≤ l) :
    TwoIndexChannel.term positive v (n+t) k (n+l) =
      base positive v n k*tailTerm positive v (v^n) (v^k) l t := by
  have hv : v ≠ 0 := Ore.QGeneric.ne_zero
  have hsub : v^(n-k) = v^n/v^k := by
    simpa only [div_eq_mul_inv] using pow_sub₀ v hv hk
  rw [TwoIndexChannel.term_factorial positive v (n+t) k (n+l) (by omega) (by omega),
    weight_shift positive v hv,TwistedChannelTail.quantum_shift v hv]
  rw [show n+l+(n+t)=2*n+(l+t) by omega,
    show n+l+k=(n+k)+l by omega,
    show n+l-(n+t)=l-t by omega,
    show n+l-k=(n-k)+l by omega,
    TwistedChannelTail.factorial_shift v (2*n) (l+t),
    TwistedChannelTail.factorial_shift v (n+k) l,
    TwistedChannelTail.factorial_shift v (n-k) l]
  rw [show v^(2*n)=(v^n)^2 by rw [mul_comm 2 n,pow_mul],pow_add v n k,hsub]
  simp only [base,tailTerm,div_eq_mul_inv,mul_inv_rev]
  ring

noncomputable def channelTail (positive : Bool) (v N V : K) (d t : ℕ) : K :=
  ∑ i ∈ Finset.range (d-t+1), tailTerm positive v N V (t+i) t

/-- There are d-t+1 terms, independently of the outer color n. -/
theorem source_tail (positive : Bool) (v : K) [Ore.QGeneric v] (n k d t : ℕ)
    (hk : k ≤ n) (ht : t ≤ d) :
    TwoIndexChannel.source positive v (n+d) (n+t) k =
      base positive v n k*channelTail positive v (v^n) (v^k) d t := by
  unfold TwoIndexChannel.source
  rw [show n+d+1=(n+t)+(d-t+1) by omega,Finset.sum_range_add]
  have hz : (∑ j ∈ Finset.range (n+t),
      TwoIndexChannel.term positive v (n+t) k j)=0 := by
    apply Finset.sum_eq_zero
    intro j hj
    exact TwoIndexChannel.term_support positive v (n+t) k j (Finset.mem_range.mp hj)
  rw [hz,zero_add]
  unfold channelTail
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [show n+t+i=n+(t+i) by omega,term_shift positive v n k (t+i) t hk (by omega)]

theorem source_tail_right (positive : Bool) (v : K) [Ore.QGeneric v] (n k d t : ℕ)
    (hk : k ≤ n) (ht : t ≤ d) :
    TwoIndexChannel.source positive v (n+d) k (n+t) =
      base positive v n k*channelTail positive v (v^n) (v^k) d t := by
  rw [TwoIndexChannel.source_symm]
  exact source_tail positive v n k d t hk ht

theorem rising_lattice_ne_zero (v : K) [Ore.QGeneric v] (a b : ℕ) :
    rising v (v^a) b ≠ 0 := by
  have hf : qfac v (a+b) ≠ 0 :=
    qfac_ne_zero (quantum_generic v (a+b)) (a+b) le_rfl
  intro hz
  apply hf
  rw [TwistedChannelTail.factorial_shift v,hz,mul_zero]

/-- Every denominator appearing in a tailTerm is regular on its actual domain. -/
theorem denominator_guards (v : K) [Ore.QGeneric v] (n k l t : ℕ)
    (hk : k ≤ n) :
    v ≠ 0 ∧ v-v⁻¹ ≠ 0 ∧ v^n ≠ 0 ∧ v^k ≠ 0 ∧ qfac v (l-t) ≠ 0 ∧
      rising v ((v^n)/(v^k)) l ≠ 0 := by
  have hv : v ≠ 0 := Ore.QGeneric.ne_zero
  have hd : v-v⁻¹ ≠ 0 := by
    intro hz
    have hh := quantum_generic v 1 1 (by omega) (by omega)
    simp [qn,hz] at hh
  refine ⟨hv,hd,pow_ne_zero _ hv,pow_ne_zero _ hv,
    qfac_ne_zero (quantum_generic v (l-t)) (l-t) le_rfl,?_⟩
  rw [div_eq_mul_inv,← pow_sub₀ v hv hk]
  exact rising_lattice_ne_zero v (n-k) l

/-- The other incident-index bound is essential: outside it the actual source
is zero whereas the purported normalized tail is one. -/
theorem outside_common_box_rejected (v : K) [Ore.QGeneric v] :
    TwoIndexChannel.source false v 0 0 1 = 0 ∧
      base false v 0 1*channelTail false v 1 v 0 0 = 1 := by
  have hd : v-v⁻¹ ≠ 0 := (denominator_guards v 0 0 0 0 (by omega)).2.1
  constructor
  · exact TwoIndexChannel.source_support_right false v 0 0 1 (by omega)
  · simp [base,channelTail,tailTerm,relativeWeight,rising,TwoIndexChannel.weight,
      qfac,qn,Q,hd]

#print axioms weight_shift
#print axioms term_shift
#print axioms source_tail
#print axioms source_tail_right
#print axioms denominator_guards
#print axioms outside_common_box_rejected
end JonesRec.Holonomic.TwoIndexChannelTail
