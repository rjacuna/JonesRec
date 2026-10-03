import JonesRec.Holonomic.BirthStratumPrimitive811

/-! Concrete retained sources for the born{k2,k3} stratum. The fourth source
is the all-three-born child, with its color law derived from actual factorials. -/
namespace JonesRec.Holonomic.Born23State811
open QSeries QSeries.RacahNewton RankFourPrimitive811 BirthStratumPrimitive811
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 2000000

def source (v : K) (n : ℕ) : Fin 4 → K := ![
  ∑ k ∈ Finset.range (n+1), born23Outside v n*NewtonSource811.edgeWeight v n k*
    TwistedChannel.source true v n k*NegativeFace811.leafTerm v k (n+1),
  ∑ k ∈ Finset.range (n+1), value v (born23Outside v n) n k 0,
  ∑ k ∈ Finset.range (n+1), value v (born23Outside v n) n k 0/((v^k)^2-v^(-2:ℤ)),
  child v (born23Outside v n) n 0]

private theorem leaf_zero (p : Bool) (v : K) [Ore.QGeneric v] (j : ℕ) :
    TwistedChannel.term p v 0 j=TwistedChannel.weight p v j*qn v (2*(j:ℤ)+1) := by
  unfold TwistedChannel.term
  simp only [Nat.add_zero,Nat.cast_zero,sub_zero]
  have h := ChannelBoundary811.factorial_reciprocal v j
  linear_combination TwistedChannel.weight p v j*qn v (2*(j:ℤ)+1)*h

private theorem negative_zero (v : K) [Ore.QGeneric v] (j : ℕ) :
    NegativeFace811.leafTerm v 0 j=TwoIndexChannel.weight false v j*qn v (2*(j:ℤ)+1) := by
  unfold NegativeFace811.leafTerm TwoIndexChannel.weight
  simp only [Bool.false_eq_true,↓reduceIte,Nat.add_zero,Nat.cast_zero,sub_zero]
  have h := ChannelBoundary811.factorial_reciprocal v j
  simp only [one_mul,neg_mul]
  linear_combination (-1:K)^j*v^(-((j:ℤ)*(j+1)))*qn v (2*(j:ℤ)+1)*h

private theorem weights_cancel (v : K) (hv : v ≠ 0) (j : ℕ) :
    (TwistedChannel.weight true v j)^2*TwoIndexChannel.weight false v j*
      TwistedChannel.weight false v j=1 := by
  have hs : ((-1:K)^j)^2=1 := by rw [← pow_mul, Nat.mul_comm j 2,pow_mul]; simp
  unfold TwistedChannel.weight TwoIndexChannel.weight
  simp only [Bool.false_eq_true,↓reduceIte]
  calc
    _ = ((-1:K)^j)^2*(v^((2:ℤ)*j*(j+1))*v^((2:ℤ)*j*(j+1))*
      v^(-(j:ℤ)*(j+1))*v^(-((3:ℤ)*j*(j+1)))) := by ring
    _ = 1 := by
      rw [hs,one_mul,← zpow_add₀ hv,← zpow_add₀ hv,← zpow_add₀ hv,
        show (2:ℤ)*j*(j+1)+2*j*(j+1)+(-(j:ℤ)*(j+1))+(-(3*j*(j+1)))=0 by ring,zpow_zero]

theorem child_closed (v : K) [Ore.QGeneric v] (n : ℕ) :
    child v (born23Outside v n) n 0=
      TwistedSource811.scale v n*(bornWeight v n)^3*qn v (2*(n:ℤ)+3)^4 := by
  unfold child born23Outside
  simp_rw [leaf_zero,negative_zero]
  have hw := weights_cancel v Ore.QGeneric.ne_zero (n+1)
  rw [show 2*((n+1:ℕ):ℤ)+1=2*(n:ℤ)+3 by push_cast; ring]
  linear_combination TwistedSource811.scale v n*(bornWeight v n)^3*qn v (2*(n:ℤ)+3)^4*hw

theorem bornWeight_color (v : K) [Ore.QGeneric v] (n : ℕ) :
    bornWeight v (n+1)=
      (-qn v (2*(n:ℤ)+3)*qn v (2*(n:ℤ)+4)/qn v ((n:ℤ)+2)^2)*bornWeight v n := by
  have hf (m : ℕ) : qfac v m ≠ 0 := qfac_ne_zero (quantum_generic v m) m le_rfl
  have hq : qn v ((n:ℤ)+2) ≠ 0 := by
    simpa only [Nat.cast_add,Nat.cast_ofNat] using quantum_generic v (n+2) (n+2) (by omega) le_rfl
  have htop : qfac v (2*(n+1)+2)=qfac v (2*n+2)*qn v (2*(n:ℤ)+3)*qn v (2*(n:ℤ)+4) := by
    rw [show 2*(n+1)+2=(2*n+2)+1+1 by omega,qfac_succ,qfac_succ]
    push_cast
    ring
  unfold bornWeight
  rw [htop,qfac_succ v (n+1),pow_succ (-1:K) (n+1)]
  simp only [Nat.cast_add,Nat.cast_one]
  rw [show (n:ℤ)+1+1=n+2 by ring]
  field_simp [hf (n+1),hq]

def childRatio (v : K) (n : ℕ) : K :=
  -v^(-((4:ℤ)*n+6))*qn v ((n:ℤ)+1)*qn v (2*(n:ℤ)+4)^3*qn v (2*(n:ℤ)+5)^4 /
    (qn v ((n:ℤ)+2)^7*qn v (2*(n:ℤ)+3))

theorem child_color (v : K) [Ore.QGeneric v] (n : ℕ) :
    source v (n+1) 3=childRatio v n*source v n 3 := by
  change child v (born23Outside v (n+1)) (n+1) 0 = childRatio v n*child v (born23Outside v n) n 0
  rw [child_closed,child_closed,ChannelNetwork811.scale_color,bornWeight_color]
  have hq : qn v (2*(n:ℤ)+3) ≠ 0 := by
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using
      quantum_generic v (2*n+3) (2*n+3) (by omega) le_rfl
  unfold childRatio
  simp only [Nat.cast_add,Nat.cast_one]
  rw [show 2*((n:ℤ)+1)+3=2*n+5 by ring]
  field_simp [hq]

def formalRatio (v N : K) : K :=
  -(v^2*N^2-1)*(v^4*N^2+1)^3*(v^10*N^4-1)^4 /
    (v^22*N^10*(v^4*N^2-1)^4*(v^6*N^4-1))

private theorem formal_algebra (v N : K) (hv : v ≠ 0) (hN : N ≠ 0)
    (hd : v^2-1 ≠ 0) (h2 : v^4*N^2-1 ≠ 0) (h3 : v^6*N^4-1 ≠ 0) :
    -v^(-6:ℤ)*N^(-4:ℤ)*Q v (v*N)*Q v (v^4*N^2)^3*Q v (v^5*N^2)^4 /
      (Q v (v^2*N)^7*Q v (v^3*N^2))=formalRatio v N := by
  unfold Q formalRatio
  simp only [zpow_neg,zpow_ofNat]
  field_simp [hv,hN,hd,h2,h3]
  ring

theorem ratio_at (v : K) [Ore.QGeneric v] (n : ℕ) : childRatio v n=formalRatio v (v^n) := by
  have hv : v ≠ 0 := Ore.QGeneric.ne_zero
  have hn : v^n ≠ 0 := pow_ne_zero _ hv
  have hq1 := TwistedChannel.qn_sum_nat v hv n 0 1
  have hq2 := TwistedChannel.qn_sum_nat v hv n 0 2
  have hq3 := TwistedChannel.qn_sum_nat v hv n n 3
  have hq4 := TwistedChannel.qn_sum_nat v hv n n 4
  have hq5 := TwistedChannel.qn_sum_nat v hv n n 5
  simp only [Nat.cast_zero,add_zero,zpow_ofNat,zpow_one,pow_zero,mul_one] at hq1 hq2 hq3 hq4 hq5
  have h3 : v^6*(v^n)^4-1 ≠ 0 := by
    apply sub_ne_zero.mpr
    intro he
    apply Ore.QGeneric.pow_ne_one (q:=v) (6+n*4) (by omega)
    simpa only [pow_add,pow_mul] using he
  unfold childRatio
  rw [hq1,hq2,show 2*(n:ℤ)+3=n+n+3 by ring,hq3,
    show 2*(n:ℤ)+4=n+n+4 by ring,hq4,show 2*(n:ℤ)+5=n+n+5 by ring,hq5,
    show -((4:ℤ)*n+6)=(-4)*(n:ℤ)+(-6) by ring,TwistedChannel.power_affine v hv]
  have hp : ∀ a : K, a*v^n*v^n=a*(v^n)^2 := by intro a; ring
  simp_rw [hp]
  simpa only [neg_mul,pow_one] using formal_algebra v (v^n) hv hn (regular_lattice v n n).quantum (regular_lattice v n n).color2 h3

def literalNumerator (v N : K) : K :=
  (1) + (-1)*v^2*N^2 + (3)*v^4*N^2 + (-3)*v^6*N^4 + (3)*v^8*N^4 + (-4)*v^10*N^4 + (-3)*v^10*N^6 + (5)*v^12*N^6 + (-12)*v^14*N^6 + (-1)*v^14*N^8 + (12)*v^16*N^8 + (-12)*v^18*N^8 + (6)*v^20*N^8 + (12)*v^20*N^10 + (-10)*v^22*N^10 + (18)*v^24*N^10 + (4)*v^24*N^12 + (-18)*v^26*N^12 + (18)*v^28*N^12 + (-4)*v^30*N^12 + (-18)*v^30*N^14 + (10)*v^32*N^14 + (-12)*v^34*N^14 + (-6)*v^34*N^16 + (12)*v^36*N^16 + (-12)*v^38*N^16 + (1)*v^40*N^16 + (12)*v^40*N^18 + (-5)*v^42*N^18 + (3)*v^44*N^18 + (4)*v^44*N^20 + (-3)*v^46*N^20 + (3)*v^48*N^20 + (-3)*v^50*N^22 + (1)*v^52*N^22 + (-1)*v^54*N^24
def literalDenominator (v N : K) : K :=
  (-1)*v^22*N^10 + (4)*v^26*N^12 + (1)*v^28*N^14 + (-6)*v^30*N^14 + (-4)*v^32*N^16 + (4)*v^34*N^16 + (6)*v^36*N^18 + (-1)*v^38*N^18 + (-4)*v^40*N^20 + (1)*v^44*N^22
def literal33 (v N : K) : K := literalNumerator v N / literalDenominator v N

theorem literal_factor (v N : K) : literal33 v N=formalRatio v N := by
  unfold literal33 formalRatio
  have hnum : literalNumerator v N= -(v^2*N^2-1)*(v^4*N^2+1)^3*(v^10*N^4-1)^4 := by
    unfold literalNumerator
    ring
  have hden : literalDenominator v N=v^22*N^10*(v^4*N^2-1)^4*(v^6*N^4-1) := by
    unfold literalDenominator
    ring
  rw [hnum,hden]

theorem actual_last_row (v : K) [Ore.QGeneric v] (n : ℕ) :
    source v (n+1) 3=literal33 v (v^n)*source v n 3 := by
  rw [literal_factor,← ratio_at]
  exact child_color v n

theorem original_denominator_ne (v : K) [Ore.QGeneric v] (n : ℕ) :
    literalDenominator v (v^n) ≠ 0 := by
  have hv : v ≠ 0 := Ore.QGeneric.ne_zero
  have hden : literalDenominator v (v^n)=v^22*(v^n)^10*(v^4*(v^n)^2-1)^4*(v^6*(v^n)^4-1) := by
    unfold literalDenominator
    ring
  have h3 : v^6*(v^n)^4-1 ≠ 0 := by
    apply sub_ne_zero.mpr
    intro he
    apply Ore.QGeneric.pow_ne_one (q:=v) (6+n*4) (by omega)
    simpa only [pow_add,pow_mul] using he
  rw [hden]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hv)
    (pow_ne_zero _ (pow_ne_zero _ hv))) (pow_ne_zero _ (regular_lattice v n n).color2)) h3

#print axioms child_closed
#print axioms bornWeight_color
#print axioms literal_factor
#print axioms original_denominator_ne
#print axioms actual_last_row
end
end JonesRec.Holonomic.Born23State811
