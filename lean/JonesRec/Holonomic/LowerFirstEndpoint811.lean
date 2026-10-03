import JonesRec.Holonomic.LowerFirstAlpha811
import JonesRec.Holonomic.Born23State811

/-! The lower first-source color extension retains its true created point.
Its scalar normalization and the genuine child color law follow from the
original factorials and vertex weights, without an old endpoint quotient. -/
namespace JonesRec.Holonomic.LowerFirstEndpoint811
open QSeries QSeries.RacahNewton LowerFirstState811
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 2000000

theorem positive_zero (v : K) [Ore.QGeneric v] (j : ℕ) :
    TwistedChannel.term true v 0 j=TwistedChannel.weight true v j*qn v (2*(j:ℤ)+1) := by
  unfold TwistedChannel.term
  simp only [Nat.add_zero,Nat.cast_zero,sub_zero]
  linear_combination TwistedChannel.weight true v j*qn v (2*(j:ℤ)+1)*
    ChannelBoundary811.factorial_reciprocal v j

theorem negative_zero (v : K) [Ore.QGeneric v] (j : ℕ) :
    NegativeFace811.leafTerm v 0 j=TwoIndexChannel.weight false v j*qn v (2*(j:ℤ)+1) := by
  unfold NegativeFace811.leafTerm TwoIndexChannel.weight
  simp only [Bool.false_eq_true,↓reduceIte,Nat.add_zero,Nat.cast_zero,sub_zero,one_mul]
  linear_combination (-1:K)^j*v^(-((j:ℤ)*(j+1)))*qn v (2*(j:ℤ)+1)*
    ChannelBoundary811.factorial_reciprocal v j

theorem positive_diagonal (v : K) [Ore.QGeneric v] (j : ℕ) :
    TwistedChannel.term true v j j=qfac v (2*j)*TwistedChannel.term true v 0 j := by
  have hf := ChannelBoundary811.factorial_reciprocal v j
  unfold TwistedChannel.term
  simp only [Nat.add_zero,Nat.cast_zero,sub_zero,sub_self,
    rf_of_nonneg v (by omega : (0:ℤ)≤0),Int.toNat_zero,qfac_zero,inv_one,mul_one]
  rw [show j+j=2*j by omega]
  linear_combination -(TwistedChannel.weight true v j*qfac v (2*j)*qn v (2*(j:ℤ)+1))*hf

theorem source_created (v : K) (n : ℕ) :
    TwistedChannel.source true v (n+1) (n+1)=TwistedChannel.term true v (n+1) (n+1) := by
  rw [TwistedChannel.source_n_succ,TwistedChannel.source_support true v n (n+1) (by omega),zero_add]

private theorem sign_square (j : ℕ) : ((-1:K)^j)^2=1 := by
  rw [← pow_mul,Nat.mul_comm j 2,pow_mul]
  simp

theorem child_closed (v : K) [Ore.QGeneric v] (n : ℕ) :
    firstChild v n=qfac v (2*(n+1))*(rf v ((n+1:ℕ):ℤ))^2*
      v^(((n+1:ℕ):ℤ)*(n+1+1))*qn v (2*(n:ℤ)+3)^2 := by
  have hv : v≠0 := Ore.QGeneric.ne_zero
  unfold firstChild BirthStratumPrimitive811.child
  rw [positive_zero,negative_zero]
  unfold RankFourPrimitive811.bornWeight TwistedChannel.weight TwoIndexChannel.weight
  simp only [Bool.false_eq_true,↓reduceIte,one_mul,div_eq_mul_inv,inv_pow,
    rf_of_nonneg v (by omega : (0:ℤ)≤((n+1:ℕ):ℤ)),Int.toNat_natCast]
  rw [show 2*n+2=2*(n+1) by omega]
  have hs := sign_square (K:=K) (n+1)
  have he : v^((2:ℤ)*(n+1)*(n+1+1))*v^(-(((n+1:ℕ):ℤ)*(n+1+1)))=
      v^(((n+1:ℕ):ℤ)*(n+1+1)) := by
    rw [← zpow_add₀ hv]
    congr 1
    push_cast
    ring
  have hq : 2*(((n+1:ℕ):ℤ))+1=2*(n:ℤ)+3 := by push_cast; ring
  rw [hq]
  push_cast at he ⊢
  calc
    _ = qfac v (2*(n+1))*(qfac v (n+1))⁻¹^2*((-1:K)^(n+1))^2*
        (v^((2:ℤ)*((n:ℤ)+1)*((n:ℤ)+1+1))*v^(-(((n:ℤ)+1)*((n:ℤ)+1+1))))*
          qn v (2*(n:ℤ)+3)^2 := by ring
    _ = _ := by rw [hs,he]; simp only [inv_pow]; ring

theorem weighted_diagonal (v : K) [Ore.QGeneric v] (j : ℕ) :
    LowerQBinomialSource811.prefactor v j*LowerQBinomialSource811.coefficient v j*
      TwistedChannel.term true v j j=
      qfac v (2*j)*(rf v (j:ℤ))^2*v^((j:ℤ)*(j+1))*qn v (2*(j:ℤ)+1) := by
  have hv : v≠0 := Ore.QGeneric.ne_zero
  rw [positive_diagonal,positive_zero]
  unfold LowerQBinomialSource811.prefactor LowerQBinomialSource811.coefficient TwistedChannel.weight
  simp only [↓reduceIte,← zpow_natCast v j]
  have hs := sign_square (K:=K) j
  have he : v^(-(j:ℤ)^2-2*j)*v^(j:ℤ)*v^((2:ℤ)*j*(j+1))=v^((j:ℤ)*(j+1)) := by
    rw [← zpow_add₀ hv,← zpow_add₀ hv]
    congr 1
    ring
  calc
    _ = qfac v (2*j)*(rf v (j:ℤ))^2*((-1:K)^j)^2*
        (v^(-(j:ℤ)^2-2*j)*v^(j:ℤ)*v^((2:ℤ)*j*(j+1)))*qn v (2*(j:ℤ)+1) := by ring
    _ = _ := by rw [hs,he]; ring

def creation0 (v : K) (n : ℕ) : K :=
  NewtonSource811.edgeWeight v (n+1) (n+1)*
    TwistedChannel.source true v (n+1) (n+1)*TwoIndexChannel.source false v (n+1) (n+1) 0

theorem actual_creation0 (v : K) [Ore.QGeneric v] (n : ℕ) :
    creation0 v n=firstChild v n/qn v (2*(n:ℤ)+3) := by
  have hw := LowerQBinomialSource811.negative_weight v (n+1) (n+1) le_rfl
  have hq : qn v (2*(n:ℤ)+3)≠0 := by
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using
      quantum_generic v (2*n+3) (2*n+3) (by omega) le_rfl
  unfold creation0
  rw [source_created,child_closed]
  calc
    _ = LowerQBinomialSource811.prefactor v (n+1)*LowerQBinomialSource811.coefficient v (n+1)*
        TwistedChannel.term true v (n+1) (n+1) := by
      linear_combination TwistedChannel.term true v (n+1) (n+1)*hw
    _ = _ := by
      rw [weighted_diagonal]
      push_cast
      rw [show 2*((n:ℤ)+1)+1=2*n+3 by ring]
      field_simp [hq]

def childRatio (v : K) (n : ℕ) : K :=
  v^(2*(n:ℤ)+4)*qn v (2*(n:ℤ)+4)*qn v (2*(n:ℤ)+5)^2 /
    (qn v ((n:ℤ)+2)^2*qn v (2*(n:ℤ)+3))

theorem actual_child_color (v : K) [Ore.QGeneric v] (n : ℕ) :
    firstChild v (n+1)=childRatio v n*firstChild v n := by
  have hv : v≠0 := Ore.QGeneric.ne_zero
  have hq3 : qn v (2*(n:ℤ)+3)≠0 := by
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using
      quantum_generic v (2*n+3) (2*n+3) (by omega) le_rfl
  have hq2 : qn v ((n:ℤ)+2)≠0 := by
    simpa only [Nat.cast_add,Nat.cast_ofNat] using
      quantum_generic v (n+2) (n+2) (by omega) le_rfl
  unfold firstChild BirthStratumPrimitive811.child
  rw [positive_zero,negative_zero,positive_zero,negative_zero,Born23State811.bornWeight_color,
    TwistedChannel.weight_succ true v hv (n+1),TwoIndexChannel.weight_succ false v hv (n+1)]
  unfold childRatio TwistedChannel.shiftWeight TwoIndexChannel.shiftWeight
  simp only [Bool.false_eq_true,↓reduceIte,Nat.cast_add,Nat.cast_one]
  rw [show 2*((n:ℤ)+1+1)+1=2*n+5 by ring,
    show 2*((n:ℤ)+1)+1=2*n+3 by ring]
  have he : v^2*(v^(n+1))^2=v^(2*(n:ℤ)+4) := by
    rw [← zpow_natCast v 2,← zpow_natCast (v^(n+1)) 2,
      ← zpow_natCast v (n+1),← zpow_mul,← zpow_add₀ hv]
    congr 1
    push_cast
    ring
  field_simp [hq2,hq3]
  linear_combination RankFourPrimitive811.bornWeight v n*TwistedChannel.weight true v (n+1)*
    TwoIndexChannel.weight false v (n+1)*qn v (2*(n:ℤ)+4)*
    qn v (2*(n:ℤ)+5)^2*he

#print axioms positive_zero
#print axioms negative_zero
#print axioms positive_diagonal
#print axioms source_created
#print axioms child_closed
#print axioms weighted_diagonal
#print axioms actual_creation0
#print axioms actual_child_color
end
end JonesRec.Holonomic.LowerFirstEndpoint811
