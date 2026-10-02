import JonesRec.Holonomic.TwistedSource811
import JonesRec.QSeries.TwoIndexChannelForward
import JonesRec.QSeries.TwistedChannelBackward

/-! Exact identification of normalized 8_11 vertex sums with certified channels. -/
namespace JonesRec.Holonomic.ChannelWeights811
open QSeries
variable {K : Type*} [Field K]

private theorem sign_square (j : ℕ) : ((-1 : K)^j)^2 = 1 := by
  rw [← pow_mul,Nat.mul_comm j 2,pow_mul]
  simp
private theorem sign_cube (j : ℕ) : ((-1 : K)^j)^3 = (-1)^j := by
  rw [show (3 : ℕ)=2+1 by omega,pow_add,sign_square]
  simp

theorem vertexWeight_two (v : K) (j : ℕ) :
    TwistedSource811.vertexWeight v 2 j = TwistedChannel.weight true v j := by
  unfold TwistedSource811.vertexWeight TwistedSource811.basicWeight TwistedChannel.weight
  simp only [↓reduceIte,zpow_ofNat,mul_pow,sign_square,one_mul]
  rw [← zpow_natCast,← zpow_mul]
  congr 1
  ring

theorem vertexWeight_neg_three (v : K) (j : ℕ) :
    TwistedSource811.vertexWeight v (-3) j = TwistedChannel.weight false v j := by
  unfold TwistedSource811.vertexWeight TwistedSource811.basicWeight TwistedChannel.weight
  simp only [Bool.false_eq_true,↓reduceIte,zpow_neg,zpow_ofNat,mul_pow,sign_cube,
    mul_inv_rev]
  rw [← inv_pow (-1 : K) j,inv_neg,inv_one,← zpow_natCast,← zpow_mul]
  have he : ((j : ℤ)*(j+1))*3=3*j*(j+1) := by ring
  norm_num only [Nat.cast_ofNat]
  rw [he]
  ring

theorem vertexWeight_two_twoIndex (v : K) (j : ℕ) :
    TwistedSource811.vertexWeight v 2 j = TwoIndexChannel.weight true v j :=
  vertexWeight_two v j

theorem vertexWeight_neg_one (v : K) (j : ℕ) :
    TwistedSource811.vertexWeight v (-1) j = TwoIndexChannel.weight false v j := by
  unfold TwistedSource811.vertexWeight TwistedSource811.basicWeight TwoIndexChannel.weight
  simp only [Bool.false_eq_true,↓reduceIte,zpow_neg_one,mul_inv_rev]
  rw [← inv_pow,inv_neg,inv_one,← zpow_neg]
  ring

noncomputable def vertexOne (v : K) (alpha : ℤ) (n k : ℕ) : K :=
  ∑ j ∈ Finset.range (n+1), TwistedSource811.vertexWeight v alpha j*
    qn v (2*(j : ℤ)+1)*NewtonSource811.labelFactor v j k
noncomputable def vertexTwo (v : K) (alpha : ℤ) (n k l : ℕ) : K :=
  ∑ j ∈ Finset.range (n+1), TwistedSource811.vertexWeight v alpha j*
    qn v (2*(j : ℤ)+1)*NewtonSource811.labelFactor v j k*NewtonSource811.labelFactor v j l

theorem vertexOne_eq (positive : Bool) (v : K) (n k : ℕ) :
    vertexOne v (if positive then 2 else -3) n k = TwistedChannel.source positive v n k := by
  apply Finset.sum_congr rfl
  intro j _
  cases positive <;> simp only [Bool.false_eq_true,↓reduceIte,vertexWeight_two,
    vertexWeight_neg_three,TwistedChannel.term,NewtonSource811.labelFactor] <;> ring

theorem vertexTwo_eq (positive : Bool) (v : K) (n k l : ℕ) :
    vertexTwo v (if positive then 2 else -1) n k l = TwoIndexChannel.source positive v n k l := by
  apply Finset.sum_congr rfl
  intro j _
  cases positive <;> simp only [Bool.false_eq_true,↓reduceIte,vertexWeight_two_twoIndex,
    vertexWeight_neg_one,TwoIndexChannel.term,NewtonSource811.labelFactor] <;> ring

end JonesRec.Holonomic.ChannelWeights811
