import JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR1C6.Fractions
import JonesRec.Holonomic.ThirdSourceTensorSelectedBinding811
import JonesRec.Holonomic.ThirdSourceTensorCanonicalBinding811
namespace JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR1C6.SourceBindings
open Fractions ThirdSourceTensorSelectedBinding811 ThirdSourceTensorCanonicalBinding811
noncomputable section
variable {K : Type*} [Field K]
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000
theorem selected11 (v N Y Z : K) : coreSelected v N Y 11 6 = c v N Z Y 0/d v N Z Y 0 := by
  change ThirdSourceMoments811.literalShape v N Y 1 = _
  simp [ThirdSourceMoments811.literalShape,ThirdSourceMoments811.literalNumerator,
    ThirdSourceMoments811.literalDenominator,c,d,Recon.PolynomialCircuit.eval,
    sub_eq_add_neg,mul_assoc,add_assoc]
#print axioms selected11
theorem selected32 (v N Y Z : K) : coreSelected v N Y 32 6 = c v N Z Y 1/d v N Z Y 1 := by
  change ThirdSourceMoments811.literalShape v N Y 2 = _
  simp [ThirdSourceMoments811.literalShape,ThirdSourceMoments811.literalNumerator,
    ThirdSourceMoments811.literalDenominator,c,d,Recon.PolynomialCircuit.eval,
    sub_eq_add_neg,mul_assoc,add_assoc]
#print axioms selected32
theorem selected49 (v N Y Z : K) : coreSelected v N Y 49 6 = c v N Z Y 2/d v N Z Y 2 := by
  change ThirdSourceMoments811.literalShape v N Y 3 = _
  simp [ThirdSourceMoments811.literalShape,ThirdSourceMoments811.literalNumerator,
    ThirdSourceMoments811.literalDenominator,c,d,Recon.PolynomialCircuit.eval,
    sub_eq_add_neg,mul_assoc,add_assoc]
#print axioms selected49
theorem denominator3 (v N Z Y : K) : d v N Z Y 3=Z*(v^2*Y-1)^2 := by
  norm_num [d,Recon.PolynomialCircuit.eval,Matrix.cons_val_four,Matrix.cons_val_three,Matrix.cons_val_two,Fin.succ]
  ring!
#print axioms denominator3
theorem denominator4 (v N Z Y : K) : d v N Z Y 4=Z*N^2*(v^2*Y-1)^2*(v^4*N^2*Y-1) := by
  norm_num [d,Recon.PolynomialCircuit.eval,Matrix.cons_val_four,Matrix.cons_val_three,Matrix.cons_val_two,Fin.succ]
  ring!
#print axioms denominator4
theorem weight66 (v N Y Z : K) (ho : ThirdSourceIndex811.Regular v N 1 Z)
    (hm : ThirdSourceMoments811.Regular v N Y) (hy : Y≠0) :
    coreWeight 0 v N Y Z 6 6=c v N Z Y 3/d v N Z Y 3 := by
  change SecondSourceTwoPrimitiveCanceled811.weightedIndex 0 v N Y *
    RankFourPrimitive811.topMultiplier v N Y * ThirdSourceIndex811.nodeFlat v N Z Y 0 0 - SecondSourceTwoPrimitive811.primitive 0 v N Y = _
  rw [denominator3]
  norm_num [SecondSourceTwoPrimitiveCanceled811.weightedIndex,RankFourPrimitive811.topMultiplier,
    SecondSourceDirectVolume811.topCoefficient,ThirdSourceIndex811.nodeFlat,ChannelState811.upper,
    SecondSourceTwoPrimitive811.primitive,c,Recon.PolynomialCircuit.eval,
    Matrix.cons_val_four,Matrix.cons_val_three,Matrix.cons_val_two,Fin.succ]
  field_simp [ho.v_ne,ho.N_ne,ho.x3_ne,ho.quantum,ho.color3,hm.self,hm.mixed,hy] <;> ring!
#print axioms weight66
theorem weight26 (v N Y Z : K) (ho : ThirdSourceIndex811.Regular v N 1 Z)
    (hm : ThirdSourceMoments811.Regular v N Y) (hy : Y≠0) :
    coreWeight 1 v N Y Z 2 6=c v N Z Y 4/d v N Z Y 4 := by
  change SecondSourceTwoPrimitiveCanceled811.weightedIndex 1 v N Y *
    (SecondSourceDirectVolume811.topCoefficient v N Y*(v^2*N^2-1/(v^4*N^2))) * ThirdSourceIndex811.nodeFlat v N Z Y 0 0 - 0 = _
  rw [denominator4]
  norm_num [SecondSourceTwoPrimitiveCanceled811.weightedIndex,RankFourPrimitive811.topMultiplier,
    SecondSourceDirectVolume811.topCoefficient,ThirdSourceIndex811.nodeFlat,ChannelState811.upper,
    SecondSourceTwoPrimitive811.primitive,c,Recon.PolynomialCircuit.eval,
    Matrix.cons_val_four,Matrix.cons_val_three,Matrix.cons_val_two,Fin.succ]
  field_simp [ho.v_ne,ho.N_ne,ho.x3_ne,ho.quantum,ho.color3,hm.self,hm.mixed,hy] <;> ring!
#print axioms weight26
end
end JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR1C6.SourceBindings
