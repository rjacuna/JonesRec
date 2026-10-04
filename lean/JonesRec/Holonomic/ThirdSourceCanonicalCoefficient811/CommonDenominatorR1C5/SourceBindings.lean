import JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR1C5.Fractions
import JonesRec.Holonomic.ThirdSourceTensorSelectedBinding811
import JonesRec.Holonomic.ThirdSourceTensorCanonicalBinding811
namespace JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR1C5.SourceBindings
open Fractions ThirdSourceTensorSelectedBinding811 ThirdSourceTensorCanonicalBinding811
noncomputable section
variable {K : Type*} [Field K]
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000
private theorem cons_val_five {α : Type*} {m : ℕ} (x : α)
    (u : Fin m.succ.succ.succ.succ.succ → α) :
    Matrix.vecCons x u 5 = Matrix.vecHead (Matrix.vecTail (Matrix.vecTail (Matrix.vecTail (Matrix.vecTail u)))) := rfl

theorem selected10 (v N Y Z : K) : coreSelected v N Y 10 5 = c v N Z Y 0/d v N Z Y 0 := by
  change ThirdSourceMoments811.literalShape v N Y 1 = _
  simp [ThirdSourceMoments811.literalShape,ThirdSourceMoments811.literalNumerator,
    ThirdSourceMoments811.literalDenominator,c,d,Recon.PolynomialCircuit.eval,
    sub_eq_add_neg,mul_assoc,add_assoc]
#print axioms selected10
theorem selected48 (v N Y Z : K) : coreSelected v N Y 48 5 = c v N Z Y 1/d v N Z Y 1 := by
  change ThirdSourceMoments811.literalShape v N Y 3 = _
  simp [ThirdSourceMoments811.literalShape,ThirdSourceMoments811.literalNumerator,
    ThirdSourceMoments811.literalDenominator,c,d,Recon.PolynomialCircuit.eval,
    sub_eq_add_neg,mul_assoc,add_assoc]
#print axioms selected48
theorem denominator2 (v N Z Y : K) : d v N Z Y 2=Z*N^2*(v^2*Y-1)^2*(v^6*N^4-1) := by
  norm_num [d,Recon.PolynomialCircuit.eval,cons_val_five,Matrix.cons_val_four,Matrix.cons_val_three,Matrix.cons_val_two,Matrix.cons_val,Fin.succ]
  ring!
#print axioms denominator2
theorem denominator3 (v N Z Y : K) : d v N Z Y 3=N^2*(v^2*Y-1)^2 := by
  norm_num [d,Recon.PolynomialCircuit.eval,cons_val_five,Matrix.cons_val_four,Matrix.cons_val_three,Matrix.cons_val_two,Matrix.cons_val,Fin.succ]
  ring!
#print axioms denominator3
theorem denominator4 (v N Z Y : K) : d v N Z Y 4=Z*N^2*(v^2*Y-1)^2*(v^6*N^4-1)^2*(v^4*N^2*Y-1) := by
  norm_num [d,Recon.PolynomialCircuit.eval,cons_val_five,Matrix.cons_val_four,Matrix.cons_val_three,Matrix.cons_val_two,Matrix.cons_val,Fin.succ]
  ring!
#print axioms denominator4
theorem denominator5 (v N Z Y : K) : d v N Z Y 5=N^4*v^4*(v^2*Y-1)^2 := by
  norm_num [d,Recon.PolynomialCircuit.eval,cons_val_five,Matrix.cons_val_four,Matrix.cons_val_three,Matrix.cons_val_two,Matrix.cons_val,Fin.succ]
  ring!
#print axioms denominator5
theorem weight0_45 (v N Y Z : K) (ho : ThirdSourceIndex811.Regular v N 1 Z)
    (hm : ThirdSourceMoments811.Regular v N Y) (hy : Y≠0) :
    coreWeight 0 v N Y Z 4 5=c v N Z Y 2/d v N Z Y 2 := by
  change SecondSourceTwoPrimitiveCanceled811.weightedIndex 0 v N Y *
    RankFourPrimitive811.topMultiplier v N Y * ThirdSourceIndex811.nodeFlat v N Z Y 0 1 - 0 = _
  rw [denominator2]
  norm_num [SecondSourceTwoPrimitiveCanceled811.weightedIndex,RankFourPrimitive811.topMultiplier,
    SecondSourceDirectVolume811.topCoefficient,ThirdSourceIndex811.nodeFlat,ChannelState811.upper,
    SecondSourceTwoPrimitive811.primitive,c,Recon.PolynomialCircuit.eval,
    cons_val_five,Matrix.cons_val_four,Matrix.cons_val_three,Matrix.cons_val_two,Matrix.cons_val,Fin.succ]
  field_simp [ho.v_ne,ho.N_ne,ho.x3_ne,ho.quantum,ho.color3,hm.self,hm.mixed,hy] <;> ring!
#print axioms weight0_45
theorem weight0_55 (v N Y Z : K) (ho : ThirdSourceIndex811.Regular v N 1 Z)
    (hm : ThirdSourceMoments811.Regular v N Y) (hy : Y≠0) :
    coreWeight 0 v N Y Z 5 5=c v N Z Y 3/d v N Z Y 3 := by
  change SecondSourceTwoPrimitiveCanceled811.weightedIndex 0 v N Y *
    RankFourPrimitive811.topMultiplier v N Y * ThirdSourceIndex811.nodeFlat v N Z Y 1 1 - SecondSourceTwoPrimitive811.primitive 0 v N Y = _
  rw [denominator3]
  norm_num [SecondSourceTwoPrimitiveCanceled811.weightedIndex,RankFourPrimitive811.topMultiplier,
    SecondSourceDirectVolume811.topCoefficient,ThirdSourceIndex811.nodeFlat,ChannelState811.upper,
    SecondSourceTwoPrimitive811.primitive,c,Recon.PolynomialCircuit.eval,
    cons_val_five,Matrix.cons_val_four,Matrix.cons_val_three,Matrix.cons_val_two,Matrix.cons_val,Fin.succ]
  field_simp [ho.v_ne,ho.N_ne,ho.x3_ne,ho.quantum,ho.color3,hm.self,hm.mixed,hy] <;> ring!
#print axioms weight0_55
theorem weight1_25 (v N Y Z : K) (ho : ThirdSourceIndex811.Regular v N 1 Z)
    (hm : ThirdSourceMoments811.Regular v N Y) (hy : Y≠0) :
    coreWeight 1 v N Y Z 2 5=c v N Z Y 4/d v N Z Y 4 := by
  change SecondSourceTwoPrimitiveCanceled811.weightedIndex 1 v N Y *
    (-SecondSourceDirectVolume811.topCoefficient v N Y) * ThirdSourceIndex811.nodeFlat v N Z Y 0 1 - 0 = _
  rw [denominator4]
  norm_num [SecondSourceTwoPrimitiveCanceled811.weightedIndex,RankFourPrimitive811.topMultiplier,
    SecondSourceDirectVolume811.topCoefficient,ThirdSourceIndex811.nodeFlat,ChannelState811.upper,
    SecondSourceTwoPrimitive811.primitive,c,Recon.PolynomialCircuit.eval,
    cons_val_five,Matrix.cons_val_four,Matrix.cons_val_three,Matrix.cons_val_two,Matrix.cons_val,Fin.succ]
  field_simp [ho.v_ne,ho.N_ne,ho.x3_ne,ho.quantum,ho.color3,hm.self,hm.mixed,hy] <;> ring!
#print axioms weight1_25
theorem weight1_55 (v N Y Z : K) (ho : ThirdSourceIndex811.Regular v N 1 Z)
    (hm : ThirdSourceMoments811.Regular v N Y) (hy : Y≠0) :
    coreWeight 1 v N Y Z 5 5=c v N Z Y 5/d v N Z Y 5 := by
  change SecondSourceTwoPrimitiveCanceled811.weightedIndex 1 v N Y *
    RankFourPrimitive811.topMultiplier v N Y * ThirdSourceIndex811.nodeFlat v N Z Y 1 1 - SecondSourceTwoPrimitive811.primitive 1 v N Y = _
  rw [denominator5]
  norm_num [SecondSourceTwoPrimitiveCanceled811.weightedIndex,RankFourPrimitive811.topMultiplier,
    SecondSourceDirectVolume811.topCoefficient,ThirdSourceIndex811.nodeFlat,ChannelState811.upper,
    SecondSourceTwoPrimitive811.primitive,c,Recon.PolynomialCircuit.eval,
    cons_val_five,Matrix.cons_val_four,Matrix.cons_val_three,Matrix.cons_val_two,Matrix.cons_val,Fin.succ]
  have hquad : 1-v^2*Y*2+v^4*Y^2 ≠ 0 := by
    convert pow_ne_zero 2 hm.self using 1 <;> ring
  field_simp [ho.v_ne,ho.N_ne,ho.x3_ne,ho.quantum,ho.color3,hm.self,hm.mixed,hy,hquad]
  ring_nf <;> field_simp [hquad] <;> ring!
#print axioms weight1_55
end
end JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR1C5.SourceBindings
