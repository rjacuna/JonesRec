import JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR1C2.Fractions
import JonesRec.Holonomic.ThirdSourceTensorR2C4Actual811
import JonesRec.Holonomic.ThirdSourceTensorSelectedBinding811
import JonesRec.Holonomic.ThirdSourceTensorCanonicalBinding811
namespace JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR1C2.SourceBindings
open Fractions ThirdSourceTensorSelectedBinding811 ThirdSourceTensorCanonicalBinding811
noncomputable section
variable {K : Type*} [Field K]
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000

theorem selected1 (v N Y Z : K) : coreSelected v N Y 1 2 = c v N Z Y 0 / d v N Z Y 0 := by
  change ThirdSourceMoments811.literalShape v N Y 0 = _
  simp [ThirdSourceMoments811.literalShape,ThirdSourceMoments811.literalNumerator,ThirdSourceMoments811.literalDenominator,c,d,Recon.PolynomialCircuit.eval,sub_eq_add_neg,mul_assoc]
theorem selected7 (v N Y Z : K) : coreSelected v N Y 7 2 = c v N Z Y 1 / d v N Z Y 1 := by
  change ThirdSourceMoments811.literalShape v N Y 1 = _
  simp [ThirdSourceMoments811.literalShape,ThirdSourceMoments811.literalNumerator,ThirdSourceMoments811.literalDenominator,c,d,Recon.PolynomialCircuit.eval,sub_eq_add_neg,mul_assoc]
theorem selected29 (v N Y Z : K) : coreSelected v N Y 29 2 = c v N Z Y 2 / d v N Z Y 2 := by
  change ThirdSourceMoments811.literalShape v N Y 2 = _
  simp [ThirdSourceMoments811.literalShape,ThirdSourceMoments811.literalNumerator,ThirdSourceMoments811.literalDenominator,c,d,Recon.PolynomialCircuit.eval,sub_eq_add_neg,mul_assoc]
theorem denominator3 (v N Y Z : K) : d v N Z Y 3 = v^2*N^2*Z*Y*(v^2*Y-1)*(v^4*N^2*Y-1) := by
  simp [d,Recon.PolynomialCircuit.eval,Matrix.cons_val_three,Matrix.cons_val_two]
  ring!
theorem weight22 (v N Y Z : K)
    (ho : ThirdSourceIndex811.Regular v N 1 Z)
    (hm : ThirdSourceMoments811.Regular v N Y) (hY : Y ≠ 0) :
    coreWeight 1 v N Y Z 2 2 = c v N Z Y 3 / d v N Z Y 3 := by
  change SecondSourceTwoPrimitiveCanceled811.weightedIndex 1 v N Y *
    SecondSourceDirectVolume811.mixedCoefficient v N Y *
    ThirdSourceIndex811.nodeFlat v N Z Y 0 0 - SecondSourceTwoPrimitive811.primitive 1 v N Y =
    c v N Z Y 3 / d v N Z Y 3
  rw [denominator3]
  norm_num [SecondSourceTwoPrimitiveCanceled811.weightedIndex,SecondSourceDirectVolume811.mixedCoefficient,
    ThirdSourceIndex811.nodeFlat,ChannelState811.upper,SecondSourceTwoPrimitive811.primitive,
    c,Recon.PolynomialCircuit.eval,Matrix.cons_val_three,Matrix.cons_val_two,Matrix.cons_val_four,Fin.succ]
  have hb : 1-Y*v^2-Y*v^4*N^2+Y^2*v^6*N^2 ≠ 0 := by
    convert mul_ne_zero hm.self hm.mixed using 1 <;> ring
  field_simp [hb,ho.v_ne,ho.N_ne,ho.x3_ne,ho.quantum,hm.self,hm.mixed,hY]
  ring_nf
  field_simp [hb] <;> ring!
theorem target (v N Y Z : K) (ho : ThirdSourceIndex811.Regular v N 1 Z) (hY : Y ≠ 0) :
    c v N Z Y 4 / d v N Z Y 4 = ThirdSourceTensorNodeAffine811.a1 v N Z / Y := by
  calc
    _ = ThirdSourceTensorR2C4Arithmetic811.right_numerator4 v N Y Z /
      ThirdSourceTensorR2C4Arithmetic811.right_denominator4 v N Y Z := by
      congr 1 <;> norm_num [c,d,ThirdSourceTensorR2C4Arithmetic811.right_numerator4,
        ThirdSourceTensorR2C4Arithmetic811.right_denominator4,ThirdSourceTensorR2C4Arithmetic811.xs,
        Recon.PolynomialCircuit.eval,Matrix.cons_val_four,Matrix.cons_val_three,Matrix.cons_val_two] <;> ring!
    _ = _ := ThirdSourceTensorR2C4Actual811.actual_target v N Y Z ho hY
#print axioms target
#print axioms selected1
#print axioms selected7
#print axioms selected29
#print axioms denominator3
#print axioms weight22
end
end JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR1C2.SourceBindings
