import JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR1C3.Fractions
import JonesRec.Holonomic.ThirdSourceTensorR2C5Actual811
import JonesRec.Holonomic.ThirdSourceTensorSelectedBinding811
import JonesRec.Holonomic.ThirdSourceTensorCanonicalBinding811
namespace JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR1C3.SourceBindings
open Fractions ThirdSourceTensorSelectedBinding811 ThirdSourceTensorCanonicalBinding811
noncomputable section
variable {K : Type*} [Field K]
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000

theorem selected8 (v N Y Z : K) : coreSelected v N Y 8 3 = c v N Z Y 0 / d v N Z Y 0 := by
  change ThirdSourceMoments811.literalShape v N Y 1 = _
  simp [ThirdSourceMoments811.literalShape,ThirdSourceMoments811.literalNumerator,ThirdSourceMoments811.literalDenominator,c,d,Recon.PolynomialCircuit.eval,sub_eq_add_neg,mul_assoc]
theorem selected30 (v N Y Z : K) : coreSelected v N Y 30 3 = c v N Z Y 1 / d v N Z Y 1 := by
  change ThirdSourceMoments811.literalShape v N Y 2 = _
  simp [ThirdSourceMoments811.literalShape,ThirdSourceMoments811.literalNumerator,ThirdSourceMoments811.literalDenominator,c,d,Recon.PolynomialCircuit.eval,sub_eq_add_neg,mul_assoc]
theorem denominator2 (v N Y Z : K) : d v N Z Y 2 = v^4*N^4*Z*Y*(v^2*Y-1)*(v^4*N^2*Y-1)*(v^6*N^4-1) := by
  simp [d,Recon.PolynomialCircuit.eval,Matrix.cons_val_three,Matrix.cons_val_two]
  ring!
theorem weight23 (v N Y Z : K)
    (ho : ThirdSourceIndex811.Regular v N 1 Z)
    (hm : ThirdSourceMoments811.Regular v N Y) (hY : Y ≠ 0) :
    coreWeight 1 v N Y Z 2 3 = c v N Z Y 2 / d v N Z Y 2 := by
  change SecondSourceTwoPrimitiveCanceled811.weightedIndex 1 v N Y *
    SecondSourceDirectVolume811.mixedCoefficient v N Y *
    ThirdSourceIndex811.nodeFlat v N Z Y 0 1 - 0 =
    c v N Z Y 2 / d v N Z Y 2
  rw [denominator2]
  norm_num [SecondSourceTwoPrimitiveCanceled811.weightedIndex,SecondSourceDirectVolume811.mixedCoefficient,
    ThirdSourceIndex811.nodeFlat,ChannelState811.upper,SecondSourceTwoPrimitive811.primitive,
    c,Recon.PolynomialCircuit.eval,Matrix.cons_val_three,Matrix.cons_val_two,Matrix.cons_val_four,Fin.succ]
  have hb : 1-Y*v^2-Y*v^4*N^2+Y^2*v^6*N^2 ≠ 0 := by
    convert mul_ne_zero hm.self hm.mixed using 1 <;> ring
  field_simp [hb,ho.v_ne,ho.N_ne,ho.x3_ne,ho.quantum,hm.self,hm.mixed,hY,ho.color3]
  ring_nf <;> field_simp [hb] <;> ring!
theorem target (v N Y Z : K) (ho : ThirdSourceIndex811.Regular v N 1 Z) (hY : Y ≠ 0) :
    c v N Z Y 3 / d v N Z Y 3 = ThirdSourceTensorNodeAffine811.b1 v N Z / Y := by
  have hd : d v N Z Y 3=Y*(N^2-Z)*(v^2*Z-1)^2*(v^6*N^4-1) := by
    simp [d,Recon.PolynomialCircuit.eval,Matrix.cons_val_three,Matrix.cons_val_two,
      Matrix.cons_val_one,Matrix.cons_val_zero]
    ring!
  rw [hd]
  simp [c,Recon.PolynomialCircuit.eval,Matrix.cons_val_three,Matrix.cons_val_two,
    ThirdSourceTensorNodeAffine811.b1,ThirdSourceIndex811.indexFactor,
    ThirdSourceIndex811.leafFlat,ChannelState811.upper]
  field_simp [ho.v_ne,ho.N_ne,ho.x3_ne,ho.quantum,ho.self,ho.mixed,ho.interior,ho.color3,hY] <;> ring

#print axioms target
#print axioms selected8
#print axioms selected30
#print axioms denominator2
#print axioms weight23
end
end JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR1C3.SourceBindings
