import JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR1C7.Fractions
import JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR1C5.SourceBindings
namespace JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR1C7.SourceBindings
open Fractions ThirdSourceTensorSelectedBinding811 ThirdSourceTensorCanonicalBinding811
noncomputable section
variable {K : Type*} [Field K]
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000
theorem selected12 (v N Y Z : K) : coreSelected v N Y 12 7=c v N Z Y 0/d v N Z Y 0 := by
  change coreSelected v N Y 10 5=CommonDenominatorR1C5.Fractions.c v N Z Y 0/CommonDenominatorR1C5.Fractions.d v N Z Y 0
  exact CommonDenominatorR1C5.SourceBindings.selected10 v N Y Z
#print axioms selected12
theorem selected50 (v N Y Z : K) : coreSelected v N Y 50 7=c v N Z Y 1/d v N Z Y 1 := by
  change coreSelected v N Y 48 5=CommonDenominatorR1C5.Fractions.c v N Z Y 1/CommonDenominatorR1C5.Fractions.d v N Z Y 1
  exact CommonDenominatorR1C5.SourceBindings.selected48 v N Y Z
#print axioms selected50
theorem weight0_67 (v N Y Z : K) (ho : ThirdSourceIndex811.Regular v N 1 Z)
    (hm : ThirdSourceMoments811.Regular v N Y) (hy : Y≠0) :
    coreWeight 0 v N Y Z 6 7=c v N Z Y 2/d v N Z Y 2 := by
  change coreWeight 0 v N Y Z 4 5=CommonDenominatorR1C5.Fractions.c v N Z Y 2/CommonDenominatorR1C5.Fractions.d v N Z Y 2
  exact CommonDenominatorR1C5.SourceBindings.weight0_45 v N Y Z ho hm hy
#print axioms weight0_67
theorem weight0_77 (v N Y Z : K) (ho : ThirdSourceIndex811.Regular v N 1 Z)
    (hm : ThirdSourceMoments811.Regular v N Y) (hy : Y≠0) :
    coreWeight 0 v N Y Z 7 7=c v N Z Y 3/d v N Z Y 3 := by
  change coreWeight 0 v N Y Z 5 5=CommonDenominatorR1C5.Fractions.c v N Z Y 3/CommonDenominatorR1C5.Fractions.d v N Z Y 3
  exact CommonDenominatorR1C5.SourceBindings.weight0_55 v N Y Z ho hm hy
#print axioms weight0_77
theorem weight1_77 (v N Y Z : K) (ho : ThirdSourceIndex811.Regular v N 1 Z)
    (hm : ThirdSourceMoments811.Regular v N Y) (hy : Y≠0) :
    coreWeight 1 v N Y Z 7 7=c v N Z Y 5/d v N Z Y 5 := by
  change coreWeight 1 v N Y Z 5 5=CommonDenominatorR1C5.Fractions.c v N Z Y 5/CommonDenominatorR1C5.Fractions.d v N Z Y 5
  exact CommonDenominatorR1C5.SourceBindings.weight1_55 v N Y Z ho hm hy
#print axioms weight1_77
theorem denominator4 (v N Z Y : K) : d v N Z Y 4=
    Z*v^2*N^4*(v^2*Y-1)^2*(v^6*N^4-1)*(v^4*N^2*Y-1) := by
  norm_num [d,Recon.PolynomialCircuit.eval,Matrix.cons_val_four,Matrix.cons_val_three,Matrix.cons_val_two,Fin.succ]
  ring!
#print axioms denominator4

theorem weight1_27 (v N Y Z : K) (ho : ThirdSourceIndex811.Regular v N 1 Z)
    (hm : ThirdSourceMoments811.Regular v N Y) (hy : Y≠0) :
    coreWeight 1 v N Y Z 2 7=c v N Z Y 4/d v N Z Y 4 := by
  change SecondSourceTwoPrimitiveCanceled811.weightedIndex 1 v N Y *
    (SecondSourceDirectVolume811.topCoefficient v N Y*(v^2*N^2-1/(v^4*N^2))) *
      ThirdSourceIndex811.nodeFlat v N Z Y 0 1 - 0 = _
  rw [denominator4]
  norm_num [SecondSourceTwoPrimitiveCanceled811.weightedIndex,RankFourPrimitive811.topMultiplier,
    SecondSourceDirectVolume811.topCoefficient,ThirdSourceIndex811.nodeFlat,ChannelState811.upper,
    SecondSourceTwoPrimitive811.primitive,c,Recon.PolynomialCircuit.eval,
    Matrix.cons_val_four,Matrix.cons_val_three,Matrix.cons_val_two,Fin.succ]
  field_simp [ho.v_ne,ho.N_ne,ho.x3_ne,ho.quantum,ho.color3,hm.self,hm.mixed,hy] <;> ring!
#print axioms weight1_27
end
end JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR1C7.SourceBindings
