import JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR18C5.Fractions
import JonesRec.Holonomic.ThirdSourceTensorCanonicalBinding811
namespace JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR18C5.WeightBindings
open Fractions ThirdSourceTensorCanonicalBinding811 FirstK2CoefficientRecipes811 SecondSourceTwoPrimitiveCanceled811
noncomputable section
variable {K : Type*} [Field K]
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

theorem actual_weight15 (v N Y Z : K) (hOuter : ThirdSourceIndex811.Regular v N 1 Z)
    (hMoment : ThirdSourceMoments811.Regular v N Y) (hY : Y≠0) :
    coreWeight 1 v N Y Z 1 5 = -(v^2*N^2-Y)^2/(v^2*N^4*(v^2*Y-1)^2*(v^6*N^4-1)) := by
  change (-numerator2 v N Y/(v^2*Y*N^2*reducedDenominator2 v N Y)) *
    ((v^2*N^2-Y)*(v^4*N^2*Y-1)/(N^2*Y*v*(v^2-1)^2)) - 0 = _
  rw [sub_zero]
  unfold reducedDenominator2 numerator2
  field_simp [hOuter.v_ne,hOuter.N_ne,hY,hOuter.quantum,hOuter.color3,hMoment.self,hMoment.mixed]
  ring_nf
  have hm : -1+Y*v^4*N^2≠0 := by
    convert hMoment.mixed using 1 <;> ring
  field_simp [hm]
  ring

theorem actual_weight35 (v N Y Z : K) (hOuter : ThirdSourceIndex811.Regular v N 1 Z)
    (hMoment : ThirdSourceMoments811.Regular v N Y) (hY : Y≠0) :
    coreWeight 1 v N Y Z 3 5 =
      -v^2*(v^2*N^2-1)*(v^2*N^2-Y)^2/(N^2*(v^2*Y-1)^2*(v^6*N^4-1)) := by
  change (-Y*(v^2-1)^4/(v^2*(v^2*Y-1)^2*(v^4*N^2*Y-1))) *
    (-(-v^5*(v^2*N^2-1)*(v^2*N^2-Y)/((v^2-1)^2*(v^6*N^4-1)))) *
    ((v^2*N^2-Y)*(v^4*N^2*Y-1)/(N^2*Y*v*(v^2-1)^2)) - 0 = _
  rw [sub_zero]
  field_simp [hOuter.v_ne,hOuter.N_ne,hY,hOuter.quantum,hOuter.color3,hMoment.self,hMoment.mixed]
  ring_nf
  have hm : -1+Y*v^4*N^2≠0 := by
    convert hMoment.mixed using 1 <;> ring
  have hsmall : 1-Y*v^2*2+Y^2*v^4≠0 := by
    convert pow_ne_zero 2 hMoment.self using 1 <;> ring
  have hbig : -1+Y*v^2*2+Y*v^4*N^2-Y^2*v^4-Y^2*v^6*N^2*2+Y^3*v^8*N^2≠0 := by
    convert mul_ne_zero (pow_ne_zero 2 hMoment.self) hMoment.mixed using 1 <;> ring
  field_simp [hm,hsmall,hbig]
  ring

theorem fraction_weight15 (v N Z Y : K) (hOuter : ThirdSourceIndex811.Regular v N 1 Z)
    (hMoment : ThirdSourceMoments811.Regular v N Y) (hY : Y≠0) :
    c v N Z Y 1/d v N Z Y 1=coreWeight 1 v N Y Z 1 5 := by
  rw [actual_weight15 v N Y Z hOuter hMoment hY]
  dsimp [c,d,Recon.PolynomialCircuit.eval]
  congr 1 <;> ring!

theorem fraction_weight35 (v N Z Y : K) (hOuter : ThirdSourceIndex811.Regular v N 1 Z)
    (hMoment : ThirdSourceMoments811.Regular v N Y) (hY : Y≠0) :
    c v N Z Y 2/d v N Z Y 2=coreWeight 1 v N Y Z 3 5 := by
  rw [actual_weight35 v N Y Z hOuter hMoment hY]
  dsimp [c,d,Recon.PolynomialCircuit.eval]
  congr 1 <;> ring!
#print axioms actual_weight15
#print axioms actual_weight35
#print axioms fraction_weight15
#print axioms fraction_weight35
end
end JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR18C5.WeightBindings
