import JonesRec.Holonomic.ThirdSourceTensorUnitWeight19Numerator811
import JonesRec.Holonomic.ThirdSourceTensorUnitWeight15Scalar811
namespace JonesRec.Holonomic.ThirdSourceTensorUnitWeight19Scalar811
open FirstK2CoefficientRecipes811 SecondSourceTwoPrimitiveCanceled811
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000
theorem cancel9 (v N Y s m u c L t : K)
    (hv : v≠0) (hN : N≠0) (hY : Y≠0) (hs : s≠0) (hm : m≠0) (hu : u≠0) (hL : L≠0) :
    (-(-v*Y^2*N^2*u^2*c^2*t)/(v^2*Y*N^2*(-s^2*L^2*m)))*
      (t*m/(N^2*Y*v*u^2)) = -c^2*t^2/(N^2*v^2*s^2*L^2) := by
  field_simp [hv,hN,hY,hs,hm,hu,hL] <;> ring
#print axioms cancel9

theorem scalar119 (v N Y Z : K) (ho : ThirdSourceIndex811.Regular v N 1 Z)
    (hm : ThirdSourceMoments811.Regular v N Y) (hY : Y≠0) :
    weightedCoefficient9 1 v N Y*ThirdSourceIndex811.nodeFlat v N Z Y 1 1-0 =
    -(v^4*N^2-1)^2*(v^2*N^2-Y)^2/(N^2*v^2*(v^2*Y-1)^2*(v^6*N^4-1)^2) := by
  change (-numerator9 v N Y/(v^2*Y*N^2*reducedDenominator9 v N Y))*
      ((v^2*N^2-Y)*(v^4*N^2*Y-1)/(N^2*Y*v*(v^2-1)^2))-0 = _
  rw [ThirdSourceTensorUnitWeight19Numerator811.factor9]
  simp only [reducedDenominator9,pow_zero,mul_one,sub_zero]
  simpa only [neg_mul,mul_assoc,one_mul] using cancel9 v N Y (v^2*Y-1) (v^4*N^2*Y-1) (v^2-1)
    (v^4*N^2-1) (v^6*N^4-1) (v^2*N^2-Y) ho.v_ne ho.N_ne hY hm.self hm.mixed ho.quantum ho.color3
#print axioms scalar119

theorem reduced919 (v N Y : K) (hv : v≠0) (hN : N≠0) (hY : Y≠0)
    (hs : v^2*Y-1≠0) (hm : v^4*N^2*Y-1≠0) (hc : v^6*N^4-1≠0)
    (hc1 : v^2*N^2-1≠0) (hc2 : v^4*N^2-1≠0) :
    weightedCoefficient13 1 v N Y-weightedCoefficient14 1 v N Y*RankFourPrimitive811.gSelf v N =
    -Y*(v^2-1)^2*(v^4*N^2-1)^2*(v^2*N^2-Y)/(v*(v^2*Y-1)^2*(v^6*N^4-1)*(v^4*N^2*Y-1)) := by
  change -numerator13 v N Y/(v^2*Y*N^2*reducedDenominator13 v N Y)-
    (-numerator14 v N Y/(v^2*Y*N^2*reducedDenominator14 v N Y))*_ = _
  rw [ThirdSourceTensorUnitWeight19Numerator811.factor13,ThirdSourceTensorUnitWeight15Numerator811.factor14]
  unfold reducedDenominator13 reducedDenominator14 RankFourPrimitive811.gSelf
  field_simp [hv,hN,hY,hs,hm,hc,hc1,hc2] <;> ring
#print axioms reduced919

theorem cancel13 (v N Y s m u c L t : K)
    (hv : v≠0) (hN : N≠0) (hY : Y≠0) (hs : s≠0) (hm : m≠0) (hu : u≠0) (hL : L≠0) :
    (-Y*u^2*c^2*t/(v*s^2*L*m))*(t*m/(N^2*Y*v*u^2)) =
    -c^2*t^2/(N^2*v^2*s^2*L) := by
  field_simp [hv,hN,hY,hs,hm,hu,hL] <;> ring
#print axioms cancel13

theorem scalar919 (v N Y Z : K) (ho : ThirdSourceIndex811.Regular v N 1 Z)
    (hm : ThirdSourceMoments811.Regular v N Y) (hY : Y≠0)
    (hc1 : v^2*N^2-1≠0) (hc2 : v^4*N^2-1≠0) :
    (weightedCoefficient13 1 v N Y-weightedCoefficient14 1 v N Y*RankFourPrimitive811.gSelf v N)*
      ThirdSourceIndex811.nodeFlat v N Z Y 1 1-0 =
    -(v^4*N^2-1)^2*(v^2*N^2-Y)^2/(N^2*v^2*(v^2*Y-1)^2*(v^6*N^4-1)) := by
  rw [reduced919 v N Y ho.v_ne ho.N_ne hY hm.self hm.mixed ho.color3 hc1 hc2]
  change (-Y*(v^2-1)^2*(v^4*N^2-1)^2*(v^2*N^2-Y)/(v*(v^2*Y-1)^2*(v^6*N^4-1)*(v^4*N^2*Y-1)))*
      ((v^2*N^2-Y)*(v^4*N^2*Y-1)/(N^2*Y*v*(v^2-1)^2))-0 = _
  simpa only [sub_zero,mul_assoc,neg_mul] using cancel13 v N Y (v^2*Y-1) (v^4*N^2*Y-1)
    (v^2-1) (v^4*N^2-1) (v^6*N^4-1) (v^2*N^2-Y)
    ho.v_ne ho.N_ne hY hm.self hm.mixed ho.quantum ho.color3
#print axioms scalar919
end
end JonesRec.Holonomic.ThirdSourceTensorUnitWeight19Scalar811
