import JonesRec.Holonomic.ThirdSourceTensorUnitWeight15Numerator811
import JonesRec.Holonomic.SecondSourceTwoPrimitiveCanceled811
import JonesRec.Holonomic.ThirdSourceMoments811
namespace JonesRec.Holonomic.ThirdSourceTensorUnitWeight21Scalar811
open FirstK2CoefficientRecipes811 SecondSourceTwoPrimitiveCanceled811
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 500000
set_option maxRecDepth 100000
theorem birth_fraction (v N : K) : RankFourPrimitiveBinding811.literalBirth v N =
    v^9*N^4*(v^2-1)/((v^2*N^2-1)*(v^4*N^2-1)^2) := by
  unfold RankFourPrimitiveBinding811.literalBirth
  rw [RankFourPrimitive811.literal_denominator]
  unfold RankFourPrimitive811.common
  rw [div_neg_eq_neg_div,← neg_div]
  congr 1
  ring
#print axioms birth_fraction

theorem cancel_birth (v N Y s m u c1 c2 L t : K)
    (hv : v≠0) (hN : N≠0) (hY : Y≠0) (hs : s≠0) (hm : m≠0) (hu : u≠0)
    (hc1 : c1≠0) (hc2 : c2≠0) (hL : L≠0) :
    (-(-N^2*Y^2*u^2*c1*c2^2*t/(v^2*Y*N^2*(-v*s^2*L*m)))*
      (v^9*N^4*u/(c1*c2^2)))*(t*m/(N^2*Y*v*u^2)) =
    -v^5*N^2*u*t^2/(s^2*L) := by
  field_simp [hv,hN,hY,hs,hm,hu,hc1,hc2,hL] <;> ring
#print axioms cancel_birth

theorem scalar921 (v N Y Z : K) (ho : ThirdSourceIndex811.Regular v N 1 Z)
    (hm : ThirdSourceMoments811.Regular v N Y) (hY : Y≠0)
    (hc1 : v^2*N^2-1≠0) (hc2 : v^4*N^2-1≠0) :
    (-weightedCoefficient14 1 v N Y*RankFourPrimitiveBinding811.literalBirth v N)*
      ThirdSourceIndex811.nodeFlat v N Z Y 1 1-0 =
    -v^5*N^2*(v^2-1)*(v^2*N^2-Y)^2/((v^2*Y-1)^2*(v^6*N^4-1)) := by
  change (-(-numerator14 v N Y/(v^2*Y*N^2*reducedDenominator14 v N Y))*_)*
      ((v^2*N^2-Y)*(v^4*N^2*Y-1)/(N^2*Y*v*(v^2-1)^2))-0 = _
  rw [ThirdSourceTensorUnitWeight15Numerator811.factor14,birth_fraction]
  simp only [reducedDenominator14,pow_zero,mul_one,sub_zero]
  simpa only [neg_mul,mul_assoc,one_mul,pow_one] using cancel_birth v N Y (v^2*Y-1) (v^4*N^2*Y-1)
    (v^2-1) (v^2*N^2-1) (v^4*N^2-1) (v^6*N^4-1) (v^2*N^2-Y)
    ho.v_ne ho.N_ne hY hm.self hm.mixed ho.quantum hc1 hc2 ho.color3
#print axioms scalar921
end
end JonesRec.Holonomic.ThirdSourceTensorUnitWeight21Scalar811
