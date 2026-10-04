import JonesRec.Holonomic.ThirdSourceTensorUnitWeight15Binding811
namespace JonesRec.Holonomic.ThirdSourceTensorUnitWeight17Scalar811
open FirstK2CoefficientRecipes811 SecondSourceTwoPrimitiveCanceled811
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 500000
set_option maxRecDepth 100000
theorem numerator8_factor (v N Y : K) : numerator8 v N Y = Y^2*(v^2-1)^2*(v^2*N^2-Y) := by
  unfold numerator8
  ring
#print axioms numerator8_factor
theorem cancel8 (v N Y s m u t : K)
    (hv : v≠0) (hN : N≠0) (hY : Y≠0) (hs : s≠0) (hm : m≠0) (hu : u≠0) :
    (-Y^2*u^2*t/(v^2*Y*N^2*(-v^3*N^2*s^2*m)))*(t*m/(N^2*Y*v*u^2)) =
    t^2/(v^6*N^6*s^2) := by
  field_simp [hv,hN,hY,hs,hm,hu] <;> ring
#print axioms cancel8

theorem scalar117 (v N Y Z : K) (ho : ThirdSourceIndex811.Regular v N 1 Z)
    (hm : ThirdSourceMoments811.Regular v N Y) (hY : Y≠0) :
    weightedCoefficient8 1 v N Y*ThirdSourceIndex811.nodeFlat v N Z Y 1 1-0 =
    (v^2*N^2-Y)^2/(v^6*N^6*(v^2*Y-1)^2) := by
  change (-numerator8 v N Y/(v^2*Y*N^2*reducedDenominator8 v N Y))*
      ((v^2*N^2-Y)*(v^4*N^2*Y-1)/(N^2*Y*v*(v^2-1)^2))-0 = _
  rw [numerator8_factor]
  simp only [reducedDenominator8,pow_zero,mul_one,sub_zero]
  simpa only [neg_mul,mul_assoc,one_mul] using cancel8 v N Y (v^2*Y-1) (v^4*N^2*Y-1) (v^2-1)
    (v^2*N^2-Y) ho.v_ne ho.N_ne hY hm.self hm.mixed ho.quantum
#print axioms scalar117
end
end JonesRec.Holonomic.ThirdSourceTensorUnitWeight17Scalar811
