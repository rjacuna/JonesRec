import JonesRec.Holonomic.SecondSourceTwoPrimitiveCanceled811
import JonesRec.Holonomic.ThirdSourceMoments811
import Mathlib.Tactic.FieldSimp
namespace JonesRec.Holonomic.ThirdSourceTensorUnitWeight1313Scalar811
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 500000

theorem cancel_self (v N Y s m u t : K)
    (hv : v ≠ 0) (hN : N ≠ 0) (hY : Y ≠ 0)
    (hs : s ≠ 0) (hm : m ≠ 0) (hu : u ≠ 0) :
    (-Y*u^4/(v^2*s^2*m)) * (-v*s*(Y-1)/(Y*u^2)) *
      (t*m/(N^2*Y*v*u^2)) = t*(Y-1)/(v^2*N^2*Y*s) := by
  field_simp [hv,hN,hY,hs,hm,hu] <;> ring

theorem scalar1313 (v N Y Z : K)
    (ho : ThirdSourceIndex811.Regular v N 1 Z)
    (hm : ThirdSourceMoments811.Regular v N Y) (hY : Y ≠ 0) :
    SecondSourceTwoPrimitiveCanceled811.weightedIndex 1 v N Y *
      SecondSourceDirectVolume811.selfCoefficient v Y * ThirdSourceIndex811.nodeFlat v N Z Y 1 1 -
      SecondSourceTwoPrimitive811.primitive 1 v N Y =
      (-v^4*N^2+v^2*N^2+v^2*Y-Y)/(v^2*N^2*(v^2*Y-1)) := by
  change (-Y*(v^2-1)^4/(v^2*(v^2*Y-1)^2*(v^4*N^2*Y-1))) *
      (-v*(v^2*Y-1)*(Y-1)/(Y*(v^2-1)^2)) *
      ((v^2*N^2-Y)*(v^4*N^2*Y-1)/(N^2*Y*v*(v^2-1)^2)) - (1/Y-1/(v^2*N^2)) = _
  rw [cancel_self v N Y (v^2*Y-1) (v^4*N^2*Y-1) (v^2-1) (v^2*N^2-Y)
    ho.v_ne ho.N_ne hY hm.self hm.mixed ho.quantum]
  field_simp [ho.v_ne,ho.N_ne,hY,hm.self] <;> ring
#print axioms scalar1313
end
end JonesRec.Holonomic.ThirdSourceTensorUnitWeight1313Scalar811
