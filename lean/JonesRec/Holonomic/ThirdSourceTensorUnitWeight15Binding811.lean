import JonesRec.Holonomic.ThirdSourceTensorUnitWeight15Structure811
import JonesRec.Holonomic.ThirdSourceTensorUnitWeight15Scalar811
import JonesRec.Holonomic.ThirdSourceTensorUnitWeight15DirectScalar811
namespace JonesRec.Holonomic.ThirdSourceTensorUnitWeight15Binding811
open ThirdSourceTensorCanonicalBinding811
noncomputable section
variable {K : Type*} [Field K]
theorem actual_weight115 (v N Y Z : K) (ho : ThirdSourceIndex811.Regular v N 1 Z)
    (hm : ThirdSourceMoments811.Regular v N Y) (hY : Y≠0) :
    coreWeight 1 v N Y Z 1 15 = -(v^2*N^2-1)*(v^2*N^2-Y)^2/(v^2*N^4*(v^2*Y-1)^2*(v^6*N^4-1)^2) := by
  exact (ThirdSourceTensorUnitWeight15Structure811.canonical115 v N Y Z).trans (ThirdSourceTensorUnitWeight15Scalar811.scalar115 v N Y Z ho hm hY)
#print axioms actual_weight115
theorem actual_weight915 (v N Y Z : K) (ho : ThirdSourceIndex811.Regular v N 1 Z)
    (hm : ThirdSourceMoments811.Regular v N Y) (hY : Y≠0)
    (hc1 : v^2*N^2-1≠0) (hc2 : v^4*N^2-1≠0) :
    coreWeight 1 v N Y Z 9 15 = (v^4*N^2-1)*(v^2*N^2-Y)^2/(N^2*(v^2*Y-1)^2*(v^6*N^4-1)) := by
  exact (ThirdSourceTensorUnitWeight15Structure811.canonical915 v N Y Z).trans (ThirdSourceTensorUnitWeight15Scalar811.scalar915 v N Y Z ho hm hY hc1 hc2)
#print axioms actual_weight915
theorem actual_weight1115 (v N Y Z : K) (ho : ThirdSourceIndex811.Regular v N 1 Z)
    (hm : ThirdSourceMoments811.Regular v N Y) (hY : Y≠0) :
    coreWeight 1 v N Y Z 11 15 = -v^2*(v^2*N^2-1)*(v^2*N^2-Y)^2/(N^2*(v^2*Y-1)^2*(v^6*N^4-1)) := by
  exact (ThirdSourceTensorUnitWeight15Structure811.canonical1115 1 v N Y Z).trans (ThirdSourceTensorUnitWeight15DirectScalar811.scalar1115 v N Y Z ho hm hY)
#print axioms actual_weight1115
theorem actual_weight1315 (v N Y Z : K) (ho : ThirdSourceIndex811.Regular v N 1 Z)
    (hm : ThirdSourceMoments811.Regular v N Y) (hY : Y≠0) :
    coreWeight 1 v N Y Z 13 15 = -v^2*(v^2*N^2-1)*(v^2*N^2-Y)^2/(N^2*(v^2*Y-1)^2*(v^6*N^4-1)) := by
  exact (ThirdSourceTensorUnitWeight15Structure811.canonical1315 1 v N Y Z).trans (ThirdSourceTensorUnitWeight15DirectScalar811.scalar1115 v N Y Z ho hm hY)
#print axioms actual_weight1315
theorem actual_weight1515 (v N Y Z : K) (ho : ThirdSourceIndex811.Regular v N 1 Z)
    (hm : ThirdSourceMoments811.Regular v N Y) (hY : Y≠0) :
    coreWeight 1 v N Y Z 15 15 = -(v^2*N^2-Y)*(v^6*N^4+v^6*N^2*Y-v^4*N^2*Y-2*v^4*N^2+1)/(v^4*N^4*(v^2*Y-1)^2) := by
  exact (ThirdSourceTensorUnitWeight15Structure811.canonical1515 1 v N Y Z).trans (ThirdSourceTensorUnitWeight15DirectScalar811.scalar1515_one v N Y Z ho hm hY)
#print axioms actual_weight1515
theorem actual_linear15 (v N Y Z : K) (ho : ThirdSourceIndex811.Regular v N 1 Z)
    (hm : ThirdSourceMoments811.Regular v N Y) (hY : Y≠0) :
    coreWeight 0 v N Y Z 15 15 = (v^2*N^2-Y)*(v^6*N^4*Y-2*v^2*N^2*Y-v^2*N^2+N^2+Y)/(N^2*(v^2*Y-1)^2) := by
  exact (ThirdSourceTensorUnitWeight15Structure811.canonical1515 0 v N Y Z).trans (ThirdSourceTensorUnitWeight15DirectScalar811.scalar1515_zero v N Y Z ho hm hY)
#print axioms actual_linear15
theorem same_weight1315 (v N Y Z : K) : coreWeight 1 v N Y Z 13 15 = coreWeight 1 v N Y Z 11 15 := by
  exact (ThirdSourceTensorUnitWeight15Structure811.canonical1315 1 v N Y Z).trans
    (ThirdSourceTensorUnitWeight15Structure811.canonical1115 1 v N Y Z).symm
#print axioms same_weight1315
end
end JonesRec.Holonomic.ThirdSourceTensorUnitWeight15Binding811
