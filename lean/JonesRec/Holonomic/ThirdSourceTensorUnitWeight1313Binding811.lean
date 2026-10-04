import JonesRec.Holonomic.ThirdSourceTensorUnitWeight1313Structure811
import JonesRec.Holonomic.ThirdSourceTensorUnitWeight1313Scalar811
namespace JonesRec.Holonomic.ThirdSourceTensorUnitWeight1313Binding811
noncomputable section
variable {K : Type*} [Field K]
theorem actual_weight1313 (v N Y Z : K)
    (ho : ThirdSourceIndex811.Regular v N 1 Z)
    (hm : ThirdSourceMoments811.Regular v N Y) (hY : Y ≠ 0) :
    ThirdSourceTensorCanonicalBinding811.coreWeight 1 v N Y Z 13 13 =
      (-v^4*N^2+v^2*N^2+v^2*Y-Y)/(v^2*N^2*(v^2*Y-1)) :=
  (ThirdSourceTensorUnitWeight1313Structure811.canonical1313 v N Y Z).trans
    (ThirdSourceTensorUnitWeight1313Scalar811.scalar1313 v N Y Z ho hm hY)
#print axioms actual_weight1313
end
end JonesRec.Holonomic.ThirdSourceTensorUnitWeight1313Binding811
