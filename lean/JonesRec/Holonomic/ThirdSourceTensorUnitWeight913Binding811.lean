import JonesRec.Holonomic.ThirdSourceTensorUnitWeight13Structure811
import JonesRec.Holonomic.ThirdSourceTensorUnitWeight13Scalar811

namespace JonesRec.Holonomic.ThirdSourceTensorUnitWeight913Binding811
noncomputable section
variable {K : Type*} [Field K]

theorem actual_weight913 (v N Y Z : K)
    (hOuter : ThirdSourceIndex811.Regular v N 1 Z)
    (hMoment : ThirdSourceMoments811.Regular v N Y) (hY : Y ≠ 0) :
    ThirdSourceTensorCanonicalBinding811.coreWeight 1 v N Y Z 9 13 =
      (v^6*N^4*Y-v^6*N^4-v^4*N^2*Y^2+v^4*N^2*Y-v^2*N^2*Y+v^2*N^2+Y^2-Y) /
        (v^2*N^2*(v^2*Y-1)^2) :=
  (ThirdSourceTensorUnitWeight13Structure811.canonical913 v N Y Z).trans
    (ThirdSourceTensorUnitWeight13Scalar811.scalar913 v N Y Z hOuter hMoment hY)

end
end JonesRec.Holonomic.ThirdSourceTensorUnitWeight913Binding811
#print axioms JonesRec.Holonomic.ThirdSourceTensorUnitWeight913Binding811.actual_weight913
