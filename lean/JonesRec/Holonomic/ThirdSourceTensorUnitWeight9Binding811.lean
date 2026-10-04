import JonesRec.Holonomic.ThirdSourceTensorUnitWeight99Structure811
import JonesRec.Holonomic.ThirdSourceTensorUnitWeight119Structure811
import JonesRec.Holonomic.ThirdSourceTensorUnitWeight9Scalar811
namespace JonesRec.Holonomic.ThirdSourceTensorUnitWeight9Binding811
open ThirdSourceTensorCanonicalBinding811
noncomputable section
variable {K : Type*} [Field K]
def normalized99 (v N Y : K) : K := ThirdSourceTensorUnitWeight9Scalar811.normalized99 v N Y

theorem actual_weight99 (v N Y Z : K) (hOuter : ThirdSourceIndex811.Regular v N 1 Z)
    (hMoment : ThirdSourceMoments811.Regular v N Y) (hY : Y≠0) :
    coreWeight 1 v N Y Z 9 9 = normalized99 v N Y := by
  exact (ThirdSourceTensorUnitWeight99Structure811.canonical99 v N Y Z).trans
    (ThirdSourceTensorUnitWeight9Scalar811.actual_weight99 v N Y Z hOuter hMoment hY)
#print axioms actual_weight99

theorem actual_weight119 (v N Y Z : K) (hOuter : ThirdSourceIndex811.Regular v N 1 Z)
    (hMoment : ThirdSourceMoments811.Regular v N Y) (hY : Y≠0) :
    coreWeight 1 v N Y Z 11 9 = (v^2*N^2-Y)/(N^2*(v^2*Y-1)) := by
  exact (ThirdSourceTensorUnitWeight119Structure811.canonical119 v N Y Z).trans
    (ThirdSourceTensorUnitWeight9Scalar811.actual_weight119 v N Y Z hOuter hMoment hY)
#print axioms actual_weight119

theorem same_weight139 (v N Y Z : K) :
    coreWeight 1 v N Y Z 13 9 = coreWeight 1 v N Y Z 11 9 := by
  exact ThirdSourceTensorUnitWeight119Structure811.same_weight139 v N Y Z
#print axioms same_weight139
end
end JonesRec.Holonomic.ThirdSourceTensorUnitWeight9Binding811
