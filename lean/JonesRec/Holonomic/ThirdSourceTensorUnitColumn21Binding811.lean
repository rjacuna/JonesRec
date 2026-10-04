import JonesRec.Holonomic.ThirdSourceTensorUnitWeight21Structure811
import JonesRec.Holonomic.ThirdSourceTensorUnitWeight21Scalar811
namespace JonesRec.Holonomic.ThirdSourceTensorUnitColumn21Binding811
open ThirdSourceTensorCanonicalBinding811
noncomputable section
variable {K : Type*} [Field K]
set_option maxRecDepth 100000
theorem actual_weight921 (v N Y Z : K) (ho : ThirdSourceIndex811.Regular v N 1 Z)
    (hm : ThirdSourceMoments811.Regular v N Y) (hY : Y≠0)
    (hc1 : v^2*N^2-1≠0) (hc2 : v^4*N^2-1≠0) :
    coreWeight 1 v N Y Z 9 21=-v^5*N^2*(v^2-1)*(v^2*N^2-Y)^2/((v^2*Y-1)^2*(v^6*N^4-1)) := by
  exact (ThirdSourceTensorUnitWeight21Structure811.canonical921 v N Y Z).trans
    (ThirdSourceTensorUnitWeight21Scalar811.scalar921 v N Y Z ho hm hY hc1 hc2)
#print axioms actual_weight921
end
end JonesRec.Holonomic.ThirdSourceTensorUnitColumn21Binding811
