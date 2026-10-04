import JonesRec.Holonomic.FirstK2CoefficientRecipes811
namespace JonesRec.Holonomic.ThirdSourceTensorUnitWeight15Numerator811
open FirstK2CoefficientRecipes811
variable {K : Type*} [Field K]
set_option maxHeartbeats 500000
theorem factor7 (v N Y : K) : numerator7 v N Y =
    v*Y^2*(v^2-1)^2*(v^2*N^2-1)*(v^2*N^2-Y) := by
  unfold numerator7
  ring
#print axioms factor7
theorem factor12 (v N Y : K) : numerator12 v N Y =
    v^3*N^2*Y^2*(v^2-1)^2*(v^2*N^2-1)*(v^2*N^2-Y)*(v^4*N^2-2) := by
  unfold numerator12
  ring
#print axioms factor12
theorem factor14 (v N Y : K) : numerator14 v N Y =
    N^2*Y^2*(v^2-1)^2*(v^2*N^2-1)*(v^4*N^2-1)^2*(v^2*N^2-Y) := by
  unfold numerator14
  ring
#print axioms factor14
end JonesRec.Holonomic.ThirdSourceTensorUnitWeight15Numerator811
