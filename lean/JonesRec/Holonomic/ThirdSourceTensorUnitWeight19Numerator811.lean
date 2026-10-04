import JonesRec.Holonomic.ThirdSourceTensorUnitWeight15Numerator811
namespace JonesRec.Holonomic.ThirdSourceTensorUnitWeight19Numerator811
open FirstK2CoefficientRecipes811
variable {K : Type*} [Field K]
set_option maxHeartbeats 500000
theorem factor9 (v N Y : K) : numerator9 v N Y =
    -v*Y^2*N^2*(v^2-1)^2*(v^4*N^2-1)^2*(v^2*N^2-Y) := by
  unfold numerator9
  ring
#print axioms factor9
theorem factor13 (v N Y : K) : numerator13 v N Y =
    -v*Y^2*N^2*(v^2-1)^2*(v^2*N^2-1)*(v^4*N^2-1)*(v^2*N^2-Y)*(v^4*N^2-3) := by
  unfold numerator13
  ring
#print axioms factor13
end JonesRec.Holonomic.ThirdSourceTensorUnitWeight19Numerator811
