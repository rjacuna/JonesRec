import JonesRec.Holonomic.FirstK2CoefficientRecipes811
namespace JonesRec.Holonomic.ThirdSourceTensorUnitWeight99Numerator811
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 500000
def H (v N Y : K) : K := -1+v^2*Y^2+v^4*N^2*Y-v^6*N^2*Y^2
theorem factor (v N Y : K) : FirstK2CoefficientRecipes811.numerator10 v N Y =
    v*N^2*Y*(v^2-1)^2*H v N Y := by
  unfold FirstK2CoefficientRecipes811.numerator10 H
  ring
#print axioms factor
end
end JonesRec.Holonomic.ThirdSourceTensorUnitWeight99Numerator811
