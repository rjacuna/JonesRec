import JonesRec.Holonomic.FirstK2CoefficientRecipes811

namespace JonesRec.Holonomic.ThirdSourceTensorUnitWeight13Numerator811
noncomputable section
variable {K : Type*} [Field K]

/-- The two source rows reuse precisely the same literal numerator. -/
theorem same (v N Y : K) :
    FirstK2CoefficientRecipes811.numerator6 v N Y =
    FirstK2CoefficientRecipes811.numerator11 v N Y := by rfl

/-- Keep the small factors visible before cancelling source denominators. -/
theorem factor (v N Y : K) :
    FirstK2CoefficientRecipes811.numerator6 v N Y =
      v * N^2 * Y^2 * (1-Y) * (v^2-1)^2 * (1-v^4*N^2) := by
  unfold FirstK2CoefficientRecipes811.numerator6
  ring

end
end JonesRec.Holonomic.ThirdSourceTensorUnitWeight13Numerator811
#print axioms JonesRec.Holonomic.ThirdSourceTensorUnitWeight13Numerator811.factor
