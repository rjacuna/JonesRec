import JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR17C1.ActualCoefficient
namespace JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR17C1.CoefficientParameter
open ActualCoefficient
noncomputable section
variable {K : Type*} [Field K]
set_option maxRecDepth 100000

/-- Recovery weights may be pulled outside the finite second-index sum. -/
theorem independent_inner_index (v N Z Y W : K) (i : Fin 5) :
    coefficient v N Z Y i = coefficient v N Z W i := by
  fin_cases i <;> rfl
#print axioms independent_inner_index
end
end JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR17C1.CoefficientParameter
