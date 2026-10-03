import JonesRec.Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data

namespace JonesRec.Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Guards
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open Data
open PhysicalSecondPrimitiveTopQuotients811
theorem eta_binding (v N Z : K) :
    PhysicalSecondPrimitiveTopRational811.rationalTopFactor v N=etaValue v N Z := by
  unfold PhysicalSecondPrimitiveTopRational811.rationalTopFactor etaValue
  congr 1 <;> simp only [etaNumerator,etaNumeratorpart0,etaDenominator,etaDenominatorpart0] <;> ring
theorem eta_denominator_ne (v N Z : K) (h : Regular v N Z) : etaDenominator v N 1 Z≠0 := by
  have hm : v*N-1≠0 := by simpa [PhysicalSecondPrimitiveTopQuotients811.Data.atom,PhysicalSecondPrimitiveTopQuotients811.Data.atom7,PhysicalSecondPrimitiveTopQuotients811.Data.atom7part0,sub_eq_add_neg,add_comm] using h.primitive.nonzero 7
  have hp : v*N+1≠0 := by simpa [PhysicalSecondPrimitiveTopQuotients811.Data.atom,PhysicalSecondPrimitiveTopQuotients811.Data.atom8,PhysicalSecondPrimitiveTopQuotients811.Data.atom8part0,add_comm] using h.primitive.nonzero 8
  have he : etaDenominator v N 1 Z=(v*N-1)*(v*N+1) := by
    simp only [etaDenominator,etaDenominatorpart0] <;> ring
  rw [he]; exact mul_ne_zero hm hp
#print axioms eta_binding
#print axioms eta_denominator_ne
end
end JonesRec.Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Guards
