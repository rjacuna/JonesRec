import JonesRec.Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Guards
import JonesRec.Holonomic.TerminalOriginalTensor811.F43
import JonesRec.Holonomic.FirstFluxCommonDenominator

namespace JonesRec.Holonomic.PhysicalSecondPrimitiveTopCoefficients811.P10
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open Data Recon.PolynomialCircuit
theorem denominator_product (v N Z : K) : poly311 v N 1 Z*cancellation10 v N 1 Z=(etaDenominator v N 1 Z*PhysicalSecondPrimitiveTopQuotients811.Data.futureDenominator10 v N 1 Z)*eval ![v,N,N^2,Z] TerminalOriginalTensor811.Data.originalDenominator43 := by
  have hZ : (![v,N,N^2,Z] : Fin 4 → K) 3=Z := rfl
  simp only [poly311,poly311part0,cancellation10,cancellation10part0,cancellation10part1,etaNumerator,etaNumeratorpart0,etaDenominator,etaDenominatorpart0,PhysicalSecondPrimitiveTopQuotients811.Data.futureNumerator10,PhysicalSecondPrimitiveTopQuotients811.Data.futureNumerator10part0,PhysicalSecondPrimitiveTopQuotients811.Data.futureDenominator10,PhysicalSecondPrimitiveTopQuotients811.Data.futureDenominator10part0,TerminalOriginalTensor811.Data.originalNumerator43,TerminalOriginalTensor811.Data.originalDenominator43,eval,hZ,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,Int.cast_ofNat,Int.cast_neg,Int.cast_one] <;> ring
theorem numerator_product (v N Z : K) : poly310 v N 1 Z*cancellation10 v N 1 Z=(etaNumerator v N 1 Z*PhysicalSecondPrimitiveTopQuotients811.Data.futureNumerator10 v N 1 Z)*eval ![v,N,N^2,Z] TerminalOriginalTensor811.Data.originalNumerator43 := by
  have hZ : (![v,N,N^2,Z] : Fin 4 → K) 3=Z := rfl
  simp only [poly310,poly310part0,poly310part1,cancellation10,cancellation10part0,cancellation10part1,etaNumerator,etaNumeratorpart0,etaDenominator,etaDenominatorpart0,PhysicalSecondPrimitiveTopQuotients811.Data.futureNumerator10,PhysicalSecondPrimitiveTopQuotients811.Data.futureNumerator10part0,PhysicalSecondPrimitiveTopQuotients811.Data.futureDenominator10,PhysicalSecondPrimitiveTopQuotients811.Data.futureDenominator10part0,TerminalOriginalTensor811.Data.originalNumerator43,TerminalOriginalTensor811.Data.originalDenominator43,eval,hZ,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,Int.cast_ofNat,Int.cast_neg,Int.cast_one] <;> ring
theorem raw_denominator_ne (v N Z : K) (h : Regular v N Z) : (etaDenominator v N 1 Z*PhysicalSecondPrimitiveTopQuotients811.Data.futureDenominator10 v N 1 Z)*eval ![v,N,N^2,Z] TerminalOriginalTensor811.Data.originalDenominator43 ≠ 0 := by
  exact mul_ne_zero (mul_ne_zero (Guards.eta_denominator_ne v N Z h) (PhysicalSecondPrimitiveTopQuotients811.F10.future_denominator_ne v N Z h.primitive)) (TerminalOriginalTensor811.F43.denominator_regular v N (N^2) Z h.terminal h.lower)
theorem product_denominator_ne (v N Z : K) (h : Regular v N Z) : poly311 v N 1 Z≠0 := by
  have hraw := raw_denominator_ne v N Z h
  intro hz
  have hprod := denominator_product v N Z
  rw [hz,zero_mul] at hprod
  exact hraw hprod.symm
theorem product_binding (v N Z : K) (h : Regular v N Z) :
    PhysicalSecondPrimitiveTopRational811.rationalTopFactor v N*PhysicalSecondPrimitiveTopQuotients811.Data.futureValue10 v N 1 Z*TerminalOriginalTensor811.Data.originalValue43 v N (N^2) Z=productValue10 v N Z := by
  rw [Guards.eta_binding]
  simp only [etaValue,PhysicalSecondPrimitiveTopQuotients811.Data.futureValue10,TerminalOriginalTensor811.Data.originalValue43]
  rw [div_mul_div_comm,div_mul_div_comm]
  have hf := FirstFluxCommonDenominator.fraction (poly310 v N 1 Z) (poly311 v N 1 Z) (cancellation10 v N 1 Z) ((etaDenominator v N 1 Z*PhysicalSecondPrimitiveTopQuotients811.Data.futureDenominator10 v N 1 Z)*eval ![v,N,N^2,Z] TerminalOriginalTensor811.Data.originalDenominator43) (product_denominator_ne v N Z h) (raw_denominator_ne v N Z h) (denominator_product v N Z)
  rw [productValue10,hf,numerator_product]
#print axioms product_binding
end
end JonesRec.Holonomic.PhysicalSecondPrimitiveTopCoefficients811.P10
