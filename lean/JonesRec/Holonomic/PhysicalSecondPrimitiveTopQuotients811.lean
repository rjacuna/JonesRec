import JonesRec.Holonomic.PhysicalSecondPrimitiveTopQuotients811.F3
import JonesRec.Holonomic.PhysicalSecondPrimitiveTopQuotients811.F5
import JonesRec.Holonomic.PhysicalSecondPrimitiveTopQuotients811.F9
import JonesRec.Holonomic.PhysicalSecondPrimitiveTopQuotients811.F10
import JonesRec.Holonomic.PhysicalSecondPrimitiveTopQuotients811.F11
import JonesRec.Holonomic.PhysicalSecondPrimitiveTopQuotients811.F13
import JonesRec.Holonomic.PhysicalSecondPrimitiveTopRational811

/-! Actual canonical future primitive readout, through the surviving original
F quotient coordinates only. The original coefficient and endpoint comparisons
are proved in the imported leaves; no source/color/zero premise is supplied. -/
namespace JonesRec.Holonomic.PhysicalSecondPrimitiveTopQuotients811
noncomputable section
open scoped Matrix BigOperators
variable {K : Type*} [Field K]
def topQuotientRow (v N Y Z : K) : Fin 44 → K := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, Data.quotientValue3 v N Y Z, Data.quotientValue3 v N Y Z, 0, 0, Data.quotientValue5 v N Y Z, Data.quotientValue5 v N Y Z, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, Data.quotientValue9 v N Y Z, Data.quotientValue9 v N Y Z, 0, 0, Data.quotientValue10 v N Y Z, Data.quotientValue10 v N Y Z, 0, 0, Data.quotientValue11 v N Y Z, Data.quotientValue11 v N Y Z, 0, 0, Data.quotientValue13 v N Y Z, Data.quotientValue13 v N Y Z]
def topFutureRow (v N Z : K) : Fin 44 → K := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, Data.futureValue3 v N 1 Z, Data.futureValue3 v N 1 Z, 0, 0, Data.futureValue5 v N 1 Z, Data.futureValue5 v N 1 Z, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, Data.futureValue9 v N 1 Z, Data.futureValue9 v N 1 Z, 0, 0, Data.futureValue10 v N 1 Z, Data.futureValue10 v N 1 Z, 0, 0, Data.futureValue11 v N 1 Z, Data.futureValue11 v N 1 Z, 0, 0, Data.futureValue13 v N 1 Z, Data.futureValue13 v N 1 Z]

theorem original_masked_quotient (v N Y Z : K) (h : Data.Regular v N Y Z) :
    PhysicalSecondPrimitiveTop811.maskedRow
      (PhysicalSecondPrimitiveData811.originalPrimitiveRow v N Y Z)=
        fun c => (Y-v^2*N^2)*topQuotientRow v N Y Z c := by
  funext c
  unfold PhysicalSecondPrimitiveTop811.maskedRow
  rw [PhysicalSecondPrimitiveTopRational811.actual_mask_columns]
  fin_cases c <;>
    simp [PhysicalSecondPrimitiveTop811.maskedRow,
      PhysicalSecondPrimitiveTopRational811.actual_mask_columns,
      PhysicalSecondPrimitiveData811.originalPrimitiveRow,topQuotientRow,
      F3.quotient_binding v N Y Z h,F5.quotient_binding v N Y Z h,F9.quotient_binding v N Y Z h,F10.quotient_binding v N Y Z h,F11.quotient_binding v N Y Z h,F13.quotient_binding v N Y Z h]

theorem future_row_binding (v N Z : K) (h : Data.Regular v N (v^2*N^2) Z) :
    topQuotientRow v N (v^2*N^2) Z=topFutureRow v N Z := by
  funext c
  fin_cases c <;>
    simp [topQuotientRow,topFutureRow,
      F3.future_binding v N Z h,F5.future_binding v N Z h,F9.future_binding v N Z h,F10.future_binding v N Z h,F11.future_binding v N Z h,F13.future_binding v N Z h]

theorem mask_future_row (v N Z : K) :
    PhysicalSecondPrimitiveTop811.maskedRow (topFutureRow v N Z)=topFutureRow v N Z := by
  funext c
  unfold PhysicalSecondPrimitiveTop811.maskedRow
  rw [PhysicalSecondPrimitiveTopRational811.actual_mask_columns]
  fin_cases c <;> simp [PhysicalSecondPrimitiveTop811.maskedRow,
    PhysicalSecondPrimitiveTopRational811.actual_mask_columns,topFutureRow]

theorem actual_future_regular (v : K) [Algebra ℚ K] (hv : Transcendental ℚ v)
    (n k3 : ℕ) : Data.Regular v (v^n) (v^2*(v^n)^2) ((v^k3)^2) := by
  convert Guards.actual_regular v hv n (n+1) k3 using 1 <;>
    simp [pow_succ,mul_pow,mul_comm,mul_left_comm,mul_assoc]

theorem actual_future_readout (v : K) [Ore.QGeneric v] [Algebra ℚ K]
    (hv : Transcendental ℚ v) (n k3 : ℕ) :
    dotProduct (topQuotientRow v (v^n) (v^2*(v^n)^2) ((v^k3)^2))
      (LowerSymmetryFutureSource811.regularizedSource44 v n (n+1) k3)=
        PhysicalSecondPrimitiveTopRational811.rationalTopFactor v (v^n)*
          dotProduct (topFutureRow v (v^n) ((v^k3)^2))
            (ThirdEndpointSource811.serializedSource44 v n n k3) := by
  rw [future_row_binding _ _ _ (actual_future_regular v hv n k3)]
  rw [PhysicalSecondPrimitiveTop811.actual_future_contraction,mask_future_row,
    PhysicalSecondPrimitiveTopRational811.actual_rational_top_factor]

theorem actual_terminal_readout (v : K) [Ore.QGeneric v] [Algebra ℚ K]
    (hv : Transcendental ℚ v) (n k3 : ℕ) (hk : k3≤n) :
    dotProduct (topQuotientRow v (v^n) (v^2*(v^n)^2) ((v^k3)^2))
      (LowerSymmetryFutureSource811.regularizedSource44 v n (n+1) k3)=
        PhysicalSecondPrimitiveTopRational811.rationalTopFactor v (v^n)*
          dotProduct (fun j : Fin 12 => ∑ c : Fin 44,
            topFutureRow v (v^n) ((v^k3)^2) c*
              TerminalOriginalTensor811.Data.originalMatrix v (v^n) ((v^n)^2) ((v^k3)^2) c j)
            (ThirdCoupledSource811.actualTerminalFamily12 v n k3) := by
  rw [actual_future_readout v hv n k3,
    TerminalOriginalBinding811.actual_original_contraction v hv n k3 hk]

#print axioms original_masked_quotient
#print axioms future_row_binding
#print axioms mask_future_row
#print axioms actual_future_regular
#print axioms actual_future_readout
#print axioms actual_terminal_readout
end
end JonesRec.Holonomic.PhysicalSecondPrimitiveTopQuotients811
