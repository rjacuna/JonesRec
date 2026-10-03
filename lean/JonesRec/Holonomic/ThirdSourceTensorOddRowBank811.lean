import JonesRec.Holonomic.ThirdSourceTensorOddTransport811

namespace JonesRec.Holonomic.ThirdSourceTensorOddRowBank811
open ThirdSourceTensorOddTransport811 ThirdSourceTensorSelectedBinding811
open ThirdSourceTensorCanonicalBinding811 ThirdCoupledSource811
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option autoImplicit false

def selectedOdd : Fin 27 → Fin 65 := ![6,8,10,12,14,16,18,20,22,24,26,28,30,34,36,38,44,46,48,50,52,54,56,58,60,62,64]

theorem selected_odd_binding (j : Fin 27) :
    (coreBits (coreCoordinates (selectedOdd j)).2).2=1 := by
  fin_cases j <;> rfl

/-- Fifty-four literal original coupled coordinates, without a caller-supplied
sparsity hypothesis or a legacy transport matrix. -/
theorem actual_future_bank (j : Fin 27) (v : K) [Ore.QGeneric v]
    (n k3 : ℕ) (hk : k3<n) (e : Fin 2) :
    actualCoupled174 v n (k3+1) ((finProdFinEquiv (selectedOdd j,e)).castAdd 44) =
      dotProduct (futureOddRow (selectedOdd j) v n k3 e) (actualCoupled174 v n k3) :=
  actual_future_odd_row (selectedOdd j) (selected_odd_binding j) v n k3 hk e

#print axioms selected_odd_binding
#print axioms actual_future_bank
end
end JonesRec.Holonomic.ThirdSourceTensorOddRowBank811
