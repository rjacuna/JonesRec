import JonesRec.Skein.K811PhysicalOffset1All174
namespace JonesRec.Skein.K811PhysicalOffset1Inactive
open K811PhysicalOffset1Literals
set_option maxHeartbeats 0
/-- The other three compressed moment rows are literal zero, including all
source slots and finite-box endpoints. -/
theorem inactive_output_code : ∀ (k : Fin 6) (j : Fin 174),
    (k = 2 ∨ k = 3 ∨ k = 5) → outputCode k j = none := by decide +kernel
theorem inactive_output (k : Fin 6) (j : Fin 174) (h : k = 2 ∨ k = 3 ∨ k = 5) :
    originalOutput k j = .int 0 := by
  simp [originalOutput,decode,inactive_output_code k j h]
#print axioms inactive_output_code
#print axioms inactive_output
end JonesRec.Skein.K811PhysicalOffset1Inactive
