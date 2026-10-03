import JonesRec.Skein.K811PhysicalOffset1Literals
-- Immutable class selectors SHA256 a1943f4710e60eaa7e5a9ad692cd80be41fc1e83de246345b3747e5650f92ab8
/-! All32 literal recipe classes: code aliases imply expression aliases.
No actual C174→source or annihilation identity is assumed or concluded. -/
namespace JonesRec.Skein.K811PhysicalOffset1Classes
open K811PhysicalOffset1Literals
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def representative : Fin 174 → Fin 174 := ![0, 0, 2, 2, 0, 0, 2, 2, 8, 8, 2, 2, 2, 2, 14, 14, 14, 14, 2, 2, 2, 2, 14, 14, 14, 14, 2, 2, 2, 2, 14, 14, 14, 14, 8, 8, 8, 8, 2, 2, 2, 2, 14, 14, 14, 14, 8, 8, 8, 8, 50, 50, 50, 50, 8, 8, 56, 56, 8, 8, 60, 60, 62, 62, 64, 64, 8, 8, 68, 68, 8, 8, 60, 60, 8, 8, 76, 76, 62, 62, 64, 64, 8, 8, 84, 84, 8, 8, 88, 88, 8, 8, 92, 92, 94, 94, 96, 96, 98, 98, 100, 100, 8, 8, 104, 104, 8, 8, 92, 92, 8, 8, 112, 112, 94, 94, 96, 96, 98, 98, 100, 100, 8, 8, 8, 8, 126, 126, 128, 128, 8, 8, 132, 132, 134, 134, 136, 136, 8, 8, 8, 8, 8, 8, 144, 144, 134, 134, 136, 136, 8, 8, 152, 152, 8, 8, 8, 8, 158, 158, 160, 160, 162, 162, 8, 8, 162, 162, 168, 168, 8, 8, 172, 172]
theorem input_code_alias : ∀ j : Fin 174, inputCode j = inputCode (representative j) := by
  decide +kernel
theorem output_code_alias : ∀ (k : Fin 6) (j : Fin 174), outputCode k j = outputCode k (representative j) := by
  decide +kernel
theorem input_alias (j : Fin 174) : originalInput j = originalInput (representative j) :=
  congrArg decode (input_code_alias j)
theorem output_alias (k : Fin 6) (j : Fin 174) : originalOutput k j = originalOutput k (representative j) :=
  congrArg decode (output_code_alias k j)
#print axioms input_code_alias
#print axioms output_code_alias
#print axioms input_alias
#print axioms output_alias
end JonesRec.Skein.K811PhysicalOffset1Classes
