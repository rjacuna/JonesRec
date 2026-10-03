import JonesRec.Ore.Check.K811.KernelOrbits.R3RabinDispatch.Monicity
import JonesRec.Ore.Sys.FrobeniusFinal
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
namespace JonesRec.Ore.Check.K811.KernelOrbitSparseR
open JonesRec.Ore.Native JonesRec.Ore.Sys
theorem prime_cases : ∀ l : ℕ, l.Prime → l ∣ 66 → l = 2 ∨ l = 3 ∨ l = 11 := by
  intro l hl hd
  have hb : l ≤ 66 := Nat.le_of_dvd (by decide +kernel) hd
  have h : ∀ l : Fin 67, l.val.Prime → l.val ∣ 66 → l.val = 2 ∨ l.val = 3 ∨ l.val = 11 := by decide +kernel
  exact h ⟨l,by omega⟩ hl hd

end JonesRec.Ore.Check.K811.KernelOrbitSparseR
#print axioms JonesRec.Ore.Check.K811.KernelOrbitSparseR.prime_cases
