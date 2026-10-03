import JonesRec.Ore.Check.K811.KernelOrbits.A3FinalSymbolic.Monicity
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
namespace JonesRec.Ore.Check.K811.KernelOrbitSparseA
open JonesRec.Ore.Native JonesRec.Ore.Sys
theorem prime_cases : ∀ l : ℕ, l.Prime → l ∣ 82 → l = 2 ∨ l = 41 := by
  intro l hl hd
  have hb : l ≤ 82 := Nat.le_of_dvd (by decide +kernel) hd
  have h : ∀ l : Fin 83, l.val.Prime → l.val ∣ 82 → l.val = 2 ∨ l.val = 41 := by decide +kernel
  exact h ⟨l,by omega⟩ hl hd
#print axioms prime_cases

end JonesRec.Ore.Check.K811.KernelOrbitSparseA
