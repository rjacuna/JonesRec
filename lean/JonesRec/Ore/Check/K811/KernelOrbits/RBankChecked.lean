import JonesRec.Ore.Check.K811.KernelOrbits.R0
import JonesRec.Ore.Check.K811.KernelOrbits.R1
import JonesRec.Ore.Check.K811.KernelOrbits.R2
import JonesRec.Ore.Check.K811.KernelOrbits.R3ActualBinding

/-! All four actual R canonical orbits, using direct linear proofs and the
split degree-66 Frobenius certificate. No remainder test is applied to the
linear orbits. Window divisibility is a separate obligation. -/
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

namespace JonesRec.Ore.Check.K811.KernelOrbits.RBankChecked
open JonesRec.Ore.Native JonesRec.Ore.Sys

theorem irreducible_at (i : Fin 4) :
    Irreducible (polyQ (K811N.orbsR.getD i.val ⟨[],0,0,[],false⟩).can) := by
  fin_cases i
  · exact R0.irreducible
  · exact R1.irreducible
  · exact R2.irreducible
  · exact KernelOrbitSparseR.irreducible_actualcan

theorem irreducible_orbits :
    ∀ O ∈ K811N.orbsR, Irreducible (polyQ O.can) := by
  intro O hO
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hO
  have hb : i < 4 := by simpa only [K811N.orbsR, List.length_cons, List.length_nil] using hi
  have h := irreducible_at ⟨i, hb⟩
  simpa only [List.getD_eq_getElem _ _ hi] using h

end JonesRec.Ore.Check.K811.KernelOrbits.RBankChecked
#print axioms JonesRec.Ore.Check.K811.KernelOrbits.RBankChecked.irreducible_at
#print axioms JonesRec.Ore.Check.K811.KernelOrbits.RBankChecked.irreducible_orbits
