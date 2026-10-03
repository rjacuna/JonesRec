import JonesRec.Ore.Check.Ann.A811StoredOperatorRows.R0
import JonesRec.Ore.Check.Ann.A811StoredOperatorRows.R1
import JonesRec.Ore.Check.Ann.A811StoredOperatorRows.R2
import JonesRec.Ore.Check.Ann.A811StoredOperatorRows.R3
import JonesRec.Ore.Check.Ann.A811StoredOperatorRows.R4
import JonesRec.Ore.Check.Ann.A811StoredOperatorRows.R5
import JonesRec.Ore.Check.Ann.A811StoredOperatorRows.R6
import JonesRec.Ore.Check.Ann.A811StoredOperatorRows.R7
import JonesRec.Ore.Check.Ann.A811StoredOperatorRows.R8
import JonesRec.Ore.Check.Ann.A811StoredOperatorRows.R9
import JonesRec.Ore.Check.Ann.A811StoredOperatorRows.R10
import JonesRec.Ore.Check.Ann.A811StoredOperatorRows.R11
import JonesRec.Ore.Check.Ann.A811StoredOperatorRows.R12
import JonesRec.Ore.Check.Ann.A811StoredOperatorRows.R13

/-! The fixed stored operator, with all 457100 literal coefficients.
Source SHA256: 519d965781e0b759779bf7441195fb1c772c1f720234c913b773ef84d55c3b41. No annihilation assertion is included. -/
namespace JonesRec.Ore.Check.Ann.A811StoredOperator
open JonesRec.Recon.LaurentOperatorPayload
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K]
def maxE : ℕ := 957
def maxJ : ℕ := 144
def payload : Fin 14 → Groups := ![JonesRec.Ore.Check.Ann.A811StoredOperatorRows.R0.groups,JonesRec.Ore.Check.Ann.A811StoredOperatorRows.R1.groups,JonesRec.Ore.Check.Ann.A811StoredOperatorRows.R2.groups,JonesRec.Ore.Check.Ann.A811StoredOperatorRows.R3.groups,JonesRec.Ore.Check.Ann.A811StoredOperatorRows.R4.groups,JonesRec.Ore.Check.Ann.A811StoredOperatorRows.R5.groups,JonesRec.Ore.Check.Ann.A811StoredOperatorRows.R6.groups,JonesRec.Ore.Check.Ann.A811StoredOperatorRows.R7.groups,JonesRec.Ore.Check.Ann.A811StoredOperatorRows.R8.groups,JonesRec.Ore.Check.Ann.A811StoredOperatorRows.R9.groups,JonesRec.Ore.Check.Ann.A811StoredOperatorRows.R10.groups,JonesRec.Ore.Check.Ann.A811StoredOperatorRows.R11.groups,JonesRec.Ore.Check.Ann.A811StoredOperatorRows.R12.groups,JonesRec.Ore.Check.Ann.A811StoredOperatorRows.R13.groups]
def coefficient (q Q : K) (i : Fin 14) : K :=
  originalValue q Q maxE maxJ (payload i)
def clearedCoefficient (W H : K) (i : Fin 14) : K := value W H (payload i)
def action (q : K) (F : ℕ → K) (n : ℕ) : K :=
  ∑ i : Fin 14, coefficient q (q^n) i * F (n+i.val)
def clearedAction (v : K) (F : ℕ → K) (n : ℕ) : K :=
  ∑ i : Fin 14, clearedCoefficient (v^2) ((v^n)^2) i * F (n+i.val)
theorem coefficient_normalization (v : K) (hv : v ≠ 0) (n : ℕ) (i : Fin 14) :
    coefficient (v^(-2 : ℤ)) ((v^(-2 : ℤ))^n) i =
      (v^(-2*(maxE : ℤ))*(v^n)^(-2*(maxJ : ℤ))) *
        clearedCoefficient (v^2) ((v^n)^2) i :=
  sequence_normalization v hv n maxE maxJ (payload i)
theorem action_normalization (v : K) (hv : v ≠ 0) (F : ℕ → K) (n : ℕ) :
    action (v^(-2 : ℤ)) F n =
      (v^(-2*(maxE : ℤ))*(v^n)^(-2*(maxJ : ℤ))) * clearedAction v F n := by
  simp only [action,coefficient_normalization v hv,clearedAction,mul_assoc,Finset.mul_sum]
#print axioms coefficient_normalization
#print axioms action_normalization
end
end JonesRec.Ore.Check.Ann.A811StoredOperator
