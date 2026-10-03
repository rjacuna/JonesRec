import JonesRec.Ore.Native.IrrQ
import JonesRec.Ore.Sys.System

/-! Degree-complete monic orbit irreducibility interface for kernel certificates.

The existing remainder-form RabinOK compares a Frobenius remainder with the
unreduced coefficient list [0,1]. That representation is valid for degree ≥2;
for degree 1 it rejects irreducible polynomials because X is not a reduced
representative. Linear orbits are therefore handled directly, and the Rabin
branch explicitly retains its degree restriction. All nonconstant monic
polynomials have one of these two degrees; no linear orbit is omitted.

Completeness here concerns degree coverage, not the existence of an irreducible
mod-prime reduction for every rational irreducible polynomial. That latter
property need not hold. SysFacts continues to accept an arbitrary independently
proved rational irreducibility theorem; this adapter is for the actual orbit
banks whose saved modular certificates satisfy the higher-degree criterion. -/
namespace JonesRec.Ore.Sys
open JonesRec.Ore.Native

/-- Linear monic polynomials use their direct irreducibility proof; higher
orders use the sound existing rational scaling/Rabin certificate. -/
def OrbitIrreducibilityOK (p : ℕ) (can : List ℚ) (D : ℕ) : Prop :=
  (can.length = 2 ∧ can.getD 1 0 = 1) ∨
    (2 ≤ can.length - 1 ∧ IrrQOK p can D)

instance (p : ℕ) (can : List ℚ) (D : ℕ) : Decidable (OrbitIrreducibilityOK p can D) := by
  unfold OrbitIrreducibilityOK; infer_instance

theorem irreducible_of_orbitIrreducibilityOK {p : ℕ} [Fact p.Prime]
    {can : List ℚ} {D : ℕ} (h : OrbitIrreducibilityOK p can D) :
    Irreducible (polyQ can) := by
  rcases h with ⟨hlen, hmonic⟩ | ⟨_, hrabin⟩
  · exact (prime_polyQ_of_lin (e := { gamma := 0, factor := can, mult := 1 })
      hlen (by simpa [hlen] using hmonic)).irreducible
  · exact irreducible_polyQ_of_irrQOK hrabin

/-- Regression: the old remainder predicate rejects the irreducible linear
polynomial X+1. This is an incomplete arithmetic predicate, not a counterexample
to its soundness theorem. -/
theorem linear_rabin_rejects : ¬ RabinOK 3 [(1 : ZMod 3), 1] 1 := by decide +kernel

theorem linear_complete_accepts : OrbitIrreducibilityOK 3 [(1 : ℚ), 1] 1 := by
  left
  decide +kernel

end JonesRec.Ore.Sys
#print axioms JonesRec.Ore.Sys.irreducible_of_orbitIrreducibilityOK
#print axioms JonesRec.Ore.Sys.linear_rabin_rejects
#print axioms JonesRec.Ore.Sys.linear_complete_accepts
