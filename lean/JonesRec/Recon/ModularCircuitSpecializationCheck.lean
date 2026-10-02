import JonesRec.Recon.ModularCircuitSpecialization
import JonesRec.Recon.ModularIdentityCheck

/-! Specializing v at three points per prime while N remains formal.
These checks exercise interpolation, not the existing packed height tests. -/
namespace JonesRec.Recon.ModularCircuitSpecializationCheck
open PolynomialCircuit ModularIdentityCheck ModularCircuitSpecialization
open scoped Matrix

private def points (p : ℕ) : Finset (ZMod p) := {0,1,2}

/-- Existing binomial circuit certified by three v-points in each of F5,F7. -/
theorem binomial_by_specializations {R : Type*} [CommRing R] (xs : Fin 2 → R) :
    eval xs binomial = 0 := by
  apply zero_of_specializations binomial 3 (by decide) (by decide) [5,7]
    (by intro p hp; simp at hp
        rcases hp with rfl | rfl <;> decide)
    (by decide) (by decide) points
  · intro p hp
    simp at hp
    rcases hp with rfl | rfl <;> decide
  · intro p _ g _
    simp [binomial,x,y,neg,eval]
    ring

def singlePointTrap : Expr 2 := .add (.var 0) (.int (-2))

/-- N remains formal and both primes agree at v=2, yet this proves no identity. -/
theorem trap_vanishes_at_two :
    eval ![Polynomial.C (2 : ZMod 5),Polynomial.X] singlePointTrap =
      (0 : Polynomial (ZMod 5)) ∧
    eval ![Polynomial.C (2 : ZMod 7),Polynomial.X] singlePointTrap =
      (0 : Polynomial (ZMod 7)) := by
  norm_num [singlePointTrap,eval,Polynomial.C_ofNat]

theorem trap_nonzero : eval ![(3 : ℤ),0] singlePointTrap ≠ 0 := by
  norm_num [singlePointTrap,eval,Polynomial.C_ofNat]

/-- The strict interpolation point-count premise blocks the trap. -/
theorem trap_insufficient_points :
    ¬ degree singlePointTrap 0 < ({(2 : ZMod 5)} : Finset (ZMod 5)).card := by
  decide

end JonesRec.Recon.ModularCircuitSpecializationCheck
