import JonesRec.Recon.ModularIndexOrbit
import JonesRec.Recon.ModularIdentityCheck

namespace JonesRec.Recon.ModularIndexOrbitCheck
open PolynomialCircuit ModularIndexOrbit ModularIdentityCheck
open scoped Matrix

private def points (p : ℕ) : Finset (ZMod p) := {2,3,4}

theorem binomial_by_orbits {R : Type*} [CommRing R] (xs : Fin 2 → R) :
    eval xs binomial = 0 := by
  apply zero_of_power_orbits binomial 3 (by decide) (by decide) [7,11]
    (by intro p hp; simp at hp
        rcases hp with rfl | rfl <;> decide)
    (by decide) (by decide) points
  · intro p hp
    simp at hp
    rcases hp with rfl | rfl <;> decide
  · intro p hp g hg
    simp at hp
    rcases hp with rfl | rfl
    all_goals
      simp [points] at hg
      rcases hg with rfl | rfl | rfl <;> decide
  · intro p _ g _ i
    simp [binomial,x,y,neg,eval]
    ring

/-- For the q-holonomic constant sequence, this is the residual of Q^12-1. -/
def periodicTrap : Expr 2 := .add (.pow (.var 1) 12) (.int (-1))

theorem trap_zero_mod_five (n : ℕ) :
    eval ![(2 : ZMod 5),(2 : ZMod 5)^n] periodicTrap = 0 := by
  change ((2 : ZMod 5)^n)^12 + (-1 : ℤ) = 0
  rw [pow_right_comm]
  have h : (2 : ZMod 5)^12 = 1 := by decide
  simp [h]

theorem trap_zero_mod_seven (n : ℕ) :
    eval ![(2 : ZMod 7),(2 : ZMod 7)^n] periodicTrap = 0 := by
  change ((2 : ZMod 7)^n)^12 + (-1 : ℤ) = 0
  rw [pow_right_comm]
  have h : (2 : ZMod 7)^12 = 1 := by decide
  simp [h]

theorem trap_nonzero : eval ![(2 : ℤ),2] periodicTrap ≠ 0 := by
  norm_num [periodicTrap,eval]

/-- Degree12 needs13 distinct index powers; the short orbit fails this guard. -/
theorem trap_fails_orbit_guard :
    ¬ Function.Injective (fun i : Fin (degree periodicTrap 1 + 1) => (2 : ZMod 5)^i.val) := by
  intro h
  have repeated := h (a₁ := 0) (a₂ := 4) (by decide)
  exact (by decide : (0 : Fin (degree periodicTrap 1 + 1)) ≠ 4) repeated

#print axioms binomial_by_orbits
#print axioms trap_zero_mod_five
#print axioms trap_nonzero
end JonesRec.Recon.ModularIndexOrbitCheck
