import JonesRec.SkeinUV.CharacterDescent
import JonesRec.SkeinUV.IntegerRecoupling
import JonesRec.SkeinUV.Framing
import Mathlib.Tactic.NormNum

namespace JonesRec.SkeinUV.CharacterDescent.Examples
open Polynomial

example : orbitPolynomial (K := ℚ) 0 = 1 := by simp [orbitPolynomial]
example : orbitPolynomial (K := ℚ) 1 = -X := by simp [orbitPolynomial, tracePair_succ, tracePair_zero, Polynomial.C_ofNat]
example : orbitPolynomial (K := ℚ) 2 = X^2-2 := by
  simp [orbitPolynomial, tracePair_succ, tracePair_zero, Polynomial.C_ofNat]
  ring
example : orbitPolynomial (K := ℚ) 3 = -X^3+3*X := by
  simp [orbitPolynomial, tracePair_succ, tracePair_zero, Polynomial.C_ofNat]
  ring
example : orbitPolynomial (K := ℚ) 4 = X^4-4*X^2+2 := by
  simp [orbitPolynomial, tracePair_succ, tracePair_zero, Polynomial.C_ofNat]
  ring

/-- Incorrectly assigning a factor of two to a zero orbit changes the result. -/
theorem zero_orbit_not_two : orbitPolynomial (K := ℚ) 0 ≠ C 2 := by
  intro h
  have he := congrArg (Polynomial.eval (0:ℚ)) h
  norm_num [orbitPolynomial] at he

end JonesRec.SkeinUV.CharacterDescent.Examples
#print axioms JonesRec.SkeinUV.CharacterDescent.Examples.zero_orbit_not_two
