import JonesRec.Character.RileyFamily
import JonesRec.Character.Factors.K71F0
import JonesRec.Character.Factors.K74F0
import JonesRec.Character.Factors.K74F1
import JonesRec.Character.Factors.K77F0
import JonesRec.Character.Factors.K77F1
import JonesRec.Character.Factors.K811F0
import JonesRec.Character.Factors.K811F1

/-!
# Concrete corrections to the former PLAN.md

These results concern the parabolic polynomial. They do not discharge any
annihilation or minimality hypothesis of `Ore.Minimal`.
-/

namespace JonesRec.Character.Riley.RepairFacts

open Polynomial

theorem old_quartic_74_factorization :
    (X ^ 4 - 3 * X ^ 3 + 4 * X ^ 2 - 3 * X + 1 : ℤ[X]) =
      (X - 1) ^ 2 * (X ^ 2 - X + 1) := by ring

theorem old_quartic_77_factorization :
    (X ^ 4 - 5 * X ^ 3 + 8 * X ^ 2 - 5 * X + 1 : ℤ[X]) =
      (X - 1) ^ 2 * (X ^ 2 - 3 * X + 1) := by ring

theorem old_quintic_88_factorization :
    (X ^ 5 - 5 * X ^ 4 + 11 * X ^ 3 - 13 * X ^ 2 + 7 * X - 1 : ℤ[X]) =
      (X - 1) * (X ^ 4 - 4 * X ^ 3 + 7 * X ^ 2 - 6 * X + 1) := by ring

theorem old_quintic_89_factorization :
    (X ^ 5 - 7 * X ^ 4 + 17 * X ^ 3 - 19 * X ^ 2 + 9 * X - 1 : ℤ[X]) =
      (X - 1) * (X ^ 4 - 6 * X ^ 3 + 11 * X ^ 2 - 8 * X + 1) := by ring

theorem k811_at_one : (polynomial 27 17).eval 1 = -192 := by
  rw [Check.k8_11.polynomial_eq]
  norm_num [Check.k8_11.phi]

/-- The purported linear trefoil factor of the 8_11 parabolic polynomial does not exist. -/
theorem k811_no_trefoil_factor : ¬ (X - 1 : ℤ[X]) ∣ polynomial 27 17 := by
  rintro ⟨g, hg⟩
  have h := congrArg (Polynomial.eval (1 : ℤ)) hg
  norm_num [k811_at_one] at h

theorem k811_factors_irreducible :
    Irreducible (Check.k8_11.factor0.map (algebraMap ℤ ℚ)) ∧
    Irreducible (Check.k8_11.factor1.map (algebraMap ℤ ℚ)) :=
  ⟨Factors.K811F0.irreducible_rat, Factors.K811F1.irreducible_rat⟩

theorem k74_factors_irreducible :
    Irreducible (Check.k7_4.factor0.map (algebraMap ℤ ℚ)) ∧
    Irreducible (Check.k7_4.factor1.map (algebraMap ℤ ℚ)) :=
  ⟨Factors.K74F0.irreducible_rat, Factors.K74F1.irreducible_rat⟩

theorem k77_factors_irreducible :
    Irreducible (Check.k7_7.factor0.map (algebraMap ℤ ℚ)) ∧
    Irreducible (Check.k7_7.factor1.map (algebraMap ℤ ℚ)) :=
  ⟨Factors.K77F0.irreducible_rat, Factors.K77F1.irreducible_rat⟩

/-- A concrete distinction between rational and geometric irreducibility. -/
theorem k71_rational_not_complex :
    Irreducible (Check.k7_1.factor0.map (algebraMap ℤ ℚ)) ∧
    ¬ Irreducible (Check.k7_1.factor0.map (algebraMap ℤ ℂ)) := by
  refine ⟨Factors.K71F0.irreducible_rat, ?_⟩
  intro h
  have hd := IsAlgClosed.degree_eq_one_of_irreducible ℂ h
  have hn : (Check.k7_1.factor0.map (algebraMap ℤ ℂ)).natDegree = 3 := by
    norm_num [Check.k7_1.factor0, Polynomial.map_sub, Polynomial.map_add,
      Polynomial.map_mul, Polynomial.map_pow]
    compute_degree! <;> simp [Polynomial.coeff_one]
  have hn1 : (Check.k7_1.factor0.map (algebraMap ℤ ℂ)).natDegree = 1 :=
    Polynomial.natDegree_eq_of_degree_eq_some hd
  omega

end JonesRec.Character.Riley.RepairFacts

#print axioms JonesRec.Character.Riley.RepairFacts.k811_no_trefoil_factor
#print axioms JonesRec.Character.Riley.RepairFacts.k811_factors_irreducible
#print axioms JonesRec.Character.Riley.RepairFacts.k71_rational_not_complex
