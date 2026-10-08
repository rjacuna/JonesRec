import JonesRec.Character.Riley

namespace JonesRec.Character.Riley

open Polynomial

/-- A checked algebraic row. The knot label and its topological identification
are input metadata; all polynomial fields below carry proofs. -/
structure CensusEntry where
  label : String
  p : ℕ
  q : ℕ
  valid : ValidSchubert p q
  phi : ℤ[X]
  polynomial_eq : polynomial p q = phi
  degree : phi.natDegree = (p - 1) / 2
  unit : ℤ
  unit_sign : unit = 1 ∨ unit = -1
  factors : List ℤ[X]
  factorization : phi = C unit * factors.prod
  irreducible_factors : ∀ f ∈ factors, Irreducible (f.map (Int.castRingHom ℚ))
  factor_degrees : List ℕ
  degrees_checked : factors.map Polynomial.natDegree = factor_degrees
  squarefree : Squarefree (phi.map (Int.castRingHom ℚ))

end JonesRec.Character.Riley
