import JonesRec.Character.QuotientMultiplicity

/-! A generation hypothesis under which characteristic and minimal polynomials agree. -/

namespace JonesRec.Character

open Polynomial

theorem multiplication_minpoly {K A : Type*} [Field K] [Ring A] [Algebra K A]
    (x : A) : minpoly K (Algebra.lmul K A x) = minpoly K x :=
  minpoly.algHom_eq (Algebra.lmul K A) Algebra.lmul_injective x

/-- Generating the entire algebra, including its nilpotents, is sufficient.
Generating only its reduced quotient is a different hypothesis. -/
theorem multiplication_charpoly_of_generates {K A : Type*} [Field K] [CommRing A]
    [Algebra K A] [FiniteDimensional K A] (x : A)
    (hx : Algebra.adjoin K ({x} : Set A) = ⊤) :
    (Algebra.lmul K A x).charpoly = minpoly K (Algebra.lmul K A x) := by
  classical
  let pb := PowerBasis.ofAdjoinEqTop (Algebra.IsIntegral.isIntegral x) hx
  rw [multiplication_minpoly, ← LinearMap.charpoly_toMatrix _ pb.basis]
  change (Algebra.leftMulMatrix pb.basis pb.gen).charpoly = _
  rw [charpoly_leftMulMatrix]
  rfl

/-- A polynomial inverse for the parameter proves the required generation
condition inside the actual quotient, without passing to its radical. -/
theorem quotientCharpoly_eq_minpoly_of_parameter_recovered {K : Type*} [Field K]
    (f : K[X]) (hf : f.Monic) (ψ g : K[X])
    (hg : aeval (AdjoinRoot.mk f ψ) g = AdjoinRoot.root f) :
    quotientCharpoly f hf ψ =
      minpoly K (Algebra.lmul K (AdjoinRoot f) (AdjoinRoot.mk f ψ)) := by
  letI := hf.finite_adjoinRoot
  apply multiplication_charpoly_of_generates
  apply PowerBasis.adjoin_eq_top_of_gen_mem_adjoin (B := AdjoinRoot.powerBasis' hf)
  change AdjoinRoot.root f ∈ Algebra.adjoin K ({AdjoinRoot.mk f ψ} : Set (AdjoinRoot f))
  rw [Algebra.adjoin_singleton_eq_range_aeval, ← hg]
  exact ⟨g, rfl⟩

end JonesRec.Character

#print axioms JonesRec.Character.multiplication_charpoly_of_generates
#print axioms JonesRec.Character.quotientCharpoly_eq_minpoly_of_parameter_recovered
