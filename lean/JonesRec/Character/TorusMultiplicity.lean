import JonesRec.Character.TorusPeripheral
import JonesRec.Character.QuotientResultant
import JonesRec.Character.CyclicMultiplicity

/-!
The longitude norm in the T(2,9) trace algebra. The geometric input
identifying the longitude function is proved separately from the linear
algebra calculation here; the comparison keeps the full degree-four algebra.
-/
namespace JonesRec.Character
open Polynomial

/-- Scalar multiplication records the entire vector-space dimension in its
characteristic polynomial, even for a reduced algebra. -/
theorem quotientCharpoly_constant {K : Type*} [Field K]
    (f : K[X]) (hf : f.Monic) (a : K) :
    quotientCharpoly f hf (C a) = (X-C a)^f.natDegree := by
  letI := hf.finite_adjoinRoot
  have he : Algebra.lmul K (AdjoinRoot f) (AdjoinRoot.mk f (C a)) =
      0-(-a) • (1 : Module.End K (AdjoinRoot f)) := by
    ext x
    simp [Algebra.smul_def]
  rw [quotientCharpoly, he, LinearMap.charpoly_sub_smul, LinearMap.charpoly_zero]
  simp only [Polynomial.pow_comp, X_comp, map_neg]
  rw [(AdjoinRoot.powerBasis' hf).finrank]
  congr 2

theorem quotient_minpoly_constant {K : Type*} [Field K]
    (f : K[X]) (hf : f.Monic) (hd : 0 < f.natDegree) (a : K) :
    minpoly K (Algebra.lmul K (AdjoinRoot f) (AdjoinRoot.mk f (C a))) = X-C a := by
  letI := AdjoinRoot.nontrivial f (by
    rw [degree_eq_natDegree hf.ne_zero]
    exact_mod_cast (Nat.ne_of_gt hd))
  rw [multiplication_minpoly]
  exact minpoly.eq_X_sub_C _ a

namespace TorusTrace

/-- This statement is over any field, so in the application take K=C(M)
and c=-M^(-18), the longitude function on the eigenvalue cover. -/
theorem degree_four_scalar_norm {K : Type*} [Field K] (c : K) :
    quotientCharpoly (equation K 4) equation_four_monic (C c) = (X-C c)^4 ∧
      minpoly K (Algebra.lmul K (AdjoinRoot (equation K 4))
        (AdjoinRoot.mk (equation K 4) (C c))) = X-C c ∧
      imageResultant (equation K 4) (C c) = (X-C c)^4 := by
  have hc := quotientCharpoly_constant (equation K 4) equation_four_monic c
  rw [equation_four_degree] at hc
  refine ⟨hc, ?_, ?_⟩
  · exact quotient_minpoly_constant _ equation_four_monic (by rw [equation_four_degree]; decide) c
  · rw [← quotientCharpoly_eq_resultant _ equation_four_monic, hc]


abbrev TraceAlgebra (K : Type*) [Field K] := AdjoinRoot (equation K 4)

noncomputable instance traceAlgebra_finite (K : Type*) [Field K] : Module.Finite K (TraceAlgebra K) :=
  equation_four_monic.finite_adjoinRoot

noncomputable def meridianUnit {K : Type*} [Field K] (s : Kˣ) : (TraceAlgebra K)ˣ :=
  Units.map (algebraMap K (TraceAlgebra K)) s

noncomputable def rileyParameter {K : Type*} [Field K] (s : Kˣ) : TraceAlgebra K :=
  (meridianUnit s : TraceAlgebra K)^2 + (↑(meridianUnit s)⁻¹ : TraceAlgebra K)^2 -
    AdjoinRoot.root (equation K 4)

/-- The entry of the actual preferred-longitude word in the universal
nonabelian trace family; not a separately assigned scalar operator. -/
noncomputable def actualLongitude {K : Type*} [Field K] (s : Kˣ) : TraceAlgebra K :=
  ((Presentations.wordValue (Riley.upperDiagonalSL (meridianUnit s))
    (Riley.lowerDiagonalSL (meridianUnit s) (rileyParameter s))
    (Presentations.peripheralWord 9 1) : Riley.SL2 (TraceAlgebra K)) :
      Riley.Mat (TraceAlgebra K)) 0 0

theorem actualLongitude_eq {K : Type*} [Field K] (s : Kˣ) :
    actualLongitude s = algebraMap K (TraceAlgebra K) (-(↑s⁻¹ : K)^18) := by
  have ht : Matrix.trace
      (Riley.upperDiagonal (meridianUnit s : TraceAlgebra K) (↑(meridianUnit s)⁻¹) *
       Riley.lowerDiagonal (meridianUnit s : TraceAlgebra K) (↑(meridianUnit s)⁻¹)
         (rileyParameter s)) = AdjoinRoot.root (equation K 4) := by
    simp [rileyParameter, Riley.upperDiagonal, Riley.lowerDiagonal,
      Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  have hz : (equation (TraceAlgebra K) 4).eval
      (AdjoinRoot.root (equation K 4)) = 0 := by
    have he := AdjoinRoot.eval₂_root (equation K 4)
    simpa [equation_four] using he
  rw [actualLongitude, nine_longitude_entry _ _ (by rw [ht]; exact hz)]
  change -(algebraMap K (TraceAlgebra K) (↑s⁻¹ : K))^18 =
    algebraMap K (TraceAlgebra K) (-(↑s⁻¹ : K)^18)
  simp only [map_neg, map_pow]

/-- The concrete multiplicity theorem for the actual longitude of T(2,9).
Over K=C(M), s=M, the three polynomials are (L+M^-18)^4, L+M^-18,
and (L+M^-18)^4 respectively. -/
theorem actualLongitude_multiplicity {K : Type*} [Field K] (s : Kˣ) :
    (Algebra.lmul K (TraceAlgebra K) (actualLongitude s)).charpoly =
      (Polynomial.X-Polynomial.C (-(↑s⁻¹ : K)^18))^4 ∧
    minpoly K (Algebra.lmul K (TraceAlgebra K) (actualLongitude s)) =
      Polynomial.X-Polynomial.C (-(↑s⁻¹ : K)^18) ∧
    imageResultant (equation K 4) (Polynomial.C (-(↑s⁻¹ : K)^18)) =
      (Polynomial.X-Polynomial.C (-(↑s⁻¹ : K)^18))^4 := by
  rw [actualLongitude_eq]
  exact degree_four_scalar_norm (-(↑s⁻¹ : K)^18)

end TorusTrace
end JonesRec.Character

#print axioms JonesRec.Character.TorusTrace.degree_four_scalar_norm

#print axioms JonesRec.Character.TorusTrace.actualLongitude_multiplicity
