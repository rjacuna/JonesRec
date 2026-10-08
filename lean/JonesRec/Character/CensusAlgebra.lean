import JonesRec.Character.CensusGeometry

/-!
# The normalized parabolic coordinate algebra

Squarefreeness implies that these finite algebras over Q are reduced. This
does not assert reducedness of a full representation or character scheme.
-/

namespace JonesRec.Character.Riley.CensusEntry

open Polynomial

abbrev ParabolicAlgebra (c : CensusEntry) := AdjoinRoot (c.phi.map (Int.castRingHom ℚ))

instance parabolicAlgebra_finite (c : CensusEntry) : FiniteDimensional ℚ c.ParabolicAlgebra :=
  (AdjoinRoot.powerBasis c.squarefree.ne_zero).finite

instance parabolicAlgebra_reduced (c : CensusEntry) : IsReduced c.ParabolicAlgebra :=
  (Ideal.isRadical_iff_quotient_reduced _).mp
    (isRadical_iff_span_singleton.mp c.squarefree.isRadical)

theorem parabolicAlgebra_rank (c : CensusEntry) :
    Module.finrank ℚ c.ParabolicAlgebra = (c.p-1)/2 := by
  change Module.finrank ℚ (ℚ[X] ⧸ Ideal.span {c.phi.map (Int.castRingHom ℚ)}) = _
  rw [finrank_quotient_span_eq_natDegree,
    Polynomial.natDegree_map_eq_of_injective Int.cast_injective, c.degree]

end JonesRec.Character.Riley.CensusEntry

#print axioms JonesRec.Character.Riley.CensusEntry.parabolicAlgebra_reduced
#print axioms JonesRec.Character.Riley.CensusEntry.parabolicAlgebra_rank
