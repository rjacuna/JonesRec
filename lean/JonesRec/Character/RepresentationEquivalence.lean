import JonesRec.Character.RepresentationIdeal

/-!
# The universal coordinate algebra really represents the presentation

For every commutative ring `R`, ring homomorphisms from the coordinate
quotient to `R` correspond to representations of the presented group in
`SL(2,R)`. No quotient by conjugation is taken.
-/

namespace JonesRec.Character.RepresentationIdeal

abbrev CoordinateAlgebra {n : ℕ} (words : List (Word n)) :=
  CoordinateRing n ⧸ ideal words

abbrev Solutions {n : ℕ} (words : List (Word n)) (R : Type*) [CommRing R] :=
  {v : Coordinates n → R // IsSolution words v}

def solutionsEquivRepresentations {n : ℕ} (words : List (Word n))
    (R : Type*) [CommRing R] :
    Solutions words R ≃ (Presented words →* Matrix.SpecialLinearGroup (Fin 2) R) where
  toFun v := solutionRepresentation v.property
  invFun ρ := ⟨representationCoordinates ρ, representation_isSolution ρ⟩
  left_inv v := by
    apply Subtype.ext
    funext a
    simp [representationCoordinates, solutionGenerators, pointMatrix]
  right_inv ρ := (solutionRepresentation_unique (representation_isSolution ρ) ρ rfl).symm

noncomputable def solutionPoint {n : ℕ} {R : Type*} [CommRing R]
    {words : List (Word n)} {v : Coordinates n → R} (h : IsSolution words v) :
    CoordinateAlgebra words →+* R :=
  Ideal.Quotient.lift (ideal words) (evaluate v)
    (fun _ ha => (ideal_le_kernel_iff words v).mpr h ha)

noncomputable def pointCoordinates {n : ℕ} {R : Type*} [CommRing R]
    {words : List (Word n)} (f : CoordinateAlgebra words →+* R) : Coordinates n → R :=
  fun a => f (Ideal.Quotient.mk (ideal words) (MvPolynomial.X a))

theorem evaluate_pointCoordinates {n : ℕ} {R : Type*} [CommRing R]
    {words : List (Word n)} (f : CoordinateAlgebra words →+* R) :
    evaluate (pointCoordinates f) = f.comp (Ideal.Quotient.mk (ideal words)) := by
  apply MvPolynomial.ringHom_ext
  · intro z
    simp [evaluate]
  · intro a
    simp [evaluate, pointCoordinates]

theorem point_isSolution {n : ℕ} {R : Type*} [CommRing R]
    {words : List (Word n)} (f : CoordinateAlgebra words →+* R) :
    IsSolution words (pointCoordinates f) := by
  apply (ideal_le_kernel_iff words _).mp
  intro a ha
  change evaluate (pointCoordinates f) a = 0
  rw [evaluate_pointCoordinates]
  change f (Ideal.Quotient.mk (ideal words) a) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]

noncomputable def pointsEquivSolutions {n : ℕ} (words : List (Word n))
    (R : Type*) [CommRing R] :
    (CoordinateAlgebra words →+* R) ≃ Solutions words R where
  toFun f := ⟨pointCoordinates f, point_isSolution f⟩
  invFun v := solutionPoint v.property
  left_inv f := by
    apply Ideal.Quotient.ringHom_ext
    change (solutionPoint (point_isSolution f)).comp (Ideal.Quotient.mk (ideal words)) = _
    rw [solutionPoint, Ideal.Quotient.lift_comp_mk, evaluate_pointCoordinates]
  right_inv v := by
    apply Subtype.ext
    funext a
    simp [pointCoordinates, solutionPoint, evaluate]

/-- The coordinate-quotient universal property, with both directions proved. -/
noncomputable def pointsEquivRepresentations {n : ℕ} (words : List (Word n))
    (R : Type*) [CommRing R] :
    (CoordinateAlgebra words →+* R) ≃ (Presented words →* Matrix.SpecialLinearGroup (Fin 2) R) :=
  (pointsEquivSolutions words R).trans (solutionsEquivRepresentations words R)

end JonesRec.Character.RepresentationIdeal

#print axioms JonesRec.Character.RepresentationIdeal.pointsEquivRepresentations
