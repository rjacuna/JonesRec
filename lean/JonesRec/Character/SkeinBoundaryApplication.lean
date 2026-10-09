import JonesRec.Character.SpecializationObstruction

/-!
# Applications to the knot exterior skein boundary action

This file exposes literature inputs as ordinary explicit hypotheses, not
axioms. The topological construction of the skein module is external:
`B` is the boundary skein algebra, `S` the exterior skein module, and `v`
the empty link. The action is allowed to be noncommutative.

The obstruction application needs only parameter-torsion-freeness of S.
The localized degree application additionally needs finite freeness over
the regular coefficient PID and the classical/generic boundary presentations.
These are not asserted for all knots by a blanket freeness theorem.
-/
namespace JonesRec.Character.SkeinBoundaryApplication
open LinearMap Module TensorProduct Polynomial
open SpecializationObstruction
noncomputable section

variable {R B S : Type*} [CommRing R] [Ring B]
    [Module R B] [AddCommGroup S] [Module R S] [Module B S]
    [IsScalarTower R B S]

/-- The actual form of the peripheral map: act on the empty link. -/
def emptyLinkAction (v : S) : B →ₗ[R] S where
  toFun b := b • v
  map_add' b c := add_smul b c v
  map_smul' r b := smul_assoc r b v

/-- Apply the obstruction theorem to the skein boundary action, assuming
only the torsion-freeness needed at the specialization parameter. -/
def skeinObstruction (v : S) (h : R)
    (hs : Function.Injective (parameterMap h S)) :
    ((residueMap h (emptyLinkAction (R := R) (B := B) v)).ker ⧸
      (oldRelations h (emptyLinkAction (R := R) (B := B) v)).range) ≃ₗ[R]
      CokernelTorsion h (emptyLinkAction (R := R) (B := B) v) :=
  obstructionEquiv h (emptyLinkAction (R := R) (B := B) v) hs

/-- Lê's freeness input implies the required injectivity, even before
meridian localization and without a finite-rank assumption. -/
def skeinObstruction_of_free [IsDomain R] [Module.Free R S]
    (v : S) (h : R) (hh : h ≠ 0) :
    ((residueMap h (emptyLinkAction (R := R) (B := B) v)).ker ⧸
      (oldRelations h (emptyLinkAction (R := R) (B := B) v)).range) ≃ₗ[R]
      CokernelTorsion h (emptyLinkAction (R := R) (B := B) v) :=
  obstructionEquiv_of_free h hh (emptyLinkAction (R := R) (B := B) v)

section ClassicalIdentification
variable {D E : Type*} [AddCommGroup D] [Module R D]
    [AddCommGroup E] [Module R E]

/-- The skein/character identification transports the specialized kernel
onto the kernel of pullback along restriction of characters. -/
def classicalKernelEquiv (v : S) (h : R)
    (boundary : Residue h B ≃ₗ[R] D) (exterior : Residue h S ≃ₗ[R] E)
    (restriction : D →ₗ[R] E)
    (hc : ∀ x, restriction (boundary x) = exterior (residueMap h (emptyLinkAction (R := R) (B := B) v) x)) :
    (residueMap h (emptyLinkAction (R := R) (B := B) v)).ker ≃ₗ[R] restriction.ker where
  toFun x := ⟨boundary x, by
    change restriction (boundary x.val) = 0
    rw [hc, x.property, map_zero]⟩
  invFun y := ⟨boundary.symm y, by
    change residueMap h (emptyLinkAction (R := R) (B := B) v) (boundary.symm y.val) = 0
    apply exterior.injective
    rw [← hc, boundary.apply_symm_apply, y.property, map_zero]⟩
  left_inv x := by apply Subtype.ext; exact boundary.symm_apply_apply x
  right_inv y := by apply Subtype.ext; exact boundary.apply_symm_apply y
  map_add' x y := by apply Subtype.ext; exact map_add boundary x.val y.val
  map_smul' r x := by apply Subtype.ext; exact map_smul boundary r x.val

/-- The obstruction expressed using the actual classical restriction map.
The denominator is the specialized quantum peripheral ideal transported
through the boundary skein/character identification. -/
def classicalSkeinObstruction (v : S) (h : R)
    (hs : Function.Injective (parameterMap h S))
    (boundary : Residue h B ≃ₗ[R] D) (exterior : Residue h S ≃ₗ[R] E)
    (restriction : D →ₗ[R] E)
    (hc : ∀ x, restriction (boundary x) = exterior (residueMap h (emptyLinkAction (R := R) (B := B) v) x)) :
    (restriction.ker ⧸
      ((oldRelations h (emptyLinkAction (R := R) (B := B) v)).range.map
        (classicalKernelEquiv v h boundary exterior restriction hc).toLinearMap)) ≃ₗ[R]
      CokernelTorsion h (emptyLinkAction (R := R) (B := B) v) :=
  (Submodule.Quotient.equiv _ _
    (classicalKernelEquiv v h boundary exterior restriction hc) rfl).symm.trans
      (skeinObstruction v h hs)
end ClassicalIdentification

section LocalizedDegree
variable {k E : Type*} [Field k] [Algebra R k]
    [IsDomain R] [IsPrincipalIdealRing R]
    [Module.Finite R S] [Module.Free R S]
    [CommRing E] [Algebra k E] [FiniteDimensional k E]

/-- Specialize the map onto its image. Its surjectivity is proved, rather
than included as an additional boundary-surjectivity hypothesis. -/
def specializedImageAction (v : S)
    (source : k[X] ≃ₗ[k] (k ⊗[R] B)) :
    k[X] →ₗ[k] (k ⊗[R] (emptyLinkAction (R := R) (B := B) v).range) :=
  ((emptyLinkAction (R := R) (B := B) v).rangeRestrict.baseChange k).comp source.toLinearMap

omit [IsDomain R] [IsPrincipalIdealRing R] [Module.Finite R S] [Module.Free R S] in
theorem specializedImageAction_surjective (v : S)
    (source : k[X] ≃ₗ[k] (k ⊗[R] B)) :
    Function.Surjective (specializedImageAction v source) :=
  ((emptyLinkAction (R := R) (B := B) v).rangeRestrict.baseChange_surjective k
    (emptyLinkAction (R := R) (B := B) v).surjective_rangeRestrict).comp source.surjective

/-- The comparison to the ambient classical character algebra is induced
by the actual inclusion of the quantum boundary image. -/
def classicalComparison (v : S) (exterior : (k ⊗[R] S) ≃ₗ[k] E) :
    (k ⊗[R] (emptyLinkAction (R := R) (B := B) v).range) →ₗ[k] E :=
  exterior.toLinearMap.comp ((emptyLinkAction (R := R) (B := B) v).range.subtype.baseChange k)

/-- Application of the degree sandwich to the localized skein action.
The external inputs identify the specialized source, character algebra,
longitude and principal image kernel; no degree bound is assumed. -/
theorem skein_degree_bounds (v : S)
    (source : k[X] ≃ₗ[k] (k ⊗[R] B))
    (exterior : (k ⊗[R] S) ≃ₗ[k] E)
    (lambda : E) (g : k[X]) (hg : g.Monic)
    (hk : (specializedImageAction v source).ker =
      (Ideal.span ({g} : Set k[X])).restrictScalars k)
    (hc : ∀ p, classicalComparison v exterior (specializedImageAction v source p) =
      aeval lambda p) :
    (minpoly k lambda).natDegree ≤ g.natDegree ∧
    g.natDegree = Module.finrank R (emptyLinkAction (R := R) (B := B) v).range ∧
    g.natDegree ≤ (Algebra.lmul k E lambda).charpoly.natDegree :=
  BoundaryOrder.degree_norm_bounds_over_pid (emptyLinkAction (R := R) (B := B) v).range g hg
    (specializedImageAction v source) (specializedImageAction_surjective v source)
    hk (classicalComparison v exterior) lambda hc exterior.symm

/-- The generic action on the same image lattice, obtained by base change. -/
def genericImageAction {F : Type*} [Field F] [Algebra R F]
    [MulSemiringAction (Multiplicative ℕ) F] (v : S)
    (source : SkewPolynomial F ≃ₗ[F] (F ⊗[R] B)) :
    SkewPolynomial F →ₗ[F] (F ⊗[R] (emptyLinkAction (R := R) (B := B) v).range) :=
  ((emptyLinkAction (R := R) (B := B) v).rangeRestrict.baseChange F).comp source.toLinearMap

/-- The minimum peripheral Ore order satisfies the same bounds. This is
not an assertion about a stored or minimal Jones recurrence. -/
theorem skein_minimum_order_bounds {F : Type*} [Field F] [Algebra R F]
    [MulSemiringAction (Multiplicative ℕ) F]
    (v : S) (source : k[X] ≃ₗ[k] (k ⊗[R] B))
    (exterior : (k ⊗[R] S) ≃ₗ[k] E)
    (lambda : E) (g : k[X]) (hg : g.Monic)
    (hk : (specializedImageAction v source).ker =
      (Ideal.span ({g} : Set k[X])).restrictScalars k)
    (hc : ∀ p, classicalComparison v exterior (specializedImageAction v source p) =
      aeval lambda p)
    (genericSource : SkewPolynomial F ≃ₗ[F] (F ⊗[R] B))
    (G : SkewPolynomial F) (d : ℕ) (horder : Ore.ExactOrd G d)
    (hkill : ∀ p, genericImageAction v genericSource (p*G) = 0)
    (hminimal : ∀ p, Ore.OrdLT p d → genericImageAction v genericSource p = 0 → p = 0) :
    (minpoly k lambda).natDegree ≤ d ∧
    d = g.natDegree ∧ g.natDegree = Module.finrank R (emptyLinkAction (R := R) (B := B) v).range ∧
    d ≤ (Algebra.lmul k E lambda).charpoly.natDegree := by
  letI : Module.Free R (emptyLinkAction (R := R) (B := B) v).range := inferInstance
  exact BoundaryOrder.boundary_generator_order_bounds (emptyLinkAction (R := R) (B := B) v).range g hg
    (specializedImageAction v source) (specializedImageAction_surjective v source)
    hk (classicalComparison v exterior) lambda hc exterior.symm
    (genericImageAction v genericSource)
    (((emptyLinkAction (R := R) (B := B) v).rangeRestrict.baseChange_surjective F
      (emptyLinkAction (R := R) (B := B) v).surjective_rangeRestrict).comp genericSource.surjective)
    G d horder hkill hminimal
end LocalizedDegree

end
end JonesRec.Character.SkeinBoundaryApplication

#print axioms JonesRec.Character.SkeinBoundaryApplication.skeinObstruction_of_free
#print axioms JonesRec.Character.SkeinBoundaryApplication.classicalSkeinObstruction
#print axioms JonesRec.Character.SkeinBoundaryApplication.skein_degree_bounds
#print axioms JonesRec.Character.SkeinBoundaryApplication.skein_minimum_order_bounds
