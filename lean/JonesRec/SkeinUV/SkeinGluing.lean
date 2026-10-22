import JonesRec.SkeinUV.SlideExterior
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Span.Basic

/-! Exterior gluing on relative skein presentations.

A relation is a finite linear combination of relative diagrams. The closed
presentation imposes its copies in every admissible exterior, exactly the
locality used in the definition of a skein module. The relation family is
an input, not an equality of the two slide diagrams. No slide relation is
inserted by this construction. Maps on both free modules and quotients are
constructed; a linear gluing map is never assumed.
-/
namespace JonesRec.SkeinUV.SkeinGluing
open SlideExterior SlideBasis
noncomputable section
variable {K : Type*} [Field K] {p q : Point}

abbrev RelativeFree (K : Type*) [Field K] (p q : Point) := Arc p q →₀ K
abbrev ClosedFree (K : Type*) [Field K] := Link →₀ K

/-- Linear extension of the literal polygon-and-basis-link constructor. -/
def glueFree (e : Exterior p q) : RelativeFree K p q →ₗ[K] ClosedFree K :=
  Finsupp.lmapDomain K K e.glue

@[simp] theorem glueFree_single (e : Exterior p q) (a : Arc p q) (r : K) :
    (glueFree e) (Finsupp.single a r)=Finsupp.single (e.glue a) r := by
  simp [glueFree]

/-- Relations in the local relative skein presentation. -/
def relativeRelations (R : Set (RelativeFree K p q)) : Submodule K (RelativeFree K p q) :=
  Submodule.span K R

/-- The same local relations inserted into arbitrary admissible exteriors.
This is a locality closure of R, not a newly assumed vanishing slide row. -/
def closedRelations (R : Set (RelativeFree K p q)) : Submodule K (ClosedFree K) :=
  Submodule.span K {v | ∃ e : Exterior p q, ∃ r∈R, (glueFree e) r=v}

abbrev Relative (R : Set (RelativeFree K p q)) := RelativeFree K p q ⧸ relativeRelations R
abbrev Closed (R : Set (RelativeFree K p q)) := ClosedFree K ⧸ closedRelations R

/-- Every generator of the relative relation submodule maps into the
closed relation submodule. Hence all linear consequences do too. -/
theorem respects_relations (e : Exterior p q) (R : Set (RelativeFree K p q)) :
    relativeRelations R ≤ (closedRelations R).comap (glueFree e) := by
  apply Submodule.span_le.mpr
  intro r hr
  exact Submodule.subset_span ⟨e,r,hr,rfl⟩

/-- Gluing descends to a well-defined linear map on the quotient presentation. -/
def glueMap (e : Exterior p q) (R : Set (RelativeFree K p q)) :
    Relative R →ₗ[K] Closed R :=
  (relativeRelations R).mapQ (closedRelations R) (glueFree e) (respects_relations e R)

def relativeClass (R : Set (RelativeFree K p q)) (a : Arc p q) : Relative R :=
  (relativeRelations R).mkQ (Finsupp.single a 1)

def closedClass (R : Set (RelativeFree K p q)) (l : Link) : Closed R :=
  (closedRelations R).mkQ (Finsupp.single l 1)

/-- The map on a diagram class is the class of the actual glued diagram. -/
@[simp] theorem glueMap_class (e : Exterior p q) (R : Set (RelativeFree K p q))
    (a : Arc p q) : glueMap e R (relativeClass R a)=closedClass R (e.glue a) := by
  simp [glueMap,relativeClass,closedClass,Submodule.mapQ_apply]

/-- Construct every `close j` from the fixed connector and actual j-component
basis family. No arbitrary family of linear maps is an argument. -/
def productionClose (R : Set (RelativeFree K p q)) (δ : BasisPerturbation) (j : ℕ) :
    Relative R →ₗ[K] Closed R :=
  glueMap (productionExterior δ p q j) R

@[simp] theorem productionClose_left (c : SlideClosure.Cut Point)
    (R : Set (RelativeFree K c.p c.q)) (δ : BasisPerturbation) (j : ℕ) :
    productionClose R δ j (relativeClass R (leftArc c))=
      closedClass R (Loop.ofList (c.left (connector c.p c.q)) 0 :: δ.family j) := by
  simp [productionClose]

@[simp] theorem productionClose_right (c : SlideClosure.Cut Point)
    (R : Set (RelativeFree K c.p c.q)) (δ : BasisPerturbation) (j : ℕ) :
    productionClose R δ j (relativeClass R (rightArc c))=
      closedClass R (Loop.ofList (c.right (connector c.p c.q)) 0 :: δ.family j) := by
  simp [productionClose]

@[simp] theorem closedRelations_empty :
    closedRelations (∅ : Set (RelativeFree K p q))=⊥ := by
  simp [closedRelations]

/-- The construction does not collapse all closed diagrams by fiat. With
no input local relations, each diagram generator remains nonzero. -/
theorem closedClass_empty_ne_zero (l : Link) :
    closedClass (∅ : Set (RelativeFree K p q)) l≠0 := by
  intro h
  have hm := (Submodule.Quotient.mk_eq_zero
    (closedRelations (∅ : Set (RelativeFree K p q)))).mp h
  simp at hm

/-- A subsequent identification with the target skein module composes with
these maps. This identification belongs to the diagram-semantics binding,
not to exterior construction. -/
def productionCloseTo {M : Type*} [AddCommGroup M] [Module K M]
    (R : Set (RelativeFree K p q)) (δ : BasisPerturbation)
    (interpret : Closed R →ₗ[K] M) (j : ℕ) : Relative R →ₗ[K] M :=
  interpret.comp (productionClose R δ j)

end
end JonesRec.SkeinUV.SkeinGluing
#print axioms JonesRec.SkeinUV.SkeinGluing.respects_relations
#print axioms JonesRec.SkeinUV.SkeinGluing.glueMap_class
#print axioms JonesRec.SkeinUV.SkeinGluing.productionClose_right

#print axioms JonesRec.SkeinUV.SkeinGluing.closedClass_empty_ne_zero
