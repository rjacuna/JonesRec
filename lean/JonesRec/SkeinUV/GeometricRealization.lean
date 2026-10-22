import JonesRec.SkeinUV.SkeinReconstruction
import Mathlib.Algebra.Polynomial.Basis

/-! The concrete linear map used to interpret production polynomials.

The monomial y^j is sent to the geometric j-component basis link, with each
component placed independently by the existing construction. The quotient
uses its pre-existing geometric relations, not the producer's computed rows.
No multiplication on the attached skein module is needed or introduced.
-/
namespace JonesRec.SkeinUV.SkeinGluing
open Polynomial SlideExterior
noncomputable section
variable {K : Type*} [Field K] {p q : SlideBasis.Point}

/-- Interpret a polynomial as an actual finite linear combination of the
independently placed basis links, before taking any geometric quotient. -/
def realizeFree (δ : BasisPerturbation) : K[X] →ₗ[K] ClosedFree K :=
  (Finsupp.linearCombination K (fun j : ℕ => Finsupp.single (δ.family j) (1:K))).comp
    (Polynomial.basisMonomials K).repr.toLinearMap

/-- The attached interpretation is the geometric quotient map after the
explicit basis-link realization. -/
def realize (R : Set (RelativeFree K p q)) (δ : BasisPerturbation) :
    K[X] →ₗ[K] Closed R := (closedRelations R).mkQ.comp (realizeFree δ)

@[simp] theorem realizeFree_X_pow (δ : BasisPerturbation) (j : ℕ) :
    realizeFree (K := K) δ (X^j)=Finsupp.single (δ.family j) 1 := by
  have h : (X^j:K[X])=(Polynomial.basisMonomials K) j := by
    simp [Polynomial.coe_basisMonomials,Polynomial.monomial_one_right_eq_X_pow]
  rw [h]
  change Finsupp.linearCombination K (fun n : ℕ => Finsupp.single (δ.family n) (1:K))
    ((Polynomial.basisMonomials K).repr ((Polynomial.basisMonomials K) j))=_
  rw [(Polynomial.basisMonomials K).repr_self,Finsupp.linearCombination_single,one_smul]

@[simp] theorem realize_X_pow (R : Set (RelativeFree K p q))
    (δ : BasisPerturbation) (j : ℕ) :
    realize R δ (X^j)=closedClass R (δ.family j) := by
  simp [realize,closedClass]

/-- In particular the empty basis link represents the constant one. -/
@[simp] theorem realize_one (R : Set (RelativeFree K p q)) (δ : BasisPerturbation) :
    realize R δ 1=closedClass R [] := by
  simpa [BasisPerturbation.family] using realize_X_pow R δ 0

/-- This interpretation is uniquely determined by its geometric basis
values. There is no additional arbitrary polynomial-to-module map. -/
theorem realize_unique (R : Set (RelativeFree K p q)) (δ : BasisPerturbation)
    (f : K[X] →ₗ[K] Closed R)
    (h : ∀ j, f (X^j)=closedClass R (δ.family j)) : f=realize R δ := by
  apply (Polynomial.basisMonomials K).ext
  intro j
  have he : (Polynomial.basisMonomials K) j=(X^j:K[X]) := by
    simp [Polynomial.coe_basisMonomials,Polynomial.monomial_one_right_eq_X_pow]
  rw [he,h,realize_X_pow]

/-- Exact remaining expansion criterion in the geometric presentation.
This is the original geometric relation space, not a newly imposed relation
asserting correctness of a produced row. -/
theorem realize_eq_class_iff (R : Set (RelativeFree K p q))
    (δ : BasisPerturbation) (poly : K[X]) (diagram : Link) :
    realize R δ poly=closedClass R diagram ↔
      realizeFree δ poly-Finsupp.single diagram 1 ∈ closedRelations R := by
  change (Submodule.Quotient.mk (realizeFree δ poly) : Closed R)=
    Submodule.Quotient.mk (Finsupp.single diagram 1) ↔ _
  exact Submodule.Quotient.eq (closedRelations R)

/-- Applying a genuine geometric relation to the concrete interpretation is
linear. This does not require an algebra structure on the attached module. -/
theorem realize_relation_combination (R : Set (RelativeFree K p q))
    (δ : BasisPerturbation) {n : ℕ} (left right : Fin n → K[X])
    (h : ∀ j, realize R δ (right j)=realize R δ (left j))
    (c : Fin n → K) :
    realize R δ (∑ j, c j • (right j-left j))=0 := by
  simp only [map_sum,map_smul,map_sub,h,sub_self,smul_zero,Finset.sum_const_zero]

end
end JonesRec.SkeinUV.SkeinGluing
#print axioms JonesRec.SkeinUV.SkeinGluing.realize_X_pow
#print axioms JonesRec.SkeinUV.SkeinGluing.realize_unique
#print axioms JonesRec.SkeinUV.SkeinGluing.realize_relation_combination

#print axioms JonesRec.SkeinUV.SkeinGluing.realize_eq_class_iff

namespace JonesRec.SkeinUV.SharedGeometry
open Polynomial SkeinGluing SlideExterior
noncomputable section
variable {K : Type*} [Field K] {g : Geometry}

/-- The interpretation for this very attachment and its fixed basis region. -/
def Geometry.Attachment.meaning (a : g.Attachment (K := K)) (δ : BasisPerturbation) :
    K[X] →ₗ[K] Closed a.relations := SkeinGluing.realize a.relations δ

@[simp] theorem Geometry.Attachment.meaning_X_pow
    (a : g.Attachment (K := K)) (δ : BasisPerturbation) (j : ℕ) :
    a.meaning δ (X^j)=closedClass a.relations (δ.family j) :=
  realize_X_pow a.relations δ j

/-- The left-source obligation with the map and exterior both constructed.
The remaining criterion is precisely a skein expansion in the original
geometric relation space; no output row becomes a new relation. -/
theorem Geometry.Attachment.leftSource_iff
    (a : g.Attachment (K := K)) (δ : BasisPerturbation) (j : ℕ) (poly : K[X]) :
    a.meaning δ poly=productionClose a.relations δ j a.local.left ↔
      realizeFree δ poly-Finsupp.single (g.link .left δ j) 1 ∈ closedRelations a.relations := by
  rw [(a.close_coordinates δ j).1]
  exact realize_eq_class_iff a.relations δ poly _

/-- The analogous right-source obligation, in the same presentation. -/
theorem Geometry.Attachment.rightSource_iff
    (a : g.Attachment (K := K)) (δ : BasisPerturbation) (j : ℕ) (poly : K[X]) :
    a.meaning δ poly=productionClose a.relations δ j a.local.right ↔
      realizeFree δ poly-Finsupp.single (g.link .right δ j) 1 ∈ closedRelations a.relations := by
  rw [(a.close_coordinates δ j).2]
  exact realize_eq_class_iff a.relations δ poly _

end
end JonesRec.SkeinUV.SharedGeometry
#print axioms JonesRec.SkeinUV.SharedGeometry.Geometry.Attachment.leftSource_iff
#print axioms JonesRec.SkeinUV.SharedGeometry.Geometry.Attachment.rightSource_iff
