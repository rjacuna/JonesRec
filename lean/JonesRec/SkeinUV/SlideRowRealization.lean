import JonesRec.SkeinUV.SlideClosure
import JonesRec.SkeinUV.ProductionSlides
import JonesRec.SkeinUV.Framing
import JonesRec.SkeinUV.FramedHandleSlideLiterature
import JonesRec.SkeinUV.SkeinGluing

/-! Algebraic realization of a relative framed disk slide.

The local topological theorem is an equality in the relative skein module
of the attached handle and collar. For each independently placed basis
link, gluing its exterior together with the shared connector is a linear
map out of that relative module. No multiplication on the final skein
quotient is used. Blackboard projection changes cancel algebraically.

This file proves the passage from that LOCAL theorem and diagram-evaluation
bindings to `hslides`; it does not assume `hslides` or a numerical motion.
It does not prove the local PL topology theorem or the evaluation bindings.
-/
namespace JonesRec.SkeinUV.SlideRowRealization
open Polynomial
noncomputable section
variable {K M N : Type*} [Field K] [AddCommGroup M] [Module K M]
  [AddCommGroup N] [Module K N]

/-- A blackboard projection and its recorded reference-framing correction
represent exactly the reference-framed object. -/
theorem corrected_blackboard (A : Kˣ) (meaning : K[X] →ₗ[K] M)
    (raw : K[X]) (value : M) (projected reference : ℤ)
    (evaluation : meaning raw=Framing.factor A (projected-reference) • value) :
    meaning (C (Framing.factor A (reference-projected))*raw)=value := by
  rw [← smul_eq_C_mul,map_smul,evaluation,smul_smul,← Framing.factor_add]
  simp [Framing.factor]

/-- The relative disk-slide equality survives every exterior gluing,
including γ together with any independently placed finite basis link. -/
theorem glue_local_slide (left right : N) (diskSlide : right=left)
    {ι : Type*} (close : ι → N →ₗ[K] M) :
    ∀ j, close j right=close j left := by
  intro j
  exact congrArg (close j) diskSlide

/-- Literal bindings of the runtime's prepared slide columns. The raw
polynomials are blackboard evaluations before the `reference-projected`
correction. `close j` glues the SAME connector and the jth exterior link.
Only the elementary relative disk slide is imported from topology. -/
theorem hslides (S : ProductionSlides K) (A : Kˣ) (meaning : K[X] →ₗ[K] M)
    (left right : N) (diskSlide : right=left)
    (close : Fin (2*S.rank-2) → N →ₗ[K] M)
    (rawLeft rawRight : Fin (2*S.rank-2) → K[X])
    (projectedLeft projectedRight referenceLeft referenceRight : Fin (2*S.rank-2) → ℤ)
    (leftBinding : ∀ j, S.left j=
      C (Framing.factor A (referenceLeft j-projectedLeft j))*rawLeft j)
    (rightBinding : ∀ j, S.right j=
      C (Framing.factor A (referenceRight j-projectedRight j))*rawRight j)
    (leftEvaluation : ∀ j, meaning (rawLeft j)=
      Framing.factor A (projectedLeft j-referenceLeft j) • close j left)
    (rightEvaluation : ∀ j, meaning (rawRight j)=
      Framing.factor A (projectedRight j-referenceRight j) • close j right) :
    ∀ j, meaning (S.right j)=meaning (S.left j) := by
  intro j
  rw [rightBinding,leftBinding,
    corrected_blackboard A meaning _ _ _ _ (rightEvaluation j),
    corrected_blackboard A meaning _ _ _ _ (leftEvaluation j)]
  exact glue_local_slide left right diskSlide close j

/-- Consequently the ACTUAL right-minus-left rows, including normalization,
vanish in the attached skein module. No row-vanishing premise is supplied. -/
theorem normalized_rows (S : ProductionSlides K) (A : Kˣ) (meaning : K[X] →ₗ[K] M)
    (left right : N) (diskSlide : right=left)
    (close : Fin (2*S.rank-2) → N →ₗ[K] M)
    (rawLeft rawRight : Fin (2*S.rank-2) → K[X])
    (projectedLeft projectedRight referenceLeft referenceRight : Fin (2*S.rank-2) → ℤ)
    (leftBinding : ∀ j, S.left j=
      C (Framing.factor A (referenceLeft j-projectedLeft j))*rawLeft j)
    (rightBinding : ∀ j, S.right j=
      C (Framing.factor A (referenceRight j-projectedRight j))*rawRight j)
    (leftEvaluation : ∀ j, meaning (rawLeft j)=
      Framing.factor A (projectedLeft j-referenceLeft j) • close j left)
    (rightEvaluation : ∀ j, meaning (rawRight j)=
      Framing.factor A (projectedRight j-referenceRight j) • close j right)
    (d : ℕ) (hr : S.rank≤d) (hb : d≤S.bound) :
    meaning (S.reducer.row d)=0 :=
  S.normalized_relation meaning
    (hslides S A meaning left right diskSlide close rawLeft rawRight
      projectedLeft projectedRight referenceLeft referenceRight
      leftBinding rightBinding leftEvaluation rightEvaluation) d hr hb


/-- The explicit Lê literature input supplies the local equality; all
exterior gluing, projection corrections, and column composition remain
kernel-checked. The hypotheses bind evaluations, not slide-row equality. -/
theorem hslides_from_literature (S : ProductionSlides K) (A : Kˣ)
    (meaning : K[X] →ₗ[K] M) (left right : N)
    (literature : FramedHandleSlide.Literature left right)
    (close : Fin (2*S.rank-2) → N →ₗ[K] M)
    (rawLeft rawRight : Fin (2*S.rank-2) → K[X])
    (projectedLeft projectedRight referenceLeft referenceRight : Fin (2*S.rank-2) → ℤ)
    (leftBinding : ∀ j, S.left j=
      C (Framing.factor A (referenceLeft j-projectedLeft j))*rawLeft j)
    (rightBinding : ∀ j, S.right j=
      C (Framing.factor A (referenceRight j-projectedRight j))*rawRight j)
    (leftEvaluation : ∀ j, meaning (rawLeft j)=
      Framing.factor A (projectedLeft j-referenceLeft j) • close j left)
    (rightEvaluation : ∀ j, meaning (rawRight j)=
      Framing.factor A (projectedRight j-referenceRight j) • close j right) :
    ∀ j, meaning (S.right j)=meaning (S.left j) :=
  hslides S A meaning left right literature.framed_disk_slide close rawLeft rawRight
    projectedLeft projectedRight referenceLeft referenceRight
    leftBinding rightBinding leftEvaluation rightEvaluation

/-- Named literature-input route all the way to the normalized slide rows. -/
theorem normalized_rows_from_literature (S : ProductionSlides K) (A : Kˣ)
    (meaning : K[X] →ₗ[K] M) (left right : N)
    (literature : FramedHandleSlide.Literature left right)
    (close : Fin (2*S.rank-2) → N →ₗ[K] M)
    (rawLeft rawRight : Fin (2*S.rank-2) → K[X])
    (projectedLeft projectedRight referenceLeft referenceRight : Fin (2*S.rank-2) → ℤ)
    (leftBinding : ∀ j, S.left j=
      C (Framing.factor A (referenceLeft j-projectedLeft j))*rawLeft j)
    (rightBinding : ∀ j, S.right j=
      C (Framing.factor A (referenceRight j-projectedRight j))*rawRight j)
    (leftEvaluation : ∀ j, meaning (rawLeft j)=
      Framing.factor A (projectedLeft j-referenceLeft j) • close j left)
    (rightEvaluation : ∀ j, meaning (rawRight j)=
      Framing.factor A (projectedRight j-referenceRight j) • close j right)
    (d : ℕ) (hr : S.rank≤d) (hb : d≤S.bound) :
    meaning (S.reducer.row d)=0 :=
  S.normalized_relation meaning
    (hslides_from_literature S A meaning left right literature close rawLeft rawRight
      projectedLeft projectedRight referenceLeft referenceRight
      leftBinding rightBinding leftEvaluation rightEvaluation) d hr hb


/-- Production route with CONSTRUCTED exterior maps. The only remaining
semantic map interprets the closed-diagram presentation; it is shared by
all columns and belongs to the raw evaluator binding, not gluing.
Neither a family `close j` nor its values are supplied as assumptions. -/
theorem hslides_from_production_exterior (S : ProductionSlides K) (A : Kˣ)
    (meaning : K[X] →ₗ[K] M) (c : SlideClosure.Cut SlideBasis.Point)
    (R : Set (SkeinGluing.RelativeFree K c.p c.q))
    (δ : SlideExterior.BasisPerturbation)
    (interpret : SkeinGluing.Closed R →ₗ[K] M)
    (literature : FramedHandleSlide.Literature
      (SkeinGluing.relativeClass R (SlideExterior.leftArc c))
      (SkeinGluing.relativeClass R (SlideExterior.rightArc c)))
    (rawLeft rawRight : Fin (2*S.rank-2) → K[X])
    (projectedLeft projectedRight referenceLeft referenceRight : Fin (2*S.rank-2) → ℤ)
    (leftBinding : ∀ j, S.left j=
      C (Framing.factor A (referenceLeft j-projectedLeft j))*rawLeft j)
    (rightBinding : ∀ j, S.right j=
      C (Framing.factor A (referenceRight j-projectedRight j))*rawRight j)
    (leftEvaluation : ∀ j, meaning (rawLeft j)=
      Framing.factor A (projectedLeft j-referenceLeft j) •
        interpret (SkeinGluing.closedClass R
          (SlideExterior.Loop.ofList (c.left (SlideExterior.connector c.p c.q)) 0 ::
            δ.family j.val)))
    (rightEvaluation : ∀ j, meaning (rawRight j)=
      Framing.factor A (projectedRight j-referenceRight j) •
        interpret (SkeinGluing.closedClass R
          (SlideExterior.Loop.ofList (c.right (SlideExterior.connector c.p c.q)) 0 ::
            δ.family j.val))) :
    ∀ j, meaning (S.right j)=meaning (S.left j) := by
  apply hslides_from_literature S A meaning
    (SkeinGluing.relativeClass R (SlideExterior.leftArc c))
    (SkeinGluing.relativeClass R (SlideExterior.rightArc c)) literature
    (fun j => SkeinGluing.productionCloseTo R δ interpret j.val)
    rawLeft rawRight projectedLeft projectedRight referenceLeft referenceRight
    leftBinding rightBinding
  · intro j
    simpa only [SkeinGluing.productionCloseTo,LinearMap.comp_apply,
      SkeinGluing.productionClose_left] using leftEvaluation j
  · intro j
    simpa only [SkeinGluing.productionCloseTo,LinearMap.comp_apply,
      SkeinGluing.productionClose_right] using rightEvaluation j

end
end JonesRec.SkeinUV.SlideRowRealization
#print axioms JonesRec.SkeinUV.SlideRowRealization.corrected_blackboard
#print axioms JonesRec.SkeinUV.SlideRowRealization.hslides
#print axioms JonesRec.SkeinUV.SlideRowRealization.normalized_rows

#print axioms JonesRec.SkeinUV.SlideRowRealization.hslides_from_literature
#print axioms JonesRec.SkeinUV.SlideRowRealization.normalized_rows_from_literature

#print axioms JonesRec.SkeinUV.SlideRowRealization.hslides_from_production_exterior
