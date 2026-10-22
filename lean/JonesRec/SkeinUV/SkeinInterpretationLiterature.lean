import JonesRec.SkeinUV.MeridianIdentification

/-! Explicit literature boundary for framed TL evaluation and two-handle attachment.

Sources:
* Masbaum--Vogel, *3-valent graphs and the Kauffman bracket* (1994),
  Theorems 1--3 and section 2, pp. 364--368:
  https://msp.org/pjm/1994/164-2/pjm-v164-n2-p07-p.pdf
  The framed diagram and its TL/6j contraction have the same bracket.
* Lê, *The Colored Jones Polynomial and the A-Polynomial of Knots*,
  math/0407521v4, sections 1.5 and 5.6.4, Lemma 5.6:
  https://arxiv.org/html/math/0407521v4#S5.SS6.SSS4
  The two-punctured handlebody has polynomial skein coordinates, and
  two-handle attachment kills every multiple of the meridian difference.

These are named, scoped literature INPUTS, not newly proved topology or
global axioms about arbitrary quotients. In `FramedBracket`, `S` is the
geometric handlebody presentation after scalar extension, the first meridian
has scalar value `x`, and `tl` is the independently defined framed TL
observation of the same diagram. In `TwoHandle`, `i` is the actual geometric
attachment inclusion. Supplying these records adopts the cited statements
in that interpretation. Neither record mentions producer rows, sparse
indices, a preferred knot, or a desired annihilator.

Equal-colour observations determine the diagonal coordinates, not the full
handlebody class. The derived theorems below use the already proved
`reconstruct_attached`; they do not assert full-space separation.
-/
namespace JonesRec.SkeinUV.LiteratureInputs
open Polynomial SkeinReconstruction MeridianIdentification
noncomputable section
variable {K : Type*} [Field K]

/-- Framed bracket interpretation and the handlebody basis theorem, after
extending scalars in the first meridian. `tl` includes the diagram's recorded
framing and is fixed independently of any reconstructed polynomial. -/
structure FramedBracket (S : Presentation K) (A : Kˣ) (x : K)
    (tl : S.Diagram → RatFunc K) where
  coordinates : S.Module ≃ₗ[K] Full K
  diagram_observation : ∀ d,
    CharacterReconstruction.observe A (diagonal x (coordinates (S.classOf d)))=tl d

/-- Lê's full quotient-presentation theorem for this geometric inclusion.
The meridian-kernel consequence is derived from this presentation, rather
than stored as an assumed field. -/
abbrev TwoHandle {S : Presentation K} {A : Kˣ} {x : K}
    {tl : S.Diagram → RatFunc K} (B : FramedBracket S A x tl)
    (T : Presentation K) (i : Inclusion S T) :=
  LePresentation x (i.map.comp B.coordinates.symm.toLinearMap)

namespace FramedBracket
variable {S T : Presentation K} {A : Kˣ} {x : K}
  {tl : S.Diagram → RatFunc K} (B : FramedBracket S A x tl)
  (i : Inclusion S T)

/-- The actual inclusion after the literature coordinate isomorphism. -/
def fullPush : Full K →ₗ[K] T.Module :=
  i.map.comp B.coordinates.symm.toLinearMap

/-- The polynomial interpretation is forced by the same coordinates and
attachment map; it is not an independently chosen `meaning` function. -/
def meaning : K[X] →ₗ[K] T.Module :=
  MeridianIdentification.meaning (B.fullPush i)

theorem fullPush_class (d : S.Diagram) :
    B.fullPush i (B.coordinates (S.classOf d))=T.classOf (i.diagram d) := by
  simp only [fullPush,LinearMap.comp_apply,LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply,Inclusion.map_class]

/-- Equal observations suffice after attachment. The polynomial side is
provided by the algorithm; the diagram side is the named bracket literature
input. There is no full-handlebody injectivity assumption. -/
theorem reconstruct (H : TwoHandle B T i) (p : K[X]) (d : S.Diagram)
    (hp : CharacterReconstruction.observe A p=tl d) :
    B.meaning i p=T.classOf (i.diagram d) := by
  have h := MeridianIdentification.reconstruct_attached A x (B.fullPush i)
    H p (B.coordinates (S.classOf d))
    (hp.trans (B.diagram_observation d).symm)
  exact h.trans (B.fullPush_class i d)

/-- Reconstruct both operands and apply the already adopted framed-slide
theorem. The source observations may differ before attachment. -/
theorem slides {J : Type*} (H : TwoHandle B T i)
    (left right : J → S.Diagram) (lp rp : J → K[X])
    (hl : ∀ j, CharacterReconstruction.observe A (lp j)=tl (left j))
    (hr : ∀ j, CharacterReconstruction.observe A (rp j)=tl (right j))
    (slide : ∀ j, FramedHandleSlide.Literature
      (T.classOf (i.diagram (left j))) (T.classOf (i.diagram (right j)))) :
    ∀ j, B.meaning i (rp j)=B.meaning i (lp j) := by
  intro j
  rw [B.reconstruct i H _ _ (hr j),B.reconstruct i H _ _ (hl j)]
  exact (slide j).framed_disk_slide

/-- Apply the same literature interpretation to an entire accepted producer
family. `source` identifies its existing TL calculation with the supplied
geometric diagrams; it does not assume anything about returned rows. -/
theorem produced {C : Type*} [DecidableEq C] [CharZero K]
    {J : Producer.Certificate.Job C} (P : J.Produced)
    (H : TwoHandle B T i) (xUnit : Kˣ) (hxUnit : (xUnit:K)=x)
    (u : (RatFunc K)ˣ)
    (hf : Function.Injective (RationalReplay.evalPoly (algebraMap ℚ (RatFunc K))
      (Producer.Certificate.scalarUnit A) u Producer.Certificate.characterVariable))
    (hx : (Producer.Certificate.scalarUnit (L := RatFunc K) xUnit:RatFunc K)=
      -(((Producer.Certificate.scalarUnit (L := RatFunc K) A^(2:ℤ)*u^(2:ℤ):(RatFunc K)ˣ):RatFunc K)+
        (((Producer.Certificate.scalarUnit (L := RatFunc K) A^(2:ℤ)*u^(2:ℤ))⁻¹:(RatFunc K)ˣ):RatFunc K)))
    (diagrams : List S.Diagram)
    (source : diagrams.map tl=J.characterValues A u) :
    P.rows.map (fun row => B.meaning i (ProductionPolynomial.realize A xUnit row))=
      diagrams.map (fun d => T.classOf (i.diagram d)) := by
  have hn : (diagrams.map (fun d => B.coordinates (S.classOf d))).map
      (fun d => CharacterReconstruction.observe A (diagonal (xUnit:K) d))=
        J.characterValues A u := by
    rw [List.map_map]
    simpa only [Function.comp_def,hxUnit,B.diagram_observation] using source
  have h := MeridianIdentification.produced_attached P A xUnit u hf hx (B.fullPush i)
    (by simpa only [hxUnit,fullPush] using H)
    (diagrams.map (fun d => B.coordinates (S.classOf d))) hn
  simpa only [meaning,List.map_map,Function.comp_def,B.fullPush_class i] using h

end FramedBracket
end
end JonesRec.SkeinUV.LiteratureInputs

#print axioms JonesRec.SkeinUV.LiteratureInputs.FramedBracket.reconstruct
#print axioms JonesRec.SkeinUV.LiteratureInputs.FramedBracket.slides
#print axioms JonesRec.SkeinUV.LiteratureInputs.FramedBracket.produced
