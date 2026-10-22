/-! Explicit external input for the local framed handle-slide relation.

Source: Thang T. Q. Lê, *The Colored Jones Polynomial and the A-Polynomial
of Knots*, arXiv:math/0407521v4, §§5.5–5.6.2, especially the paragraph after
the definition of `sl(a)` (https://arxiv.org/html/math/0407521v4#S5.SS6.SSS2).

Interpretation contract for `left` and `right`:
* they are the classes of the complementary attaching-boundary arcs in
  the relative framed skein module of the ATTACHED handle/collar region;
* their marked ends and ribbon framings match the common exterior gluing;
* the 2-handle is attached along this boundary, so its core fills it.

Under this interpretation the two classes agree. This is the local version
of Lê's framed isotopy of the two closures. It is an explicit literature
parameter, not a theorem proved by Mathlib, a global Lean axiom, or a claim
about arbitrary classes in an arbitrary module. Instantiating it requires
the geometric interpretation above. It says nothing about Python execution,
computed polynomial columns, or matrices. Exterior gluing and framing
arithmetic are proved separately in `SlideRowRealization`.

Lê also records a common unit ambiguity from changing endpoint-framing
choices. The equality below uses ONE compatible choice for both sides;
it does not assert equality for independently reframed closures.
-/
namespace JonesRec.SkeinUV.FramedHandleSlide

universe u

/-- User-authorized literature input in a fixed geometric interpretation.
No instance is supplied automatically, and no production validity is
inferred merely from possession of two algebraic elements. -/
structure Literature {N : Type u} (left right : N) : Prop where
  framed_disk_slide : right=left

end JonesRec.SkeinUV.FramedHandleSlide
