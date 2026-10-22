import JonesRec.SkeinUV.NativeReconstruction
import Mathlib.Algebra.Polynomial.Div

/-! Production already identifies the two puncture meridians. The correct
bridge therefore factors attachment through x'=x before doing univariate
character reconstruction. Lê §5.6.4, Lemma 5.6, places (x-x')S(H0) in the
geometric attachment kernel. These relations are independent of computed rows.
-/
namespace JonesRec.SkeinUV.MeridianIdentification
open Polynomial
noncomputable section
variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]

/-- The inner variable is y; the outer variable is the second meridian x'.
The first meridian x belongs to the chosen coefficient field. -/
abbrev Full (K : Type*) [Field K] := Polynomial (Polynomial K)

def diagonal (x : K) : Full K →ₗ[K] K[X] :=
  (aeval (C x : K[X])).toLinearMap.restrictScalars K

def sectionMap : K[X] →ₗ[K] Full K :=
  (CAlgHom : K[X] →ₐ[K] Full K).toLinearMap

def relation (x : K) : Full K := X-C (C x)

@[simp] theorem diagonal_section (x : K) (p : K[X]) :
    diagonal x (sectionMap p)=p := by
  simp [diagonal,sectionMap]

/-- Polynomial division proves the entire kernel identity needed for
factorization, not merely equality on the two meridian generators. -/
theorem difference_multiple (x : K) (p : Full K) :
    ∃ q : Full K, p-sectionMap (diagonal x p)=relation x*q := by
  have h := X_sub_C_dvd_sub_C_eval (p := p) (a := C x)
  obtain ⟨q,hq⟩ := h
  exact ⟨q,by simpa [relation,sectionMap,diagonal,aeval_def] using hq⟩

def meaning (push : Full K →ₗ[K] M) : K[X] →ₗ[K] M := push.comp sectionMap

/-- Lê §5.6.4--5.7: the attachment relations are the meridian ideal together
with the linear span of the distinguished geometric slide and its exteriors.
`slide` is that geometric operation, not a family of computed output rows. -/
def leRelations (x : K) (slide : K[X] →ₗ[K] Full K) : Submodule K (Full K) :=
  Submodule.span K (Set.range (fun q : Full K => relation x*q)) ⊔ LinearMap.range slide

/-- The full attachment-presentation theorem adopted from Lê, Lemma 5.6.
The isomorphism identifies the genuine attached module with the classical
quotient, and identifies its inclusion with the quotient map. There is no
meridian-kernel field: that consequence is proved below.

This is a scoped literature input for a geometric attachment, not an axiom
that arbitrary linear maps or arbitrary relation sets have this presentation.
After extension of scalars in the first meridian, the distinguished slide
has domain K[y]. No algebra structure on the attached module is required. -/
structure LePresentation (x : K) (push : Full K →ₗ[K] M) where
  slide : K[X] →ₗ[K] Full K
  coordinates : M ≃ₗ[K] (Full K ⧸ leRelations x slide)
  inclusion : ∀ p, coordinates (push p)=(leRelations x slide).mkQ p

theorem meridian_mem_leRelations (x : K) (slide : K[X] →ₗ[K] Full K)
    (q : Full K) : relation x*q ∈ leRelations x slide := by
  apply (show Submodule.span K (Set.range (fun q : Full K => relation x*q)) ≤
    leRelations x slide from le_sup_left)
  exact Submodule.subset_span ⟨q,rfl⟩

/-- The literature presentation determines the entire kernel of the genuine
inclusion, not merely its value on the two meridian generators. -/
theorem LePresentation.kernel_eq {x : K} {push : Full K →ₗ[K] M}
    (H : LePresentation x push) : LinearMap.ker push=leRelations x H.slide := by
  ext p
  change push p=0 ↔ p∈leRelations x H.slide
  constructor
  · intro hp
    apply (Submodule.Quotient.mk_eq_zero (leRelations x H.slide)).mp
    change (leRelations x H.slide).mkQ p=0
    rw [←H.inclusion,hp,map_zero]
  · intro hp
    apply H.coordinates.injective
    rw [H.inclusion,map_zero]
    exact (Submodule.Quotient.mk_eq_zero (leRelations x H.slide)).mpr hp

/-- Lê's meridian-kernel consequence is discharged by his presentation:
every multiple of x'-x maps to zero under the actual inclusion. -/
theorem LePresentation.meridian_kernel {x : K} {push : Full K →ₗ[K] M}
    (H : LePresentation x push) (q : Full K) : push (relation x*q)=0 := by
  apply H.coordinates.injective
  rw [H.inclusion,map_zero]
  exact (Submodule.Quotient.mk_eq_zero (leRelations x H.slide)).mpr
    (meridian_mem_leRelations x H.slide q)

/-- The attachment map factors through the geometric meridian relation.
The relation is derived from Lê's presentation, not supplied by the caller. -/
theorem attachment_factors (x : K) (push : Full K →ₗ[K] M)
    (H : LePresentation x push) (p : Full K) :
    push p=meaning push (diagonal x p) := by
  obtain ⟨q,hq⟩ := difference_multiple x p
  have h : push (p-sectionMap (diagonal x p))=0 := by
    rw [hq,H.meridian_kernel]
  exact sub_eq_zero.mp (by simpa only [map_sub,meaning,LinearMap.comp_apply] using h)

/-- An independent character determines the diagonal class, which is all
that is required for its image under handle attachment. -/
theorem reconstruct_attached (A : Kˣ) (x : K) (push : Full K →ₗ[K] M)
    (H : LePresentation x push)
    (p : K[X]) (diagram : Full K)
    (scalar_agreement : CharacterReconstruction.observe A p=
      CharacterReconstruction.observe A (diagonal x diagram)) :
    meaning push p=push diagram := by
  have hp := CharacterReconstruction.observe_injective A scalar_agreement
  rw [hp,←attachment_factors x push H]

/-- The univariate production representation cannot distinguish x' from x
in the full pre-attachment module. This prevents a false faithfulness claim. -/
theorem diagonal_not_injective (x : K) : ¬Function.Injective (diagonal x) := by
  intro h
  have he : diagonal x (X : Full K)=diagonal x (C (C x)) := by simp [diagonal]
  have hh := congrArg (fun p : Full K => p.coeff 1) (h he)
  simp at hh

/-- The three-stage bridge in the coordinates actually used by production.
Lê's presentation supplies the meridian-kernel theorem automatically. -/
theorem hslides (A : Kˣ) (x : K) (push : Full K →ₗ[K] M)
    (H : LePresentation x push)
    {J : Type*} (left right : J → K[X]) (leftDiagram rightDiagram : J → Full K)
    (left_evaluation : ∀ j, CharacterReconstruction.observe A (left j)=
      CharacterReconstruction.observe A (diagonal x (leftDiagram j)))
    (right_evaluation : ∀ j, CharacterReconstruction.observe A (right j)=
      CharacterReconstruction.observe A (diagonal x (rightDiagram j)))
    (geometric_slide : ∀ j, push (rightDiagram j)=push (leftDiagram j)) :
    ∀ j, meaning push (right j)=meaning push (left j) := by
  intro j
  rw [reconstruct_attached A x push H _ _ (right_evaluation j),
    reconstruct_attached A x push H _ _ (left_evaluation j)]
  exact geometric_slide j

end
end JonesRec.SkeinUV.MeridianIdentification
#print axioms JonesRec.SkeinUV.MeridianIdentification.attachment_factors
#print axioms JonesRec.SkeinUV.MeridianIdentification.LePresentation.meridian_kernel
#print axioms JonesRec.SkeinUV.MeridianIdentification.LePresentation.kernel_eq
#print axioms JonesRec.SkeinUV.MeridianIdentification.diagonal_not_injective
#print axioms JonesRec.SkeinUV.MeridianIdentification.hslides

namespace JonesRec.SkeinUV.MeridianIdentification
open Polynomial Producer Producer.Certificate RationalReplay RationalReplay.Wire
noncomputable section
variable {C K M : Type*} [DecidableEq C] [Field K] [CharZero K]
  [AddCommGroup M] [Module K M]

/-- Producer-to-attachment composition in the actual diagonal coordinates.
The TL input is the observation of the original full skein diagram, not an
assumption about the returned polynomial. Producer correctness and faithful
character reconstruction discharge the polynomial side of the comparison. -/
theorem produced_attached {J : Job C} (P : J.Produced)
    (A x : Kˣ) (u : (RatFunc K)ˣ)
    (hf : Function.Injective (evalPoly (algebraMap ℚ (RatFunc K))
      (scalarUnit A) u characterVariable))
    (hx : (scalarUnit (L := RatFunc K) x:RatFunc K)=
      -(((scalarUnit (L := RatFunc K) A^(2:ℤ)*u^(2:ℤ):(RatFunc K)ˣ):RatFunc K)+
        (((scalarUnit (L := RatFunc K) A^(2:ℤ)*u^(2:ℤ))⁻¹:(RatFunc K)ˣ):RatFunc K)))
    (push : Full K →ₗ[K] M)
    (H : LePresentation (x:K) push)
    (fullDiagrams : List (Full K))
    (native_diagrams : fullDiagrams.map
        (fun d => CharacterReconstruction.observe A (diagonal (x:K) d))=
      J.characterValues A u) :
    P.rows.map (fun row => meaning push (ProductionPolynomial.realize A x row))=
      fullDiagrams.map push := by
  have hrows := P.canonical_reconstruction A x u hf hx
  have hn : J.reconstructedRows A u=fullDiagrams.map (diagonal (x:K)) := by
    unfold Job.reconstructedRows
    rw [←native_diagrams,List.map_map]
    simp only [Function.comp_def,CharacterReconstruction.recover_observe]
  rw [hn] at hrows
  calc
    P.rows.map (fun row => meaning push (ProductionPolynomial.realize A x row)) =
        (P.rows.map (ProductionPolynomial.realize A x)).map (meaning push) := by
      simp only [List.map_map,Function.comp_def]
    _ = (fullDiagrams.map (diagonal (x:K))).map (meaning push) := by rw [hrows]
    _ = fullDiagrams.map push := by
      rw [List.map_map]
      apply List.map_congr_left
      intro d _
      exact (attachment_factors (x:K) push H d).symm

end
end JonesRec.SkeinUV.MeridianIdentification
#print axioms JonesRec.SkeinUV.MeridianIdentification.produced_attached
