import JonesRec.Character.TraceCoordinateAlgebra
import JonesRec.Character.SchubertTrace

/-! The actual vanishing kernel of Schubert trace coordinates. Combined
with the quotient equivalence, this gives the reduced coordinate algebra. -/
namespace JonesRec.Character.SchubertTrace
open Riley Presentations TwoGenerator

noncomputable def coordinateEvaluation (p q : ℕ) (K : Type*) [Field K] :
    MvPolynomial (Fin 3) K →ₐ[K] (SLRepresentation (SchubertGroup p q) K → K) :=
  MvPolynomial.aeval (traceCoordinates K (PresentedGroup.of true) (PresentedGroup.of false))

noncomputable def coordinateQuotient (p q : ℕ) (K : Type*) [Field K] :
    (MvPolynomial (Fin 3) K ⧸ RingHom.ker (coordinateEvaluation p q K)) ≃ₐ[K]
      CharacterRing (SchubertGroup p q) K :=
  traceCoordinateQuotient (PresentedGroup.mk {relator (schubertWord p q)})
    (PresentedGroup.mk_surjective _)

theorem coordinate_kernel {K : Type*} [Field K] [IsAlgClosed K] (p q : ℕ)
    (hc : ∀ x z : K, normal p q x z 1=normal p q x z 2)
    (P : MvPolynomial (Fin 3) K) :
    P ∈ RingHom.ker (coordinateEvaluation p q K) ↔
      ∀ x z : K, (equation p q x z=0 ∨ z=x^2-2) →
        MvPolynomial.eval ![x,x,z] P=0 := by
  change P ∈ RingHom.ker (MvPolynomial.aeval (R:=K)
    (traceCoordinates K (PresentedGroup.of true : SchubertGroup p q)
      (PresentedGroup.of false))) ↔ _
  rw [traceCoordinate_kernel]
  constructor
  · intro h x z hz
    obtain ⟨ρ,hx,hz⟩ := (character_trace_set p q hc x z).2 hz
    have ht := representation_traces p q ρ
    have h := h ρ
    simpa only [character,map_mul,Matrix.SpecialLinearGroup.coe_mul,←ht,hx,hz] using h
  · intro h ρ
    have ht := representation_traces p q ρ
    have hz := (character_trace_set p q hc
      (Matrix.trace (ρ (PresentedGroup.of true) : Mat K))
      (Matrix.trace ((ρ (PresentedGroup.of true) : Mat K)*
        (ρ (PresentedGroup.of false) : Mat K)))).1 ⟨ρ,rfl,rfl⟩
    have he := h _ _ hz
    simpa only [character,map_mul,Matrix.SpecialLinearGroup.coe_mul,←ht] using he

end JonesRec.Character.SchubertTrace
#print axioms JonesRec.Character.SchubertTrace.coordinateQuotient
#print axioms JonesRec.Character.SchubertTrace.coordinate_kernel
