import JonesRec.Character.SchubertCoordinateAlgebra
import Mathlib.RingTheory.Nullstellensatz

/-! A reduced affine coordinate presentation of the full character algebra.
The radical is essential: no unproved reducedness of a presentation scheme
or absolute irreducibility of a factor is assumed. -/
namespace JonesRec.Character.SchubertTrace
open Riley Presentations TwoGenerator MvPolynomial

theorem equation_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (p q : ℕ) (x z : R) :
    f (equation p q x z)=equation p q (f x) (f z) := by
  have hc := coefficients_map f x x z (signedWord (schubertWord p q))
  have he (i) := congrFun hc i
  simp only [equation,normal,map_add,map_mul,map_sub,map_one,he]

noncomputable def traceIdeal (p q : ℕ) (K : Type*) [Field K] :
    Ideal (MvPolynomial (Fin 3) K) :=
  Ideal.span {X 1-X 0, equation p q (X 0) (X 2)*(X 2-(X 0^2-2))}

theorem mem_trace_zeroLocus {K : Type*} [Field K] (p q : ℕ) (v : Fin 3 → K) :
    v ∈ zeroLocus K (traceIdeal p q K) ↔
      v 1=v 0 ∧ (equation p q (v 0) (v 2)=0 ∨ v 2=(v 0)^2-2) := by
  simp only [traceIdeal,zeroLocus_span,Set.mem_setOf_eq,Set.forall_mem_insert,
    Set.mem_singleton_iff,forall_eq,map_sub,aeval_X,map_mul,map_pow,map_ofNat]
  change v 1-v 0=0 ∧
    eval v (equation p q (X 0) (X 2))*(v 2-(v 0^2-2))=0 ↔ _
  rw [equation_map,eval_X,eval_X,mul_eq_zero,sub_eq_zero,sub_eq_zero]

theorem coordinate_kernel_eq_radical {K : Type*} [Field K] [IsAlgClosed K]
    (p q : ℕ) (hc : ∀ x z : K,normal p q x z 1=normal p q x z 2) :
    RingHom.ker (coordinateEvaluation p q K)=(traceIdeal p q K).radical := by
  rw [←vanishingIdeal_zeroLocus_eq_radical (K:=K)]
  ext P
  rw [coordinate_kernel p q hc,mem_vanishingIdeal_iff]
  constructor
  · intro h v hv
    rw [mem_trace_zeroLocus] at hv
    have he : v=![v 0,v 0,v 2] := by
      ext i; fin_cases i <;> simp [hv.1]
    change eval v P=0
    rw [he]
    exact h _ _ hv.2
  · intro h x z hz
    have hv : ![x,x,z] ∈ zeroLocus K (traceIdeal p q K) := by
      rw [mem_trace_zeroLocus]
      exact ⟨rfl,hz⟩
    exact h _ hv

noncomputable def reducedAffineQuotient {K : Type*} [Field K] [IsAlgClosed K]
    (p q : ℕ) (hc : ∀ x z : K,normal p q x z 1=normal p q x z 2) :
    (MvPolynomial (Fin 3) K ⧸ (traceIdeal p q K).radical) ≃ₐ[K]
      CharacterRing (SchubertGroup p q) K :=
  (Ideal.quotientEquivAlgOfEq K (coordinate_kernel_eq_radical p q hc).symm).trans
    (coordinateQuotient p q K)

end JonesRec.Character.SchubertTrace
#print axioms JonesRec.Character.SchubertTrace.coordinate_kernel_eq_radical
#print axioms JonesRec.Character.SchubertTrace.reducedAffineQuotient
