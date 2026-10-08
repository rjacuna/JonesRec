import JonesRec.Character.TwoGeneratorCharacters

/-! The reduced trace algebra is an actual quotient of the polynomial
algebra on three trace coordinates, not merely a classification of points. -/
namespace JonesRec.Character.TwoGenerator
open Riley

def traceCoordinates {G : Type*} (K : Type*) [Group G] [Field K] (a b : G) :
    Fin 3 → (SLRepresentation G K → K) :=
  ![traceFunction K a, traceFunction K b, traceFunction K (a*b)]

theorem aeval_at_representation {G K : Type*} [Group G] [Field K]
    (c : Fin 3 → (SLRepresentation G K → K)) (ρ : SLRepresentation G K)
    (p : MvPolynomial (Fin 3) K) :
    MvPolynomial.aeval c p ρ = MvPolynomial.eval (fun i => c i ρ) p := by
  have h : (Pi.evalAlgHom K (fun _ : SLRepresentation G K => K) ρ).comp
      (MvPolynomial.aeval c) = MvPolynomial.aeval (fun i => c i ρ) := by
    ext i
    simp
  exact DFunLike.congr_fun h p

theorem traceCoordinates_range {G K : Type*} [Group G] [Field K]
    (f : FreeGroup Bool →* G) (hf : Function.Surjective f) :
    (MvPolynomial.aeval (R:=K) (traceCoordinates K (f (FreeGroup.of true))
      (f (FreeGroup.of false)))).range = traceAlgebra G K := by
  apply le_antisymm
  · rw [MvPolynomial.aeval_range]
    apply Algebra.adjoin_le
    rintro _ ⟨i,rfl⟩
    fin_cases i <;> exact Algebra.subset_adjoin ⟨_,rfl⟩
  · apply Algebra.adjoin_le
    rintro _ ⟨g,rfl⟩
    obtain ⟨v,rfl⟩ := hf g
    induction v using Quot.inductionOn with
    | h w =>
      refine ⟨tracePolynomial K w,?_⟩
      funext ρ
      change MvPolynomial.aeval (R:=K) (traceCoordinates K (f (FreeGroup.of true))
        (f (FreeGroup.of false))) (tracePolynomial K w) ρ =
        traceFunction K (f (FreeGroup.mk w)) ρ
      rw [aeval_at_representation]
      have hv : (fun i => traceCoordinates K (f (FreeGroup.of true))
          (f (FreeGroup.of false)) i ρ) =
          ![character ρ (f (FreeGroup.of true)),character ρ (f (FreeGroup.of false)),
            character ρ (f (FreeGroup.of true)*f (FreeGroup.of false))] := by
        ext i; fin_cases i <;> rfl
      rw [hv]
      have he := tracePolynomial_eval (ρ (f (FreeGroup.of true)))
        (ρ (f (FreeGroup.of false))) w
      rw [wordMatrix_lift,←representation_eq_lift f ρ] at he
      simpa only [traceCoordinates,traceFunction,character,map_mul,
        Matrix.SpecialLinearGroup.coe_mul,MonoidHom.comp_apply] using he

noncomputable def traceCoordinateQuotient {G K : Type*} [Group G] [Field K]
    (f : FreeGroup Bool →* G) (hf : Function.Surjective f) :
    (MvPolynomial (Fin 3) K ⧸ RingHom.ker (MvPolynomial.aeval (R:=K)
      (traceCoordinates K (f (FreeGroup.of true)) (f (FreeGroup.of false))))) ≃ₐ[K]
      CharacterRing G K := by
  let e := Ideal.quotientKerEquivRange (MvPolynomial.aeval (R:=K)
    (traceCoordinates K (f (FreeGroup.of true)) (f (FreeGroup.of false))))
  exact e.trans (Subalgebra.equivOfEq _ _ (traceCoordinates_range f hf))

theorem traceCoordinate_kernel {G K : Type*} [Group G] [Field K] (a b : G)
    (p : MvPolynomial (Fin 3) K) :
    p ∈ RingHom.ker (MvPolynomial.aeval (R:=K) (traceCoordinates K a b)) ↔
      ∀ ρ : SLRepresentation G K,
        MvPolynomial.eval ![character ρ a,character ρ b,character ρ (a*b)] p=0 := by
  change MvPolynomial.aeval (R:=K) (traceCoordinates K a b) p = 0 ↔ _
  rw [funext_iff]
  have hv (ρ : SLRepresentation G K) :
      (fun i => traceCoordinates K a b i ρ) =
        ![character ρ a,character ρ b,character ρ (a*b)] := by
    ext i; fin_cases i <;> rfl
  simp only [aeval_at_representation,hv,Pi.zero_apply]

end JonesRec.Character.TwoGenerator
#print axioms JonesRec.Character.TwoGenerator.traceCoordinates_range
#print axioms JonesRec.Character.TwoGenerator.traceCoordinateQuotient
#print axioms JonesRec.Character.TwoGenerator.traceCoordinate_kernel
