import JonesRec.Character.TorusPeripheral
import JonesRec.Character.TwoGeneratorCharacters

/-! The full two-coordinate trace set for T(2,9), with actual representation
witnesses at every point of the nonabelian equation. -/
namespace JonesRec.Character.TorusTrace
open Polynomial Riley Presentations

theorem exists_meridian_unit {K : Type*} [Field K] [IsAlgClosed K] (x : K) :
    ∃ s : Kˣ, (s : K)+(↑s⁻¹ : K)=x := by
  obtain ⟨s,hs⟩ := IsAlgClosed.exists_root (X^2-C x*X+1 : K[X]) (by
    have hd : (X^2-C x*X+1 : K[X]).degree=2 := by compute_degree!
    rw [hd]; decide)
  have he : s^2-x*s+1=0 := by simpa [Polynomial.IsRoot] using hs
  have hn : s ≠ 0 := by intro h; simp [h] at he
  refine ⟨Units.mk0 s hn, ?_⟩
  change s+s⁻¹=x
  apply (mul_right_cancel₀ hn)
  field_simp
  linear_combination he

/-- Every point of F4(z)=0 is realized by an actual representation of the
Schubert presentation, for every meridian trace x. -/
theorem curve_point_realized {K : Type*} [Field K] [IsAlgClosed K] (x z : K)
    (hz : (equation K 4).eval z=0) :
    ∃ ρ : SchubertGroup 9 1 →* SL2 K,
      Matrix.trace (ρ (PresentedGroup.of true) : Mat K)=x ∧
      Matrix.trace (ρ (PresentedGroup.of false) : Mat K)=x ∧
      Matrix.trace ((ρ (PresentedGroup.of true) : Mat K)*
        (ρ (PresentedGroup.of false) : Mat K))=z := by
  obtain ⟨s,hs⟩ := exists_meridian_unit x
  let u : K := (s:K)^2+(↑s⁻¹:K)^2-z
  let A := upperDiagonalSL s
  let B := lowerDiagonalSL s u
  have hA : Matrix.trace (A : Mat K)=x := by simpa [A,upperDiagonalSL,diagonal_trace] using hs
  have hB : Matrix.trace (B : Mat K)=x := by
    simpa [B,lowerDiagonalSL,lowerDiagonal,Matrix.trace,Fin.sum_univ_two] using hs
  have hAB : Matrix.trace ((A : Mat K)*(B : Mat K))=z := by
    change Matrix.trace (upperDiagonal (s:K) (↑s⁻¹) * lowerDiagonal (s:K) (↑s⁻¹) u)=z
    rw [diagonal_product_trace]
    dsimp [u]; ring
  let ρ := nine_representation A B (hA.trans hB.symm) (by rw [hAB]; exact hz)
  refine ⟨ρ, ?_, ?_, ?_⟩
  all_goals simpa [ρ,nine_representation,sendGenerator] using (by assumption)

/-- The exceptional diagonal of the trace curve is precisely the reducible
locus for these normalized witnesses; the other obstruction z=2 never lies
on F4=0 in characteristic zero. -/
theorem curve_witness_irreducible {K : Type*} [Field K] [CharZero K]
    (s : Kˣ) (z : K) (hz : (equation K 4).eval z=0)
    (hx : (s:K)^2+(↑s⁻¹:K)^2 ≠ z) :
    ¬ HasCommonEigenvector (upperDiagonal (s:K) (↑s⁻¹))
      (lowerDiagonal (s:K) (↑s⁻¹) ((s:K)^2+(↑s⁻¹:K)^2-z)) := by
  rw [diagonal_no_common_eigenvector_iff]
  refine ⟨sub_ne_zero.mpr hx, ?_⟩
  intro he
  have hst : (s:K)*(↑s⁻¹:K)=1 := by simp
  have hz2 : z=2 := by linear_combination -he+2*hst
  rw [hz2] at hz
  norm_num [equation_four] at hz


theorem presented_relation (p q : ℕ) :
    wordValue (PresentedGroup.of true) (PresentedGroup.of false) (schubertWord p q) *
      (PresentedGroup.of true : SchubertGroup p q) =
    PresentedGroup.of false * wordValue (PresentedGroup.of true) (PresentedGroup.of false)
      (schubertWord p q) := by
  have h := PresentedGroup.one_of_mem (rels := {Presentations.relator (schubertWord p q)})
    (Set.mem_singleton (Presentations.relator (schubertWord p q)))
  change PresentedGroup.mk {Presentations.relator (schubertWord p q)}
    (wordValue (FreeGroup.of true) (FreeGroup.of false) (schubertWord p q) * FreeGroup.of true *
      (FreeGroup.of false * wordValue (FreeGroup.of true) (FreeGroup.of false) (schubertWord p q))⁻¹)=1 at h
  simp only [map_mul, map_inv, wordValue_map] at h
  exact eq_of_mul_inv_eq_one h

theorem representation_relation {K : Type*} [CommRing K]
    (ρ : SchubertGroup 9 1 →* SL2 K) :
    (ρ (PresentedGroup.of true)*ρ (PresentedGroup.of false))^4*ρ (PresentedGroup.of true)=
      ρ (PresentedGroup.of false)*(ρ (PresentedGroup.of true)*ρ (PresentedGroup.of false))^4 := by
  have h := congrArg ρ (presented_relation 9 1)
  simpa only [map_mul, map_pow, wordValue_map, nine_wordValue] using h

theorem representation_traces {K : Type*} [CommRing K]
    (ρ : SchubertGroup 9 1 →* SL2 K) :
    Matrix.trace (ρ (PresentedGroup.of true) : Mat K)=
      Matrix.trace (ρ (PresentedGroup.of false) : Mat K) := by
  let A := ρ (PresentedGroup.of true)
  let B := ρ (PresentedGroup.of false)
  let W := (A*B)^4
  have h : W*A=B*W := representation_relation ρ
  have he : A=W⁻¹*B*W := by rw [mul_assoc,←h]; simp [mul_assoc]
  have he' := congrArg (fun C : SL2 K => Matrix.trace (C : Mat K)) he
  simp only [Matrix.SpecialLinearGroup.coe_mul] at he'
  rw [Matrix.trace_mul_cycle] at he'
  simpa only [←Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, inv_mul_cancel, mul_one,
    one_mul, Matrix.SpecialLinearGroup.coe_one, A, B] using he'

theorem trace_square {K : Type*} [CommRing K] (A : SL2 K) :
    Matrix.trace ((A : Mat K)*(A : Mat K))=(Matrix.trace (A : Mat K))^2-2 := by
  rw [←pow_two,quadratic,A.property,one_smul,Matrix.trace_sub,Matrix.trace_smul]
  simp [Matrix.trace_one,pow_two]

/-- The complete set of two-coordinate complex characters is the union of
the abelian parabola and the four nonabelian lines. -/
theorem full_character_trace_set {K : Type*} [Field K] [IsAlgClosed K] (x z : K) :
    (∃ ρ : SchubertGroup 9 1 →* SL2 K,
      Matrix.trace (ρ (PresentedGroup.of true) : Mat K)=x ∧
      Matrix.trace ((ρ (PresentedGroup.of true) : Mat K)*
        (ρ (PresentedGroup.of false) : Mat K))=z) ↔
      (equation K 4).eval z=0 ∨ z=x^2-2 := by
  constructor
  · rintro ⟨ρ,hx,hz⟩
    have ht := representation_traces ρ
    have hr := congrArg (fun C : SL2 K => (C : Mat K)) (representation_relation ρ)
    simp only [Matrix.SpecialLinearGroup.coe_mul,Matrix.SpecialLinearGroup.coe_pow] at hr
    rcases (relation_iff _ _ (ρ _).property (ρ _).property ht 4).1 hr with h | h
    · exact Or.inl (by simpa only [hz] using h)
    · right
      rw [←hz,←h,trace_square,hx]
  · rintro (h | h)
    · obtain ⟨ρ,hx,_,hz⟩ := curve_point_realized x z h
      exact ⟨ρ,hx,hz⟩
    · obtain ⟨s,hs⟩ := exists_meridian_unit x
      let A := upperDiagonalSL s
      have ha : Matrix.trace (A : Mat K)=x := by simpa [A,upperDiagonalSL,diagonal_trace] using hs
      let ρ : SchubertGroup 9 1 →* SL2 K := schubertHom 9 1 A A (by
        rw [nine_wordValue]; simp only [pow_succ,pow_zero,mul_one]; group)
      refine ⟨ρ,?_,?_⟩
      · simpa [ρ,sendGenerator] using ha
      · simpa [ρ,sendGenerator,trace_square,ha] using h.symm

end JonesRec.Character.TorusTrace
#print axioms JonesRec.Character.TorusTrace.curve_point_realized
#print axioms JonesRec.Character.TorusTrace.curve_witness_irreducible

#print axioms JonesRec.Character.TorusTrace.full_character_trace_set
