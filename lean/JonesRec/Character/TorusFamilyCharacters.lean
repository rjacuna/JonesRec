import JonesRec.Character.TorusFamilyPeripheral
import JonesRec.Character.TorusCharacterCurve

/-! Full character trace sets and irreducible witnesses for every positive
odd two-strand torus presentation. -/
namespace JonesRec.Character.TorusTrace
open Polynomial Riley Presentations

def torus_representation {R : Type*} [CommRing R] (A B : SL2 R) (n : ℕ)
    (ht : Matrix.trace (A : Mat R)=Matrix.trace (B : Mat R))
    (hz : (equation R n).eval (Matrix.trace ((A : Mat R)*(B : Mat R)))=0) :
    SchubertGroup (2*n+1) 1 →* SL2 R :=
  schubertHom (2*n+1) 1 A B (by
    rw [schubertWord_torus_value]
    apply Subtype.ext
    have he := word_difference (A : Mat R) (B : Mat R) A.property B.property ht n
    rw [hz,zero_smul,sub_eq_zero] at he
    simpa only [Matrix.SpecialLinearGroup.coe_mul,Matrix.SpecialLinearGroup.coe_pow] using he)

theorem family_point_realized {K : Type*} [Field K] [IsAlgClosed K] (n : ℕ) (x z : K)
    (hz : (equation K n).eval z=0) :
    ∃ ρ : SchubertGroup (2*n+1) 1 →* SL2 K,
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
  let ρ := torus_representation A B n (hA.trans hB.symm) (by rw [hAB]; exact hz)
  refine ⟨ρ, ?_, ?_, ?_⟩
  all_goals simpa [ρ,torus_representation,sendGenerator] using (by assumption)

theorem family_representation_relation {K : Type*} [CommRing K] (n : ℕ)
    (ρ : SchubertGroup (2*n+1) 1 →* SL2 K) :
    (ρ (PresentedGroup.of true)*ρ (PresentedGroup.of false))^n*ρ (PresentedGroup.of true)=
      ρ (PresentedGroup.of false)*(ρ (PresentedGroup.of true)*ρ (PresentedGroup.of false))^n := by
  have h := congrArg ρ (presented_relation (2*n+1) 1)
  simpa only [map_mul,map_pow,wordValue_map,schubertWord_torus_value] using h

theorem family_representation_traces {K : Type*} [CommRing K] (n : ℕ)
    (ρ : SchubertGroup (2*n+1) 1 →* SL2 K) :
    Matrix.trace (ρ (PresentedGroup.of true) : Mat K)=
      Matrix.trace (ρ (PresentedGroup.of false) : Mat K) := by
  let A := ρ (PresentedGroup.of true)
  let B := ρ (PresentedGroup.of false)
  let W := (A*B)^n
  have h : W*A=B*W := family_representation_relation n ρ
  have he : A=W⁻¹*B*W := by rw [mul_assoc,←h]; simp
  have he' := congrArg (fun C : SL2 K => Matrix.trace (C : Mat K)) he
  simp only [Matrix.SpecialLinearGroup.coe_mul] at he'
  rw [Matrix.trace_mul_cycle] at he'
  simpa only [←Matrix.SpecialLinearGroup.coe_mul,mul_inv_cancel,mul_one,
    one_mul,Matrix.SpecialLinearGroup.coe_one,A,B] using he'

theorem family_character_trace_set {K : Type*} [Field K] [IsAlgClosed K] (n : ℕ) (x z : K) :
    (∃ ρ : SchubertGroup (2*n+1) 1 →* SL2 K,
      Matrix.trace (ρ (PresentedGroup.of true) : Mat K)=x ∧
      Matrix.trace ((ρ (PresentedGroup.of true) : Mat K)*
        (ρ (PresentedGroup.of false) : Mat K))=z) ↔
      (equation K n).eval z=0 ∨ z=x^2-2 := by
  constructor
  · rintro ⟨ρ,hx,hz⟩
    have ht := family_representation_traces n ρ
    have hr := congrArg (fun C : SL2 K => (C : Mat K)) (family_representation_relation n ρ)
    simp only [Matrix.SpecialLinearGroup.coe_mul,Matrix.SpecialLinearGroup.coe_pow] at hr
    rcases (relation_iff _ _ (ρ _).property (ρ _).property ht n).1 hr with h | h
    · exact Or.inl (by simpa only [hz] using h)
    · right
      rw [←hz,←h,trace_square,hx]
  · rintro (h | h)
    · obtain ⟨ρ,hx,_,hz⟩ := family_point_realized n x z h
      exact ⟨ρ,hx,hz⟩
    · obtain ⟨s,hs⟩ := exists_meridian_unit x
      let A := upperDiagonalSL s
      have ha : Matrix.trace (A : Mat K)=x := by simpa [A,upperDiagonalSL,diagonal_trace] using hs
      let ρ : SchubertGroup (2*n+1) 1 →* SL2 K := schubertHom (2*n+1) 1 A A (by
        rw [schubertWord_torus_value,←pow_two,←pow_mul]
        exact ((Commute.refl A).pow_left (2*n)).eq)
      refine ⟨ρ,?_,?_⟩
      · simpa [ρ,sendGenerator] using ha
      · simpa [ρ,sendGenerator,trace_square,ha] using h.symm

theorem equation_eval_two {R : Type*} [CommRing R] (n : ℕ) : (equation R n).eval 2=1 := by
  induction n using Nat.twoStepInduction with
  | zero => simp [equation]
  | one => norm_num [equation]
  | more n ih0 ih1 => simp [equation,ih0,ih1]; ring

theorem family_witness_irreducible {K : Type*} [Field K] (n : ℕ)
    (s : Kˣ) (z : K) (hz : (equation K n).eval z=0)
    (hx : (s:K)^2+(↑s⁻¹:K)^2 ≠ z) :
    ¬ HasCommonEigenvector (upperDiagonal (s:K) (↑s⁻¹))
      (lowerDiagonal (s:K) (↑s⁻¹) ((s:K)^2+(↑s⁻¹:K)^2-z)) := by
  rw [diagonal_no_common_eigenvector_iff]
  refine ⟨sub_ne_zero.mpr hx,?_⟩
  intro he
  have hst : (s:K)*(↑s⁻¹:K)=1 := by simp
  have hz2 : z=2 := by linear_combination -he+2*hst
  rw [hz2,equation_eval_two] at hz
  exact one_ne_zero hz

end JonesRec.Character.TorusTrace
#print axioms JonesRec.Character.TorusTrace.family_character_trace_set
#print axioms JonesRec.Character.TorusTrace.family_witness_irreducible
