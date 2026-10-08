import JonesRec.Character.TorusCharacterCurve

/-! Full two-variable trace equations from certified four-term word normal
forms. Symmetry certificates concern polynomials in free trace variables;
there is no parabolic specialization in this construction. -/
namespace JonesRec.Character.SchubertTrace
open Riley Presentations TwoGenerator TorusTrace

def signedWord (w : List (Bool × ℤ)) : List (Bool × Bool) :=
  w.map fun a => (a.1,decide (a.2=1))

theorem signedWord_matrix {R : Type*} [CommRing R] (A B : SL2 R) (w : List (Bool × ℤ))
    (hs : ∀ a ∈ w,a.2=1 ∨ a.2 = -1) :
    TwoGenerator.wordMatrix A B (signedWord w) = ((wordValue A B w : SL2 R) : Mat R) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have hi := ih (fun b hb => hs b (by simp [hb]))
    have ha := hs a (by simp)
    simp only [signedWord,List.map_cons,TwoGenerator.wordMatrix,List.prod_cons,
      Matrix.SpecialLinearGroup.coe_mul,wordValue] at hi ⊢
    rw [hi]
    rcases a with ⟨a,e⟩
    rcases ha with rfl | rfl <;> cases a <;> simp

def normal (p q : ℕ) {R : Type*} [CommRing R] (x z : R) : Coeff R :=
  coefficients x x z (signedWord (schubertWord p q))

def equation (p q : ℕ) {R : Type*} [CommRing R] (x z : R) : R :=
  normal p q x z 0+x*normal p q x z 1+(z-1)*normal p q x z 3

theorem normal_difference {R : Type*} [CommRing R] (A B : Mat R)
    (hA : A.det=1) (hB : B.det=1) (ht : Matrix.trace A=Matrix.trace B)
    (c : Coeff R) (hc : c 1=c 2) :
    value A B c*A-B*value A B c =
      (c 0+Matrix.trace A*c 1+(Matrix.trace (A*B)-1)*c 3) • (A-B) := by
  calc
    _ = c 0 • (A-B)+c 1 • (A^2-B^2)+c 3 • (A*B*A-B*A*B) := by
      simp only [value,←hc,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,pow_two]
      simp only [mul_assoc]
      module
    _ = _ := by
      rw [first_difference A B hA hB ht,quadratic A,quadratic B,hA,hB,one_smul,ht]
      module

theorem word_difference {R : Type*} [CommRing R] (A B : SL2 R) (p q : ℕ)
    (ht : Matrix.trace (A : Mat R)=Matrix.trace (B : Mat R))
    (hc : normal p q (Matrix.trace (A : Mat R)) (Matrix.trace ((A : Mat R)*(B : Mat R))) 1 =
      normal p q (Matrix.trace (A : Mat R)) (Matrix.trace ((A : Mat R)*(B : Mat R))) 2) :
    ((wordValue A B (schubertWord p q) : SL2 R) : Mat R)*(A : Mat R)-
      (B : Mat R)*((wordValue A B (schubertWord p q) : SL2 R) : Mat R) =
      equation p q (Matrix.trace (A : Mat R)) (Matrix.trace ((A : Mat R)*(B : Mat R))) •
        ((A : Mat R)-(B : Mat R)) := by
  have hn := word_normal_form A B (signedWord (schubertWord p q))
  rw [signedWord_matrix A B _ (schubert_signed p q)] at hn
  have hn' : ((wordValue A B (schubertWord p q) : SL2 R) : Mat R) =
      value A B (normal p q (Matrix.trace (A:Mat R)) (Matrix.trace ((A:Mat R)*(B:Mat R)))) := by
    simpa only [normal,←ht] using hn
  have hd := normal_difference (A:Mat R) (B:Mat R) A.property B.property ht
    (normal p q (Matrix.trace (A:Mat R)) (Matrix.trace ((A:Mat R)*(B:Mat R)))) hc
  simpa only [←hn',equation] using hd

theorem representation_traces {K : Type*} [CommRing K] (p q : ℕ)
    (ρ : SchubertGroup p q →* SL2 K) :
    Matrix.trace (ρ (PresentedGroup.of true) : Mat K)=
      Matrix.trace (ρ (PresentedGroup.of false) : Mat K) := by
  let A := ρ (PresentedGroup.of true)
  let B := ρ (PresentedGroup.of false)
  let W := wordValue A B (schubertWord p q)
  have h : W*A=B*W := by
    have h := congrArg ρ (presented_relation p q)
    simpa only [map_mul,wordValue_map] using h
  have he : A=W⁻¹*B*W := by rw [mul_assoc,←h]; simp
  have he' := congrArg (fun C : SL2 K => Matrix.trace (C : Mat K)) he
  simp only [Matrix.SpecialLinearGroup.coe_mul] at he'
  rw [Matrix.trace_mul_cycle] at he'
  simpa only [←Matrix.SpecialLinearGroup.coe_mul,mul_inv_cancel,mul_one,
    one_mul,Matrix.SpecialLinearGroup.coe_one,A,B] using he'

theorem point_realized {K : Type*} [Field K] [IsAlgClosed K] (p q : ℕ) (x z : K)
    (hc : normal p q x z 1=normal p q x z 2) (hz : equation p q x z=0) :
    ∃ ρ : SchubertGroup p q →* SL2 K,
      Matrix.trace (ρ (PresentedGroup.of true) : Mat K)=x ∧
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
  have hr : wordValue A B (schubertWord p q)*A=B*wordValue A B (schubertWord p q) := by
    apply Subtype.ext
    have he := word_difference A B p q (hA.trans hB.symm) (by simpa only [hA,hAB] using hc)
    rw [hA,hAB,hz,zero_smul,sub_eq_zero] at he
    exact he
  refine ⟨schubertHom p q A B hr,?_,?_⟩
  · simpa [sendGenerator] using hA
  · simpa [sendGenerator] using hAB


theorem equal_word_commute {G : Type*} [Group G] (A : G) (w : List (Bool × ℤ)) :
    Commute (wordValue A A w) A := by
  induction w with
  | nil => simp [wordValue]
  | cons a w ih =>
    rcases a with ⟨b,e⟩
    simp only [wordValue,List.map_cons,List.prod_cons] at ih ⊢
    cases b <;> simp only [Bool.false_eq_true,↓reduceIte]
    all_goals exact ((Commute.refl A).zpow_left e).mul_left ih

/-- The full reduced character trace set, assuming a checked symmetry of
the universal word coefficients. -/
theorem character_trace_set {K : Type*} [Field K] [IsAlgClosed K] (p q : ℕ)
    (hc : ∀ x z : K,normal p q x z 1=normal p q x z 2) (x z : K) :
    (∃ ρ : SchubertGroup p q →* SL2 K,
      Matrix.trace (ρ (PresentedGroup.of true) : Mat K)=x ∧
      Matrix.trace ((ρ (PresentedGroup.of true) : Mat K)*
        (ρ (PresentedGroup.of false) : Mat K))=z) ↔
      equation p q x z=0 ∨ z=x^2-2 := by
  constructor
  · rintro ⟨ρ,hx,hz⟩
    let A := ρ (PresentedGroup.of true)
    let B := ρ (PresentedGroup.of false)
    have ht := representation_traces p q ρ
    have hr : wordValue A B (schubertWord p q)*A=B*wordValue A B (schubertWord p q) := by
      have h := congrArg ρ (presented_relation p q)
      simpa only [map_mul,wordValue_map] using h
    have he := word_difference A B p q ht (hc _ _)
    have hm := congrArg (fun C : SL2 K => (C : Mat K)) hr
    have hzero : equation p q (Matrix.trace (A:Mat K)) (Matrix.trace ((A:Mat K)*(B:Mat K))) •
        ((A:Mat K)-(B:Mat K))=0 := by rw [←he]; exact sub_eq_zero.mpr hm
    rcases smul_eq_zero.mp hzero with h | h
    · exact Or.inl (by simpa only [A,B,hx,hz] using h)
    · right
      have hab := sub_eq_zero.mp h
      rw [←hz]
      change Matrix.trace ((A:Mat K)*(B:Mat K))=x^2-2
      rw [←hab,trace_square]
      exact congrArg (fun t : K => t^2-2) hx
  · rintro (h | h)
    · exact point_realized p q x z (hc x z) h
    · obtain ⟨s,hs⟩ := exists_meridian_unit x
      let A := upperDiagonalSL s
      have ha : Matrix.trace (A:Mat K)=x := by simpa [A,upperDiagonalSL,diagonal_trace] using hs
      let ρ := schubertHom p q A A (equal_word_commute A _).eq
      refine ⟨ρ,?_,?_⟩
      · simpa [ρ,sendGenerator] using ha
      · simpa [ρ,sendGenerator,trace_square,ha] using h.symm

end JonesRec.Character.SchubertTrace
#print axioms JonesRec.Character.SchubertTrace.word_difference
#print axioms JonesRec.Character.SchubertTrace.point_realized

#print axioms JonesRec.Character.SchubertTrace.character_trace_set
