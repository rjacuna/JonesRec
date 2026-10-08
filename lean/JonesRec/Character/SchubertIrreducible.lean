import JonesRec.Character.SchubertTrace

/-! Every point away from the two reducible trace loci has an actual
irreducible representation. No absolute factorization assumption is used. -/
namespace JonesRec.Character.SchubertTrace
open Riley Presentations TwoGenerator TorusTrace

theorem point_realized_irreducible {K : Type*} [Field K] [IsAlgClosed K] (p q : ℕ) (x z : K)
    (hc : normal p q x z 1=normal p q x z 2) (hz : equation p q x z=0)
    (hz2 : z ≠ 2) (hxz : z ≠ x^2-2) :
    ∃ ρ : SchubertGroup p q →* SL2 K,
      Matrix.trace (ρ (PresentedGroup.of true) : Mat K)=x ∧
      Matrix.trace ((ρ (PresentedGroup.of true) : Mat K)*
        (ρ (PresentedGroup.of false) : Mat K))=z ∧
      ¬ HasCommonEigenvector (ρ (PresentedGroup.of true) : Mat K)
        (ρ (PresentedGroup.of false) : Mat K) := by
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
  refine ⟨schubertHom p q A B hr,?_,?_,?_⟩
  · simpa [sendGenerator] using hA
  · simpa [sendGenerator] using hAB

  · simp only [schubertHom_of, sendGenerator, if_pos, if_neg, Bool.false_eq_true]
    change ¬ HasCommonEigenvector (upperDiagonal (s:K) (↑s⁻¹:K))
      (lowerDiagonal (s:K) (↑s⁻¹:K) u)
    rw [diagonal_no_common_eigenvector_iff]
    have hst : (s:K)*(↑s⁻¹:K)=1 := by simp
    constructor
    · intro hu
      apply hxz
      dsimp [u] at hu
      rw [←hs]
      linear_combination -hu-2*hst
    · intro hu
      apply hz2
      dsimp [u] at hu
      linear_combination -hu+2*hst

end JonesRec.Character.SchubertTrace
#print axioms JonesRec.Character.SchubertTrace.point_realized_irreducible
