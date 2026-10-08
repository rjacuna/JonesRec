import JonesRec.Character.SchubertTrace

/-! The parabolic Riley polynomial is the exact x=2 fiber of the full
trace equation after the coordinate change z=2-u. -/
namespace JonesRec.Character.SchubertTrace
open Riley Presentations

theorem parabolic_specialization {R : Type*} [CommRing R] (p q : ℕ) (u : R)
    (hc : normal p q (2:R) (2-u) 1=normal p q (2:R) (2-u) 2) :
    equation p q (2:R) (2-u) = (polynomial p q).eval₂ (Int.castRingHom R) u := by
  let A := upperSL (1:R)
  let B := lowerSL u 1
  have ha : Matrix.trace (A:Mat R)=2 := by simp [A,upperSL,upper,Matrix.trace,Fin.sum_univ_two]; ring
  have hb : Matrix.trace (B:Mat R)=2 := by simp [B,lowerSL,lower,Matrix.trace,Fin.sum_univ_two]; ring
  have hab : Matrix.trace ((A:Mat R)*(B:Mat R))=2-u := by
    simp [A,B,upperSL,lowerSL,upper,lower,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_two]; ring
  have he := word_difference A B p q (ha.trans hb.symm) (by simpa only [ha,hab] using hc)
  rw [ha,hab] at he
  have hm := congrArg (fun M : Mat R => M 0 1) he
  simp only [A,B,signed_wordValue_matrix u _ (schubert_signed p q)] at hm
  rw [polynomial_eval₂]
  simpa [upperSL,lowerSL,upper,lower,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two] using hm.symm

end JonesRec.Character.SchubertTrace
#print axioms JonesRec.Character.SchubertTrace.parabolic_specialization
