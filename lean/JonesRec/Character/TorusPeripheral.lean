import JonesRec.Character.TorusTrace
import JonesRec.Character.PeripheralWords

/-! The actual Schubert longitude word of T(2,9), evaluated on its full
trace-equation family, is the scalar sign times the inverse eighteenth
power of the meridian. This supplies the peripheral function for the norm. -/
namespace JonesRec.Character.TorusTrace
open Riley Presentations

theorem nine_wordValue {G : Type*} [Group G] (A B : G) :
    wordValue A B (schubertWord 9 1)=(A*B)^4 := by
  have hw : schubertWord 9 1 = [(true,1),(false,1),(true,1),(false,1),
      (true,1),(false,1),(true,1),(false,1)] := by decide +kernel
  simp [hw, wordValue, pow_succ, mul_assoc]

/-- Every equal-trace determinant-one pair on F4=0 defines an actual
representation of the Schubert presentation, over arbitrary base rings. -/
def nine_representation {R : Type*} [CommRing R] (A B : SL2 R)
    (ht : Matrix.trace (A : Mat R)=Matrix.trace (B : Mat R))
    (hz : (equation R 4).eval (Matrix.trace ((A : Mat R)*(B : Mat R)))=0) :
    SchubertGroup 9 1 →* SL2 R :=
  schubertHom 9 1 A B (by
    rw [nine_wordValue]
    apply Subtype.ext
    have he := word_difference (A : Mat R) (B : Mat R) A.property B.property ht 4
    rw [hz, zero_smul, sub_eq_zero] at he
    simpa only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_pow] using he)

theorem nine_central {G : Type*} [Group G] (A B : G)
    (h : (A*B)^4*A=B*(A*B)^4) : ((A*B)^4*A)^2=(A*B)^9 := by
  calc
    ((A*B)^4*A)^2 = (A*B)^4*A*((A*B)^4*A) := by simp only [pow_succ, pow_zero, mul_one]; group
    _ = (A*B)^4*A*(B*(A*B)^4) := by rw [h]
    _ = (A*B)^9 := by simp only [pow_succ, pow_zero, mul_one]; group

theorem nine_longitude_word {G : Type*} [Group G] (A B : G)
    (h : (A*B)^4*A=B*(A*B)^4) :
    wordValue A B (peripheralWord 9 1) = A⁻¹*(A*B)^9*(A^17)⁻¹ := by
  have hc := nine_central A B h
  rw [← hc]
  have hw : schubertWord 9 1 = [(true,1),(false,1),(true,1),(false,1),
      (true,1),(false,1),(true,1),(false,1)] := by decide +kernel
  norm_num [peripheralWord, hw, wordValue, powerWord, List.replicate_succ]
  simp only [pow_succ, pow_zero, mul_one]
  group

theorem nine_longitude_matrix {K : Type*} [CommRing K] (A B : SL2 K)
    (ht : Matrix.trace (A : Mat K)=Matrix.trace (B : Mat K))
    (hz : (equation K 4).eval (Matrix.trace ((A : Mat K)*(B : Mat K)))=0) :
    ((wordValue A B (peripheralWord 9 1) : SL2 K) : Mat K) =
      -(((A^18)⁻¹ : SL2 K) : Mat K) := by
  have hdA : (A : Mat K).det=1 := A.property
  have hdB : (B : Mat K).det=1 := B.property
  have hr : (A*B)^4*A=B*(A*B)^4 := by
    apply Subtype.ext
    have he := word_difference (A : Mat K) (B : Mat K) hdA hdB ht 4
    rw [hz, zero_smul, sub_eq_zero] at he
    simpa only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_pow] using he
  rw [nine_longitude_word A B hr]
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_pow]
  rw [ninth_power_of_root _ (by simp [hdA,hdB]) hz]
  simp only [mul_neg, mul_one, neg_mul]
  congr 1
  have he : A⁻¹*(A^17)⁻¹=(A^18)⁻¹ := by simp only [pow_succ, pow_zero, mul_one]; group
  exact congrArg (fun C : SL2 K => (C : Mat K)) he


theorem triangular_power {R : Type*} [CommRing R] (A : Mat R)
    (h : A 1 0=0) (n : ℕ) : (A^n) 1 0=0 ∧ (A^n) 0 0=(A 0 0)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    simp [Matrix.mul_apply, Fin.sum_univ_two, ih.1, ih.2, h, pow_succ]

theorem nine_longitude_entry {R : Type*} [CommRing R] (s : Rˣ) (u : R)
    (hz : (equation R 4).eval
      (Matrix.trace (upperDiagonal (s:R) (↑s⁻¹) * lowerDiagonal (s:R) (↑s⁻¹) u))=0) :
    ((wordValue (upperDiagonalSL s) (lowerDiagonalSL s u)
      (peripheralWord 9 1) : SL2 R) : Mat R) 0 0 = -(↑s⁻¹ : R)^18 := by
  have ht : Matrix.trace ((upperDiagonalSL s : SL2 R) : Mat R) =
      Matrix.trace ((lowerDiagonalSL s u : SL2 R) : Mat R) := by
    simp [upperDiagonalSL, lowerDiagonalSL, upperDiagonal, lowerDiagonal,
      Matrix.trace, Fin.sum_univ_two]
  rw [nine_longitude_matrix _ _ ht hz]
  rw [← inv_pow]
  simp only [Matrix.SpecialLinearGroup.coe_pow, Matrix.neg_apply]
  have hi : (((upperDiagonalSL s)⁻¹ : SL2 R) : Mat R) 1 0=0 := by
    simp [Matrix.SpecialLinearGroup.coe_inv, upperDiagonalSL, upperDiagonal,
      Matrix.adjugate_fin_two]
  rw [(triangular_power _ hi 18).2]
  simp [Matrix.SpecialLinearGroup.coe_inv, upperDiagonalSL, upperDiagonal,
    Matrix.adjugate_fin_two]

end JonesRec.Character.TorusTrace
#print axioms JonesRec.Character.TorusTrace.nine_longitude_matrix
