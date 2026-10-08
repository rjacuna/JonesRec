import JonesRec.Character.TorusWords
import JonesRec.Character.TorusTraceGeneral

/-! The longitude identity for the entire T(2,2n+1) family, in the actual
Schubert word convention. -/
namespace JonesRec.Character.TorusTrace
open Riley Presentations

theorem reverse_power {G : Type*} [Group G] (A B : G) (n : ℕ) :
    (B*A)^n=A⁻¹*(A*B)^n*A := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,pow_succ,ih]; group

theorem torus_central {G : Type*} [Group G] (A B : G) (n : ℕ)
    (h : (A*B)^n*A=B*(A*B)^n) : ((A*B)^n*A)^2=(A*B)^(2*n+1) := by
  calc
    ((A*B)^n*A)^2 = (A*B)^n*A*((A*B)^n*A) := by rw [pow_two]
    _ = (A*B)^n*A*(B*(A*B)^n) := by rw [h]
    _ = (A*B)^(n+1+n) := by rw [pow_add,pow_succ]; group
    _ = (A*B)^(2*n+1) := by congr 1; omega

theorem torus_longitude_word {G : Type*} [Group G] (A B : G) (n : ℕ)
    (h : (A*B)^n*A=B*(A*B)^n) :
    wordValue A B (peripheralWord (2*n+1) 1)=A⁻¹*(A*B)^(2*n+1)*(A^(4*n+1))⁻¹ := by
  rw [torus_peripheral_value,reverse_power,←torus_central A B n h,pow_two]
  group

theorem torus_longitude_matrix {R : Type*} [CommRing R] (A B : SL2 R) (n : ℕ)
    (ht : Matrix.trace (A : Mat R)=Matrix.trace (B : Mat R))
    (hz : (equation R n).eval (Matrix.trace ((A : Mat R)*(B : Mat R)))=0) :
    ((wordValue A B (peripheralWord (2*n+1) 1) : SL2 R) : Mat R) =
      -(((A^(4*n+2))⁻¹ : SL2 R) : Mat R) := by
  have hr : (A*B)^n*A=B*(A*B)^n := by
    apply Subtype.ext
    have he := word_difference (A : Mat R) (B : Mat R) A.property B.property ht n
    rw [hz,zero_smul,sub_eq_zero] at he
    simpa only [Matrix.SpecialLinearGroup.coe_mul,Matrix.SpecialLinearGroup.coe_pow] using he
  rw [torus_longitude_word A B n hr]
  simp only [Matrix.SpecialLinearGroup.coe_mul,Matrix.SpecialLinearGroup.coe_pow]
  rw [odd_power_of_root _ (by simp [A.property,B.property]) n hz]
  simp only [mul_neg,mul_one,neg_mul]
  congr 1
  have he : A⁻¹*(A^(4*n+1))⁻¹=(A^(4*n+2))⁻¹ := by
    rw [←mul_inv_rev,←pow_succ]
  exact congrArg (fun C : SL2 R => (C : Mat R)) he

theorem torus_longitude_entry {R : Type*} [CommRing R] (s : Rˣ) (u : R) (n : ℕ)
    (hz : (equation R n).eval
      (Matrix.trace (upperDiagonal (s:R) (↑s⁻¹) * lowerDiagonal (s:R) (↑s⁻¹) u))=0) :
    ((wordValue (upperDiagonalSL s) (lowerDiagonalSL s u)
      (peripheralWord (2*n+1) 1) : SL2 R) : Mat R) 0 0 = -(↑s⁻¹ : R)^(4*n+2) := by
  have ht : Matrix.trace ((upperDiagonalSL s : SL2 R) : Mat R) =
      Matrix.trace ((lowerDiagonalSL s u : SL2 R) : Mat R) := by
    simp [upperDiagonalSL,lowerDiagonalSL,upperDiagonal,lowerDiagonal,Matrix.trace,Fin.sum_univ_two]
  rw [torus_longitude_matrix _ _ n ht hz,←inv_pow]
  simp only [Matrix.SpecialLinearGroup.coe_pow,Matrix.neg_apply]
  have hi : (((upperDiagonalSL s)⁻¹ : SL2 R) : Mat R) 1 0=0 := by
    simp [Matrix.SpecialLinearGroup.coe_inv,upperDiagonalSL,upperDiagonal,Matrix.adjugate_fin_two]
  rw [(triangular_power _ hi (4*n+2)).2]
  simp [Matrix.SpecialLinearGroup.coe_inv,upperDiagonalSL,upperDiagonal,Matrix.adjugate_fin_two]

end JonesRec.Character.TorusTrace
#print axioms JonesRec.Character.TorusTrace.torus_longitude_entry
