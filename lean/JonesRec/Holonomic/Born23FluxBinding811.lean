import JonesRec.Holonomic.Born23FluxCross811
import JonesRec.Holonomic.Born23FluxTransport811
import JonesRec.Holonomic.Born23IndexRational811
namespace JonesRec.Holonomic.Born23FluxBinding811
open Recon.PolynomialCircuit Born23CoefficientRecipes811 Born23FluxFactors811
open JonesRec.Ore.Check.A811Born23Scalar
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000
theorem cross_R0C0T2 (v N X : K) :
    eval ![v,N,X] Born23FluxCross811.R0C0T2.numerator /
      eval ![v,N,X] Born23FluxCross811.R0C0T2.denominator =
      Born23FluxTransport811.dividedFlux v N X 0 0 * Born23IndexRational811.matrix v N X 0 0 := by
  simp only [Born23FluxCross811.R0C0T2.numerator,Born23FluxCross811.R0C0T2.denominator,
    Born23FluxTerms811.S,Born23FluxTerms811.T,Born23FluxTerms811.C,Born23FluxTerms811.J,
    Born23FluxTerms811.R,Born23FluxTerms811.Y,Born23FluxTerms811.H,Born23FluxTerms811.A,
    Born23FluxTerms811.Z,Born23FluxTerms811.V,Born23FluxTerms811.Ps,Born23FluxTerms811.Qs,
    eval,Matrix.of_apply,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,
    Int.cast_neg,Int.cast_one,Int.cast_ofNat,pow_zero,pow_one,mul_one,one_mul,neg_one_mul,← sub_eq_add_neg,
    Born23FluxTransport811.dividedFlux,Born23FluxTransport811.Ps,Born23FluxTransport811.Qs,
    Born23IndexRational811.matrix,Born23IndexRational811.chart,RankFourPrimitive811.topMultiplier]
  rw [show v^2*N^2-X= -(X-v^2*N^2) by ring]
  simp only [div_pow,div_div,div_mul_div_comm]
  congr 1 <;> ring

theorem cross_R0C1T2 (v N X : K) :
    eval ![v,N,X] Born23FluxCross811.R0C1T2.numerator /
      eval ![v,N,X] Born23FluxCross811.R0C1T2.denominator =
      Born23FluxTransport811.dividedFlux v N X 0 0 * Born23IndexRational811.matrix v N X 0 1 := by
  simp only [Born23FluxCross811.R0C1T2.numerator,Born23FluxCross811.R0C1T2.denominator,
    Born23FluxTerms811.S,Born23FluxTerms811.T,Born23FluxTerms811.C,Born23FluxTerms811.J,
    Born23FluxTerms811.R,Born23FluxTerms811.Y,Born23FluxTerms811.H,Born23FluxTerms811.A,
    Born23FluxTerms811.Z,Born23FluxTerms811.V,Born23FluxTerms811.Ps,Born23FluxTerms811.Qs,
    eval,Matrix.of_apply,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,
    Int.cast_neg,Int.cast_one,Int.cast_ofNat,pow_zero,pow_one,mul_one,one_mul,neg_one_mul,← sub_eq_add_neg,
    Born23FluxTransport811.dividedFlux,Born23FluxTransport811.Ps,Born23FluxTransport811.Qs,
    Born23IndexRational811.matrix,Born23IndexRational811.chart,RankFourPrimitive811.topMultiplier]
  rw [show v^2*N^2-X= -(X-v^2*N^2) by ring]
  simp only [div_pow,div_div,div_mul_div_comm]
  congr 1 <;> ring

theorem cross_R0C1T4 (v N X : K) :
    eval ![v,N,X] Born23FluxCross811.R0C1T4.numerator /
      eval ![v,N,X] Born23FluxCross811.R0C1T4.denominator =
      Born23FluxTransport811.dividedFlux v N X 0 1 * Born23IndexRational811.matrix v N X 1 1 := by
  simp only [Born23FluxCross811.R0C1T4.numerator,Born23FluxCross811.R0C1T4.denominator,
    Born23FluxTerms811.S,Born23FluxTerms811.T,Born23FluxTerms811.C,Born23FluxTerms811.J,
    Born23FluxTerms811.R,Born23FluxTerms811.Y,Born23FluxTerms811.H,Born23FluxTerms811.A,
    Born23FluxTerms811.Z,Born23FluxTerms811.V,Born23FluxTerms811.Ps,Born23FluxTerms811.Qs,
    eval,Matrix.of_apply,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,
    Int.cast_neg,Int.cast_one,Int.cast_ofNat,pow_zero,pow_one,mul_one,one_mul,neg_one_mul,← sub_eq_add_neg,
    Born23FluxTransport811.dividedFlux,Born23FluxTransport811.Ps,Born23FluxTransport811.Qs,
    Born23IndexRational811.matrix,Born23IndexRational811.chart,RankFourPrimitive811.topMultiplier]
  rw [show v^2*N^2-X= -(X-v^2*N^2) by ring]
  simp only [div_pow,div_div,div_mul_div_comm]
  congr 1 <;> ring

theorem cross_R1C1T4 (v N X : K) :
    eval ![v,N,X] Born23FluxCross811.R1C1T4.numerator /
      eval ![v,N,X] Born23FluxCross811.R1C1T4.denominator =
      Born23FluxTransport811.dividedFlux v N X 1 1 * Born23IndexRational811.matrix v N X 1 1 := by
  simp only [Born23FluxCross811.R1C1T4.numerator,Born23FluxCross811.R1C1T4.denominator,
    Born23FluxTerms811.S,Born23FluxTerms811.T,Born23FluxTerms811.C,Born23FluxTerms811.J,
    Born23FluxTerms811.R,Born23FluxTerms811.Y,Born23FluxTerms811.H,Born23FluxTerms811.A,
    Born23FluxTerms811.Z,Born23FluxTerms811.V,Born23FluxTerms811.Ps,Born23FluxTerms811.Qs,
    eval,Matrix.of_apply,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,
    Int.cast_neg,Int.cast_one,Int.cast_ofNat,pow_zero,pow_one,mul_one,one_mul,neg_one_mul,← sub_eq_add_neg,
    Born23FluxTransport811.dividedFlux,Born23FluxTransport811.Ps,Born23FluxTransport811.Qs,
    Born23IndexRational811.matrix,Born23IndexRational811.chart,RankFourPrimitive811.topMultiplier]
  rw [show v^2*N^2-X= -(X-v^2*N^2) by ring]
  simp only [div_pow,div_div,div_mul_div_comm]
  congr 1 <;> ring

theorem cross_R2C1T4 (v N X : K) :
    eval ![v,N,X] Born23FluxCross811.R2C1T4.numerator /
      eval ![v,N,X] Born23FluxCross811.R2C1T4.denominator =
      Born23FluxTransport811.dividedFlux v N X 2 1 * Born23IndexRational811.matrix v N X 1 1 := by
  simp only [Born23FluxCross811.R2C1T4.numerator,Born23FluxCross811.R2C1T4.denominator,
    Born23FluxTerms811.S,Born23FluxTerms811.T,Born23FluxTerms811.C,Born23FluxTerms811.J,
    Born23FluxTerms811.R,Born23FluxTerms811.Y,Born23FluxTerms811.H,Born23FluxTerms811.A,
    Born23FluxTerms811.Z,Born23FluxTerms811.V,Born23FluxTerms811.Ps,Born23FluxTerms811.Qs,
    eval,Matrix.of_apply,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,
    Int.cast_neg,Int.cast_one,Int.cast_ofNat,pow_zero,pow_one,mul_one,one_mul,neg_one_mul,← sub_eq_add_neg,
    Born23FluxTransport811.dividedFlux,Born23FluxTransport811.Ps,Born23FluxTransport811.Qs,
    Born23IndexRational811.matrix,Born23IndexRational811.chart,RankFourPrimitive811.topMultiplier]
  rw [show v^2*N^2-X= -(X-v^2*N^2) by ring]
  simp only [div_pow,div_div,div_mul_div_comm]
  congr 1 <;> ring

theorem original_term_two (v N X : K) (h : Regular v N X)
    (hlower : v^2*N^2-X ≠ 0) (r : Fin 3) (c : Fin 2) :
    originalTerm v N X r c 2=Born23FluxTransport811.dividedFlux v N X r 0 *
      Born23IndexRational811.matrix v N X 0 c := by
  have hr : r=0 ∨ r=1 ∨ r=2 := by omega
  have hc : c=0 ∨ c=1 := by omega
  rcases hr with rfl | rfl | rfl <;> rcases hc with rfl | rfl
  · rw [Born23FluxCross811.R0C0T2.fraction_binding v N X h hlower]
    exact cross_R0C0T2 v N X
  · rw [Born23FluxCross811.R0C1T2.fraction_binding v N X h hlower]
    exact cross_R0C1T2 v N X
  · simp [originalTerm,originalNumerator,FULLINCIDENT_N_8_C1.originalNumeratorCircuits,
      FULLINCIDENT_N_8_C1.p1,eval,Born23FluxTransport811.dividedFlux,Born23IndexRational811.matrix]
  · simp [originalTerm,originalNumerator,FULLINCIDENT_N_8_C3.originalNumeratorCircuits,
      FULLINCIDENT_N_8_C3.p2,eval,Born23FluxTransport811.dividedFlux,Born23IndexRational811.matrix]
  · simp [originalTerm,originalNumerator,FULLINCIDENT_N_11_C1.originalNumeratorCircuits,
      FULLINCIDENT_N_11_C1.p1,eval,Born23FluxTransport811.dividedFlux,Born23IndexRational811.matrix]
  · simp [originalTerm,originalNumerator,FULLINCIDENT_N_11_C3.originalNumeratorCircuits,
      FULLINCIDENT_N_11_C3.p2,eval,Born23FluxTransport811.dividedFlux,Born23IndexRational811.matrix]

theorem original_term_four (v N X : K) (h : Regular v N X)
    (hlower : v^2*N^2-X ≠ 0) (r : Fin 3) (c : Fin 2) :
    originalTerm v N X r c 4=Born23FluxTransport811.dividedFlux v N X r 1 *
      Born23IndexRational811.matrix v N X 1 c := by
  have hr : r=0 ∨ r=1 ∨ r=2 := by omega
  have hc : c=0 ∨ c=1 := by omega
  rcases hr with rfl | rfl | rfl <;> rcases hc with rfl | rfl
  · simp [originalTerm,originalNumerator,FULLINCIDENT_N_2_C1.originalNumeratorCircuits,
      FULLINCIDENT_N_2_C1.p2,eval,Born23FluxTransport811.dividedFlux,Born23IndexRational811.matrix]
  · rw [Born23FluxCross811.R0C1T4.fraction_binding v N X h hlower]
    exact cross_R0C1T4 v N X
  · simp [originalTerm,originalNumerator,FULLINCIDENT_N_8_C1.originalNumeratorCircuits,
      FULLINCIDENT_N_8_C1.p1,eval,Born23FluxTransport811.dividedFlux,Born23IndexRational811.matrix]
  · rw [Born23FluxCross811.R1C1T4.fraction_binding v N X h hlower]
    exact cross_R1C1T4 v N X
  · simp [originalTerm,originalNumerator,FULLINCIDENT_N_11_C1.originalNumeratorCircuits,
      FULLINCIDENT_N_11_C1.p1,eval,Born23FluxTransport811.dividedFlux,Born23IndexRational811.matrix]
  · rw [Born23FluxCross811.R2C1T4.fraction_binding v N X h hlower]
    exact cross_R2C1T4 v N X

#print axioms original_term_two
#print axioms original_term_four
end
end JonesRec.Holonomic.Born23FluxBinding811
