import JonesRec.Skein.K811PhysicalColorLowerSharedPolynomial
import JonesRec.Skein.K811PhysicalColorLowerDomain
import JonesRec.Holonomic.FirstFluxCommonDenominator
namespace JonesRec.Skein.K811PhysicalColorLowerSharedFractions
open K811PhysicalColorLowerSharedPolynomial K811PhysicalColorLowerCoefficients K811PhysicalColorLowerDomain
set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable section
variable {K : Type*} [Field K] [Algebra ℚ K]
local instance : CharZero K := algebraRat.charZero K
theorem common_ne0 (v N Z : K) (h : LowerRegular v N Z) : (Recon.PolynomialCircuit.eval ![v,N,Z] common0) ≠ 0 := by
  have he : (Recon.PolynomialCircuit.eval ![v,N,Z] common0) = ((1 : K)/(1 : K)) := by
    simp only [common0,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  rw [he]
  exact (by norm_num : (1 : K)/(1 : K) ≠ 0)
#print axioms common_ne0
theorem fraction_sum_zero0 (v N Z : K) (h : LowerRegular v N Z) : 0 = 0 := by
  have hc := common_ne0 v N Z h
  rfl
#print axioms fraction_sum_zero0
theorem common_ne2 (v N Z : K) (h : LowerRegular v N Z) : (Recon.PolynomialCircuit.eval ![v,N,Z] common2) ≠ 0 := by
  have he : (Recon.PolynomialCircuit.eval ![v,N,Z] common2) = ((1 : K)/(1 : K))*N^8*v^10*(-1+v^2*N)^1*(1+v^2*N)^1*(-1+v^4*N^2*Z)^1 := by
    simp only [common2,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K)/(1 : K) ≠ 0) (pow_ne_zero 8 (by simpa [sub_eq_add_neg] using h.f0))) (pow_ne_zero 10 (by simpa [sub_eq_add_neg] using h.f1))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f2))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f3))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f4)))
#print axioms common_ne2
theorem denominator_ne2_0 (v N Z : K) (h : LowerRegular v N Z) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator2_0) ≠ 0 := by
  have he : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator2_0) = ((1 : K)/(1 : K))*N^6*v^8*(-1+v^2*N)^1*(1+v^2*N)^1*(-1+v^4*N^2*Z)^1 := by
    simp only [denominator2_0,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K)/(1 : K) ≠ 0) (pow_ne_zero 6 (by simpa [sub_eq_add_neg] using h.f0))) (pow_ne_zero 8 (by simpa [sub_eq_add_neg] using h.f1))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f2))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f3))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f4)))
theorem common_product2_0 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator2_0)*(Recon.PolynomialCircuit.eval ![v,N,Z] multiplier2_0) = (Recon.PolynomialCircuit.eval ![v,N,Z] common2) := by
  have hh := clearing2_0_zero ![v,N,Z]
  apply sub_eq_zero.mp
  simpa only [clearing2_0,Recon.PolynomialCircuit.eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hh
#print axioms denominator_ne2_0
#print axioms common_product2_0
theorem denominator_ne2_1 (v N Z : K) (h : LowerRegular v N Z) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator2_1) ≠ 0 := by
  have he : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator2_1) = ((1 : K)/(1 : K))*N^8*v^10*(-1+v^2*N)^1*(1+v^2*N)^1*(-1+v^4*N^2*Z)^1 := by
    simp only [denominator2_1,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K)/(1 : K) ≠ 0) (pow_ne_zero 8 (by simpa [sub_eq_add_neg] using h.f0))) (pow_ne_zero 10 (by simpa [sub_eq_add_neg] using h.f1))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f2))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f3))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f4)))
theorem common_product2_1 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator2_1)*(Recon.PolynomialCircuit.eval ![v,N,Z] multiplier2_1) = (Recon.PolynomialCircuit.eval ![v,N,Z] common2) := by
  have hh := clearing2_1_zero ![v,N,Z]
  apply sub_eq_zero.mp
  simpa only [clearing2_1,Recon.PolynomialCircuit.eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hh
#print axioms denominator_ne2_1
#print axioms common_product2_1
theorem denominator_ne2_2 (v N Z : K) (h : LowerRegular v N Z) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator2_2) ≠ 0 := by
  have he : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator2_2) = ((1 : K)/(1 : K))*N^8*v^10*(-1+v^2*N)^1*(1+v^2*N)^1*(-1+v^4*N^2*Z)^1 := by
    simp only [denominator2_2,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K)/(1 : K) ≠ 0) (pow_ne_zero 8 (by simpa [sub_eq_add_neg] using h.f0))) (pow_ne_zero 10 (by simpa [sub_eq_add_neg] using h.f1))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f2))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f3))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f4)))
theorem common_product2_2 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator2_2)*(Recon.PolynomialCircuit.eval ![v,N,Z] multiplier2_2) = (Recon.PolynomialCircuit.eval ![v,N,Z] common2) := by
  have hh := clearing2_2_zero ![v,N,Z]
  apply sub_eq_zero.mp
  simpa only [clearing2_2,Recon.PolynomialCircuit.eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hh
#print axioms denominator_ne2_2
#print axioms common_product2_2
theorem fraction_sum_zero2 (v N Z : K) (h : LowerRegular v N Z) : (((0+(Recon.PolynomialCircuit.eval ![v,N,Z] numerator2_0)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator2_0))+(Recon.PolynomialCircuit.eval ![v,N,Z] numerator2_1)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator2_1))+(Recon.PolynomialCircuit.eval ![v,N,Z] numerator2_2)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator2_2)) = 0 := by
  have hc := common_ne2 v N Z h
  have hs0 := Holonomic.FirstFluxCommonDenominator.fraction (Recon.PolynomialCircuit.eval ![v,N,Z] numerator2_0) (Recon.PolynomialCircuit.eval ![v,N,Z] denominator2_0) (Recon.PolynomialCircuit.eval ![v,N,Z] multiplier2_0) (Recon.PolynomialCircuit.eval ![v,N,Z] common2) (denominator_ne2_0 v N Z h) hc (common_product2_0 v N Z)
  have hs1 := Holonomic.FirstFluxCommonDenominator.fraction (Recon.PolynomialCircuit.eval ![v,N,Z] numerator2_1) (Recon.PolynomialCircuit.eval ![v,N,Z] denominator2_1) (Recon.PolynomialCircuit.eval ![v,N,Z] multiplier2_1) (Recon.PolynomialCircuit.eval ![v,N,Z] common2) (denominator_ne2_1 v N Z h) hc (common_product2_1 v N Z)
  have hs2 := Holonomic.FirstFluxCommonDenominator.fraction (Recon.PolynomialCircuit.eval ![v,N,Z] numerator2_2) (Recon.PolynomialCircuit.eval ![v,N,Z] denominator2_2) (Recon.PolynomialCircuit.eval ![v,N,Z] multiplier2_2) (Recon.PolynomialCircuit.eval ![v,N,Z] common2) (denominator_ne2_2 v N Z h) hc (common_product2_2 v N Z)
  rw [hs0,hs1,hs2]
  calc
    _ = (Recon.PolynomialCircuit.eval ![v,N,Z] combined2)/(Recon.PolynomialCircuit.eval ![v,N,Z] common2) := by
      simp only [combined2,Recon.PolynomialCircuit.eval]
      ring
    _ = 0 := by rw [combined2_zero,zero_div]
#print axioms fraction_sum_zero2
theorem common_ne4 (v N Z : K) (h : LowerRegular v N Z) : (Recon.PolynomialCircuit.eval ![v,N,Z] common4) ≠ 0 := by
  have he : (Recon.PolynomialCircuit.eval ![v,N,Z] common4) = ((8 : K)/(1 : K))*N^10*v^12*(-1+v^2*N)^1*(1+v^2*N)^1*(-1+v^4*N^2*Z)^1*(-1+2*Z)^1 := by
    simp only [common4,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (8 : K)/(1 : K) ≠ 0) (pow_ne_zero 10 (by simpa [sub_eq_add_neg] using h.f0))) (pow_ne_zero 12 (by simpa [sub_eq_add_neg] using h.f1))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f2))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f3))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f4))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f5)))
#print axioms common_ne4
theorem denominator_ne4_0 (v N Z : K) (h : LowerRegular v N Z) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator4_0) ≠ 0 := by
  have he : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator4_0) = ((1 : K)/(1 : K))*N^8*v^10*(-1+v^2*N)^1*(1+v^2*N)^1*(-1+v^4*N^2*Z)^1*(-1+2*Z)^1 := by
    simp only [denominator4_0,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K)/(1 : K) ≠ 0) (pow_ne_zero 8 (by simpa [sub_eq_add_neg] using h.f0))) (pow_ne_zero 10 (by simpa [sub_eq_add_neg] using h.f1))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f2))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f3))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f4))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f5)))
theorem common_product4_0 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator4_0)*(Recon.PolynomialCircuit.eval ![v,N,Z] multiplier4_0) = (Recon.PolynomialCircuit.eval ![v,N,Z] common4) := by
  have hh := clearing4_0_zero ![v,N,Z]
  apply sub_eq_zero.mp
  simpa only [clearing4_0,Recon.PolynomialCircuit.eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hh
#print axioms denominator_ne4_0
#print axioms common_product4_0
theorem denominator_ne4_1 (v N Z : K) (h : LowerRegular v N Z) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator4_1) ≠ 0 := by
  have he : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator4_1) = ((1 : K)/(1 : K))*N^10*v^12*(-1+v^2*N)^1*(1+v^2*N)^1*(-1+v^4*N^2*Z)^1*(-1+2*Z)^1 := by
    simp only [denominator4_1,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K)/(1 : K) ≠ 0) (pow_ne_zero 10 (by simpa [sub_eq_add_neg] using h.f0))) (pow_ne_zero 12 (by simpa [sub_eq_add_neg] using h.f1))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f2))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f3))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f4))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f5)))
theorem common_product4_1 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator4_1)*(Recon.PolynomialCircuit.eval ![v,N,Z] multiplier4_1) = (Recon.PolynomialCircuit.eval ![v,N,Z] common4) := by
  have hh := clearing4_1_zero ![v,N,Z]
  apply sub_eq_zero.mp
  simpa only [clearing4_1,Recon.PolynomialCircuit.eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hh
#print axioms denominator_ne4_1
#print axioms common_product4_1
theorem denominator_ne4_2 (v N Z : K) (h : LowerRegular v N Z) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator4_2) ≠ 0 := by
  have he : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator4_2) = ((8 : K)/(1 : K))*N^10*v^12*(-1+v^2*N)^1*(1+v^2*N)^1*(-1+v^4*N^2*Z)^1*(-1+2*Z)^1 := by
    simp only [denominator4_2,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (8 : K)/(1 : K) ≠ 0) (pow_ne_zero 10 (by simpa [sub_eq_add_neg] using h.f0))) (pow_ne_zero 12 (by simpa [sub_eq_add_neg] using h.f1))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f2))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f3))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f4))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f5)))
theorem common_product4_2 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator4_2)*(Recon.PolynomialCircuit.eval ![v,N,Z] multiplier4_2) = (Recon.PolynomialCircuit.eval ![v,N,Z] common4) := by
  have hh := clearing4_2_zero ![v,N,Z]
  apply sub_eq_zero.mp
  simpa only [clearing4_2,Recon.PolynomialCircuit.eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hh
#print axioms denominator_ne4_2
#print axioms common_product4_2
theorem fraction_sum_zero4 (v N Z : K) (h : LowerRegular v N Z) : (((0+(Recon.PolynomialCircuit.eval ![v,N,Z] numerator4_0)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator4_0))+(Recon.PolynomialCircuit.eval ![v,N,Z] numerator4_1)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator4_1))+(Recon.PolynomialCircuit.eval ![v,N,Z] numerator4_2)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator4_2)) = 0 := by
  have hc := common_ne4 v N Z h
  have hs0 := Holonomic.FirstFluxCommonDenominator.fraction (Recon.PolynomialCircuit.eval ![v,N,Z] numerator4_0) (Recon.PolynomialCircuit.eval ![v,N,Z] denominator4_0) (Recon.PolynomialCircuit.eval ![v,N,Z] multiplier4_0) (Recon.PolynomialCircuit.eval ![v,N,Z] common4) (denominator_ne4_0 v N Z h) hc (common_product4_0 v N Z)
  have hs1 := Holonomic.FirstFluxCommonDenominator.fraction (Recon.PolynomialCircuit.eval ![v,N,Z] numerator4_1) (Recon.PolynomialCircuit.eval ![v,N,Z] denominator4_1) (Recon.PolynomialCircuit.eval ![v,N,Z] multiplier4_1) (Recon.PolynomialCircuit.eval ![v,N,Z] common4) (denominator_ne4_1 v N Z h) hc (common_product4_1 v N Z)
  have hs2 := Holonomic.FirstFluxCommonDenominator.fraction (Recon.PolynomialCircuit.eval ![v,N,Z] numerator4_2) (Recon.PolynomialCircuit.eval ![v,N,Z] denominator4_2) (Recon.PolynomialCircuit.eval ![v,N,Z] multiplier4_2) (Recon.PolynomialCircuit.eval ![v,N,Z] common4) (denominator_ne4_2 v N Z h) hc (common_product4_2 v N Z)
  rw [hs0,hs1,hs2]
  calc
    _ = (Recon.PolynomialCircuit.eval ![v,N,Z] combined4)/(Recon.PolynomialCircuit.eval ![v,N,Z] common4) := by
      simp only [combined4,Recon.PolynomialCircuit.eval]
      ring
    _ = 0 := by rw [combined4_zero,zero_div]
#print axioms fraction_sum_zero4
theorem common_ne6 (v N Z : K) (h : LowerRegular v N Z) : (Recon.PolynomialCircuit.eval ![v,N,Z] common6) ≠ 0 := by
  have he : (Recon.PolynomialCircuit.eval ![v,N,Z] common6) = ((16 : K)/(1 : K))*N^10*v^14*(-1+v^2*N)^2*(1+v^2*N)^2*(-1+v^4*N^2*Z)^1*(-1+2*Z)^1*(v*N-1)^1*(v*N+1)^1 := by
    simp only [common6,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (16 : K)/(1 : K) ≠ 0) (pow_ne_zero 10 (by simpa [sub_eq_add_neg] using h.f0))) (pow_ne_zero 14 (by simpa [sub_eq_add_neg] using h.f1))) (pow_ne_zero 2 (by simpa [sub_eq_add_neg] using h.f2))) (pow_ne_zero 2 (by simpa [sub_eq_add_neg] using h.f3))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f4))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f5))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f11))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f12)))
#print axioms common_ne6
theorem denominator_ne6_0 (v N Z : K) (h : LowerRegular v N Z) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator6_0) ≠ 0 := by
  have he : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator6_0) = ((1 : K)/(1 : K))*N^8*v^12*(-1+v^2*N)^1*(1+v^2*N)^1*(-1+v^4*N^2*Z)^1 := by
    simp only [denominator6_0,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K)/(1 : K) ≠ 0) (pow_ne_zero 8 (by simpa [sub_eq_add_neg] using h.f0))) (pow_ne_zero 12 (by simpa [sub_eq_add_neg] using h.f1))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f2))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f3))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f4)))
theorem common_product6_0 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator6_0)*(Recon.PolynomialCircuit.eval ![v,N,Z] multiplier6_0) = (Recon.PolynomialCircuit.eval ![v,N,Z] common6) := by
  have hh := clearing6_0_zero ![v,N,Z]
  apply sub_eq_zero.mp
  simpa only [clearing6_0,Recon.PolynomialCircuit.eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hh
#print axioms denominator_ne6_0
#print axioms common_product6_0
theorem denominator_ne6_1 (v N Z : K) (h : LowerRegular v N Z) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator6_1) ≠ 0 := by
  have he : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator6_1) = ((1 : K)/(1 : K))*N^10*v^14*(-1+v^2*N)^1*(1+v^2*N)^1*(-1+v^4*N^2*Z)^1 := by
    simp only [denominator6_1,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K)/(1 : K) ≠ 0) (pow_ne_zero 10 (by simpa [sub_eq_add_neg] using h.f0))) (pow_ne_zero 14 (by simpa [sub_eq_add_neg] using h.f1))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f2))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f3))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f4)))
theorem common_product6_1 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator6_1)*(Recon.PolynomialCircuit.eval ![v,N,Z] multiplier6_1) = (Recon.PolynomialCircuit.eval ![v,N,Z] common6) := by
  have hh := clearing6_1_zero ![v,N,Z]
  apply sub_eq_zero.mp
  simpa only [clearing6_1,Recon.PolynomialCircuit.eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hh
#print axioms denominator_ne6_1
#print axioms common_product6_1
theorem denominator_ne6_2 (v N Z : K) (h : LowerRegular v N Z) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator6_2) ≠ 0 := by
  have he : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator6_2) = ((-1 : K)/(1 : K))*N^6*v^8*(-1+v^2*N)^2*(1+v^2*N)^2*(-1+v^4*N^2*Z)^1*(-1+2*Z)^1*(v*N-1)^1*(v*N+1)^1 := by
    simp only [denominator6_2,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K)/(1 : K) ≠ 0) (pow_ne_zero 6 (by simpa [sub_eq_add_neg] using h.f0))) (pow_ne_zero 8 (by simpa [sub_eq_add_neg] using h.f1))) (pow_ne_zero 2 (by simpa [sub_eq_add_neg] using h.f2))) (pow_ne_zero 2 (by simpa [sub_eq_add_neg] using h.f3))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f4))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f5))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f11))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f12)))
theorem common_product6_2 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator6_2)*(Recon.PolynomialCircuit.eval ![v,N,Z] multiplier6_2) = (Recon.PolynomialCircuit.eval ![v,N,Z] common6) := by
  have hh := clearing6_2_zero ![v,N,Z]
  apply sub_eq_zero.mp
  simpa only [clearing6_2,Recon.PolynomialCircuit.eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hh
#print axioms denominator_ne6_2
#print axioms common_product6_2
theorem denominator_ne6_3 (v N Z : K) (h : LowerRegular v N Z) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator6_3) ≠ 0 := by
  have he : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator6_3) = ((-1 : K)/(1 : K))*N^8*v^10*(-1+v^2*N)^2*(1+v^2*N)^2*(-1+v^4*N^2*Z)^1*(-1+2*Z)^1*(v*N-1)^1*(v*N+1)^1 := by
    simp only [denominator6_3,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K)/(1 : K) ≠ 0) (pow_ne_zero 8 (by simpa [sub_eq_add_neg] using h.f0))) (pow_ne_zero 10 (by simpa [sub_eq_add_neg] using h.f1))) (pow_ne_zero 2 (by simpa [sub_eq_add_neg] using h.f2))) (pow_ne_zero 2 (by simpa [sub_eq_add_neg] using h.f3))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f4))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f5))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f11))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f12)))
theorem common_product6_3 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator6_3)*(Recon.PolynomialCircuit.eval ![v,N,Z] multiplier6_3) = (Recon.PolynomialCircuit.eval ![v,N,Z] common6) := by
  have hh := clearing6_3_zero ![v,N,Z]
  apply sub_eq_zero.mp
  simpa only [clearing6_3,Recon.PolynomialCircuit.eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hh
#print axioms denominator_ne6_3
#print axioms common_product6_3
theorem denominator_ne6_4 (v N Z : K) (h : LowerRegular v N Z) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator6_4) ≠ 0 := by
  have he : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator6_4) = ((1 : K)/(1 : K))*N^10*v^12*(-1+v^2*N)^2*(1+v^2*N)^2*(-1+v^4*N^2*Z)^1*(-1+2*Z)^1*(v*N-1)^1*(v*N+1)^1 := by
    simp only [denominator6_4,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K)/(1 : K) ≠ 0) (pow_ne_zero 10 (by simpa [sub_eq_add_neg] using h.f0))) (pow_ne_zero 12 (by simpa [sub_eq_add_neg] using h.f1))) (pow_ne_zero 2 (by simpa [sub_eq_add_neg] using h.f2))) (pow_ne_zero 2 (by simpa [sub_eq_add_neg] using h.f3))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f4))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f5))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f11))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f12)))
theorem common_product6_4 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator6_4)*(Recon.PolynomialCircuit.eval ![v,N,Z] multiplier6_4) = (Recon.PolynomialCircuit.eval ![v,N,Z] common6) := by
  have hh := clearing6_4_zero ![v,N,Z]
  apply sub_eq_zero.mp
  simpa only [clearing6_4,Recon.PolynomialCircuit.eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hh
#print axioms denominator_ne6_4
#print axioms common_product6_4
theorem denominator_ne6_5 (v N Z : K) (h : LowerRegular v N Z) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator6_5) ≠ 0 := by
  have he : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator6_5) = ((16 : K)/(1 : K))*N^10*v^14*(-1+v^2*N)^1*(1+v^2*N)^1*(-1+v^4*N^2*Z)^1*(-1+2*Z)^1 := by
    simp only [denominator6_5,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (16 : K)/(1 : K) ≠ 0) (pow_ne_zero 10 (by simpa [sub_eq_add_neg] using h.f0))) (pow_ne_zero 14 (by simpa [sub_eq_add_neg] using h.f1))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f2))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f3))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f4))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f5)))
theorem common_product6_5 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator6_5)*(Recon.PolynomialCircuit.eval ![v,N,Z] multiplier6_5) = (Recon.PolynomialCircuit.eval ![v,N,Z] common6) := by
  have hh := clearing6_5_zero ![v,N,Z]
  apply sub_eq_zero.mp
  simpa only [clearing6_5,Recon.PolynomialCircuit.eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hh
#print axioms denominator_ne6_5
#print axioms common_product6_5
theorem fraction_sum_zero6 (v N Z : K) (h : LowerRegular v N Z) : ((((((0+(Recon.PolynomialCircuit.eval ![v,N,Z] numerator6_0)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator6_0))+(Recon.PolynomialCircuit.eval ![v,N,Z] numerator6_1)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator6_1))+(Recon.PolynomialCircuit.eval ![v,N,Z] numerator6_2)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator6_2))+(Recon.PolynomialCircuit.eval ![v,N,Z] numerator6_3)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator6_3))+(Recon.PolynomialCircuit.eval ![v,N,Z] numerator6_4)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator6_4))+(Recon.PolynomialCircuit.eval ![v,N,Z] numerator6_5)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator6_5)) = 0 := by
  have hc := common_ne6 v N Z h
  have hs0 := Holonomic.FirstFluxCommonDenominator.fraction (Recon.PolynomialCircuit.eval ![v,N,Z] numerator6_0) (Recon.PolynomialCircuit.eval ![v,N,Z] denominator6_0) (Recon.PolynomialCircuit.eval ![v,N,Z] multiplier6_0) (Recon.PolynomialCircuit.eval ![v,N,Z] common6) (denominator_ne6_0 v N Z h) hc (common_product6_0 v N Z)
  have hs1 := Holonomic.FirstFluxCommonDenominator.fraction (Recon.PolynomialCircuit.eval ![v,N,Z] numerator6_1) (Recon.PolynomialCircuit.eval ![v,N,Z] denominator6_1) (Recon.PolynomialCircuit.eval ![v,N,Z] multiplier6_1) (Recon.PolynomialCircuit.eval ![v,N,Z] common6) (denominator_ne6_1 v N Z h) hc (common_product6_1 v N Z)
  have hs2 := Holonomic.FirstFluxCommonDenominator.fraction (Recon.PolynomialCircuit.eval ![v,N,Z] numerator6_2) (Recon.PolynomialCircuit.eval ![v,N,Z] denominator6_2) (Recon.PolynomialCircuit.eval ![v,N,Z] multiplier6_2) (Recon.PolynomialCircuit.eval ![v,N,Z] common6) (denominator_ne6_2 v N Z h) hc (common_product6_2 v N Z)
  have hs3 := Holonomic.FirstFluxCommonDenominator.fraction (Recon.PolynomialCircuit.eval ![v,N,Z] numerator6_3) (Recon.PolynomialCircuit.eval ![v,N,Z] denominator6_3) (Recon.PolynomialCircuit.eval ![v,N,Z] multiplier6_3) (Recon.PolynomialCircuit.eval ![v,N,Z] common6) (denominator_ne6_3 v N Z h) hc (common_product6_3 v N Z)
  have hs4 := Holonomic.FirstFluxCommonDenominator.fraction (Recon.PolynomialCircuit.eval ![v,N,Z] numerator6_4) (Recon.PolynomialCircuit.eval ![v,N,Z] denominator6_4) (Recon.PolynomialCircuit.eval ![v,N,Z] multiplier6_4) (Recon.PolynomialCircuit.eval ![v,N,Z] common6) (denominator_ne6_4 v N Z h) hc (common_product6_4 v N Z)
  have hs5 := Holonomic.FirstFluxCommonDenominator.fraction (Recon.PolynomialCircuit.eval ![v,N,Z] numerator6_5) (Recon.PolynomialCircuit.eval ![v,N,Z] denominator6_5) (Recon.PolynomialCircuit.eval ![v,N,Z] multiplier6_5) (Recon.PolynomialCircuit.eval ![v,N,Z] common6) (denominator_ne6_5 v N Z h) hc (common_product6_5 v N Z)
  rw [hs0,hs1,hs2,hs3,hs4,hs5]
  calc
    _ = (Recon.PolynomialCircuit.eval ![v,N,Z] combined6)/(Recon.PolynomialCircuit.eval ![v,N,Z] common6) := by
      simp only [combined6,Recon.PolynomialCircuit.eval]
      ring
    _ = 0 := by rw [combined6_zero,zero_div]
#print axioms fraction_sum_zero6
theorem common_ne8 (v N Z : K) (h : LowerRegular v N Z) : (Recon.PolynomialCircuit.eval ![v,N,Z] common8) ≠ 0 := by
  have he : (Recon.PolynomialCircuit.eval ![v,N,Z] common8) = ((1 : K)/(1 : K))*N^10*v^12*(-1+v^2*N)^1*(1+v^2*N)^1*(-1+v^4*N^2*Z)^1*(-1+2*Z)^1*(-1+v^3*N^2)^1*(1+v^3*N^2)^1 := by
    simp only [common8,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K)/(1 : K) ≠ 0) (pow_ne_zero 10 (by simpa [sub_eq_add_neg] using h.f0))) (pow_ne_zero 12 (by simpa [sub_eq_add_neg] using h.f1))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f2))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f3))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f4))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f5))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f6))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f7)))
#print axioms common_ne8
theorem denominator_ne8_0 (v N Z : K) (h : LowerRegular v N Z) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator8_0) ≠ 0 := by
  have he : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator8_0) = ((1 : K)/(1 : K))*N^6*v^6*(-1+v^2*N)^1*(1+v^2*N)^1*(-1+v^4*N^2*Z)^1*(-1+2*Z)^1 := by
    simp only [denominator8_0,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K)/(1 : K) ≠ 0) (pow_ne_zero 6 (by simpa [sub_eq_add_neg] using h.f0))) (pow_ne_zero 6 (by simpa [sub_eq_add_neg] using h.f1))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f2))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f3))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f4))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f5)))
theorem common_product8_0 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator8_0)*(Recon.PolynomialCircuit.eval ![v,N,Z] multiplier8_0) = (Recon.PolynomialCircuit.eval ![v,N,Z] common8) := by
  have hh := clearing8_0_zero ![v,N,Z]
  apply sub_eq_zero.mp
  simpa only [clearing8_0,Recon.PolynomialCircuit.eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hh
#print axioms denominator_ne8_0
#print axioms common_product8_0
theorem denominator_ne8_1 (v N Z : K) (h : LowerRegular v N Z) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator8_1) ≠ 0 := by
  have he : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator8_1) = ((1 : K)/(1 : K))*N^8*v^8*(-1+v^2*N)^1*(1+v^2*N)^1*(-1+v^4*N^2*Z)^1*(-1+2*Z)^1 := by
    simp only [denominator8_1,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K)/(1 : K) ≠ 0) (pow_ne_zero 8 (by simpa [sub_eq_add_neg] using h.f0))) (pow_ne_zero 8 (by simpa [sub_eq_add_neg] using h.f1))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f2))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f3))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f4))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f5)))
theorem common_product8_1 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator8_1)*(Recon.PolynomialCircuit.eval ![v,N,Z] multiplier8_1) = (Recon.PolynomialCircuit.eval ![v,N,Z] common8) := by
  have hh := clearing8_1_zero ![v,N,Z]
  apply sub_eq_zero.mp
  simpa only [clearing8_1,Recon.PolynomialCircuit.eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hh
#print axioms denominator_ne8_1
#print axioms common_product8_1
theorem denominator_ne8_2 (v N Z : K) (h : LowerRegular v N Z) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator8_2) ≠ 0 := by
  have he : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator8_2) = ((1 : K)/(1 : K))*N^8*v^10*(-1+v^2*N)^1*(1+v^2*N)^1*(-1+v^4*N^2*Z)^1*(-1+2*Z)^1*(-1+v^3*N^2)^1*(1+v^3*N^2)^1 := by
    simp only [denominator8_2,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K)/(1 : K) ≠ 0) (pow_ne_zero 8 (by simpa [sub_eq_add_neg] using h.f0))) (pow_ne_zero 10 (by simpa [sub_eq_add_neg] using h.f1))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f2))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f3))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f4))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f5))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f6))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f7)))
theorem common_product8_2 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator8_2)*(Recon.PolynomialCircuit.eval ![v,N,Z] multiplier8_2) = (Recon.PolynomialCircuit.eval ![v,N,Z] common8) := by
  have hh := clearing8_2_zero ![v,N,Z]
  apply sub_eq_zero.mp
  simpa only [clearing8_2,Recon.PolynomialCircuit.eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hh
#print axioms denominator_ne8_2
#print axioms common_product8_2
theorem denominator_ne8_3 (v N Z : K) (h : LowerRegular v N Z) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator8_3) ≠ 0 := by
  have he : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator8_3) = ((1 : K)/(1 : K))*N^10*v^12*(-1+v^2*N)^1*(1+v^2*N)^1*(-1+v^4*N^2*Z)^1*(-1+2*Z)^1*(-1+v^3*N^2)^1*(1+v^3*N^2)^1 := by
    simp only [denominator8_3,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K)/(1 : K) ≠ 0) (pow_ne_zero 10 (by simpa [sub_eq_add_neg] using h.f0))) (pow_ne_zero 12 (by simpa [sub_eq_add_neg] using h.f1))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f2))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f3))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f4))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f5))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f6))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f7)))
theorem common_product8_3 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator8_3)*(Recon.PolynomialCircuit.eval ![v,N,Z] multiplier8_3) = (Recon.PolynomialCircuit.eval ![v,N,Z] common8) := by
  have hh := clearing8_3_zero ![v,N,Z]
  apply sub_eq_zero.mp
  simpa only [clearing8_3,Recon.PolynomialCircuit.eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hh
#print axioms denominator_ne8_3
#print axioms common_product8_3
theorem fraction_sum_zero8 (v N Z : K) (h : LowerRegular v N Z) : ((((0+(Recon.PolynomialCircuit.eval ![v,N,Z] numerator8_0)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator8_0))+(Recon.PolynomialCircuit.eval ![v,N,Z] numerator8_1)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator8_1))+(Recon.PolynomialCircuit.eval ![v,N,Z] numerator8_2)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator8_2))+(Recon.PolynomialCircuit.eval ![v,N,Z] numerator8_3)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator8_3)) = 0 := by
  have hc := common_ne8 v N Z h
  have hs0 := Holonomic.FirstFluxCommonDenominator.fraction (Recon.PolynomialCircuit.eval ![v,N,Z] numerator8_0) (Recon.PolynomialCircuit.eval ![v,N,Z] denominator8_0) (Recon.PolynomialCircuit.eval ![v,N,Z] multiplier8_0) (Recon.PolynomialCircuit.eval ![v,N,Z] common8) (denominator_ne8_0 v N Z h) hc (common_product8_0 v N Z)
  have hs1 := Holonomic.FirstFluxCommonDenominator.fraction (Recon.PolynomialCircuit.eval ![v,N,Z] numerator8_1) (Recon.PolynomialCircuit.eval ![v,N,Z] denominator8_1) (Recon.PolynomialCircuit.eval ![v,N,Z] multiplier8_1) (Recon.PolynomialCircuit.eval ![v,N,Z] common8) (denominator_ne8_1 v N Z h) hc (common_product8_1 v N Z)
  have hs2 := Holonomic.FirstFluxCommonDenominator.fraction (Recon.PolynomialCircuit.eval ![v,N,Z] numerator8_2) (Recon.PolynomialCircuit.eval ![v,N,Z] denominator8_2) (Recon.PolynomialCircuit.eval ![v,N,Z] multiplier8_2) (Recon.PolynomialCircuit.eval ![v,N,Z] common8) (denominator_ne8_2 v N Z h) hc (common_product8_2 v N Z)
  have hs3 := Holonomic.FirstFluxCommonDenominator.fraction (Recon.PolynomialCircuit.eval ![v,N,Z] numerator8_3) (Recon.PolynomialCircuit.eval ![v,N,Z] denominator8_3) (Recon.PolynomialCircuit.eval ![v,N,Z] multiplier8_3) (Recon.PolynomialCircuit.eval ![v,N,Z] common8) (denominator_ne8_3 v N Z h) hc (common_product8_3 v N Z)
  rw [hs0,hs1,hs2,hs3]
  calc
    _ = (Recon.PolynomialCircuit.eval ![v,N,Z] combined8)/(Recon.PolynomialCircuit.eval ![v,N,Z] common8) := by
      simp only [combined8,Recon.PolynomialCircuit.eval]
      ring
    _ = 0 := by rw [combined8_zero,zero_div]
#print axioms fraction_sum_zero8
theorem common_ne10 (v N Z : K) (h : LowerRegular v N Z) : (Recon.PolynomialCircuit.eval ![v,N,Z] common10) ≠ 0 := by
  have he : (Recon.PolynomialCircuit.eval ![v,N,Z] common10) = ((1 : K)/(1 : K))*N^10*v^12*(-1+v^2*N)^2*(1+v^2*N)^2*(-1+v^4*N^2*Z)^1*(-1+2*Z)^1*(-1+v^3*N^2)^1*(1+v^3*N^2)^1*(v*N-1)^1*(v*N+1)^1 := by
    simp only [common10,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K)/(1 : K) ≠ 0) (pow_ne_zero 10 (by simpa [sub_eq_add_neg] using h.f0))) (pow_ne_zero 12 (by simpa [sub_eq_add_neg] using h.f1))) (pow_ne_zero 2 (by simpa [sub_eq_add_neg] using h.f2))) (pow_ne_zero 2 (by simpa [sub_eq_add_neg] using h.f3))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f4))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f5))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f6))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f7))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f11))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f12)))
#print axioms common_ne10
theorem denominator_ne10_0 (v N Z : K) (h : LowerRegular v N Z) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator10_0) ≠ 0 := by
  have he : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator10_0) = ((1 : K)/(1 : K))*N^4*v^4*(-1+v^2*N)^2*(1+v^2*N)^2*(-1+v^4*N^2*Z)^1*(-1+2*Z)^1*(-1+v^3*N^2)^1*(1+v^3*N^2)^1*(v*N-1)^1*(v*N+1)^1 := by
    simp only [denominator10_0,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K)/(1 : K) ≠ 0) (pow_ne_zero 4 (by simpa [sub_eq_add_neg] using h.f0))) (pow_ne_zero 4 (by simpa [sub_eq_add_neg] using h.f1))) (pow_ne_zero 2 (by simpa [sub_eq_add_neg] using h.f2))) (pow_ne_zero 2 (by simpa [sub_eq_add_neg] using h.f3))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f4))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f5))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f6))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f7))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f11))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f12)))
theorem common_product10_0 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator10_0)*(Recon.PolynomialCircuit.eval ![v,N,Z] multiplier10_0) = (Recon.PolynomialCircuit.eval ![v,N,Z] common10) := by
  have hh := clearing10_0_zero ![v,N,Z]
  apply sub_eq_zero.mp
  simpa only [clearing10_0,Recon.PolynomialCircuit.eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hh
#print axioms denominator_ne10_0
#print axioms common_product10_0
theorem denominator_ne10_1 (v N Z : K) (h : LowerRegular v N Z) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator10_1) ≠ 0 := by
  have he : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator10_1) = ((1 : K)/(1 : K))*N^6*v^6*(-1+v^2*N)^2*(1+v^2*N)^2*(-1+v^4*N^2*Z)^1*(-1+2*Z)^1*(-1+v^3*N^2)^1*(1+v^3*N^2)^1*(v*N-1)^1*(v*N+1)^1 := by
    simp only [denominator10_1,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K)/(1 : K) ≠ 0) (pow_ne_zero 6 (by simpa [sub_eq_add_neg] using h.f0))) (pow_ne_zero 6 (by simpa [sub_eq_add_neg] using h.f1))) (pow_ne_zero 2 (by simpa [sub_eq_add_neg] using h.f2))) (pow_ne_zero 2 (by simpa [sub_eq_add_neg] using h.f3))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f4))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f5))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f6))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f7))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f11))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f12)))
theorem common_product10_1 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator10_1)*(Recon.PolynomialCircuit.eval ![v,N,Z] multiplier10_1) = (Recon.PolynomialCircuit.eval ![v,N,Z] common10) := by
  have hh := clearing10_1_zero ![v,N,Z]
  apply sub_eq_zero.mp
  simpa only [clearing10_1,Recon.PolynomialCircuit.eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hh
#print axioms denominator_ne10_1
#print axioms common_product10_1
theorem denominator_ne10_2 (v N Z : K) (h : LowerRegular v N Z) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator10_2) ≠ 0 := by
  have he : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator10_2) = ((1 : K)/(1 : K))*N^8*v^8*(-1+v^2*N)^2*(1+v^2*N)^2*(-1+v^4*N^2*Z)^1*(-1+2*Z)^1*(-1+v^3*N^2)^1*(1+v^3*N^2)^1*(v*N-1)^1*(v*N+1)^1 := by
    simp only [denominator10_2,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K)/(1 : K) ≠ 0) (pow_ne_zero 8 (by simpa [sub_eq_add_neg] using h.f0))) (pow_ne_zero 8 (by simpa [sub_eq_add_neg] using h.f1))) (pow_ne_zero 2 (by simpa [sub_eq_add_neg] using h.f2))) (pow_ne_zero 2 (by simpa [sub_eq_add_neg] using h.f3))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f4))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f5))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f6))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f7))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f11))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f12)))
theorem common_product10_2 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator10_2)*(Recon.PolynomialCircuit.eval ![v,N,Z] multiplier10_2) = (Recon.PolynomialCircuit.eval ![v,N,Z] common10) := by
  have hh := clearing10_2_zero ![v,N,Z]
  apply sub_eq_zero.mp
  simpa only [clearing10_2,Recon.PolynomialCircuit.eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hh
#print axioms denominator_ne10_2
#print axioms common_product10_2
theorem denominator_ne10_3 (v N Z : K) (h : LowerRegular v N Z) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator10_3) ≠ 0 := by
  have he : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator10_3) = ((-1 : K)/(1 : K))*N^6*v^8*(-1+v^2*N)^2*(1+v^2*N)^2*(-1+v^4*N^2*Z)^1*(-1+2*Z)^1*(-1+v^3*N^2)^1*(1+v^3*N^2)^1*(v*N-1)^1*(v*N+1)^1 := by
    simp only [denominator10_3,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K)/(1 : K) ≠ 0) (pow_ne_zero 6 (by simpa [sub_eq_add_neg] using h.f0))) (pow_ne_zero 8 (by simpa [sub_eq_add_neg] using h.f1))) (pow_ne_zero 2 (by simpa [sub_eq_add_neg] using h.f2))) (pow_ne_zero 2 (by simpa [sub_eq_add_neg] using h.f3))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f4))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f5))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f6))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f7))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f11))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f12)))
theorem common_product10_3 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator10_3)*(Recon.PolynomialCircuit.eval ![v,N,Z] multiplier10_3) = (Recon.PolynomialCircuit.eval ![v,N,Z] common10) := by
  have hh := clearing10_3_zero ![v,N,Z]
  apply sub_eq_zero.mp
  simpa only [clearing10_3,Recon.PolynomialCircuit.eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hh
#print axioms denominator_ne10_3
#print axioms common_product10_3
theorem denominator_ne10_4 (v N Z : K) (h : LowerRegular v N Z) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator10_4) ≠ 0 := by
  have he : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator10_4) = ((-1 : K)/(1 : K))*N^8*v^10*(-1+v^2*N)^2*(1+v^2*N)^2*(-1+v^4*N^2*Z)^1*(-1+2*Z)^1*(-1+v^3*N^2)^1*(1+v^3*N^2)^1*(v*N-1)^1*(v*N+1)^1 := by
    simp only [denominator10_4,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K)/(1 : K) ≠ 0) (pow_ne_zero 8 (by simpa [sub_eq_add_neg] using h.f0))) (pow_ne_zero 10 (by simpa [sub_eq_add_neg] using h.f1))) (pow_ne_zero 2 (by simpa [sub_eq_add_neg] using h.f2))) (pow_ne_zero 2 (by simpa [sub_eq_add_neg] using h.f3))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f4))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f5))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f6))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f7))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f11))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f12)))
theorem common_product10_4 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator10_4)*(Recon.PolynomialCircuit.eval ![v,N,Z] multiplier10_4) = (Recon.PolynomialCircuit.eval ![v,N,Z] common10) := by
  have hh := clearing10_4_zero ![v,N,Z]
  apply sub_eq_zero.mp
  simpa only [clearing10_4,Recon.PolynomialCircuit.eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hh
#print axioms denominator_ne10_4
#print axioms common_product10_4
theorem denominator_ne10_5 (v N Z : K) (h : LowerRegular v N Z) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator10_5) ≠ 0 := by
  have he : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator10_5) = ((1 : K)/(1 : K))*N^10*v^12*(-1+v^2*N)^2*(1+v^2*N)^2*(-1+v^4*N^2*Z)^1*(-1+2*Z)^1*(-1+v^3*N^2)^1*(1+v^3*N^2)^1*(v*N-1)^1*(v*N+1)^1 := by
    simp only [denominator10_5,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K)/(1 : K) ≠ 0) (pow_ne_zero 10 (by simpa [sub_eq_add_neg] using h.f0))) (pow_ne_zero 12 (by simpa [sub_eq_add_neg] using h.f1))) (pow_ne_zero 2 (by simpa [sub_eq_add_neg] using h.f2))) (pow_ne_zero 2 (by simpa [sub_eq_add_neg] using h.f3))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f4))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f5))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f6))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f7))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f11))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f12)))
theorem common_product10_5 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator10_5)*(Recon.PolynomialCircuit.eval ![v,N,Z] multiplier10_5) = (Recon.PolynomialCircuit.eval ![v,N,Z] common10) := by
  have hh := clearing10_5_zero ![v,N,Z]
  apply sub_eq_zero.mp
  simpa only [clearing10_5,Recon.PolynomialCircuit.eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hh
#print axioms denominator_ne10_5
#print axioms common_product10_5
theorem fraction_sum_zero10 (v N Z : K) (h : LowerRegular v N Z) : ((((((0+(Recon.PolynomialCircuit.eval ![v,N,Z] numerator10_0)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator10_0))+(Recon.PolynomialCircuit.eval ![v,N,Z] numerator10_1)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator10_1))+(Recon.PolynomialCircuit.eval ![v,N,Z] numerator10_2)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator10_2))+(Recon.PolynomialCircuit.eval ![v,N,Z] numerator10_3)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator10_3))+(Recon.PolynomialCircuit.eval ![v,N,Z] numerator10_4)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator10_4))+(Recon.PolynomialCircuit.eval ![v,N,Z] numerator10_5)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator10_5)) = 0 := by
  have hc := common_ne10 v N Z h
  have hs0 := Holonomic.FirstFluxCommonDenominator.fraction (Recon.PolynomialCircuit.eval ![v,N,Z] numerator10_0) (Recon.PolynomialCircuit.eval ![v,N,Z] denominator10_0) (Recon.PolynomialCircuit.eval ![v,N,Z] multiplier10_0) (Recon.PolynomialCircuit.eval ![v,N,Z] common10) (denominator_ne10_0 v N Z h) hc (common_product10_0 v N Z)
  have hs1 := Holonomic.FirstFluxCommonDenominator.fraction (Recon.PolynomialCircuit.eval ![v,N,Z] numerator10_1) (Recon.PolynomialCircuit.eval ![v,N,Z] denominator10_1) (Recon.PolynomialCircuit.eval ![v,N,Z] multiplier10_1) (Recon.PolynomialCircuit.eval ![v,N,Z] common10) (denominator_ne10_1 v N Z h) hc (common_product10_1 v N Z)
  have hs2 := Holonomic.FirstFluxCommonDenominator.fraction (Recon.PolynomialCircuit.eval ![v,N,Z] numerator10_2) (Recon.PolynomialCircuit.eval ![v,N,Z] denominator10_2) (Recon.PolynomialCircuit.eval ![v,N,Z] multiplier10_2) (Recon.PolynomialCircuit.eval ![v,N,Z] common10) (denominator_ne10_2 v N Z h) hc (common_product10_2 v N Z)
  have hs3 := Holonomic.FirstFluxCommonDenominator.fraction (Recon.PolynomialCircuit.eval ![v,N,Z] numerator10_3) (Recon.PolynomialCircuit.eval ![v,N,Z] denominator10_3) (Recon.PolynomialCircuit.eval ![v,N,Z] multiplier10_3) (Recon.PolynomialCircuit.eval ![v,N,Z] common10) (denominator_ne10_3 v N Z h) hc (common_product10_3 v N Z)
  have hs4 := Holonomic.FirstFluxCommonDenominator.fraction (Recon.PolynomialCircuit.eval ![v,N,Z] numerator10_4) (Recon.PolynomialCircuit.eval ![v,N,Z] denominator10_4) (Recon.PolynomialCircuit.eval ![v,N,Z] multiplier10_4) (Recon.PolynomialCircuit.eval ![v,N,Z] common10) (denominator_ne10_4 v N Z h) hc (common_product10_4 v N Z)
  have hs5 := Holonomic.FirstFluxCommonDenominator.fraction (Recon.PolynomialCircuit.eval ![v,N,Z] numerator10_5) (Recon.PolynomialCircuit.eval ![v,N,Z] denominator10_5) (Recon.PolynomialCircuit.eval ![v,N,Z] multiplier10_5) (Recon.PolynomialCircuit.eval ![v,N,Z] common10) (denominator_ne10_5 v N Z h) hc (common_product10_5 v N Z)
  rw [hs0,hs1,hs2,hs3,hs4,hs5]
  calc
    _ = (Recon.PolynomialCircuit.eval ![v,N,Z] combined10)/(Recon.PolynomialCircuit.eval ![v,N,Z] common10) := by
      simp only [combined10,Recon.PolynomialCircuit.eval]
      ring
    _ = 0 := by rw [combined10_zero,zero_div]
#print axioms fraction_sum_zero10
theorem common_ne14 (v N Z : K) (h : LowerRegular v N Z) : (Recon.PolynomialCircuit.eval ![v,N,Z] common14) ≠ 0 := by
  have he : (Recon.PolynomialCircuit.eval ![v,N,Z] common14) = ((1 : K)/(1 : K))*N^8*v^10*(-1+v^2*N)^1*(1+v^2*N)^1*(-1+v^4*N^2*Z)^1*(-1+v^3*N^2)^1*(1+v^3*N^2)^1 := by
    simp only [common14,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K)/(1 : K) ≠ 0) (pow_ne_zero 8 (by simpa [sub_eq_add_neg] using h.f0))) (pow_ne_zero 10 (by simpa [sub_eq_add_neg] using h.f1))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f2))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f3))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f4))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f6))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f7)))
#print axioms common_ne14
theorem denominator_ne14_0 (v N Z : K) (h : LowerRegular v N Z) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator14_0) ≠ 0 := by
  have he : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator14_0) = ((1 : K)/(1 : K))*N^6*v^8*(-1+v^2*N)^1*(1+v^2*N)^1*(-1+v^4*N^2*Z)^1*(-1+v^3*N^2)^1*(1+v^3*N^2)^1 := by
    simp only [denominator14_0,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K)/(1 : K) ≠ 0) (pow_ne_zero 6 (by simpa [sub_eq_add_neg] using h.f0))) (pow_ne_zero 8 (by simpa [sub_eq_add_neg] using h.f1))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f2))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f3))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f4))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f6))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f7)))
theorem common_product14_0 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator14_0)*(Recon.PolynomialCircuit.eval ![v,N,Z] multiplier14_0) = (Recon.PolynomialCircuit.eval ![v,N,Z] common14) := by
  have hh := clearing14_0_zero ![v,N,Z]
  apply sub_eq_zero.mp
  simpa only [clearing14_0,Recon.PolynomialCircuit.eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hh
#print axioms denominator_ne14_0
#print axioms common_product14_0
theorem denominator_ne14_1 (v N Z : K) (h : LowerRegular v N Z) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator14_1) ≠ 0 := by
  have he : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator14_1) = ((1 : K)/(1 : K))*N^8*v^10*(-1+v^2*N)^1*(1+v^2*N)^1*(-1+v^4*N^2*Z)^1*(-1+v^3*N^2)^1*(1+v^3*N^2)^1 := by
    simp only [denominator14_1,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K)/(1 : K) ≠ 0) (pow_ne_zero 8 (by simpa [sub_eq_add_neg] using h.f0))) (pow_ne_zero 10 (by simpa [sub_eq_add_neg] using h.f1))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f2))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f3))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f4))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f6))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f7)))
theorem common_product14_1 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator14_1)*(Recon.PolynomialCircuit.eval ![v,N,Z] multiplier14_1) = (Recon.PolynomialCircuit.eval ![v,N,Z] common14) := by
  have hh := clearing14_1_zero ![v,N,Z]
  apply sub_eq_zero.mp
  simpa only [clearing14_1,Recon.PolynomialCircuit.eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hh
#print axioms denominator_ne14_1
#print axioms common_product14_1
theorem denominator_ne14_2 (v N Z : K) (h : LowerRegular v N Z) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator14_2) ≠ 0 := by
  have he : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator14_2) = ((1 : K)/(1 : K))*N^8*v^10*(-1+v^2*N)^1*(1+v^2*N)^1*(-1+v^4*N^2*Z)^1*(-1+v^3*N^2)^1*(1+v^3*N^2)^1 := by
    simp only [denominator14_2,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K)/(1 : K) ≠ 0) (pow_ne_zero 8 (by simpa [sub_eq_add_neg] using h.f0))) (pow_ne_zero 10 (by simpa [sub_eq_add_neg] using h.f1))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f2))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f3))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f4))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f6))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f7)))
theorem common_product14_2 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator14_2)*(Recon.PolynomialCircuit.eval ![v,N,Z] multiplier14_2) = (Recon.PolynomialCircuit.eval ![v,N,Z] common14) := by
  have hh := clearing14_2_zero ![v,N,Z]
  apply sub_eq_zero.mp
  simpa only [clearing14_2,Recon.PolynomialCircuit.eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hh
#print axioms denominator_ne14_2
#print axioms common_product14_2
theorem fraction_sum_zero14 (v N Z : K) (h : LowerRegular v N Z) : (((0+(Recon.PolynomialCircuit.eval ![v,N,Z] numerator14_0)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator14_0))+(Recon.PolynomialCircuit.eval ![v,N,Z] numerator14_1)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator14_1))+(Recon.PolynomialCircuit.eval ![v,N,Z] numerator14_2)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator14_2)) = 0 := by
  have hc := common_ne14 v N Z h
  have hs0 := Holonomic.FirstFluxCommonDenominator.fraction (Recon.PolynomialCircuit.eval ![v,N,Z] numerator14_0) (Recon.PolynomialCircuit.eval ![v,N,Z] denominator14_0) (Recon.PolynomialCircuit.eval ![v,N,Z] multiplier14_0) (Recon.PolynomialCircuit.eval ![v,N,Z] common14) (denominator_ne14_0 v N Z h) hc (common_product14_0 v N Z)
  have hs1 := Holonomic.FirstFluxCommonDenominator.fraction (Recon.PolynomialCircuit.eval ![v,N,Z] numerator14_1) (Recon.PolynomialCircuit.eval ![v,N,Z] denominator14_1) (Recon.PolynomialCircuit.eval ![v,N,Z] multiplier14_1) (Recon.PolynomialCircuit.eval ![v,N,Z] common14) (denominator_ne14_1 v N Z h) hc (common_product14_1 v N Z)
  have hs2 := Holonomic.FirstFluxCommonDenominator.fraction (Recon.PolynomialCircuit.eval ![v,N,Z] numerator14_2) (Recon.PolynomialCircuit.eval ![v,N,Z] denominator14_2) (Recon.PolynomialCircuit.eval ![v,N,Z] multiplier14_2) (Recon.PolynomialCircuit.eval ![v,N,Z] common14) (denominator_ne14_2 v N Z h) hc (common_product14_2 v N Z)
  rw [hs0,hs1,hs2]
  calc
    _ = (Recon.PolynomialCircuit.eval ![v,N,Z] combined14)/(Recon.PolynomialCircuit.eval ![v,N,Z] common14) := by
      simp only [combined14,Recon.PolynomialCircuit.eval]
      ring
    _ = 0 := by rw [combined14_zero,zero_div]
#print axioms fraction_sum_zero14
theorem common_ne18 (v N Z : K) (h : LowerRegular v N Z) : (Recon.PolynomialCircuit.eval ![v,N,Z] common18) ≠ 0 := by
  have he : (Recon.PolynomialCircuit.eval ![v,N,Z] common18) = ((16 : K)/(1 : K))*N^10*v^14*(-1+v^2*N)^2*(1+v^2*N)^2*(-1+v^4*N^2*Z)^1*(-1+2*Z)^1*(v*N-1)^1*(v*N+1)^1 := by
    simp only [common18,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (16 : K)/(1 : K) ≠ 0) (pow_ne_zero 10 (by simpa [sub_eq_add_neg] using h.f0))) (pow_ne_zero 14 (by simpa [sub_eq_add_neg] using h.f1))) (pow_ne_zero 2 (by simpa [sub_eq_add_neg] using h.f2))) (pow_ne_zero 2 (by simpa [sub_eq_add_neg] using h.f3))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f4))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f5))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f11))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f12)))
#print axioms common_ne18
theorem denominator_ne18_0 (v N Z : K) (h : LowerRegular v N Z) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator18_0) ≠ 0 := by
  have he : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator18_0) = ((-1 : K)/(1 : K))*N^8*v^12*(-1+v^2*N)^1*(1+v^2*N)^1*(-1+v^4*N^2*Z)^1 := by
    simp only [denominator18_0,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K)/(1 : K) ≠ 0) (pow_ne_zero 8 (by simpa [sub_eq_add_neg] using h.f0))) (pow_ne_zero 12 (by simpa [sub_eq_add_neg] using h.f1))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f2))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f3))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f4)))
theorem common_product18_0 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator18_0)*(Recon.PolynomialCircuit.eval ![v,N,Z] multiplier18_0) = (Recon.PolynomialCircuit.eval ![v,N,Z] common18) := by
  have hh := clearing18_0_zero ![v,N,Z]
  apply sub_eq_zero.mp
  simpa only [clearing18_0,Recon.PolynomialCircuit.eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hh
#print axioms denominator_ne18_0
#print axioms common_product18_0
theorem denominator_ne18_1 (v N Z : K) (h : LowerRegular v N Z) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator18_1) ≠ 0 := by
  have he : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator18_1) = ((-1 : K)/(1 : K))*N^10*v^14*(-1+v^2*N)^1*(1+v^2*N)^1*(-1+v^4*N^2*Z)^1 := by
    simp only [denominator18_1,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K)/(1 : K) ≠ 0) (pow_ne_zero 10 (by simpa [sub_eq_add_neg] using h.f0))) (pow_ne_zero 14 (by simpa [sub_eq_add_neg] using h.f1))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f2))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f3))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f4)))
theorem common_product18_1 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator18_1)*(Recon.PolynomialCircuit.eval ![v,N,Z] multiplier18_1) = (Recon.PolynomialCircuit.eval ![v,N,Z] common18) := by
  have hh := clearing18_1_zero ![v,N,Z]
  apply sub_eq_zero.mp
  simpa only [clearing18_1,Recon.PolynomialCircuit.eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hh
#print axioms denominator_ne18_1
#print axioms common_product18_1
theorem denominator_ne18_2 (v N Z : K) (h : LowerRegular v N Z) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator18_2) ≠ 0 := by
  have he : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator18_2) = ((-1 : K)/(1 : K))*N^6*v^8*(-1+v^2*N)^2*(1+v^2*N)^2*(-1+v^4*N^2*Z)^1*(-1+2*Z)^1*(v*N-1)^1*(v*N+1)^1 := by
    simp only [denominator18_2,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K)/(1 : K) ≠ 0) (pow_ne_zero 6 (by simpa [sub_eq_add_neg] using h.f0))) (pow_ne_zero 8 (by simpa [sub_eq_add_neg] using h.f1))) (pow_ne_zero 2 (by simpa [sub_eq_add_neg] using h.f2))) (pow_ne_zero 2 (by simpa [sub_eq_add_neg] using h.f3))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f4))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f5))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f11))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f12)))
theorem common_product18_2 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator18_2)*(Recon.PolynomialCircuit.eval ![v,N,Z] multiplier18_2) = (Recon.PolynomialCircuit.eval ![v,N,Z] common18) := by
  have hh := clearing18_2_zero ![v,N,Z]
  apply sub_eq_zero.mp
  simpa only [clearing18_2,Recon.PolynomialCircuit.eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hh
#print axioms denominator_ne18_2
#print axioms common_product18_2
theorem denominator_ne18_3 (v N Z : K) (h : LowerRegular v N Z) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator18_3) ≠ 0 := by
  have he : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator18_3) = ((1 : K)/(1 : K))*N^8*v^10*(-1+v^2*N)^2*(1+v^2*N)^2*(-1+v^4*N^2*Z)^1*(-1+2*Z)^1*(v*N-1)^1*(v*N+1)^1 := by
    simp only [denominator18_3,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K)/(1 : K) ≠ 0) (pow_ne_zero 8 (by simpa [sub_eq_add_neg] using h.f0))) (pow_ne_zero 10 (by simpa [sub_eq_add_neg] using h.f1))) (pow_ne_zero 2 (by simpa [sub_eq_add_neg] using h.f2))) (pow_ne_zero 2 (by simpa [sub_eq_add_neg] using h.f3))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f4))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f5))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f11))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f12)))
theorem common_product18_3 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator18_3)*(Recon.PolynomialCircuit.eval ![v,N,Z] multiplier18_3) = (Recon.PolynomialCircuit.eval ![v,N,Z] common18) := by
  have hh := clearing18_3_zero ![v,N,Z]
  apply sub_eq_zero.mp
  simpa only [clearing18_3,Recon.PolynomialCircuit.eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hh
#print axioms denominator_ne18_3
#print axioms common_product18_3
theorem denominator_ne18_4 (v N Z : K) (h : LowerRegular v N Z) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator18_4) ≠ 0 := by
  have he : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator18_4) = ((-1 : K)/(1 : K))*N^10*v^12*(-1+v^2*N)^2*(1+v^2*N)^2*(-1+v^4*N^2*Z)^1*(-1+2*Z)^1*(v*N-1)^1*(v*N+1)^1 := by
    simp only [denominator18_4,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K)/(1 : K) ≠ 0) (pow_ne_zero 10 (by simpa [sub_eq_add_neg] using h.f0))) (pow_ne_zero 12 (by simpa [sub_eq_add_neg] using h.f1))) (pow_ne_zero 2 (by simpa [sub_eq_add_neg] using h.f2))) (pow_ne_zero 2 (by simpa [sub_eq_add_neg] using h.f3))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f4))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f5))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f11))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f12)))
theorem common_product18_4 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator18_4)*(Recon.PolynomialCircuit.eval ![v,N,Z] multiplier18_4) = (Recon.PolynomialCircuit.eval ![v,N,Z] common18) := by
  have hh := clearing18_4_zero ![v,N,Z]
  apply sub_eq_zero.mp
  simpa only [clearing18_4,Recon.PolynomialCircuit.eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hh
#print axioms denominator_ne18_4
#print axioms common_product18_4
theorem denominator_ne18_5 (v N Z : K) (h : LowerRegular v N Z) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator18_5) ≠ 0 := by
  have he : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator18_5) = ((16 : K)/(1 : K))*N^10*v^14*(-1+v^2*N)^1*(1+v^2*N)^1*(-1+v^4*N^2*Z)^1*(-1+2*Z)^1 := by
    simp only [denominator18_5,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (16 : K)/(1 : K) ≠ 0) (pow_ne_zero 10 (by simpa [sub_eq_add_neg] using h.f0))) (pow_ne_zero 14 (by simpa [sub_eq_add_neg] using h.f1))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f2))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f3))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f4))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f5)))
theorem common_product18_5 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator18_5)*(Recon.PolynomialCircuit.eval ![v,N,Z] multiplier18_5) = (Recon.PolynomialCircuit.eval ![v,N,Z] common18) := by
  have hh := clearing18_5_zero ![v,N,Z]
  apply sub_eq_zero.mp
  simpa only [clearing18_5,Recon.PolynomialCircuit.eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hh
#print axioms denominator_ne18_5
#print axioms common_product18_5
theorem fraction_sum_zero18 (v N Z : K) (h : LowerRegular v N Z) : ((((((0+(Recon.PolynomialCircuit.eval ![v,N,Z] numerator18_0)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator18_0))+(Recon.PolynomialCircuit.eval ![v,N,Z] numerator18_1)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator18_1))+(Recon.PolynomialCircuit.eval ![v,N,Z] numerator18_2)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator18_2))+(Recon.PolynomialCircuit.eval ![v,N,Z] numerator18_3)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator18_3))+(Recon.PolynomialCircuit.eval ![v,N,Z] numerator18_4)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator18_4))+(Recon.PolynomialCircuit.eval ![v,N,Z] numerator18_5)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator18_5)) = 0 := by
  have hc := common_ne18 v N Z h
  have hs0 := Holonomic.FirstFluxCommonDenominator.fraction (Recon.PolynomialCircuit.eval ![v,N,Z] numerator18_0) (Recon.PolynomialCircuit.eval ![v,N,Z] denominator18_0) (Recon.PolynomialCircuit.eval ![v,N,Z] multiplier18_0) (Recon.PolynomialCircuit.eval ![v,N,Z] common18) (denominator_ne18_0 v N Z h) hc (common_product18_0 v N Z)
  have hs1 := Holonomic.FirstFluxCommonDenominator.fraction (Recon.PolynomialCircuit.eval ![v,N,Z] numerator18_1) (Recon.PolynomialCircuit.eval ![v,N,Z] denominator18_1) (Recon.PolynomialCircuit.eval ![v,N,Z] multiplier18_1) (Recon.PolynomialCircuit.eval ![v,N,Z] common18) (denominator_ne18_1 v N Z h) hc (common_product18_1 v N Z)
  have hs2 := Holonomic.FirstFluxCommonDenominator.fraction (Recon.PolynomialCircuit.eval ![v,N,Z] numerator18_2) (Recon.PolynomialCircuit.eval ![v,N,Z] denominator18_2) (Recon.PolynomialCircuit.eval ![v,N,Z] multiplier18_2) (Recon.PolynomialCircuit.eval ![v,N,Z] common18) (denominator_ne18_2 v N Z h) hc (common_product18_2 v N Z)
  have hs3 := Holonomic.FirstFluxCommonDenominator.fraction (Recon.PolynomialCircuit.eval ![v,N,Z] numerator18_3) (Recon.PolynomialCircuit.eval ![v,N,Z] denominator18_3) (Recon.PolynomialCircuit.eval ![v,N,Z] multiplier18_3) (Recon.PolynomialCircuit.eval ![v,N,Z] common18) (denominator_ne18_3 v N Z h) hc (common_product18_3 v N Z)
  have hs4 := Holonomic.FirstFluxCommonDenominator.fraction (Recon.PolynomialCircuit.eval ![v,N,Z] numerator18_4) (Recon.PolynomialCircuit.eval ![v,N,Z] denominator18_4) (Recon.PolynomialCircuit.eval ![v,N,Z] multiplier18_4) (Recon.PolynomialCircuit.eval ![v,N,Z] common18) (denominator_ne18_4 v N Z h) hc (common_product18_4 v N Z)
  have hs5 := Holonomic.FirstFluxCommonDenominator.fraction (Recon.PolynomialCircuit.eval ![v,N,Z] numerator18_5) (Recon.PolynomialCircuit.eval ![v,N,Z] denominator18_5) (Recon.PolynomialCircuit.eval ![v,N,Z] multiplier18_5) (Recon.PolynomialCircuit.eval ![v,N,Z] common18) (denominator_ne18_5 v N Z h) hc (common_product18_5 v N Z)
  rw [hs0,hs1,hs2,hs3,hs4,hs5]
  calc
    _ = (Recon.PolynomialCircuit.eval ![v,N,Z] combined18)/(Recon.PolynomialCircuit.eval ![v,N,Z] common18) := by
      simp only [combined18,Recon.PolynomialCircuit.eval]
      ring
    _ = 0 := by rw [combined18_zero,zero_div]
#print axioms fraction_sum_zero18
theorem common_ne22 (v N Z : K) (h : LowerRegular v N Z) : (Recon.PolynomialCircuit.eval ![v,N,Z] common22) ≠ 0 := by
  have he : (Recon.PolynomialCircuit.eval ![v,N,Z] common22) = ((1 : K)/(1 : K))*N^4*v^8*(-1+v^2*N)^1*(1+v^2*N)^1*(-1+v^4*N^2*Z)^1*(-1+v^3*N^2)^2*(1+v^3*N^2)^2*(v*N-1)^1*(v*N+1)^1 := by
    simp only [common22,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K)/(1 : K) ≠ 0) (pow_ne_zero 4 (by simpa [sub_eq_add_neg] using h.f0))) (pow_ne_zero 8 (by simpa [sub_eq_add_neg] using h.f1))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f2))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f3))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f4))) (pow_ne_zero 2 (by simpa [sub_eq_add_neg] using h.f6))) (pow_ne_zero 2 (by simpa [sub_eq_add_neg] using h.f7))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f11))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f12)))
#print axioms common_ne22
theorem denominator_ne22_0 (v N Z : K) (h : LowerRegular v N Z) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator22_0) ≠ 0 := by
  have he : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator22_0) = ((-1 : K)/(1 : K))*N^2*v^6*(-1+v^4*N^2*Z)^1*(-1+v^3*N^2)^1*(1+v^3*N^2)^1 := by
    simp only [denominator22_0,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K)/(1 : K) ≠ 0) (pow_ne_zero 2 (by simpa [sub_eq_add_neg] using h.f0))) (pow_ne_zero 6 (by simpa [sub_eq_add_neg] using h.f1))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f4))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f6))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f7)))
theorem common_product22_0 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator22_0)*(Recon.PolynomialCircuit.eval ![v,N,Z] multiplier22_0) = (Recon.PolynomialCircuit.eval ![v,N,Z] common22) := by
  have hh := clearing22_0_zero ![v,N,Z]
  apply sub_eq_zero.mp
  simpa only [clearing22_0,Recon.PolynomialCircuit.eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hh
#print axioms denominator_ne22_0
#print axioms common_product22_0
theorem denominator_ne22_1 (v N Z : K) (h : LowerRegular v N Z) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator22_1) ≠ 0 := by
  have he : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator22_1) = ((-1 : K)/(1 : K))*N^4*v^8*(-1+v^4*N^2*Z)^1*(-1+v^3*N^2)^1*(1+v^3*N^2)^1 := by
    simp only [denominator22_1,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K)/(1 : K) ≠ 0) (pow_ne_zero 4 (by simpa [sub_eq_add_neg] using h.f0))) (pow_ne_zero 8 (by simpa [sub_eq_add_neg] using h.f1))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f4))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f6))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f7)))
theorem common_product22_1 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator22_1)*(Recon.PolynomialCircuit.eval ![v,N,Z] multiplier22_1) = (Recon.PolynomialCircuit.eval ![v,N,Z] common22) := by
  have hh := clearing22_1_zero ![v,N,Z]
  apply sub_eq_zero.mp
  simpa only [clearing22_1,Recon.PolynomialCircuit.eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hh
#print axioms denominator_ne22_1
#print axioms common_product22_1
theorem denominator_ne22_2 (v N Z : K) (h : LowerRegular v N Z) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator22_2) ≠ 0 := by
  have he : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator22_2) = ((1 : K)/(1 : K))*N^2*v^2*(-1+v^2*N)^1*(1+v^2*N)^1*(-1+v^4*N^2*Z)^1*(-1+v^3*N^2)^2*(1+v^3*N^2)^2*(v*N-1)^1*(v*N+1)^1 := by
    simp only [denominator22_2,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K)/(1 : K) ≠ 0) (pow_ne_zero 2 (by simpa [sub_eq_add_neg] using h.f0))) (pow_ne_zero 2 (by simpa [sub_eq_add_neg] using h.f1))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f2))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f3))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f4))) (pow_ne_zero 2 (by simpa [sub_eq_add_neg] using h.f6))) (pow_ne_zero 2 (by simpa [sub_eq_add_neg] using h.f7))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f11))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f12)))
theorem common_product22_2 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator22_2)*(Recon.PolynomialCircuit.eval ![v,N,Z] multiplier22_2) = (Recon.PolynomialCircuit.eval ![v,N,Z] common22) := by
  have hh := clearing22_2_zero ![v,N,Z]
  apply sub_eq_zero.mp
  simpa only [clearing22_2,Recon.PolynomialCircuit.eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hh
#print axioms denominator_ne22_2
#print axioms common_product22_2
theorem denominator_ne22_3 (v N Z : K) (h : LowerRegular v N Z) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator22_3) ≠ 0 := by
  have he : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator22_3) = ((1 : K)/(1 : K))*N^2*v^4*(-1+v^2*N)^1*(1+v^2*N)^1*(-1+v^4*N^2*Z)^1*(-1+v^3*N^2)^2*(1+v^3*N^2)^2*(v*N-1)^1*(v*N+1)^1 := by
    simp only [denominator22_3,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K)/(1 : K) ≠ 0) (pow_ne_zero 2 (by simpa [sub_eq_add_neg] using h.f0))) (pow_ne_zero 4 (by simpa [sub_eq_add_neg] using h.f1))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f2))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f3))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f4))) (pow_ne_zero 2 (by simpa [sub_eq_add_neg] using h.f6))) (pow_ne_zero 2 (by simpa [sub_eq_add_neg] using h.f7))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f11))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f12)))
theorem common_product22_3 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator22_3)*(Recon.PolynomialCircuit.eval ![v,N,Z] multiplier22_3) = (Recon.PolynomialCircuit.eval ![v,N,Z] common22) := by
  have hh := clearing22_3_zero ![v,N,Z]
  apply sub_eq_zero.mp
  simpa only [clearing22_3,Recon.PolynomialCircuit.eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hh
#print axioms denominator_ne22_3
#print axioms common_product22_3
theorem denominator_ne22_4 (v N Z : K) (h : LowerRegular v N Z) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator22_4) ≠ 0 := by
  have he : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator22_4) = ((1 : K)/(1 : K))*N^4*v^6*(-1+v^2*N)^1*(1+v^2*N)^1*(-1+v^4*N^2*Z)^1*(-1+v^3*N^2)^2*(1+v^3*N^2)^2*(v*N-1)^1*(v*N+1)^1 := by
    simp only [denominator22_4,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K)/(1 : K) ≠ 0) (pow_ne_zero 4 (by simpa [sub_eq_add_neg] using h.f0))) (pow_ne_zero 6 (by simpa [sub_eq_add_neg] using h.f1))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f2))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f3))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f4))) (pow_ne_zero 2 (by simpa [sub_eq_add_neg] using h.f6))) (pow_ne_zero 2 (by simpa [sub_eq_add_neg] using h.f7))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f11))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f12)))
theorem common_product22_4 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator22_4)*(Recon.PolynomialCircuit.eval ![v,N,Z] multiplier22_4) = (Recon.PolynomialCircuit.eval ![v,N,Z] common22) := by
  have hh := clearing22_4_zero ![v,N,Z]
  apply sub_eq_zero.mp
  simpa only [clearing22_4,Recon.PolynomialCircuit.eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hh
#print axioms denominator_ne22_4
#print axioms common_product22_4
theorem denominator_ne22_5 (v N Z : K) (h : LowerRegular v N Z) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator22_5) ≠ 0 := by
  have he : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator22_5) = ((-1 : K)/(1 : K))*N^4*v^8*(-1+v^4*N^2*Z)^1*(-1+v^3*N^2)^1*(1+v^3*N^2)^1 := by
    simp only [denominator22_5,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K)/(1 : K) ≠ 0) (pow_ne_zero 4 (by simpa [sub_eq_add_neg] using h.f0))) (pow_ne_zero 8 (by simpa [sub_eq_add_neg] using h.f1))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f4))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f6))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f7)))
theorem common_product22_5 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator22_5)*(Recon.PolynomialCircuit.eval ![v,N,Z] multiplier22_5) = (Recon.PolynomialCircuit.eval ![v,N,Z] common22) := by
  have hh := clearing22_5_zero ![v,N,Z]
  apply sub_eq_zero.mp
  simpa only [clearing22_5,Recon.PolynomialCircuit.eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hh
#print axioms denominator_ne22_5
#print axioms common_product22_5
theorem fraction_sum_zero22 (v N Z : K) (h : LowerRegular v N Z) : ((((((0+(Recon.PolynomialCircuit.eval ![v,N,Z] numerator22_0)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator22_0))+(Recon.PolynomialCircuit.eval ![v,N,Z] numerator22_1)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator22_1))+(Recon.PolynomialCircuit.eval ![v,N,Z] numerator22_2)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator22_2))+(Recon.PolynomialCircuit.eval ![v,N,Z] numerator22_3)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator22_3))+(Recon.PolynomialCircuit.eval ![v,N,Z] numerator22_4)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator22_4))+(Recon.PolynomialCircuit.eval ![v,N,Z] numerator22_5)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator22_5)) = 0 := by
  have hc := common_ne22 v N Z h
  have hs0 := Holonomic.FirstFluxCommonDenominator.fraction (Recon.PolynomialCircuit.eval ![v,N,Z] numerator22_0) (Recon.PolynomialCircuit.eval ![v,N,Z] denominator22_0) (Recon.PolynomialCircuit.eval ![v,N,Z] multiplier22_0) (Recon.PolynomialCircuit.eval ![v,N,Z] common22) (denominator_ne22_0 v N Z h) hc (common_product22_0 v N Z)
  have hs1 := Holonomic.FirstFluxCommonDenominator.fraction (Recon.PolynomialCircuit.eval ![v,N,Z] numerator22_1) (Recon.PolynomialCircuit.eval ![v,N,Z] denominator22_1) (Recon.PolynomialCircuit.eval ![v,N,Z] multiplier22_1) (Recon.PolynomialCircuit.eval ![v,N,Z] common22) (denominator_ne22_1 v N Z h) hc (common_product22_1 v N Z)
  have hs2 := Holonomic.FirstFluxCommonDenominator.fraction (Recon.PolynomialCircuit.eval ![v,N,Z] numerator22_2) (Recon.PolynomialCircuit.eval ![v,N,Z] denominator22_2) (Recon.PolynomialCircuit.eval ![v,N,Z] multiplier22_2) (Recon.PolynomialCircuit.eval ![v,N,Z] common22) (denominator_ne22_2 v N Z h) hc (common_product22_2 v N Z)
  have hs3 := Holonomic.FirstFluxCommonDenominator.fraction (Recon.PolynomialCircuit.eval ![v,N,Z] numerator22_3) (Recon.PolynomialCircuit.eval ![v,N,Z] denominator22_3) (Recon.PolynomialCircuit.eval ![v,N,Z] multiplier22_3) (Recon.PolynomialCircuit.eval ![v,N,Z] common22) (denominator_ne22_3 v N Z h) hc (common_product22_3 v N Z)
  have hs4 := Holonomic.FirstFluxCommonDenominator.fraction (Recon.PolynomialCircuit.eval ![v,N,Z] numerator22_4) (Recon.PolynomialCircuit.eval ![v,N,Z] denominator22_4) (Recon.PolynomialCircuit.eval ![v,N,Z] multiplier22_4) (Recon.PolynomialCircuit.eval ![v,N,Z] common22) (denominator_ne22_4 v N Z h) hc (common_product22_4 v N Z)
  have hs5 := Holonomic.FirstFluxCommonDenominator.fraction (Recon.PolynomialCircuit.eval ![v,N,Z] numerator22_5) (Recon.PolynomialCircuit.eval ![v,N,Z] denominator22_5) (Recon.PolynomialCircuit.eval ![v,N,Z] multiplier22_5) (Recon.PolynomialCircuit.eval ![v,N,Z] common22) (denominator_ne22_5 v N Z h) hc (common_product22_5 v N Z)
  rw [hs0,hs1,hs2,hs3,hs4,hs5]
  calc
    _ = (Recon.PolynomialCircuit.eval ![v,N,Z] combined22)/(Recon.PolynomialCircuit.eval ![v,N,Z] common22) := by
      simp only [combined22,Recon.PolynomialCircuit.eval]
      ring
    _ = 0 := by rw [combined22_zero,zero_div]
#print axioms fraction_sum_zero22
theorem common_ne26 (v N Z : K) (h : LowerRegular v N Z) : (Recon.PolynomialCircuit.eval ![v,N,Z] common26) ≠ 0 := by
  have he : (Recon.PolynomialCircuit.eval ![v,N,Z] common26) = ((1 : K)/(1 : K))*N^10*v^12*(-1+v^2*N)^2*(1+v^2*N)^2*(-1+v^4*N^2*Z)^1*(-1+2*Z)^1*(-1+v^3*N^2)^2*(1+v^3*N^2)^2*(v*N-1)^1*(v*N+1)^1 := by
    simp only [common26,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K)/(1 : K) ≠ 0) (pow_ne_zero 10 (by simpa [sub_eq_add_neg] using h.f0))) (pow_ne_zero 12 (by simpa [sub_eq_add_neg] using h.f1))) (pow_ne_zero 2 (by simpa [sub_eq_add_neg] using h.f2))) (pow_ne_zero 2 (by simpa [sub_eq_add_neg] using h.f3))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f4))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f5))) (pow_ne_zero 2 (by simpa [sub_eq_add_neg] using h.f6))) (pow_ne_zero 2 (by simpa [sub_eq_add_neg] using h.f7))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f11))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f12)))
#print axioms common_ne26
theorem denominator_ne26_0 (v N Z : K) (h : LowerRegular v N Z) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator26_0) ≠ 0 := by
  have he : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator26_0) = ((-1 : K)/(1 : K))*N^4*v^4*(-1+v^2*N)^2*(1+v^2*N)^2*(-1+v^4*N^2*Z)^1*(-1+2*Z)^1*(-1+v^3*N^2)^2*(1+v^3*N^2)^2*(v*N-1)^1*(v*N+1)^1 := by
    simp only [denominator26_0,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K)/(1 : K) ≠ 0) (pow_ne_zero 4 (by simpa [sub_eq_add_neg] using h.f0))) (pow_ne_zero 4 (by simpa [sub_eq_add_neg] using h.f1))) (pow_ne_zero 2 (by simpa [sub_eq_add_neg] using h.f2))) (pow_ne_zero 2 (by simpa [sub_eq_add_neg] using h.f3))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f4))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f5))) (pow_ne_zero 2 (by simpa [sub_eq_add_neg] using h.f6))) (pow_ne_zero 2 (by simpa [sub_eq_add_neg] using h.f7))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f11))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f12)))
theorem common_product26_0 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator26_0)*(Recon.PolynomialCircuit.eval ![v,N,Z] multiplier26_0) = (Recon.PolynomialCircuit.eval ![v,N,Z] common26) := by
  have hh := clearing26_0_zero ![v,N,Z]
  apply sub_eq_zero.mp
  simpa only [clearing26_0,Recon.PolynomialCircuit.eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hh
#print axioms denominator_ne26_0
#print axioms common_product26_0
theorem denominator_ne26_1 (v N Z : K) (h : LowerRegular v N Z) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator26_1) ≠ 0 := by
  have he : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator26_1) = ((-1 : K)/(1 : K))*N^6*v^6*(-1+v^2*N)^2*(1+v^2*N)^2*(-1+v^4*N^2*Z)^1*(-1+2*Z)^1*(-1+v^3*N^2)^2*(1+v^3*N^2)^2*(v*N-1)^1*(v*N+1)^1 := by
    simp only [denominator26_1,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K)/(1 : K) ≠ 0) (pow_ne_zero 6 (by simpa [sub_eq_add_neg] using h.f0))) (pow_ne_zero 6 (by simpa [sub_eq_add_neg] using h.f1))) (pow_ne_zero 2 (by simpa [sub_eq_add_neg] using h.f2))) (pow_ne_zero 2 (by simpa [sub_eq_add_neg] using h.f3))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f4))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f5))) (pow_ne_zero 2 (by simpa [sub_eq_add_neg] using h.f6))) (pow_ne_zero 2 (by simpa [sub_eq_add_neg] using h.f7))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f11))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f12)))
theorem common_product26_1 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator26_1)*(Recon.PolynomialCircuit.eval ![v,N,Z] multiplier26_1) = (Recon.PolynomialCircuit.eval ![v,N,Z] common26) := by
  have hh := clearing26_1_zero ![v,N,Z]
  apply sub_eq_zero.mp
  simpa only [clearing26_1,Recon.PolynomialCircuit.eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hh
#print axioms denominator_ne26_1
#print axioms common_product26_1
theorem denominator_ne26_2 (v N Z : K) (h : LowerRegular v N Z) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator26_2) ≠ 0 := by
  have he : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator26_2) = ((1 : K)/(1 : K))*N^8*v^8*(-1+v^2*N)^2*(1+v^2*N)^2*(-1+v^4*N^2*Z)^1*(-1+2*Z)^1*(-1+v^3*N^2)^2*(1+v^3*N^2)^2*(v*N-1)^1*(v*N+1)^1 := by
    simp only [denominator26_2,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K)/(1 : K) ≠ 0) (pow_ne_zero 8 (by simpa [sub_eq_add_neg] using h.f0))) (pow_ne_zero 8 (by simpa [sub_eq_add_neg] using h.f1))) (pow_ne_zero 2 (by simpa [sub_eq_add_neg] using h.f2))) (pow_ne_zero 2 (by simpa [sub_eq_add_neg] using h.f3))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f4))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f5))) (pow_ne_zero 2 (by simpa [sub_eq_add_neg] using h.f6))) (pow_ne_zero 2 (by simpa [sub_eq_add_neg] using h.f7))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f11))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f12)))
theorem common_product26_2 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator26_2)*(Recon.PolynomialCircuit.eval ![v,N,Z] multiplier26_2) = (Recon.PolynomialCircuit.eval ![v,N,Z] common26) := by
  have hh := clearing26_2_zero ![v,N,Z]
  apply sub_eq_zero.mp
  simpa only [clearing26_2,Recon.PolynomialCircuit.eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hh
#print axioms denominator_ne26_2
#print axioms common_product26_2
theorem denominator_ne26_3 (v N Z : K) (h : LowerRegular v N Z) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator26_3) ≠ 0 := by
  have he : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator26_3) = ((-1 : K)/(1 : K))*N^6*v^8*(-1+v^2*N)^2*(1+v^2*N)^2*(-1+v^4*N^2*Z)^1*(-1+2*Z)^1*(-1+v^3*N^2)^1*(1+v^3*N^2)^1*(v*N-1)^1*(v*N+1)^1 := by
    simp only [denominator26_3,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K)/(1 : K) ≠ 0) (pow_ne_zero 6 (by simpa [sub_eq_add_neg] using h.f0))) (pow_ne_zero 8 (by simpa [sub_eq_add_neg] using h.f1))) (pow_ne_zero 2 (by simpa [sub_eq_add_neg] using h.f2))) (pow_ne_zero 2 (by simpa [sub_eq_add_neg] using h.f3))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f4))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f5))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f6))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f7))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f11))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f12)))
theorem common_product26_3 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator26_3)*(Recon.PolynomialCircuit.eval ![v,N,Z] multiplier26_3) = (Recon.PolynomialCircuit.eval ![v,N,Z] common26) := by
  have hh := clearing26_3_zero ![v,N,Z]
  apply sub_eq_zero.mp
  simpa only [clearing26_3,Recon.PolynomialCircuit.eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hh
#print axioms denominator_ne26_3
#print axioms common_product26_3
theorem denominator_ne26_4 (v N Z : K) (h : LowerRegular v N Z) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator26_4) ≠ 0 := by
  have he : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator26_4) = ((1 : K)/(1 : K))*N^8*v^10*(-1+v^2*N)^2*(1+v^2*N)^2*(-1+v^4*N^2*Z)^1*(-1+2*Z)^1*(-1+v^3*N^2)^1*(1+v^3*N^2)^1*(v*N-1)^1*(v*N+1)^1 := by
    simp only [denominator26_4,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K)/(1 : K) ≠ 0) (pow_ne_zero 8 (by simpa [sub_eq_add_neg] using h.f0))) (pow_ne_zero 10 (by simpa [sub_eq_add_neg] using h.f1))) (pow_ne_zero 2 (by simpa [sub_eq_add_neg] using h.f2))) (pow_ne_zero 2 (by simpa [sub_eq_add_neg] using h.f3))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f4))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f5))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f6))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f7))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f11))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f12)))
theorem common_product26_4 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator26_4)*(Recon.PolynomialCircuit.eval ![v,N,Z] multiplier26_4) = (Recon.PolynomialCircuit.eval ![v,N,Z] common26) := by
  have hh := clearing26_4_zero ![v,N,Z]
  apply sub_eq_zero.mp
  simpa only [clearing26_4,Recon.PolynomialCircuit.eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hh
#print axioms denominator_ne26_4
#print axioms common_product26_4
theorem denominator_ne26_5 (v N Z : K) (h : LowerRegular v N Z) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator26_5) ≠ 0 := by
  have he : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator26_5) = ((-1 : K)/(1 : K))*N^10*v^12*(-1+v^2*N)^2*(1+v^2*N)^2*(-1+v^4*N^2*Z)^1*(-1+2*Z)^1*(-1+v^3*N^2)^1*(1+v^3*N^2)^1*(v*N-1)^1*(v*N+1)^1 := by
    simp only [denominator26_5,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K)/(1 : K) ≠ 0) (pow_ne_zero 10 (by simpa [sub_eq_add_neg] using h.f0))) (pow_ne_zero 12 (by simpa [sub_eq_add_neg] using h.f1))) (pow_ne_zero 2 (by simpa [sub_eq_add_neg] using h.f2))) (pow_ne_zero 2 (by simpa [sub_eq_add_neg] using h.f3))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f4))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f5))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f6))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f7))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f11))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f12)))
theorem common_product26_5 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator26_5)*(Recon.PolynomialCircuit.eval ![v,N,Z] multiplier26_5) = (Recon.PolynomialCircuit.eval ![v,N,Z] common26) := by
  have hh := clearing26_5_zero ![v,N,Z]
  apply sub_eq_zero.mp
  simpa only [clearing26_5,Recon.PolynomialCircuit.eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hh
#print axioms denominator_ne26_5
#print axioms common_product26_5
theorem denominator_ne26_6 (v N Z : K) (h : LowerRegular v N Z) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator26_6) ≠ 0 := by
  have he : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator26_6) = ((1 : K)/(1 : K))*(-1+v^2*N)^1*(1+v^2*N)^1*(-1+v^4*N^2*Z)^1*(-1+v^3*N^2)^2*(1+v^3*N^2)^2*(v*N-1)^1*(v*N+1)^1 := by
    simp only [denominator26_6,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K)/(1 : K) ≠ 0) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f2))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f3))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f4))) (pow_ne_zero 2 (by simpa [sub_eq_add_neg] using h.f6))) (pow_ne_zero 2 (by simpa [sub_eq_add_neg] using h.f7))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f11))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f12)))
theorem common_product26_6 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator26_6)*(Recon.PolynomialCircuit.eval ![v,N,Z] multiplier26_6) = (Recon.PolynomialCircuit.eval ![v,N,Z] common26) := by
  have hh := clearing26_6_zero ![v,N,Z]
  apply sub_eq_zero.mp
  simpa only [clearing26_6,Recon.PolynomialCircuit.eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hh
#print axioms denominator_ne26_6
#print axioms common_product26_6
theorem denominator_ne26_7 (v N Z : K) (h : LowerRegular v N Z) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator26_7) ≠ 0 := by
  have he : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator26_7) = ((1 : K)/(1 : K))*v^2*(-1+v^2*N)^1*(1+v^2*N)^1*(-1+v^4*N^2*Z)^1*(-1+v^3*N^2)^2*(1+v^3*N^2)^2*(v*N-1)^1*(v*N+1)^1 := by
    simp only [denominator26_7,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K)/(1 : K) ≠ 0) (pow_ne_zero 2 (by simpa [sub_eq_add_neg] using h.f1))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f2))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f3))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f4))) (pow_ne_zero 2 (by simpa [sub_eq_add_neg] using h.f6))) (pow_ne_zero 2 (by simpa [sub_eq_add_neg] using h.f7))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f11))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f12)))
theorem common_product26_7 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator26_7)*(Recon.PolynomialCircuit.eval ![v,N,Z] multiplier26_7) = (Recon.PolynomialCircuit.eval ![v,N,Z] common26) := by
  have hh := clearing26_7_zero ![v,N,Z]
  apply sub_eq_zero.mp
  simpa only [clearing26_7,Recon.PolynomialCircuit.eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hh
#print axioms denominator_ne26_7
#print axioms common_product26_7
theorem denominator_ne26_8 (v N Z : K) (h : LowerRegular v N Z) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator26_8) ≠ 0 := by
  have he : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator26_8) = ((1 : K)/(1 : K))*N^2*v^4*(-1+v^2*N)^1*(1+v^2*N)^1*(-1+v^4*N^2*Z)^1*(-1+v^3*N^2)^2*(1+v^3*N^2)^2*(v*N-1)^1*(v*N+1)^1 := by
    simp only [denominator26_8,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K)/(1 : K) ≠ 0) (pow_ne_zero 2 (by simpa [sub_eq_add_neg] using h.f0))) (pow_ne_zero 4 (by simpa [sub_eq_add_neg] using h.f1))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f2))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f3))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f4))) (pow_ne_zero 2 (by simpa [sub_eq_add_neg] using h.f6))) (pow_ne_zero 2 (by simpa [sub_eq_add_neg] using h.f7))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f11))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f12)))
theorem common_product26_8 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator26_8)*(Recon.PolynomialCircuit.eval ![v,N,Z] multiplier26_8) = (Recon.PolynomialCircuit.eval ![v,N,Z] common26) := by
  have hh := clearing26_8_zero ![v,N,Z]
  apply sub_eq_zero.mp
  simpa only [clearing26_8,Recon.PolynomialCircuit.eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hh
#print axioms denominator_ne26_8
#print axioms common_product26_8
theorem fraction_sum_zero26 (v N Z : K) (h : LowerRegular v N Z) : (((((((((0+(Recon.PolynomialCircuit.eval ![v,N,Z] numerator26_0)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator26_0))+(Recon.PolynomialCircuit.eval ![v,N,Z] numerator26_1)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator26_1))+(Recon.PolynomialCircuit.eval ![v,N,Z] numerator26_2)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator26_2))+(Recon.PolynomialCircuit.eval ![v,N,Z] numerator26_3)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator26_3))+(Recon.PolynomialCircuit.eval ![v,N,Z] numerator26_4)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator26_4))+(Recon.PolynomialCircuit.eval ![v,N,Z] numerator26_5)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator26_5))+(Recon.PolynomialCircuit.eval ![v,N,Z] numerator26_6)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator26_6))+(Recon.PolynomialCircuit.eval ![v,N,Z] numerator26_7)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator26_7))+(Recon.PolynomialCircuit.eval ![v,N,Z] numerator26_8)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator26_8)) = 0 := by
  have hc := common_ne26 v N Z h
  have hs0 := Holonomic.FirstFluxCommonDenominator.fraction (Recon.PolynomialCircuit.eval ![v,N,Z] numerator26_0) (Recon.PolynomialCircuit.eval ![v,N,Z] denominator26_0) (Recon.PolynomialCircuit.eval ![v,N,Z] multiplier26_0) (Recon.PolynomialCircuit.eval ![v,N,Z] common26) (denominator_ne26_0 v N Z h) hc (common_product26_0 v N Z)
  have hs1 := Holonomic.FirstFluxCommonDenominator.fraction (Recon.PolynomialCircuit.eval ![v,N,Z] numerator26_1) (Recon.PolynomialCircuit.eval ![v,N,Z] denominator26_1) (Recon.PolynomialCircuit.eval ![v,N,Z] multiplier26_1) (Recon.PolynomialCircuit.eval ![v,N,Z] common26) (denominator_ne26_1 v N Z h) hc (common_product26_1 v N Z)
  have hs2 := Holonomic.FirstFluxCommonDenominator.fraction (Recon.PolynomialCircuit.eval ![v,N,Z] numerator26_2) (Recon.PolynomialCircuit.eval ![v,N,Z] denominator26_2) (Recon.PolynomialCircuit.eval ![v,N,Z] multiplier26_2) (Recon.PolynomialCircuit.eval ![v,N,Z] common26) (denominator_ne26_2 v N Z h) hc (common_product26_2 v N Z)
  have hs3 := Holonomic.FirstFluxCommonDenominator.fraction (Recon.PolynomialCircuit.eval ![v,N,Z] numerator26_3) (Recon.PolynomialCircuit.eval ![v,N,Z] denominator26_3) (Recon.PolynomialCircuit.eval ![v,N,Z] multiplier26_3) (Recon.PolynomialCircuit.eval ![v,N,Z] common26) (denominator_ne26_3 v N Z h) hc (common_product26_3 v N Z)
  have hs4 := Holonomic.FirstFluxCommonDenominator.fraction (Recon.PolynomialCircuit.eval ![v,N,Z] numerator26_4) (Recon.PolynomialCircuit.eval ![v,N,Z] denominator26_4) (Recon.PolynomialCircuit.eval ![v,N,Z] multiplier26_4) (Recon.PolynomialCircuit.eval ![v,N,Z] common26) (denominator_ne26_4 v N Z h) hc (common_product26_4 v N Z)
  have hs5 := Holonomic.FirstFluxCommonDenominator.fraction (Recon.PolynomialCircuit.eval ![v,N,Z] numerator26_5) (Recon.PolynomialCircuit.eval ![v,N,Z] denominator26_5) (Recon.PolynomialCircuit.eval ![v,N,Z] multiplier26_5) (Recon.PolynomialCircuit.eval ![v,N,Z] common26) (denominator_ne26_5 v N Z h) hc (common_product26_5 v N Z)
  have hs6 := Holonomic.FirstFluxCommonDenominator.fraction (Recon.PolynomialCircuit.eval ![v,N,Z] numerator26_6) (Recon.PolynomialCircuit.eval ![v,N,Z] denominator26_6) (Recon.PolynomialCircuit.eval ![v,N,Z] multiplier26_6) (Recon.PolynomialCircuit.eval ![v,N,Z] common26) (denominator_ne26_6 v N Z h) hc (common_product26_6 v N Z)
  have hs7 := Holonomic.FirstFluxCommonDenominator.fraction (Recon.PolynomialCircuit.eval ![v,N,Z] numerator26_7) (Recon.PolynomialCircuit.eval ![v,N,Z] denominator26_7) (Recon.PolynomialCircuit.eval ![v,N,Z] multiplier26_7) (Recon.PolynomialCircuit.eval ![v,N,Z] common26) (denominator_ne26_7 v N Z h) hc (common_product26_7 v N Z)
  have hs8 := Holonomic.FirstFluxCommonDenominator.fraction (Recon.PolynomialCircuit.eval ![v,N,Z] numerator26_8) (Recon.PolynomialCircuit.eval ![v,N,Z] denominator26_8) (Recon.PolynomialCircuit.eval ![v,N,Z] multiplier26_8) (Recon.PolynomialCircuit.eval ![v,N,Z] common26) (denominator_ne26_8 v N Z h) hc (common_product26_8 v N Z)
  rw [hs0,hs1,hs2,hs3,hs4,hs5,hs6,hs7,hs8]
  calc
    _ = (Recon.PolynomialCircuit.eval ![v,N,Z] combined26)/(Recon.PolynomialCircuit.eval ![v,N,Z] common26) := by
      simp only [combined26,Recon.PolynomialCircuit.eval]
      ring
    _ = 0 := by rw [combined26_zero,zero_div]
#print axioms fraction_sum_zero26
theorem common_ne28 (v N Z : K) (h : LowerRegular v N Z) : (Recon.PolynomialCircuit.eval ![v,N,Z] common28) ≠ 0 := by
  have he : (Recon.PolynomialCircuit.eval ![v,N,Z] common28) = ((8 : K)/(1 : K))*N^4*v^3*(-1+v^2*N)^1*(1+v^2*N)^1*(-1+v^4*N^2*Z)^1*(-1+2*Z)^1*(-1+v^3*N^2)^1*(1+v^3*N^2)^1 := by
    simp only [common28,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (8 : K)/(1 : K) ≠ 0) (pow_ne_zero 4 (by simpa [sub_eq_add_neg] using h.f0))) (pow_ne_zero 3 (by simpa [sub_eq_add_neg] using h.f1))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f2))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f3))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f4))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f5))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f6))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f7)))
#print axioms common_ne28
theorem denominator_ne28_0 (v N Z : K) (h : LowerRegular v N Z) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator28_0) ≠ 0 := by
  have he : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator28_0) = ((1 : K)/(1 : K))*N^2*v^1*(-1+v^2*N)^1*(1+v^2*N)^1*(-1+v^4*N^2*Z)^1*(-1+2*Z)^1*(-1+v^3*N^2)^1*(1+v^3*N^2)^1 := by
    simp only [denominator28_0,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K)/(1 : K) ≠ 0) (pow_ne_zero 2 (by simpa [sub_eq_add_neg] using h.f0))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f1))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f2))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f3))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f4))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f5))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f6))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f7)))
theorem common_product28_0 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator28_0)*(Recon.PolynomialCircuit.eval ![v,N,Z] multiplier28_0) = (Recon.PolynomialCircuit.eval ![v,N,Z] common28) := by
  have hh := clearing28_0_zero ![v,N,Z]
  apply sub_eq_zero.mp
  simpa only [clearing28_0,Recon.PolynomialCircuit.eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hh
#print axioms denominator_ne28_0
#print axioms common_product28_0
theorem denominator_ne28_1 (v N Z : K) (h : LowerRegular v N Z) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator28_1) ≠ 0 := by
  have he : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator28_1) = ((1 : K)/(1 : K))*N^4*v^3*(-1+v^2*N)^1*(1+v^2*N)^1*(-1+v^4*N^2*Z)^1*(-1+2*Z)^1*(-1+v^3*N^2)^1*(1+v^3*N^2)^1 := by
    simp only [denominator28_1,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K)/(1 : K) ≠ 0) (pow_ne_zero 4 (by simpa [sub_eq_add_neg] using h.f0))) (pow_ne_zero 3 (by simpa [sub_eq_add_neg] using h.f1))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f2))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f3))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f4))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f5))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f6))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f7)))
theorem common_product28_1 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator28_1)*(Recon.PolynomialCircuit.eval ![v,N,Z] multiplier28_1) = (Recon.PolynomialCircuit.eval ![v,N,Z] common28) := by
  have hh := clearing28_1_zero ![v,N,Z]
  apply sub_eq_zero.mp
  simpa only [clearing28_1,Recon.PolynomialCircuit.eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hh
#print axioms denominator_ne28_1
#print axioms common_product28_1
theorem denominator_ne28_2 (v N Z : K) (h : LowerRegular v N Z) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator28_2) ≠ 0 := by
  have he : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator28_2) = ((8 : K)/(1 : K))*N^4*v^3*(-1+v^2*N)^1*(1+v^2*N)^1*(-1+v^4*N^2*Z)^1*(-1+2*Z)^1*(-1+v^3*N^2)^1*(1+v^3*N^2)^1 := by
    simp only [denominator28_2,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (8 : K)/(1 : K) ≠ 0) (pow_ne_zero 4 (by simpa [sub_eq_add_neg] using h.f0))) (pow_ne_zero 3 (by simpa [sub_eq_add_neg] using h.f1))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f2))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f3))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f4))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f5))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f6))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f7)))
theorem common_product28_2 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator28_2)*(Recon.PolynomialCircuit.eval ![v,N,Z] multiplier28_2) = (Recon.PolynomialCircuit.eval ![v,N,Z] common28) := by
  have hh := clearing28_2_zero ![v,N,Z]
  apply sub_eq_zero.mp
  simpa only [clearing28_2,Recon.PolynomialCircuit.eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hh
#print axioms denominator_ne28_2
#print axioms common_product28_2
theorem fraction_sum_zero28 (v N Z : K) (h : LowerRegular v N Z) : (((0+(Recon.PolynomialCircuit.eval ![v,N,Z] numerator28_0)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator28_0))+(Recon.PolynomialCircuit.eval ![v,N,Z] numerator28_1)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator28_1))+(Recon.PolynomialCircuit.eval ![v,N,Z] numerator28_2)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator28_2)) = 0 := by
  have hc := common_ne28 v N Z h
  have hs0 := Holonomic.FirstFluxCommonDenominator.fraction (Recon.PolynomialCircuit.eval ![v,N,Z] numerator28_0) (Recon.PolynomialCircuit.eval ![v,N,Z] denominator28_0) (Recon.PolynomialCircuit.eval ![v,N,Z] multiplier28_0) (Recon.PolynomialCircuit.eval ![v,N,Z] common28) (denominator_ne28_0 v N Z h) hc (common_product28_0 v N Z)
  have hs1 := Holonomic.FirstFluxCommonDenominator.fraction (Recon.PolynomialCircuit.eval ![v,N,Z] numerator28_1) (Recon.PolynomialCircuit.eval ![v,N,Z] denominator28_1) (Recon.PolynomialCircuit.eval ![v,N,Z] multiplier28_1) (Recon.PolynomialCircuit.eval ![v,N,Z] common28) (denominator_ne28_1 v N Z h) hc (common_product28_1 v N Z)
  have hs2 := Holonomic.FirstFluxCommonDenominator.fraction (Recon.PolynomialCircuit.eval ![v,N,Z] numerator28_2) (Recon.PolynomialCircuit.eval ![v,N,Z] denominator28_2) (Recon.PolynomialCircuit.eval ![v,N,Z] multiplier28_2) (Recon.PolynomialCircuit.eval ![v,N,Z] common28) (denominator_ne28_2 v N Z h) hc (common_product28_2 v N Z)
  rw [hs0,hs1,hs2]
  calc
    _ = (Recon.PolynomialCircuit.eval ![v,N,Z] combined28)/(Recon.PolynomialCircuit.eval ![v,N,Z] common28) := by
      simp only [combined28,Recon.PolynomialCircuit.eval]
      ring
    _ = 0 := by rw [combined28_zero,zero_div]
#print axioms fraction_sum_zero28
theorem common_ne30 (v N Z : K) (h : LowerRegular v N Z) : (Recon.PolynomialCircuit.eval ![v,N,Z] common30) ≠ 0 := by
  have he : (Recon.PolynomialCircuit.eval ![v,N,Z] common30) = ((16 : K)/(1 : K))*N^4*v^3*(-1+v^2*N)^2*(1+v^2*N)^2*(-1+v^4*N^2*Z)^1*(-1+2*Z)^1*(-1+v^3*N^2)^2*(1+v^3*N^2)^2*(v*N-1)^1*(v*N+1)^1 := by
    simp only [common30,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (16 : K)/(1 : K) ≠ 0) (pow_ne_zero 4 (by simpa [sub_eq_add_neg] using h.f0))) (pow_ne_zero 3 (by simpa [sub_eq_add_neg] using h.f1))) (pow_ne_zero 2 (by simpa [sub_eq_add_neg] using h.f2))) (pow_ne_zero 2 (by simpa [sub_eq_add_neg] using h.f3))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f4))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f5))) (pow_ne_zero 2 (by simpa [sub_eq_add_neg] using h.f6))) (pow_ne_zero 2 (by simpa [sub_eq_add_neg] using h.f7))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f11))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f12)))
#print axioms common_ne30
theorem denominator_ne30_0 (v N Z : K) (h : LowerRegular v N Z) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator30_0) ≠ 0 := by
  have he : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator30_0) = ((-1 : K)/(1 : K))*(-1+v^2*N)^2*(1+v^2*N)^2*(-1+v^4*N^2*Z)^1*(-1+2*Z)^1*(-1+v^3*N^2)^2*(1+v^3*N^2)^2*(v*N-1)^1*(v*N+1)^1 := by
    simp only [denominator30_0,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K)/(1 : K) ≠ 0) (pow_ne_zero 2 (by simpa [sub_eq_add_neg] using h.f2))) (pow_ne_zero 2 (by simpa [sub_eq_add_neg] using h.f3))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f4))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f5))) (pow_ne_zero 2 (by simpa [sub_eq_add_neg] using h.f6))) (pow_ne_zero 2 (by simpa [sub_eq_add_neg] using h.f7))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f11))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f12)))
theorem common_product30_0 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator30_0)*(Recon.PolynomialCircuit.eval ![v,N,Z] multiplier30_0) = (Recon.PolynomialCircuit.eval ![v,N,Z] common30) := by
  have hh := clearing30_0_zero ![v,N,Z]
  apply sub_eq_zero.mp
  simpa only [clearing30_0,Recon.PolynomialCircuit.eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hh
#print axioms denominator_ne30_0
#print axioms common_product30_0
theorem denominator_ne30_1 (v N Z : K) (h : LowerRegular v N Z) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator30_1) ≠ 0 := by
  have he : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator30_1) = ((-1 : K)/(1 : K))*N^2*v^1*(-1+v^2*N)^2*(1+v^2*N)^2*(-1+v^4*N^2*Z)^1*(-1+2*Z)^1*(-1+v^3*N^2)^2*(1+v^3*N^2)^2*(v*N-1)^1*(v*N+1)^1 := by
    simp only [denominator30_1,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K)/(1 : K) ≠ 0) (pow_ne_zero 2 (by simpa [sub_eq_add_neg] using h.f0))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f1))) (pow_ne_zero 2 (by simpa [sub_eq_add_neg] using h.f2))) (pow_ne_zero 2 (by simpa [sub_eq_add_neg] using h.f3))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f4))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f5))) (pow_ne_zero 2 (by simpa [sub_eq_add_neg] using h.f6))) (pow_ne_zero 2 (by simpa [sub_eq_add_neg] using h.f7))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f11))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f12)))
theorem common_product30_1 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator30_1)*(Recon.PolynomialCircuit.eval ![v,N,Z] multiplier30_1) = (Recon.PolynomialCircuit.eval ![v,N,Z] common30) := by
  have hh := clearing30_1_zero ![v,N,Z]
  apply sub_eq_zero.mp
  simpa only [clearing30_1,Recon.PolynomialCircuit.eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hh
#print axioms denominator_ne30_1
#print axioms common_product30_1
theorem denominator_ne30_2 (v N Z : K) (h : LowerRegular v N Z) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator30_2) ≠ 0 := by
  have he : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator30_2) = ((1 : K)/(1 : K))*N^4*v^3*(-1+v^2*N)^2*(1+v^2*N)^2*(-1+v^4*N^2*Z)^1*(-1+2*Z)^1*(-1+v^3*N^2)^2*(1+v^3*N^2)^2*(v*N-1)^1*(v*N+1)^1 := by
    simp only [denominator30_2,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K)/(1 : K) ≠ 0) (pow_ne_zero 4 (by simpa [sub_eq_add_neg] using h.f0))) (pow_ne_zero 3 (by simpa [sub_eq_add_neg] using h.f1))) (pow_ne_zero 2 (by simpa [sub_eq_add_neg] using h.f2))) (pow_ne_zero 2 (by simpa [sub_eq_add_neg] using h.f3))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f4))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f5))) (pow_ne_zero 2 (by simpa [sub_eq_add_neg] using h.f6))) (pow_ne_zero 2 (by simpa [sub_eq_add_neg] using h.f7))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f11))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f12)))
theorem common_product30_2 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator30_2)*(Recon.PolynomialCircuit.eval ![v,N,Z] multiplier30_2) = (Recon.PolynomialCircuit.eval ![v,N,Z] common30) := by
  have hh := clearing30_2_zero ![v,N,Z]
  apply sub_eq_zero.mp
  simpa only [clearing30_2,Recon.PolynomialCircuit.eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hh
#print axioms denominator_ne30_2
#print axioms common_product30_2
theorem denominator_ne30_3 (v N Z : K) (h : LowerRegular v N Z) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator30_3) ≠ 0 := by
  have he : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator30_3) = ((16 : K)/(1 : K))*N^4*v^3*(-1+v^2*N)^1*(1+v^2*N)^1*(-1+v^4*N^2*Z)^1*(-1+2*Z)^1*(-1+v^3*N^2)^2*(1+v^3*N^2)^2 := by
    simp only [denominator30_3,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (16 : K)/(1 : K) ≠ 0) (pow_ne_zero 4 (by simpa [sub_eq_add_neg] using h.f0))) (pow_ne_zero 3 (by simpa [sub_eq_add_neg] using h.f1))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f2))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f3))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f4))) (pow_ne_zero 1 (by simpa [sub_eq_add_neg] using h.f5))) (pow_ne_zero 2 (by simpa [sub_eq_add_neg] using h.f6))) (pow_ne_zero 2 (by simpa [sub_eq_add_neg] using h.f7)))
theorem common_product30_3 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator30_3)*(Recon.PolynomialCircuit.eval ![v,N,Z] multiplier30_3) = (Recon.PolynomialCircuit.eval ![v,N,Z] common30) := by
  have hh := clearing30_3_zero ![v,N,Z]
  apply sub_eq_zero.mp
  simpa only [clearing30_3,Recon.PolynomialCircuit.eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hh
#print axioms denominator_ne30_3
#print axioms common_product30_3
theorem fraction_sum_zero30 (v N Z : K) (h : LowerRegular v N Z) : ((((0+(Recon.PolynomialCircuit.eval ![v,N,Z] numerator30_0)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator30_0))+(Recon.PolynomialCircuit.eval ![v,N,Z] numerator30_1)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator30_1))+(Recon.PolynomialCircuit.eval ![v,N,Z] numerator30_2)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator30_2))+(Recon.PolynomialCircuit.eval ![v,N,Z] numerator30_3)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator30_3)) = 0 := by
  have hc := common_ne30 v N Z h
  have hs0 := Holonomic.FirstFluxCommonDenominator.fraction (Recon.PolynomialCircuit.eval ![v,N,Z] numerator30_0) (Recon.PolynomialCircuit.eval ![v,N,Z] denominator30_0) (Recon.PolynomialCircuit.eval ![v,N,Z] multiplier30_0) (Recon.PolynomialCircuit.eval ![v,N,Z] common30) (denominator_ne30_0 v N Z h) hc (common_product30_0 v N Z)
  have hs1 := Holonomic.FirstFluxCommonDenominator.fraction (Recon.PolynomialCircuit.eval ![v,N,Z] numerator30_1) (Recon.PolynomialCircuit.eval ![v,N,Z] denominator30_1) (Recon.PolynomialCircuit.eval ![v,N,Z] multiplier30_1) (Recon.PolynomialCircuit.eval ![v,N,Z] common30) (denominator_ne30_1 v N Z h) hc (common_product30_1 v N Z)
  have hs2 := Holonomic.FirstFluxCommonDenominator.fraction (Recon.PolynomialCircuit.eval ![v,N,Z] numerator30_2) (Recon.PolynomialCircuit.eval ![v,N,Z] denominator30_2) (Recon.PolynomialCircuit.eval ![v,N,Z] multiplier30_2) (Recon.PolynomialCircuit.eval ![v,N,Z] common30) (denominator_ne30_2 v N Z h) hc (common_product30_2 v N Z)
  have hs3 := Holonomic.FirstFluxCommonDenominator.fraction (Recon.PolynomialCircuit.eval ![v,N,Z] numerator30_3) (Recon.PolynomialCircuit.eval ![v,N,Z] denominator30_3) (Recon.PolynomialCircuit.eval ![v,N,Z] multiplier30_3) (Recon.PolynomialCircuit.eval ![v,N,Z] common30) (denominator_ne30_3 v N Z h) hc (common_product30_3 v N Z)
  rw [hs0,hs1,hs2,hs3]
  calc
    _ = (Recon.PolynomialCircuit.eval ![v,N,Z] combined30)/(Recon.PolynomialCircuit.eval ![v,N,Z] common30) := by
      simp only [combined30,Recon.PolynomialCircuit.eval]
      ring
    _ = 0 := by rw [combined30_zero,zero_div]
#print axioms fraction_sum_zero30
end
end JonesRec.Skein.K811PhysicalColorLowerSharedFractions
