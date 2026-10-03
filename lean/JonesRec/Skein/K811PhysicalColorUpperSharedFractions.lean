import JonesRec.Skein.K811PhysicalColorUpperSharedPolynomial
import JonesRec.Holonomic.FirstFluxCommonDenominator
namespace JonesRec.Skein.K811PhysicalColorUpperSharedFractions
open K811PhysicalColorUpperSharedPolynomial
set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable section
variable {K : Type*} [Field K] [Algebra ℚ K]
local instance : CharZero K := algebraRat.charZero K
def factor0 : Recon.PolynomialCircuit.Expr 3 := (.add (.int 0) (.mul (.int (1)) (.pow (.var 1) 1)))
def factor1 : Recon.PolynomialCircuit.Expr 3 := (.add (.int 0) (.mul (.int (1)) (.pow (.var 0) 1)))
def factor2 : Recon.PolynomialCircuit.Expr 3 := (.add (.add (.int 0) (.int (-1))) (.mul (.mul (.int (1)) (.pow (.var 0) 2)) (.pow (.var 1) 1)))
def factor3 : Recon.PolynomialCircuit.Expr 3 := (.add (.add (.int 0) (.int (1))) (.mul (.mul (.int (1)) (.pow (.var 0) 2)) (.pow (.var 1) 1)))
def factor4 : Recon.PolynomialCircuit.Expr 3 := (.add (.add (.int 0) (.int (-1))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 4)) (.pow (.var 1) 2)) (.pow (.var 2) 1)))
def factor5 : Recon.PolynomialCircuit.Expr 3 := (.add (.add (.int 0) (.int (-1))) (.mul (.int (2)) (.pow (.var 2) 1)))
def factor6 : Recon.PolynomialCircuit.Expr 3 := (.add (.add (.int 0) (.int (-1))) (.mul (.mul (.int (1)) (.pow (.var 0) 3)) (.pow (.var 1) 2)))
def factor7 : Recon.PolynomialCircuit.Expr 3 := (.add (.add (.int 0) (.int (1))) (.mul (.mul (.int (1)) (.pow (.var 0) 3)) (.pow (.var 1) 2)))
def factor8 : Recon.PolynomialCircuit.Expr 3 := (.add (.add (.add (.int 0) (.int (1))) (.mul (.int (-1)) (.pow (.var 0) 2))) (.mul (.mul (.int (1)) (.pow (.var 0) 4)) (.pow (.var 1) 2)))
def factor9 : Recon.PolynomialCircuit.Expr 3 := (.add (.add (.add (.add (.int 0) (.int (1))) (.mul (.int (-1)) (.pow (.var 1) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 2)) (.pow (.var 1) 2))) (.mul (.mul (.int (1)) (.pow (.var 0) 4)) (.pow (.var 1) 4)))
def factor10 : Recon.PolynomialCircuit.Expr 3 := (.add (.add (.int 0) (.int (-2))) (.mul (.mul (.int (1)) (.pow (.var 0) 4)) (.pow (.var 1) 2)))
def factor11 : Recon.PolynomialCircuit.Expr 3 := (.add (.add (.int 0) (.int (-1))) (.mul (.mul (.int (1)) (.pow (.var 0) 1)) (.pow (.var 1) 1)))
def factor12 : Recon.PolynomialCircuit.Expr 3 := (.add (.add (.int 0) (.int (1))) (.mul (.mul (.int (1)) (.pow (.var 0) 1)) (.pow (.var 1) 1)))
def factor13 : Recon.PolynomialCircuit.Expr 3 := (.add (.add (.int 0) (.int (-1))) (.mul (.int (1)) (.pow (.var 0) 1)))
def factor14 : Recon.PolynomialCircuit.Expr 3 := (.add (.add (.int 0) (.int (1))) (.mul (.int (1)) (.pow (.var 0) 1)))
def factor15 : Recon.PolynomialCircuit.Expr 3 := (.add (.add (.int 0) (.int (1))) (.mul (.mul (.int (1)) (.pow (.var 0) 2)) (.pow (.var 1) 2)))
def factor16 : Recon.PolynomialCircuit.Expr 3 := (.add (.add (.int 0) (.mul (.int (-1)) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 2)) (.pow (.var 1) 2)))
structure UpperRegular (v N Z : K) : Prop where
  f0 : (Recon.PolynomialCircuit.eval ![v,N,Z] factor0) ≠ 0
  f1 : (Recon.PolynomialCircuit.eval ![v,N,Z] factor1) ≠ 0
  f2 : (Recon.PolynomialCircuit.eval ![v,N,Z] factor2) ≠ 0
  f3 : (Recon.PolynomialCircuit.eval ![v,N,Z] factor3) ≠ 0
  f4 : (Recon.PolynomialCircuit.eval ![v,N,Z] factor4) ≠ 0
  f5 : (Recon.PolynomialCircuit.eval ![v,N,Z] factor5) ≠ 0
  f6 : (Recon.PolynomialCircuit.eval ![v,N,Z] factor6) ≠ 0
  f7 : (Recon.PolynomialCircuit.eval ![v,N,Z] factor7) ≠ 0
  f8 : (Recon.PolynomialCircuit.eval ![v,N,Z] factor8) ≠ 0
  f9 : (Recon.PolynomialCircuit.eval ![v,N,Z] factor9) ≠ 0
  f10 : (Recon.PolynomialCircuit.eval ![v,N,Z] factor10) ≠ 0
  f11 : (Recon.PolynomialCircuit.eval ![v,N,Z] factor11) ≠ 0
  f12 : (Recon.PolynomialCircuit.eval ![v,N,Z] factor12) ≠ 0
  f13 : (Recon.PolynomialCircuit.eval ![v,N,Z] factor13) ≠ 0
  f14 : (Recon.PolynomialCircuit.eval ![v,N,Z] factor14) ≠ 0
  f15 : (Recon.PolynomialCircuit.eval ![v,N,Z] factor15) ≠ 0
  f16 : (Recon.PolynomialCircuit.eval ![v,N,Z] factor16) ≠ 0
theorem common_ne0 (v N Z : K) (h : UpperRegular v N Z) : (Recon.PolynomialCircuit.eval ![v,N,Z] common0) ≠ 0 := by
  have he : (Recon.PolynomialCircuit.eval ![v,N,Z] common0) = ((1 : K)/(1 : K))*(Recon.PolynomialCircuit.eval ![v,N,Z] factor0)^8*(Recon.PolynomialCircuit.eval ![v,N,Z] factor1)^10*(Recon.PolynomialCircuit.eval ![v,N,Z] factor2)^2*(Recon.PolynomialCircuit.eval ![v,N,Z] factor3)^2*(Recon.PolynomialCircuit.eval ![v,N,Z] factor4)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor8)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor13)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor14)^1 := by
    simp only [common0,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,factor0,factor1,factor2,factor3,factor4,factor5,factor6,factor7,factor8,factor9,factor10,factor11,factor12,factor13,factor14,factor15,factor16] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K)/(1 : K) ≠ 0) (pow_ne_zero 8 h.f0)) (pow_ne_zero 10 h.f1)) (pow_ne_zero 2 h.f2)) (pow_ne_zero 2 h.f3)) (pow_ne_zero 1 h.f4)) (pow_ne_zero 1 h.f8)) (pow_ne_zero 1 h.f13)) (pow_ne_zero 1 h.f14))
#print axioms common_ne0
theorem denominator_ne0_0 (v N Z : K) (h : UpperRegular v N Z) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator0_0) ≠ 0 := by
  have he : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator0_0) = ((-1 : K)/(1 : K))*(Recon.PolynomialCircuit.eval ![v,N,Z] factor0)^8*(Recon.PolynomialCircuit.eval ![v,N,Z] factor1)^10*(Recon.PolynomialCircuit.eval ![v,N,Z] factor2)^2*(Recon.PolynomialCircuit.eval ![v,N,Z] factor3)^2*(Recon.PolynomialCircuit.eval ![v,N,Z] factor4)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor8)^1 := by
    simp only [denominator0_0,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,factor0,factor1,factor2,factor3,factor4,factor5,factor6,factor7,factor8,factor9,factor10,factor11,factor12,factor13,factor14,factor15,factor16] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K)/(1 : K) ≠ 0) (pow_ne_zero 8 h.f0)) (pow_ne_zero 10 h.f1)) (pow_ne_zero 2 h.f2)) (pow_ne_zero 2 h.f3)) (pow_ne_zero 1 h.f4)) (pow_ne_zero 1 h.f8))
theorem common_product0_0 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator0_0)*(Recon.PolynomialCircuit.eval ![v,N,Z] multiplier0_0) = (Recon.PolynomialCircuit.eval ![v,N,Z] common0) := by
  have hh := clearing0_0_zero ![v,N,Z]
  apply sub_eq_zero.mp
  simpa only [clearing0_0,Recon.PolynomialCircuit.eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hh
#print axioms denominator_ne0_0
#print axioms common_product0_0
theorem denominator_ne0_1 (v N Z : K) (h : UpperRegular v N Z) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator0_1) ≠ 0 := by
  have he : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator0_1) = ((1 : K)/(1 : K))*(Recon.PolynomialCircuit.eval ![v,N,Z] factor0)^6*(Recon.PolynomialCircuit.eval ![v,N,Z] factor1)^10*(Recon.PolynomialCircuit.eval ![v,N,Z] factor2)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor3)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor4)^1 := by
    simp only [denominator0_1,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,factor0,factor1,factor2,factor3,factor4,factor5,factor6,factor7,factor8,factor9,factor10,factor11,factor12,factor13,factor14,factor15,factor16] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K)/(1 : K) ≠ 0) (pow_ne_zero 6 h.f0)) (pow_ne_zero 10 h.f1)) (pow_ne_zero 1 h.f2)) (pow_ne_zero 1 h.f3)) (pow_ne_zero 1 h.f4))
theorem common_product0_1 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator0_1)*(Recon.PolynomialCircuit.eval ![v,N,Z] multiplier0_1) = (Recon.PolynomialCircuit.eval ![v,N,Z] common0) := by
  have hh := clearing0_1_zero ![v,N,Z]
  apply sub_eq_zero.mp
  simpa only [clearing0_1,Recon.PolynomialCircuit.eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hh
#print axioms denominator_ne0_1
#print axioms common_product0_1
theorem denominator_ne0_2 (v N Z : K) (h : UpperRegular v N Z) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator0_2) ≠ 0 := by
  have he : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator0_2) = ((1 : K)/(1 : K))*(Recon.PolynomialCircuit.eval ![v,N,Z] factor0)^6*(Recon.PolynomialCircuit.eval ![v,N,Z] factor1)^10*(Recon.PolynomialCircuit.eval ![v,N,Z] factor2)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor3)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor4)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor8)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor13)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor14)^1 := by
    simp only [denominator0_2,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,factor0,factor1,factor2,factor3,factor4,factor5,factor6,factor7,factor8,factor9,factor10,factor11,factor12,factor13,factor14,factor15,factor16] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K)/(1 : K) ≠ 0) (pow_ne_zero 6 h.f0)) (pow_ne_zero 10 h.f1)) (pow_ne_zero 1 h.f2)) (pow_ne_zero 1 h.f3)) (pow_ne_zero 1 h.f4)) (pow_ne_zero 1 h.f8)) (pow_ne_zero 1 h.f13)) (pow_ne_zero 1 h.f14))
theorem common_product0_2 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator0_2)*(Recon.PolynomialCircuit.eval ![v,N,Z] multiplier0_2) = (Recon.PolynomialCircuit.eval ![v,N,Z] common0) := by
  have hh := clearing0_2_zero ![v,N,Z]
  apply sub_eq_zero.mp
  simpa only [clearing0_2,Recon.PolynomialCircuit.eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hh
#print axioms denominator_ne0_2
#print axioms common_product0_2
theorem denominator_ne0_3 (v N Z : K) (h : UpperRegular v N Z) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator0_3) ≠ 0 := by
  have he : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator0_3) = ((-1 : K)/(1 : K))*(Recon.PolynomialCircuit.eval ![v,N,Z] factor0)^8*(Recon.PolynomialCircuit.eval ![v,N,Z] factor1)^10*(Recon.PolynomialCircuit.eval ![v,N,Z] factor2)^2*(Recon.PolynomialCircuit.eval ![v,N,Z] factor3)^2*(Recon.PolynomialCircuit.eval ![v,N,Z] factor4)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor8)^1 := by
    simp only [denominator0_3,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,factor0,factor1,factor2,factor3,factor4,factor5,factor6,factor7,factor8,factor9,factor10,factor11,factor12,factor13,factor14,factor15,factor16] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K)/(1 : K) ≠ 0) (pow_ne_zero 8 h.f0)) (pow_ne_zero 10 h.f1)) (pow_ne_zero 2 h.f2)) (pow_ne_zero 2 h.f3)) (pow_ne_zero 1 h.f4)) (pow_ne_zero 1 h.f8))
theorem common_product0_3 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator0_3)*(Recon.PolynomialCircuit.eval ![v,N,Z] multiplier0_3) = (Recon.PolynomialCircuit.eval ![v,N,Z] common0) := by
  have hh := clearing0_3_zero ![v,N,Z]
  apply sub_eq_zero.mp
  simpa only [clearing0_3,Recon.PolynomialCircuit.eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hh
#print axioms denominator_ne0_3
#print axioms common_product0_3
theorem fraction_sum_zero0 (v N Z : K) (h : UpperRegular v N Z) : ((((0+(Recon.PolynomialCircuit.eval ![v,N,Z] numerator0_0)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator0_0))+(Recon.PolynomialCircuit.eval ![v,N,Z] numerator0_1)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator0_1))+(Recon.PolynomialCircuit.eval ![v,N,Z] numerator0_2)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator0_2))+(Recon.PolynomialCircuit.eval ![v,N,Z] numerator0_3)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator0_3)) = 0 := by
  have hc := common_ne0 v N Z h
  have hs0 := Holonomic.FirstFluxCommonDenominator.fraction (Recon.PolynomialCircuit.eval ![v,N,Z] numerator0_0) (Recon.PolynomialCircuit.eval ![v,N,Z] denominator0_0) (Recon.PolynomialCircuit.eval ![v,N,Z] multiplier0_0) (Recon.PolynomialCircuit.eval ![v,N,Z] common0) (denominator_ne0_0 v N Z h) hc (common_product0_0 v N Z)
  have hs1 := Holonomic.FirstFluxCommonDenominator.fraction (Recon.PolynomialCircuit.eval ![v,N,Z] numerator0_1) (Recon.PolynomialCircuit.eval ![v,N,Z] denominator0_1) (Recon.PolynomialCircuit.eval ![v,N,Z] multiplier0_1) (Recon.PolynomialCircuit.eval ![v,N,Z] common0) (denominator_ne0_1 v N Z h) hc (common_product0_1 v N Z)
  have hs2 := Holonomic.FirstFluxCommonDenominator.fraction (Recon.PolynomialCircuit.eval ![v,N,Z] numerator0_2) (Recon.PolynomialCircuit.eval ![v,N,Z] denominator0_2) (Recon.PolynomialCircuit.eval ![v,N,Z] multiplier0_2) (Recon.PolynomialCircuit.eval ![v,N,Z] common0) (denominator_ne0_2 v N Z h) hc (common_product0_2 v N Z)
  have hs3 := Holonomic.FirstFluxCommonDenominator.fraction (Recon.PolynomialCircuit.eval ![v,N,Z] numerator0_3) (Recon.PolynomialCircuit.eval ![v,N,Z] denominator0_3) (Recon.PolynomialCircuit.eval ![v,N,Z] multiplier0_3) (Recon.PolynomialCircuit.eval ![v,N,Z] common0) (denominator_ne0_3 v N Z h) hc (common_product0_3 v N Z)
  rw [hs0,hs1,hs2,hs3]
  calc
    _ = (Recon.PolynomialCircuit.eval ![v,N,Z] combined0)/(Recon.PolynomialCircuit.eval ![v,N,Z] common0) := by
      simp only [combined0,Recon.PolynomialCircuit.eval]
      ring
    _ = 0 := by rw [combined0_zero,zero_div]
#print axioms fraction_sum_zero0
theorem common_ne1 (v N Z : K) (h : UpperRegular v N Z) : (Recon.PolynomialCircuit.eval ![v,N,Z] common1) ≠ 0 := by
  have he : (Recon.PolynomialCircuit.eval ![v,N,Z] common1) = ((1 : K)/(1 : K))*(Recon.PolynomialCircuit.eval ![v,N,Z] factor0)^8*(Recon.PolynomialCircuit.eval ![v,N,Z] factor1)^10*(Recon.PolynomialCircuit.eval ![v,N,Z] factor2)^2*(Recon.PolynomialCircuit.eval ![v,N,Z] factor3)^2*(Recon.PolynomialCircuit.eval ![v,N,Z] factor4)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor8)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor13)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor14)^1 := by
    simp only [common1,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,factor0,factor1,factor2,factor3,factor4,factor5,factor6,factor7,factor8,factor9,factor10,factor11,factor12,factor13,factor14,factor15,factor16] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K)/(1 : K) ≠ 0) (pow_ne_zero 8 h.f0)) (pow_ne_zero 10 h.f1)) (pow_ne_zero 2 h.f2)) (pow_ne_zero 2 h.f3)) (pow_ne_zero 1 h.f4)) (pow_ne_zero 1 h.f8)) (pow_ne_zero 1 h.f13)) (pow_ne_zero 1 h.f14))
#print axioms common_ne1
theorem denominator_ne1_0 (v N Z : K) (h : UpperRegular v N Z) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator1_0) ≠ 0 := by
  have he : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator1_0) = ((1 : K)/(1 : K))*(Recon.PolynomialCircuit.eval ![v,N,Z] factor0)^8*(Recon.PolynomialCircuit.eval ![v,N,Z] factor1)^10*(Recon.PolynomialCircuit.eval ![v,N,Z] factor2)^2*(Recon.PolynomialCircuit.eval ![v,N,Z] factor3)^2*(Recon.PolynomialCircuit.eval ![v,N,Z] factor4)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor8)^1 := by
    simp only [denominator1_0,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,factor0,factor1,factor2,factor3,factor4,factor5,factor6,factor7,factor8,factor9,factor10,factor11,factor12,factor13,factor14,factor15,factor16] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K)/(1 : K) ≠ 0) (pow_ne_zero 8 h.f0)) (pow_ne_zero 10 h.f1)) (pow_ne_zero 2 h.f2)) (pow_ne_zero 2 h.f3)) (pow_ne_zero 1 h.f4)) (pow_ne_zero 1 h.f8))
theorem common_product1_0 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator1_0)*(Recon.PolynomialCircuit.eval ![v,N,Z] multiplier1_0) = (Recon.PolynomialCircuit.eval ![v,N,Z] common1) := by
  have hh := clearing1_0_zero ![v,N,Z]
  apply sub_eq_zero.mp
  simpa only [clearing1_0,Recon.PolynomialCircuit.eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hh
#print axioms denominator_ne1_0
#print axioms common_product1_0
theorem denominator_ne1_1 (v N Z : K) (h : UpperRegular v N Z) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator1_1) ≠ 0 := by
  have he : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator1_1) = ((1 : K)/(1 : K))*(Recon.PolynomialCircuit.eval ![v,N,Z] factor0)^6*(Recon.PolynomialCircuit.eval ![v,N,Z] factor1)^10*(Recon.PolynomialCircuit.eval ![v,N,Z] factor2)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor3)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor4)^1 := by
    simp only [denominator1_1,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,factor0,factor1,factor2,factor3,factor4,factor5,factor6,factor7,factor8,factor9,factor10,factor11,factor12,factor13,factor14,factor15,factor16] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K)/(1 : K) ≠ 0) (pow_ne_zero 6 h.f0)) (pow_ne_zero 10 h.f1)) (pow_ne_zero 1 h.f2)) (pow_ne_zero 1 h.f3)) (pow_ne_zero 1 h.f4))
theorem common_product1_1 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator1_1)*(Recon.PolynomialCircuit.eval ![v,N,Z] multiplier1_1) = (Recon.PolynomialCircuit.eval ![v,N,Z] common1) := by
  have hh := clearing1_1_zero ![v,N,Z]
  apply sub_eq_zero.mp
  simpa only [clearing1_1,Recon.PolynomialCircuit.eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hh
#print axioms denominator_ne1_1
#print axioms common_product1_1
theorem denominator_ne1_2 (v N Z : K) (h : UpperRegular v N Z) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator1_2) ≠ 0 := by
  have he : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator1_2) = ((1 : K)/(1 : K))*(Recon.PolynomialCircuit.eval ![v,N,Z] factor0)^6*(Recon.PolynomialCircuit.eval ![v,N,Z] factor1)^10*(Recon.PolynomialCircuit.eval ![v,N,Z] factor2)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor3)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor4)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor8)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor13)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor14)^1 := by
    simp only [denominator1_2,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,factor0,factor1,factor2,factor3,factor4,factor5,factor6,factor7,factor8,factor9,factor10,factor11,factor12,factor13,factor14,factor15,factor16] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K)/(1 : K) ≠ 0) (pow_ne_zero 6 h.f0)) (pow_ne_zero 10 h.f1)) (pow_ne_zero 1 h.f2)) (pow_ne_zero 1 h.f3)) (pow_ne_zero 1 h.f4)) (pow_ne_zero 1 h.f8)) (pow_ne_zero 1 h.f13)) (pow_ne_zero 1 h.f14))
theorem common_product1_2 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator1_2)*(Recon.PolynomialCircuit.eval ![v,N,Z] multiplier1_2) = (Recon.PolynomialCircuit.eval ![v,N,Z] common1) := by
  have hh := clearing1_2_zero ![v,N,Z]
  apply sub_eq_zero.mp
  simpa only [clearing1_2,Recon.PolynomialCircuit.eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hh
#print axioms denominator_ne1_2
#print axioms common_product1_2
theorem denominator_ne1_3 (v N Z : K) (h : UpperRegular v N Z) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator1_3) ≠ 0 := by
  have he : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator1_3) = ((-1 : K)/(1 : K))*(Recon.PolynomialCircuit.eval ![v,N,Z] factor0)^8*(Recon.PolynomialCircuit.eval ![v,N,Z] factor1)^10*(Recon.PolynomialCircuit.eval ![v,N,Z] factor2)^2*(Recon.PolynomialCircuit.eval ![v,N,Z] factor3)^2*(Recon.PolynomialCircuit.eval ![v,N,Z] factor4)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor8)^1 := by
    simp only [denominator1_3,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,factor0,factor1,factor2,factor3,factor4,factor5,factor6,factor7,factor8,factor9,factor10,factor11,factor12,factor13,factor14,factor15,factor16] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K)/(1 : K) ≠ 0) (pow_ne_zero 8 h.f0)) (pow_ne_zero 10 h.f1)) (pow_ne_zero 2 h.f2)) (pow_ne_zero 2 h.f3)) (pow_ne_zero 1 h.f4)) (pow_ne_zero 1 h.f8))
theorem common_product1_3 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator1_3)*(Recon.PolynomialCircuit.eval ![v,N,Z] multiplier1_3) = (Recon.PolynomialCircuit.eval ![v,N,Z] common1) := by
  have hh := clearing1_3_zero ![v,N,Z]
  apply sub_eq_zero.mp
  simpa only [clearing1_3,Recon.PolynomialCircuit.eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hh
#print axioms denominator_ne1_3
#print axioms common_product1_3
theorem fraction_sum_zero1 (v N Z : K) (h : UpperRegular v N Z) : ((((0+(Recon.PolynomialCircuit.eval ![v,N,Z] numerator1_0)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator1_0))+(Recon.PolynomialCircuit.eval ![v,N,Z] numerator1_1)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator1_1))+(Recon.PolynomialCircuit.eval ![v,N,Z] numerator1_2)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator1_2))+(Recon.PolynomialCircuit.eval ![v,N,Z] numerator1_3)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator1_3)) = 0 := by
  have hc := common_ne1 v N Z h
  have hs0 := Holonomic.FirstFluxCommonDenominator.fraction (Recon.PolynomialCircuit.eval ![v,N,Z] numerator1_0) (Recon.PolynomialCircuit.eval ![v,N,Z] denominator1_0) (Recon.PolynomialCircuit.eval ![v,N,Z] multiplier1_0) (Recon.PolynomialCircuit.eval ![v,N,Z] common1) (denominator_ne1_0 v N Z h) hc (common_product1_0 v N Z)
  have hs1 := Holonomic.FirstFluxCommonDenominator.fraction (Recon.PolynomialCircuit.eval ![v,N,Z] numerator1_1) (Recon.PolynomialCircuit.eval ![v,N,Z] denominator1_1) (Recon.PolynomialCircuit.eval ![v,N,Z] multiplier1_1) (Recon.PolynomialCircuit.eval ![v,N,Z] common1) (denominator_ne1_1 v N Z h) hc (common_product1_1 v N Z)
  have hs2 := Holonomic.FirstFluxCommonDenominator.fraction (Recon.PolynomialCircuit.eval ![v,N,Z] numerator1_2) (Recon.PolynomialCircuit.eval ![v,N,Z] denominator1_2) (Recon.PolynomialCircuit.eval ![v,N,Z] multiplier1_2) (Recon.PolynomialCircuit.eval ![v,N,Z] common1) (denominator_ne1_2 v N Z h) hc (common_product1_2 v N Z)
  have hs3 := Holonomic.FirstFluxCommonDenominator.fraction (Recon.PolynomialCircuit.eval ![v,N,Z] numerator1_3) (Recon.PolynomialCircuit.eval ![v,N,Z] denominator1_3) (Recon.PolynomialCircuit.eval ![v,N,Z] multiplier1_3) (Recon.PolynomialCircuit.eval ![v,N,Z] common1) (denominator_ne1_3 v N Z h) hc (common_product1_3 v N Z)
  rw [hs0,hs1,hs2,hs3]
  calc
    _ = (Recon.PolynomialCircuit.eval ![v,N,Z] combined1)/(Recon.PolynomialCircuit.eval ![v,N,Z] common1) := by
      simp only [combined1,Recon.PolynomialCircuit.eval]
      ring
    _ = 0 := by rw [combined1_zero,zero_div]
#print axioms fraction_sum_zero1
theorem common_ne2 (v N Z : K) (h : UpperRegular v N Z) : (Recon.PolynomialCircuit.eval ![v,N,Z] common2) ≠ 0 := by
  have he : (Recon.PolynomialCircuit.eval ![v,N,Z] common2) = ((1 : K)/(1 : K)) := by
    simp only [common2,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,factor0,factor1,factor2,factor3,factor4,factor5,factor6,factor7,factor8,factor9,factor10,factor11,factor12,factor13,factor14,factor15,factor16] <;> ring
  rw [he]
  exact (by norm_num : (1 : K)/(1 : K) ≠ 0)
#print axioms common_ne2
theorem denominator_ne2_0 (v N Z : K) (h : UpperRegular v N Z) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator2_0) ≠ 0 := by
  have he : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator2_0) = ((1 : K)/(1 : K)) := by
    simp only [denominator2_0,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,factor0,factor1,factor2,factor3,factor4,factor5,factor6,factor7,factor8,factor9,factor10,factor11,factor12,factor13,factor14,factor15,factor16] <;> ring
  rw [he]
  exact (by norm_num : (1 : K)/(1 : K) ≠ 0)
theorem common_product2_0 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator2_0)*(Recon.PolynomialCircuit.eval ![v,N,Z] multiplier2_0) = (Recon.PolynomialCircuit.eval ![v,N,Z] common2) := by
  have hh := clearing2_0_zero ![v,N,Z]
  apply sub_eq_zero.mp
  simpa only [clearing2_0,Recon.PolynomialCircuit.eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hh
#print axioms denominator_ne2_0
#print axioms common_product2_0
theorem fraction_sum_zero2 (v N Z : K) (h : UpperRegular v N Z) : (0+(Recon.PolynomialCircuit.eval ![v,N,Z] numerator2_0)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator2_0)) = 0 := by
  have hc := common_ne2 v N Z h
  have hs0 := Holonomic.FirstFluxCommonDenominator.fraction (Recon.PolynomialCircuit.eval ![v,N,Z] numerator2_0) (Recon.PolynomialCircuit.eval ![v,N,Z] denominator2_0) (Recon.PolynomialCircuit.eval ![v,N,Z] multiplier2_0) (Recon.PolynomialCircuit.eval ![v,N,Z] common2) (denominator_ne2_0 v N Z h) hc (common_product2_0 v N Z)
  rw [hs0]
  calc
    _ = (Recon.PolynomialCircuit.eval ![v,N,Z] combined2)/(Recon.PolynomialCircuit.eval ![v,N,Z] common2) := by
      simp only [combined2,Recon.PolynomialCircuit.eval]
      ring
    _ = 0 := by rw [combined2_zero,zero_div]
#print axioms fraction_sum_zero2
theorem common_ne3 (v N Z : K) (h : UpperRegular v N Z) : (Recon.PolynomialCircuit.eval ![v,N,Z] common3) ≠ 0 := by
  have he : (Recon.PolynomialCircuit.eval ![v,N,Z] common3) = ((1 : K)/(1 : K)) := by
    simp only [common3,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,factor0,factor1,factor2,factor3,factor4,factor5,factor6,factor7,factor8,factor9,factor10,factor11,factor12,factor13,factor14,factor15,factor16] <;> ring
  rw [he]
  exact (by norm_num : (1 : K)/(1 : K) ≠ 0)
#print axioms common_ne3
theorem denominator_ne3_0 (v N Z : K) (h : UpperRegular v N Z) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator3_0) ≠ 0 := by
  have he : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator3_0) = ((1 : K)/(1 : K)) := by
    simp only [denominator3_0,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,factor0,factor1,factor2,factor3,factor4,factor5,factor6,factor7,factor8,factor9,factor10,factor11,factor12,factor13,factor14,factor15,factor16] <;> ring
  rw [he]
  exact (by norm_num : (1 : K)/(1 : K) ≠ 0)
theorem common_product3_0 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator3_0)*(Recon.PolynomialCircuit.eval ![v,N,Z] multiplier3_0) = (Recon.PolynomialCircuit.eval ![v,N,Z] common3) := by
  have hh := clearing3_0_zero ![v,N,Z]
  apply sub_eq_zero.mp
  simpa only [clearing3_0,Recon.PolynomialCircuit.eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hh
#print axioms denominator_ne3_0
#print axioms common_product3_0
theorem fraction_sum_zero3 (v N Z : K) (h : UpperRegular v N Z) : (0+(Recon.PolynomialCircuit.eval ![v,N,Z] numerator3_0)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator3_0)) = 0 := by
  have hc := common_ne3 v N Z h
  have hs0 := Holonomic.FirstFluxCommonDenominator.fraction (Recon.PolynomialCircuit.eval ![v,N,Z] numerator3_0) (Recon.PolynomialCircuit.eval ![v,N,Z] denominator3_0) (Recon.PolynomialCircuit.eval ![v,N,Z] multiplier3_0) (Recon.PolynomialCircuit.eval ![v,N,Z] common3) (denominator_ne3_0 v N Z h) hc (common_product3_0 v N Z)
  rw [hs0]
  calc
    _ = (Recon.PolynomialCircuit.eval ![v,N,Z] combined3)/(Recon.PolynomialCircuit.eval ![v,N,Z] common3) := by
      simp only [combined3,Recon.PolynomialCircuit.eval]
      ring
    _ = 0 := by rw [combined3_zero,zero_div]
#print axioms fraction_sum_zero3
theorem common_ne4 (v N Z : K) (h : UpperRegular v N Z) : (Recon.PolynomialCircuit.eval ![v,N,Z] common4) ≠ 0 := by
  have he : (Recon.PolynomialCircuit.eval ![v,N,Z] common4) = ((1 : K)/(1 : K))*(Recon.PolynomialCircuit.eval ![v,N,Z] factor0)^8*(Recon.PolynomialCircuit.eval ![v,N,Z] factor1)^10*(Recon.PolynomialCircuit.eval ![v,N,Z] factor2)^2*(Recon.PolynomialCircuit.eval ![v,N,Z] factor3)^2*(Recon.PolynomialCircuit.eval ![v,N,Z] factor4)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor8)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor13)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor14)^1 := by
    simp only [common4,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,factor0,factor1,factor2,factor3,factor4,factor5,factor6,factor7,factor8,factor9,factor10,factor11,factor12,factor13,factor14,factor15,factor16] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K)/(1 : K) ≠ 0) (pow_ne_zero 8 h.f0)) (pow_ne_zero 10 h.f1)) (pow_ne_zero 2 h.f2)) (pow_ne_zero 2 h.f3)) (pow_ne_zero 1 h.f4)) (pow_ne_zero 1 h.f8)) (pow_ne_zero 1 h.f13)) (pow_ne_zero 1 h.f14))
#print axioms common_ne4
theorem denominator_ne4_0 (v N Z : K) (h : UpperRegular v N Z) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator4_0) ≠ 0 := by
  have he : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator4_0) = ((1 : K)/(1 : K))*(Recon.PolynomialCircuit.eval ![v,N,Z] factor0)^8*(Recon.PolynomialCircuit.eval ![v,N,Z] factor1)^10*(Recon.PolynomialCircuit.eval ![v,N,Z] factor2)^2*(Recon.PolynomialCircuit.eval ![v,N,Z] factor3)^2*(Recon.PolynomialCircuit.eval ![v,N,Z] factor4)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor8)^1 := by
    simp only [denominator4_0,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,factor0,factor1,factor2,factor3,factor4,factor5,factor6,factor7,factor8,factor9,factor10,factor11,factor12,factor13,factor14,factor15,factor16] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K)/(1 : K) ≠ 0) (pow_ne_zero 8 h.f0)) (pow_ne_zero 10 h.f1)) (pow_ne_zero 2 h.f2)) (pow_ne_zero 2 h.f3)) (pow_ne_zero 1 h.f4)) (pow_ne_zero 1 h.f8))
theorem common_product4_0 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator4_0)*(Recon.PolynomialCircuit.eval ![v,N,Z] multiplier4_0) = (Recon.PolynomialCircuit.eval ![v,N,Z] common4) := by
  have hh := clearing4_0_zero ![v,N,Z]
  apply sub_eq_zero.mp
  simpa only [clearing4_0,Recon.PolynomialCircuit.eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hh
#print axioms denominator_ne4_0
#print axioms common_product4_0
theorem denominator_ne4_1 (v N Z : K) (h : UpperRegular v N Z) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator4_1) ≠ 0 := by
  have he : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator4_1) = ((1 : K)/(1 : K))*(Recon.PolynomialCircuit.eval ![v,N,Z] factor0)^6*(Recon.PolynomialCircuit.eval ![v,N,Z] factor1)^10*(Recon.PolynomialCircuit.eval ![v,N,Z] factor2)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor3)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor4)^1 := by
    simp only [denominator4_1,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,factor0,factor1,factor2,factor3,factor4,factor5,factor6,factor7,factor8,factor9,factor10,factor11,factor12,factor13,factor14,factor15,factor16] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K)/(1 : K) ≠ 0) (pow_ne_zero 6 h.f0)) (pow_ne_zero 10 h.f1)) (pow_ne_zero 1 h.f2)) (pow_ne_zero 1 h.f3)) (pow_ne_zero 1 h.f4))
theorem common_product4_1 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator4_1)*(Recon.PolynomialCircuit.eval ![v,N,Z] multiplier4_1) = (Recon.PolynomialCircuit.eval ![v,N,Z] common4) := by
  have hh := clearing4_1_zero ![v,N,Z]
  apply sub_eq_zero.mp
  simpa only [clearing4_1,Recon.PolynomialCircuit.eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hh
#print axioms denominator_ne4_1
#print axioms common_product4_1
theorem denominator_ne4_2 (v N Z : K) (h : UpperRegular v N Z) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator4_2) ≠ 0 := by
  have he : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator4_2) = ((1 : K)/(1 : K))*(Recon.PolynomialCircuit.eval ![v,N,Z] factor0)^6*(Recon.PolynomialCircuit.eval ![v,N,Z] factor1)^10*(Recon.PolynomialCircuit.eval ![v,N,Z] factor2)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor3)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor4)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor8)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor13)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor14)^1 := by
    simp only [denominator4_2,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,factor0,factor1,factor2,factor3,factor4,factor5,factor6,factor7,factor8,factor9,factor10,factor11,factor12,factor13,factor14,factor15,factor16] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K)/(1 : K) ≠ 0) (pow_ne_zero 6 h.f0)) (pow_ne_zero 10 h.f1)) (pow_ne_zero 1 h.f2)) (pow_ne_zero 1 h.f3)) (pow_ne_zero 1 h.f4)) (pow_ne_zero 1 h.f8)) (pow_ne_zero 1 h.f13)) (pow_ne_zero 1 h.f14))
theorem common_product4_2 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator4_2)*(Recon.PolynomialCircuit.eval ![v,N,Z] multiplier4_2) = (Recon.PolynomialCircuit.eval ![v,N,Z] common4) := by
  have hh := clearing4_2_zero ![v,N,Z]
  apply sub_eq_zero.mp
  simpa only [clearing4_2,Recon.PolynomialCircuit.eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hh
#print axioms denominator_ne4_2
#print axioms common_product4_2
theorem denominator_ne4_3 (v N Z : K) (h : UpperRegular v N Z) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator4_3) ≠ 0 := by
  have he : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator4_3) = ((-1 : K)/(1 : K))*(Recon.PolynomialCircuit.eval ![v,N,Z] factor0)^8*(Recon.PolynomialCircuit.eval ![v,N,Z] factor1)^10*(Recon.PolynomialCircuit.eval ![v,N,Z] factor2)^2*(Recon.PolynomialCircuit.eval ![v,N,Z] factor3)^2*(Recon.PolynomialCircuit.eval ![v,N,Z] factor4)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor8)^1 := by
    simp only [denominator4_3,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,factor0,factor1,factor2,factor3,factor4,factor5,factor6,factor7,factor8,factor9,factor10,factor11,factor12,factor13,factor14,factor15,factor16] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K)/(1 : K) ≠ 0) (pow_ne_zero 8 h.f0)) (pow_ne_zero 10 h.f1)) (pow_ne_zero 2 h.f2)) (pow_ne_zero 2 h.f3)) (pow_ne_zero 1 h.f4)) (pow_ne_zero 1 h.f8))
theorem common_product4_3 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator4_3)*(Recon.PolynomialCircuit.eval ![v,N,Z] multiplier4_3) = (Recon.PolynomialCircuit.eval ![v,N,Z] common4) := by
  have hh := clearing4_3_zero ![v,N,Z]
  apply sub_eq_zero.mp
  simpa only [clearing4_3,Recon.PolynomialCircuit.eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hh
#print axioms denominator_ne4_3
#print axioms common_product4_3
theorem fraction_sum_zero4 (v N Z : K) (h : UpperRegular v N Z) : ((((0+(Recon.PolynomialCircuit.eval ![v,N,Z] numerator4_0)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator4_0))+(Recon.PolynomialCircuit.eval ![v,N,Z] numerator4_1)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator4_1))+(Recon.PolynomialCircuit.eval ![v,N,Z] numerator4_2)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator4_2))+(Recon.PolynomialCircuit.eval ![v,N,Z] numerator4_3)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator4_3)) = 0 := by
  have hc := common_ne4 v N Z h
  have hs0 := Holonomic.FirstFluxCommonDenominator.fraction (Recon.PolynomialCircuit.eval ![v,N,Z] numerator4_0) (Recon.PolynomialCircuit.eval ![v,N,Z] denominator4_0) (Recon.PolynomialCircuit.eval ![v,N,Z] multiplier4_0) (Recon.PolynomialCircuit.eval ![v,N,Z] common4) (denominator_ne4_0 v N Z h) hc (common_product4_0 v N Z)
  have hs1 := Holonomic.FirstFluxCommonDenominator.fraction (Recon.PolynomialCircuit.eval ![v,N,Z] numerator4_1) (Recon.PolynomialCircuit.eval ![v,N,Z] denominator4_1) (Recon.PolynomialCircuit.eval ![v,N,Z] multiplier4_1) (Recon.PolynomialCircuit.eval ![v,N,Z] common4) (denominator_ne4_1 v N Z h) hc (common_product4_1 v N Z)
  have hs2 := Holonomic.FirstFluxCommonDenominator.fraction (Recon.PolynomialCircuit.eval ![v,N,Z] numerator4_2) (Recon.PolynomialCircuit.eval ![v,N,Z] denominator4_2) (Recon.PolynomialCircuit.eval ![v,N,Z] multiplier4_2) (Recon.PolynomialCircuit.eval ![v,N,Z] common4) (denominator_ne4_2 v N Z h) hc (common_product4_2 v N Z)
  have hs3 := Holonomic.FirstFluxCommonDenominator.fraction (Recon.PolynomialCircuit.eval ![v,N,Z] numerator4_3) (Recon.PolynomialCircuit.eval ![v,N,Z] denominator4_3) (Recon.PolynomialCircuit.eval ![v,N,Z] multiplier4_3) (Recon.PolynomialCircuit.eval ![v,N,Z] common4) (denominator_ne4_3 v N Z h) hc (common_product4_3 v N Z)
  rw [hs0,hs1,hs2,hs3]
  calc
    _ = (Recon.PolynomialCircuit.eval ![v,N,Z] combined4)/(Recon.PolynomialCircuit.eval ![v,N,Z] common4) := by
      simp only [combined4,Recon.PolynomialCircuit.eval]
      ring
    _ = 0 := by rw [combined4_zero,zero_div]
#print axioms fraction_sum_zero4
theorem common_ne5 (v N Z : K) (h : UpperRegular v N Z) : (Recon.PolynomialCircuit.eval ![v,N,Z] common5) ≠ 0 := by
  have he : (Recon.PolynomialCircuit.eval ![v,N,Z] common5) = ((1 : K)/(1 : K))*(Recon.PolynomialCircuit.eval ![v,N,Z] factor0)^8*(Recon.PolynomialCircuit.eval ![v,N,Z] factor1)^10*(Recon.PolynomialCircuit.eval ![v,N,Z] factor2)^2*(Recon.PolynomialCircuit.eval ![v,N,Z] factor3)^2*(Recon.PolynomialCircuit.eval ![v,N,Z] factor4)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor8)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor13)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor14)^1 := by
    simp only [common5,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,factor0,factor1,factor2,factor3,factor4,factor5,factor6,factor7,factor8,factor9,factor10,factor11,factor12,factor13,factor14,factor15,factor16] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K)/(1 : K) ≠ 0) (pow_ne_zero 8 h.f0)) (pow_ne_zero 10 h.f1)) (pow_ne_zero 2 h.f2)) (pow_ne_zero 2 h.f3)) (pow_ne_zero 1 h.f4)) (pow_ne_zero 1 h.f8)) (pow_ne_zero 1 h.f13)) (pow_ne_zero 1 h.f14))
#print axioms common_ne5
theorem denominator_ne5_0 (v N Z : K) (h : UpperRegular v N Z) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator5_0) ≠ 0 := by
  have he : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator5_0) = ((-1 : K)/(1 : K))*(Recon.PolynomialCircuit.eval ![v,N,Z] factor0)^8*(Recon.PolynomialCircuit.eval ![v,N,Z] factor1)^10*(Recon.PolynomialCircuit.eval ![v,N,Z] factor2)^2*(Recon.PolynomialCircuit.eval ![v,N,Z] factor3)^2*(Recon.PolynomialCircuit.eval ![v,N,Z] factor4)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor8)^1 := by
    simp only [denominator5_0,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,factor0,factor1,factor2,factor3,factor4,factor5,factor6,factor7,factor8,factor9,factor10,factor11,factor12,factor13,factor14,factor15,factor16] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K)/(1 : K) ≠ 0) (pow_ne_zero 8 h.f0)) (pow_ne_zero 10 h.f1)) (pow_ne_zero 2 h.f2)) (pow_ne_zero 2 h.f3)) (pow_ne_zero 1 h.f4)) (pow_ne_zero 1 h.f8))
theorem common_product5_0 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator5_0)*(Recon.PolynomialCircuit.eval ![v,N,Z] multiplier5_0) = (Recon.PolynomialCircuit.eval ![v,N,Z] common5) := by
  have hh := clearing5_0_zero ![v,N,Z]
  apply sub_eq_zero.mp
  simpa only [clearing5_0,Recon.PolynomialCircuit.eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hh
#print axioms denominator_ne5_0
#print axioms common_product5_0
theorem denominator_ne5_1 (v N Z : K) (h : UpperRegular v N Z) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator5_1) ≠ 0 := by
  have he : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator5_1) = ((1 : K)/(1 : K))*(Recon.PolynomialCircuit.eval ![v,N,Z] factor0)^6*(Recon.PolynomialCircuit.eval ![v,N,Z] factor1)^10*(Recon.PolynomialCircuit.eval ![v,N,Z] factor2)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor3)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor4)^1 := by
    simp only [denominator5_1,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,factor0,factor1,factor2,factor3,factor4,factor5,factor6,factor7,factor8,factor9,factor10,factor11,factor12,factor13,factor14,factor15,factor16] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K)/(1 : K) ≠ 0) (pow_ne_zero 6 h.f0)) (pow_ne_zero 10 h.f1)) (pow_ne_zero 1 h.f2)) (pow_ne_zero 1 h.f3)) (pow_ne_zero 1 h.f4))
theorem common_product5_1 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator5_1)*(Recon.PolynomialCircuit.eval ![v,N,Z] multiplier5_1) = (Recon.PolynomialCircuit.eval ![v,N,Z] common5) := by
  have hh := clearing5_1_zero ![v,N,Z]
  apply sub_eq_zero.mp
  simpa only [clearing5_1,Recon.PolynomialCircuit.eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hh
#print axioms denominator_ne5_1
#print axioms common_product5_1
theorem denominator_ne5_2 (v N Z : K) (h : UpperRegular v N Z) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator5_2) ≠ 0 := by
  have he : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator5_2) = ((1 : K)/(1 : K))*(Recon.PolynomialCircuit.eval ![v,N,Z] factor0)^6*(Recon.PolynomialCircuit.eval ![v,N,Z] factor1)^10*(Recon.PolynomialCircuit.eval ![v,N,Z] factor2)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor3)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor4)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor8)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor13)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor14)^1 := by
    simp only [denominator5_2,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,factor0,factor1,factor2,factor3,factor4,factor5,factor6,factor7,factor8,factor9,factor10,factor11,factor12,factor13,factor14,factor15,factor16] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K)/(1 : K) ≠ 0) (pow_ne_zero 6 h.f0)) (pow_ne_zero 10 h.f1)) (pow_ne_zero 1 h.f2)) (pow_ne_zero 1 h.f3)) (pow_ne_zero 1 h.f4)) (pow_ne_zero 1 h.f8)) (pow_ne_zero 1 h.f13)) (pow_ne_zero 1 h.f14))
theorem common_product5_2 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator5_2)*(Recon.PolynomialCircuit.eval ![v,N,Z] multiplier5_2) = (Recon.PolynomialCircuit.eval ![v,N,Z] common5) := by
  have hh := clearing5_2_zero ![v,N,Z]
  apply sub_eq_zero.mp
  simpa only [clearing5_2,Recon.PolynomialCircuit.eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hh
#print axioms denominator_ne5_2
#print axioms common_product5_2
theorem denominator_ne5_3 (v N Z : K) (h : UpperRegular v N Z) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator5_3) ≠ 0 := by
  have he : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator5_3) = ((-1 : K)/(1 : K))*(Recon.PolynomialCircuit.eval ![v,N,Z] factor0)^8*(Recon.PolynomialCircuit.eval ![v,N,Z] factor1)^10*(Recon.PolynomialCircuit.eval ![v,N,Z] factor2)^2*(Recon.PolynomialCircuit.eval ![v,N,Z] factor3)^2*(Recon.PolynomialCircuit.eval ![v,N,Z] factor4)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor8)^1 := by
    simp only [denominator5_3,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,factor0,factor1,factor2,factor3,factor4,factor5,factor6,factor7,factor8,factor9,factor10,factor11,factor12,factor13,factor14,factor15,factor16] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K)/(1 : K) ≠ 0) (pow_ne_zero 8 h.f0)) (pow_ne_zero 10 h.f1)) (pow_ne_zero 2 h.f2)) (pow_ne_zero 2 h.f3)) (pow_ne_zero 1 h.f4)) (pow_ne_zero 1 h.f8))
theorem common_product5_3 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator5_3)*(Recon.PolynomialCircuit.eval ![v,N,Z] multiplier5_3) = (Recon.PolynomialCircuit.eval ![v,N,Z] common5) := by
  have hh := clearing5_3_zero ![v,N,Z]
  apply sub_eq_zero.mp
  simpa only [clearing5_3,Recon.PolynomialCircuit.eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hh
#print axioms denominator_ne5_3
#print axioms common_product5_3
theorem fraction_sum_zero5 (v N Z : K) (h : UpperRegular v N Z) : ((((0+(Recon.PolynomialCircuit.eval ![v,N,Z] numerator5_0)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator5_0))+(Recon.PolynomialCircuit.eval ![v,N,Z] numerator5_1)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator5_1))+(Recon.PolynomialCircuit.eval ![v,N,Z] numerator5_2)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator5_2))+(Recon.PolynomialCircuit.eval ![v,N,Z] numerator5_3)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator5_3)) = 0 := by
  have hc := common_ne5 v N Z h
  have hs0 := Holonomic.FirstFluxCommonDenominator.fraction (Recon.PolynomialCircuit.eval ![v,N,Z] numerator5_0) (Recon.PolynomialCircuit.eval ![v,N,Z] denominator5_0) (Recon.PolynomialCircuit.eval ![v,N,Z] multiplier5_0) (Recon.PolynomialCircuit.eval ![v,N,Z] common5) (denominator_ne5_0 v N Z h) hc (common_product5_0 v N Z)
  have hs1 := Holonomic.FirstFluxCommonDenominator.fraction (Recon.PolynomialCircuit.eval ![v,N,Z] numerator5_1) (Recon.PolynomialCircuit.eval ![v,N,Z] denominator5_1) (Recon.PolynomialCircuit.eval ![v,N,Z] multiplier5_1) (Recon.PolynomialCircuit.eval ![v,N,Z] common5) (denominator_ne5_1 v N Z h) hc (common_product5_1 v N Z)
  have hs2 := Holonomic.FirstFluxCommonDenominator.fraction (Recon.PolynomialCircuit.eval ![v,N,Z] numerator5_2) (Recon.PolynomialCircuit.eval ![v,N,Z] denominator5_2) (Recon.PolynomialCircuit.eval ![v,N,Z] multiplier5_2) (Recon.PolynomialCircuit.eval ![v,N,Z] common5) (denominator_ne5_2 v N Z h) hc (common_product5_2 v N Z)
  have hs3 := Holonomic.FirstFluxCommonDenominator.fraction (Recon.PolynomialCircuit.eval ![v,N,Z] numerator5_3) (Recon.PolynomialCircuit.eval ![v,N,Z] denominator5_3) (Recon.PolynomialCircuit.eval ![v,N,Z] multiplier5_3) (Recon.PolynomialCircuit.eval ![v,N,Z] common5) (denominator_ne5_3 v N Z h) hc (common_product5_3 v N Z)
  rw [hs0,hs1,hs2,hs3]
  calc
    _ = (Recon.PolynomialCircuit.eval ![v,N,Z] combined5)/(Recon.PolynomialCircuit.eval ![v,N,Z] common5) := by
      simp only [combined5,Recon.PolynomialCircuit.eval]
      ring
    _ = 0 := by rw [combined5_zero,zero_div]
#print axioms fraction_sum_zero5
theorem common_ne6 (v N Z : K) (h : UpperRegular v N Z) : (Recon.PolynomialCircuit.eval ![v,N,Z] common6) ≠ 0 := by
  have he : (Recon.PolynomialCircuit.eval ![v,N,Z] common6) = ((1 : K)/(1 : K))*(Recon.PolynomialCircuit.eval ![v,N,Z] factor0)^4*(Recon.PolynomialCircuit.eval ![v,N,Z] factor1)^8*(Recon.PolynomialCircuit.eval ![v,N,Z] factor2)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor3)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor4)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor6)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor7)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor8)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor9)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor13)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor14)^1 := by
    simp only [common6,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,factor0,factor1,factor2,factor3,factor4,factor5,factor6,factor7,factor8,factor9,factor10,factor11,factor12,factor13,factor14,factor15,factor16] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K)/(1 : K) ≠ 0) (pow_ne_zero 4 h.f0)) (pow_ne_zero 8 h.f1)) (pow_ne_zero 1 h.f2)) (pow_ne_zero 1 h.f3)) (pow_ne_zero 1 h.f4)) (pow_ne_zero 1 h.f6)) (pow_ne_zero 1 h.f7)) (pow_ne_zero 1 h.f8)) (pow_ne_zero 1 h.f9)) (pow_ne_zero 1 h.f13)) (pow_ne_zero 1 h.f14))
#print axioms common_ne6
theorem denominator_ne6_0 (v N Z : K) (h : UpperRegular v N Z) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator6_0) ≠ 0 := by
  have he : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator6_0) = ((1 : K)/(1 : K))*(Recon.PolynomialCircuit.eval ![v,N,Z] factor0)^2*(Recon.PolynomialCircuit.eval ![v,N,Z] factor1)^2*(Recon.PolynomialCircuit.eval ![v,N,Z] factor2)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor3)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor4)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor8)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor9)^1 := by
    simp only [denominator6_0,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,factor0,factor1,factor2,factor3,factor4,factor5,factor6,factor7,factor8,factor9,factor10,factor11,factor12,factor13,factor14,factor15,factor16] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K)/(1 : K) ≠ 0) (pow_ne_zero 2 h.f0)) (pow_ne_zero 2 h.f1)) (pow_ne_zero 1 h.f2)) (pow_ne_zero 1 h.f3)) (pow_ne_zero 1 h.f4)) (pow_ne_zero 1 h.f8)) (pow_ne_zero 1 h.f9))
theorem common_product6_0 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator6_0)*(Recon.PolynomialCircuit.eval ![v,N,Z] multiplier6_0) = (Recon.PolynomialCircuit.eval ![v,N,Z] common6) := by
  have hh := clearing6_0_zero ![v,N,Z]
  apply sub_eq_zero.mp
  simpa only [clearing6_0,Recon.PolynomialCircuit.eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hh
#print axioms denominator_ne6_0
#print axioms common_product6_0
theorem denominator_ne6_1 (v N Z : K) (h : UpperRegular v N Z) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator6_1) ≠ 0 := by
  have he : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator6_1) = ((-1 : K)/(1 : K))*(Recon.PolynomialCircuit.eval ![v,N,Z] factor0)^4*(Recon.PolynomialCircuit.eval ![v,N,Z] factor1)^8*(Recon.PolynomialCircuit.eval ![v,N,Z] factor2)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor3)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor4)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor6)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor7)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor8)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor9)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor13)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor14)^1 := by
    simp only [denominator6_1,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,factor0,factor1,factor2,factor3,factor4,factor5,factor6,factor7,factor8,factor9,factor10,factor11,factor12,factor13,factor14,factor15,factor16] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K)/(1 : K) ≠ 0) (pow_ne_zero 4 h.f0)) (pow_ne_zero 8 h.f1)) (pow_ne_zero 1 h.f2)) (pow_ne_zero 1 h.f3)) (pow_ne_zero 1 h.f4)) (pow_ne_zero 1 h.f6)) (pow_ne_zero 1 h.f7)) (pow_ne_zero 1 h.f8)) (pow_ne_zero 1 h.f9)) (pow_ne_zero 1 h.f13)) (pow_ne_zero 1 h.f14))
theorem common_product6_1 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator6_1)*(Recon.PolynomialCircuit.eval ![v,N,Z] multiplier6_1) = (Recon.PolynomialCircuit.eval ![v,N,Z] common6) := by
  have hh := clearing6_1_zero ![v,N,Z]
  apply sub_eq_zero.mp
  simpa only [clearing6_1,Recon.PolynomialCircuit.eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hh
#print axioms denominator_ne6_1
#print axioms common_product6_1
theorem denominator_ne6_2 (v N Z : K) (h : UpperRegular v N Z) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator6_2) ≠ 0 := by
  have he : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator6_2) = ((-1 : K)/(1 : K))*(Recon.PolynomialCircuit.eval ![v,N,Z] factor0)^4*(Recon.PolynomialCircuit.eval ![v,N,Z] factor1)^8*(Recon.PolynomialCircuit.eval ![v,N,Z] factor2)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor3)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor4)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor9)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor13)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor14)^1 := by
    simp only [denominator6_2,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,factor0,factor1,factor2,factor3,factor4,factor5,factor6,factor7,factor8,factor9,factor10,factor11,factor12,factor13,factor14,factor15,factor16] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K)/(1 : K) ≠ 0) (pow_ne_zero 4 h.f0)) (pow_ne_zero 8 h.f1)) (pow_ne_zero 1 h.f2)) (pow_ne_zero 1 h.f3)) (pow_ne_zero 1 h.f4)) (pow_ne_zero 1 h.f9)) (pow_ne_zero 1 h.f13)) (pow_ne_zero 1 h.f14))
theorem common_product6_2 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator6_2)*(Recon.PolynomialCircuit.eval ![v,N,Z] multiplier6_2) = (Recon.PolynomialCircuit.eval ![v,N,Z] common6) := by
  have hh := clearing6_2_zero ![v,N,Z]
  apply sub_eq_zero.mp
  simpa only [clearing6_2,Recon.PolynomialCircuit.eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hh
#print axioms denominator_ne6_2
#print axioms common_product6_2
theorem denominator_ne6_3 (v N Z : K) (h : UpperRegular v N Z) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator6_3) ≠ 0 := by
  have he : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator6_3) = ((1 : K)/(1 : K))*(Recon.PolynomialCircuit.eval ![v,N,Z] factor0)^2*(Recon.PolynomialCircuit.eval ![v,N,Z] factor1)^2*(Recon.PolynomialCircuit.eval ![v,N,Z] factor2)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor3)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor4)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor8)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor9)^1 := by
    simp only [denominator6_3,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,factor0,factor1,factor2,factor3,factor4,factor5,factor6,factor7,factor8,factor9,factor10,factor11,factor12,factor13,factor14,factor15,factor16] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K)/(1 : K) ≠ 0) (pow_ne_zero 2 h.f0)) (pow_ne_zero 2 h.f1)) (pow_ne_zero 1 h.f2)) (pow_ne_zero 1 h.f3)) (pow_ne_zero 1 h.f4)) (pow_ne_zero 1 h.f8)) (pow_ne_zero 1 h.f9))
theorem common_product6_3 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator6_3)*(Recon.PolynomialCircuit.eval ![v,N,Z] multiplier6_3) = (Recon.PolynomialCircuit.eval ![v,N,Z] common6) := by
  have hh := clearing6_3_zero ![v,N,Z]
  apply sub_eq_zero.mp
  simpa only [clearing6_3,Recon.PolynomialCircuit.eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hh
#print axioms denominator_ne6_3
#print axioms common_product6_3
theorem fraction_sum_zero6 (v N Z : K) (h : UpperRegular v N Z) : ((((0+(Recon.PolynomialCircuit.eval ![v,N,Z] numerator6_0)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator6_0))+(Recon.PolynomialCircuit.eval ![v,N,Z] numerator6_1)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator6_1))+(Recon.PolynomialCircuit.eval ![v,N,Z] numerator6_2)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator6_2))+(Recon.PolynomialCircuit.eval ![v,N,Z] numerator6_3)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator6_3)) = 0 := by
  have hc := common_ne6 v N Z h
  have hs0 := Holonomic.FirstFluxCommonDenominator.fraction (Recon.PolynomialCircuit.eval ![v,N,Z] numerator6_0) (Recon.PolynomialCircuit.eval ![v,N,Z] denominator6_0) (Recon.PolynomialCircuit.eval ![v,N,Z] multiplier6_0) (Recon.PolynomialCircuit.eval ![v,N,Z] common6) (denominator_ne6_0 v N Z h) hc (common_product6_0 v N Z)
  have hs1 := Holonomic.FirstFluxCommonDenominator.fraction (Recon.PolynomialCircuit.eval ![v,N,Z] numerator6_1) (Recon.PolynomialCircuit.eval ![v,N,Z] denominator6_1) (Recon.PolynomialCircuit.eval ![v,N,Z] multiplier6_1) (Recon.PolynomialCircuit.eval ![v,N,Z] common6) (denominator_ne6_1 v N Z h) hc (common_product6_1 v N Z)
  have hs2 := Holonomic.FirstFluxCommonDenominator.fraction (Recon.PolynomialCircuit.eval ![v,N,Z] numerator6_2) (Recon.PolynomialCircuit.eval ![v,N,Z] denominator6_2) (Recon.PolynomialCircuit.eval ![v,N,Z] multiplier6_2) (Recon.PolynomialCircuit.eval ![v,N,Z] common6) (denominator_ne6_2 v N Z h) hc (common_product6_2 v N Z)
  have hs3 := Holonomic.FirstFluxCommonDenominator.fraction (Recon.PolynomialCircuit.eval ![v,N,Z] numerator6_3) (Recon.PolynomialCircuit.eval ![v,N,Z] denominator6_3) (Recon.PolynomialCircuit.eval ![v,N,Z] multiplier6_3) (Recon.PolynomialCircuit.eval ![v,N,Z] common6) (denominator_ne6_3 v N Z h) hc (common_product6_3 v N Z)
  rw [hs0,hs1,hs2,hs3]
  calc
    _ = (Recon.PolynomialCircuit.eval ![v,N,Z] combined6)/(Recon.PolynomialCircuit.eval ![v,N,Z] common6) := by
      simp only [combined6,Recon.PolynomialCircuit.eval]
      ring
    _ = 0 := by rw [combined6_zero,zero_div]
#print axioms fraction_sum_zero6
theorem common_ne7 (v N Z : K) (h : UpperRegular v N Z) : (Recon.PolynomialCircuit.eval ![v,N,Z] common7) ≠ 0 := by
  have he : (Recon.PolynomialCircuit.eval ![v,N,Z] common7) = ((1 : K)/(1 : K))*(Recon.PolynomialCircuit.eval ![v,N,Z] factor0)^4*(Recon.PolynomialCircuit.eval ![v,N,Z] factor1)^8*(Recon.PolynomialCircuit.eval ![v,N,Z] factor2)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor3)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor4)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor6)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor7)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor8)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor9)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor13)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor14)^1 := by
    simp only [common7,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,factor0,factor1,factor2,factor3,factor4,factor5,factor6,factor7,factor8,factor9,factor10,factor11,factor12,factor13,factor14,factor15,factor16] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K)/(1 : K) ≠ 0) (pow_ne_zero 4 h.f0)) (pow_ne_zero 8 h.f1)) (pow_ne_zero 1 h.f2)) (pow_ne_zero 1 h.f3)) (pow_ne_zero 1 h.f4)) (pow_ne_zero 1 h.f6)) (pow_ne_zero 1 h.f7)) (pow_ne_zero 1 h.f8)) (pow_ne_zero 1 h.f9)) (pow_ne_zero 1 h.f13)) (pow_ne_zero 1 h.f14))
#print axioms common_ne7
theorem denominator_ne7_0 (v N Z : K) (h : UpperRegular v N Z) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator7_0) ≠ 0 := by
  have he : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator7_0) = ((-1 : K)/(1 : K))*(Recon.PolynomialCircuit.eval ![v,N,Z] factor0)^2*(Recon.PolynomialCircuit.eval ![v,N,Z] factor1)^2*(Recon.PolynomialCircuit.eval ![v,N,Z] factor2)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor3)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor4)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor8)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor9)^1 := by
    simp only [denominator7_0,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,factor0,factor1,factor2,factor3,factor4,factor5,factor6,factor7,factor8,factor9,factor10,factor11,factor12,factor13,factor14,factor15,factor16] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K)/(1 : K) ≠ 0) (pow_ne_zero 2 h.f0)) (pow_ne_zero 2 h.f1)) (pow_ne_zero 1 h.f2)) (pow_ne_zero 1 h.f3)) (pow_ne_zero 1 h.f4)) (pow_ne_zero 1 h.f8)) (pow_ne_zero 1 h.f9))
theorem common_product7_0 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator7_0)*(Recon.PolynomialCircuit.eval ![v,N,Z] multiplier7_0) = (Recon.PolynomialCircuit.eval ![v,N,Z] common7) := by
  have hh := clearing7_0_zero ![v,N,Z]
  apply sub_eq_zero.mp
  simpa only [clearing7_0,Recon.PolynomialCircuit.eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hh
#print axioms denominator_ne7_0
#print axioms common_product7_0
theorem denominator_ne7_1 (v N Z : K) (h : UpperRegular v N Z) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator7_1) ≠ 0 := by
  have he : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator7_1) = ((-1 : K)/(1 : K))*(Recon.PolynomialCircuit.eval ![v,N,Z] factor0)^4*(Recon.PolynomialCircuit.eval ![v,N,Z] factor1)^8*(Recon.PolynomialCircuit.eval ![v,N,Z] factor2)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor3)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor4)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor6)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor7)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor8)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor9)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor13)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor14)^1 := by
    simp only [denominator7_1,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,factor0,factor1,factor2,factor3,factor4,factor5,factor6,factor7,factor8,factor9,factor10,factor11,factor12,factor13,factor14,factor15,factor16] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K)/(1 : K) ≠ 0) (pow_ne_zero 4 h.f0)) (pow_ne_zero 8 h.f1)) (pow_ne_zero 1 h.f2)) (pow_ne_zero 1 h.f3)) (pow_ne_zero 1 h.f4)) (pow_ne_zero 1 h.f6)) (pow_ne_zero 1 h.f7)) (pow_ne_zero 1 h.f8)) (pow_ne_zero 1 h.f9)) (pow_ne_zero 1 h.f13)) (pow_ne_zero 1 h.f14))
theorem common_product7_1 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator7_1)*(Recon.PolynomialCircuit.eval ![v,N,Z] multiplier7_1) = (Recon.PolynomialCircuit.eval ![v,N,Z] common7) := by
  have hh := clearing7_1_zero ![v,N,Z]
  apply sub_eq_zero.mp
  simpa only [clearing7_1,Recon.PolynomialCircuit.eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hh
#print axioms denominator_ne7_1
#print axioms common_product7_1
theorem denominator_ne7_2 (v N Z : K) (h : UpperRegular v N Z) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator7_2) ≠ 0 := by
  have he : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator7_2) = ((-1 : K)/(1 : K))*(Recon.PolynomialCircuit.eval ![v,N,Z] factor0)^4*(Recon.PolynomialCircuit.eval ![v,N,Z] factor1)^8*(Recon.PolynomialCircuit.eval ![v,N,Z] factor2)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor3)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor4)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor9)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor13)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor14)^1 := by
    simp only [denominator7_2,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,factor0,factor1,factor2,factor3,factor4,factor5,factor6,factor7,factor8,factor9,factor10,factor11,factor12,factor13,factor14,factor15,factor16] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K)/(1 : K) ≠ 0) (pow_ne_zero 4 h.f0)) (pow_ne_zero 8 h.f1)) (pow_ne_zero 1 h.f2)) (pow_ne_zero 1 h.f3)) (pow_ne_zero 1 h.f4)) (pow_ne_zero 1 h.f9)) (pow_ne_zero 1 h.f13)) (pow_ne_zero 1 h.f14))
theorem common_product7_2 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator7_2)*(Recon.PolynomialCircuit.eval ![v,N,Z] multiplier7_2) = (Recon.PolynomialCircuit.eval ![v,N,Z] common7) := by
  have hh := clearing7_2_zero ![v,N,Z]
  apply sub_eq_zero.mp
  simpa only [clearing7_2,Recon.PolynomialCircuit.eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hh
#print axioms denominator_ne7_2
#print axioms common_product7_2
theorem denominator_ne7_3 (v N Z : K) (h : UpperRegular v N Z) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator7_3) ≠ 0 := by
  have he : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator7_3) = ((1 : K)/(1 : K))*(Recon.PolynomialCircuit.eval ![v,N,Z] factor0)^2*(Recon.PolynomialCircuit.eval ![v,N,Z] factor1)^2*(Recon.PolynomialCircuit.eval ![v,N,Z] factor2)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor3)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor4)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor8)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor9)^1 := by
    simp only [denominator7_3,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,factor0,factor1,factor2,factor3,factor4,factor5,factor6,factor7,factor8,factor9,factor10,factor11,factor12,factor13,factor14,factor15,factor16] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K)/(1 : K) ≠ 0) (pow_ne_zero 2 h.f0)) (pow_ne_zero 2 h.f1)) (pow_ne_zero 1 h.f2)) (pow_ne_zero 1 h.f3)) (pow_ne_zero 1 h.f4)) (pow_ne_zero 1 h.f8)) (pow_ne_zero 1 h.f9))
theorem common_product7_3 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator7_3)*(Recon.PolynomialCircuit.eval ![v,N,Z] multiplier7_3) = (Recon.PolynomialCircuit.eval ![v,N,Z] common7) := by
  have hh := clearing7_3_zero ![v,N,Z]
  apply sub_eq_zero.mp
  simpa only [clearing7_3,Recon.PolynomialCircuit.eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hh
#print axioms denominator_ne7_3
#print axioms common_product7_3
theorem fraction_sum_zero7 (v N Z : K) (h : UpperRegular v N Z) : ((((0+(Recon.PolynomialCircuit.eval ![v,N,Z] numerator7_0)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator7_0))+(Recon.PolynomialCircuit.eval ![v,N,Z] numerator7_1)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator7_1))+(Recon.PolynomialCircuit.eval ![v,N,Z] numerator7_2)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator7_2))+(Recon.PolynomialCircuit.eval ![v,N,Z] numerator7_3)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator7_3)) = 0 := by
  have hc := common_ne7 v N Z h
  have hs0 := Holonomic.FirstFluxCommonDenominator.fraction (Recon.PolynomialCircuit.eval ![v,N,Z] numerator7_0) (Recon.PolynomialCircuit.eval ![v,N,Z] denominator7_0) (Recon.PolynomialCircuit.eval ![v,N,Z] multiplier7_0) (Recon.PolynomialCircuit.eval ![v,N,Z] common7) (denominator_ne7_0 v N Z h) hc (common_product7_0 v N Z)
  have hs1 := Holonomic.FirstFluxCommonDenominator.fraction (Recon.PolynomialCircuit.eval ![v,N,Z] numerator7_1) (Recon.PolynomialCircuit.eval ![v,N,Z] denominator7_1) (Recon.PolynomialCircuit.eval ![v,N,Z] multiplier7_1) (Recon.PolynomialCircuit.eval ![v,N,Z] common7) (denominator_ne7_1 v N Z h) hc (common_product7_1 v N Z)
  have hs2 := Holonomic.FirstFluxCommonDenominator.fraction (Recon.PolynomialCircuit.eval ![v,N,Z] numerator7_2) (Recon.PolynomialCircuit.eval ![v,N,Z] denominator7_2) (Recon.PolynomialCircuit.eval ![v,N,Z] multiplier7_2) (Recon.PolynomialCircuit.eval ![v,N,Z] common7) (denominator_ne7_2 v N Z h) hc (common_product7_2 v N Z)
  have hs3 := Holonomic.FirstFluxCommonDenominator.fraction (Recon.PolynomialCircuit.eval ![v,N,Z] numerator7_3) (Recon.PolynomialCircuit.eval ![v,N,Z] denominator7_3) (Recon.PolynomialCircuit.eval ![v,N,Z] multiplier7_3) (Recon.PolynomialCircuit.eval ![v,N,Z] common7) (denominator_ne7_3 v N Z h) hc (common_product7_3 v N Z)
  rw [hs0,hs1,hs2,hs3]
  calc
    _ = (Recon.PolynomialCircuit.eval ![v,N,Z] combined7)/(Recon.PolynomialCircuit.eval ![v,N,Z] common7) := by
      simp only [combined7,Recon.PolynomialCircuit.eval]
      ring
    _ = 0 := by rw [combined7_zero,zero_div]
#print axioms fraction_sum_zero7
theorem common_ne8 (v N Z : K) (h : UpperRegular v N Z) : (Recon.PolynomialCircuit.eval ![v,N,Z] common8) ≠ 0 := by
  have he : (Recon.PolynomialCircuit.eval ![v,N,Z] common8) = ((1 : K)/(1 : K)) := by
    simp only [common8,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,factor0,factor1,factor2,factor3,factor4,factor5,factor6,factor7,factor8,factor9,factor10,factor11,factor12,factor13,factor14,factor15,factor16] <;> ring
  rw [he]
  exact (by norm_num : (1 : K)/(1 : K) ≠ 0)
#print axioms common_ne8
theorem denominator_ne8_0 (v N Z : K) (h : UpperRegular v N Z) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator8_0) ≠ 0 := by
  have he : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator8_0) = ((1 : K)/(1 : K)) := by
    simp only [denominator8_0,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,factor0,factor1,factor2,factor3,factor4,factor5,factor6,factor7,factor8,factor9,factor10,factor11,factor12,factor13,factor14,factor15,factor16] <;> ring
  rw [he]
  exact (by norm_num : (1 : K)/(1 : K) ≠ 0)
theorem common_product8_0 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator8_0)*(Recon.PolynomialCircuit.eval ![v,N,Z] multiplier8_0) = (Recon.PolynomialCircuit.eval ![v,N,Z] common8) := by
  have hh := clearing8_0_zero ![v,N,Z]
  apply sub_eq_zero.mp
  simpa only [clearing8_0,Recon.PolynomialCircuit.eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hh
#print axioms denominator_ne8_0
#print axioms common_product8_0
theorem fraction_sum_zero8 (v N Z : K) (h : UpperRegular v N Z) : (0+(Recon.PolynomialCircuit.eval ![v,N,Z] numerator8_0)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator8_0)) = 0 := by
  have hc := common_ne8 v N Z h
  have hs0 := Holonomic.FirstFluxCommonDenominator.fraction (Recon.PolynomialCircuit.eval ![v,N,Z] numerator8_0) (Recon.PolynomialCircuit.eval ![v,N,Z] denominator8_0) (Recon.PolynomialCircuit.eval ![v,N,Z] multiplier8_0) (Recon.PolynomialCircuit.eval ![v,N,Z] common8) (denominator_ne8_0 v N Z h) hc (common_product8_0 v N Z)
  rw [hs0]
  calc
    _ = (Recon.PolynomialCircuit.eval ![v,N,Z] combined8)/(Recon.PolynomialCircuit.eval ![v,N,Z] common8) := by
      simp only [combined8,Recon.PolynomialCircuit.eval]
      ring
    _ = 0 := by rw [combined8_zero,zero_div]
#print axioms fraction_sum_zero8
theorem common_ne9 (v N Z : K) (h : UpperRegular v N Z) : (Recon.PolynomialCircuit.eval ![v,N,Z] common9) ≠ 0 := by
  have he : (Recon.PolynomialCircuit.eval ![v,N,Z] common9) = ((1 : K)/(1 : K)) := by
    simp only [common9,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,factor0,factor1,factor2,factor3,factor4,factor5,factor6,factor7,factor8,factor9,factor10,factor11,factor12,factor13,factor14,factor15,factor16] <;> ring
  rw [he]
  exact (by norm_num : (1 : K)/(1 : K) ≠ 0)
#print axioms common_ne9
theorem denominator_ne9_0 (v N Z : K) (h : UpperRegular v N Z) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator9_0) ≠ 0 := by
  have he : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator9_0) = ((1 : K)/(1 : K)) := by
    simp only [denominator9_0,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,factor0,factor1,factor2,factor3,factor4,factor5,factor6,factor7,factor8,factor9,factor10,factor11,factor12,factor13,factor14,factor15,factor16] <;> ring
  rw [he]
  exact (by norm_num : (1 : K)/(1 : K) ≠ 0)
theorem common_product9_0 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator9_0)*(Recon.PolynomialCircuit.eval ![v,N,Z] multiplier9_0) = (Recon.PolynomialCircuit.eval ![v,N,Z] common9) := by
  have hh := clearing9_0_zero ![v,N,Z]
  apply sub_eq_zero.mp
  simpa only [clearing9_0,Recon.PolynomialCircuit.eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hh
#print axioms denominator_ne9_0
#print axioms common_product9_0
theorem fraction_sum_zero9 (v N Z : K) (h : UpperRegular v N Z) : (0+(Recon.PolynomialCircuit.eval ![v,N,Z] numerator9_0)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator9_0)) = 0 := by
  have hc := common_ne9 v N Z h
  have hs0 := Holonomic.FirstFluxCommonDenominator.fraction (Recon.PolynomialCircuit.eval ![v,N,Z] numerator9_0) (Recon.PolynomialCircuit.eval ![v,N,Z] denominator9_0) (Recon.PolynomialCircuit.eval ![v,N,Z] multiplier9_0) (Recon.PolynomialCircuit.eval ![v,N,Z] common9) (denominator_ne9_0 v N Z h) hc (common_product9_0 v N Z)
  rw [hs0]
  calc
    _ = (Recon.PolynomialCircuit.eval ![v,N,Z] combined9)/(Recon.PolynomialCircuit.eval ![v,N,Z] common9) := by
      simp only [combined9,Recon.PolynomialCircuit.eval]
      ring
    _ = 0 := by rw [combined9_zero,zero_div]
#print axioms fraction_sum_zero9
theorem common_ne10 (v N Z : K) (h : UpperRegular v N Z) : (Recon.PolynomialCircuit.eval ![v,N,Z] common10) ≠ 0 := by
  have he : (Recon.PolynomialCircuit.eval ![v,N,Z] common10) = ((1 : K)/(1 : K))*(Recon.PolynomialCircuit.eval ![v,N,Z] factor0)^4*(Recon.PolynomialCircuit.eval ![v,N,Z] factor1)^6*(Recon.PolynomialCircuit.eval ![v,N,Z] factor2)^2*(Recon.PolynomialCircuit.eval ![v,N,Z] factor3)^2*(Recon.PolynomialCircuit.eval ![v,N,Z] factor4)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor6)^2*(Recon.PolynomialCircuit.eval ![v,N,Z] factor7)^2*(Recon.PolynomialCircuit.eval ![v,N,Z] factor8)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor9)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor13)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor14)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor15)^1 := by
    simp only [common10,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,factor0,factor1,factor2,factor3,factor4,factor5,factor6,factor7,factor8,factor9,factor10,factor11,factor12,factor13,factor14,factor15,factor16] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K)/(1 : K) ≠ 0) (pow_ne_zero 4 h.f0)) (pow_ne_zero 6 h.f1)) (pow_ne_zero 2 h.f2)) (pow_ne_zero 2 h.f3)) (pow_ne_zero 1 h.f4)) (pow_ne_zero 2 h.f6)) (pow_ne_zero 2 h.f7)) (pow_ne_zero 1 h.f8)) (pow_ne_zero 1 h.f9)) (pow_ne_zero 1 h.f13)) (pow_ne_zero 1 h.f14)) (pow_ne_zero 1 h.f15))
#print axioms common_ne10
theorem denominator_ne10_0 (v N Z : K) (h : UpperRegular v N Z) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator10_0) ≠ 0 := by
  have he : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator10_0) = ((-1 : K)/(1 : K))*(Recon.PolynomialCircuit.eval ![v,N,Z] factor1)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor2)^2*(Recon.PolynomialCircuit.eval ![v,N,Z] factor3)^2*(Recon.PolynomialCircuit.eval ![v,N,Z] factor4)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor8)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor9)^1 := by
    simp only [denominator10_0,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,factor0,factor1,factor2,factor3,factor4,factor5,factor6,factor7,factor8,factor9,factor10,factor11,factor12,factor13,factor14,factor15,factor16] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K)/(1 : K) ≠ 0) (pow_ne_zero 1 h.f1)) (pow_ne_zero 2 h.f2)) (pow_ne_zero 2 h.f3)) (pow_ne_zero 1 h.f4)) (pow_ne_zero 1 h.f8)) (pow_ne_zero 1 h.f9))
theorem common_product10_0 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator10_0)*(Recon.PolynomialCircuit.eval ![v,N,Z] multiplier10_0) = (Recon.PolynomialCircuit.eval ![v,N,Z] common10) := by
  have hh := clearing10_0_zero ![v,N,Z]
  apply sub_eq_zero.mp
  simpa only [clearing10_0,Recon.PolynomialCircuit.eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hh
#print axioms denominator_ne10_0
#print axioms common_product10_0
theorem denominator_ne10_1 (v N Z : K) (h : UpperRegular v N Z) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator10_1) ≠ 0 := by
  have he : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator10_1) = ((1 : K)/(1 : K))*(Recon.PolynomialCircuit.eval ![v,N,Z] factor1)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor2)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor3)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor4)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor6)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor7)^1 := by
    simp only [denominator10_1,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,factor0,factor1,factor2,factor3,factor4,factor5,factor6,factor7,factor8,factor9,factor10,factor11,factor12,factor13,factor14,factor15,factor16] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K)/(1 : K) ≠ 0) (pow_ne_zero 1 h.f1)) (pow_ne_zero 1 h.f2)) (pow_ne_zero 1 h.f3)) (pow_ne_zero 1 h.f4)) (pow_ne_zero 1 h.f6)) (pow_ne_zero 1 h.f7))
theorem common_product10_1 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator10_1)*(Recon.PolynomialCircuit.eval ![v,N,Z] multiplier10_1) = (Recon.PolynomialCircuit.eval ![v,N,Z] common10) := by
  have hh := clearing10_1_zero ![v,N,Z]
  apply sub_eq_zero.mp
  simpa only [clearing10_1,Recon.PolynomialCircuit.eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hh
#print axioms denominator_ne10_1
#print axioms common_product10_1
theorem denominator_ne10_2 (v N Z : K) (h : UpperRegular v N Z) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator10_2) ≠ 0 := by
  have he : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator10_2) = ((1 : K)/(1 : K))*(Recon.PolynomialCircuit.eval ![v,N,Z] factor0)^4*(Recon.PolynomialCircuit.eval ![v,N,Z] factor1)^6*(Recon.PolynomialCircuit.eval ![v,N,Z] factor2)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor3)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor4)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor6)^2*(Recon.PolynomialCircuit.eval ![v,N,Z] factor7)^2*(Recon.PolynomialCircuit.eval ![v,N,Z] factor8)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor9)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor13)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor14)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor15)^1 := by
    simp only [denominator10_2,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,factor0,factor1,factor2,factor3,factor4,factor5,factor6,factor7,factor8,factor9,factor10,factor11,factor12,factor13,factor14,factor15,factor16] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K)/(1 : K) ≠ 0) (pow_ne_zero 4 h.f0)) (pow_ne_zero 6 h.f1)) (pow_ne_zero 1 h.f2)) (pow_ne_zero 1 h.f3)) (pow_ne_zero 1 h.f4)) (pow_ne_zero 2 h.f6)) (pow_ne_zero 2 h.f7)) (pow_ne_zero 1 h.f8)) (pow_ne_zero 1 h.f9)) (pow_ne_zero 1 h.f13)) (pow_ne_zero 1 h.f14)) (pow_ne_zero 1 h.f15))
theorem common_product10_2 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator10_2)*(Recon.PolynomialCircuit.eval ![v,N,Z] multiplier10_2) = (Recon.PolynomialCircuit.eval ![v,N,Z] common10) := by
  have hh := clearing10_2_zero ![v,N,Z]
  apply sub_eq_zero.mp
  simpa only [clearing10_2,Recon.PolynomialCircuit.eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hh
#print axioms denominator_ne10_2
#print axioms common_product10_2
theorem denominator_ne10_3 (v N Z : K) (h : UpperRegular v N Z) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator10_3) ≠ 0 := by
  have he : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator10_3) = ((1 : K)/(1 : K))*(Recon.PolynomialCircuit.eval ![v,N,Z] factor0)^4*(Recon.PolynomialCircuit.eval ![v,N,Z] factor1)^6*(Recon.PolynomialCircuit.eval ![v,N,Z] factor2)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor3)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor4)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor6)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor7)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor9)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor13)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor14)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor15)^1 := by
    simp only [denominator10_3,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,factor0,factor1,factor2,factor3,factor4,factor5,factor6,factor7,factor8,factor9,factor10,factor11,factor12,factor13,factor14,factor15,factor16] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K)/(1 : K) ≠ 0) (pow_ne_zero 4 h.f0)) (pow_ne_zero 6 h.f1)) (pow_ne_zero 1 h.f2)) (pow_ne_zero 1 h.f3)) (pow_ne_zero 1 h.f4)) (pow_ne_zero 1 h.f6)) (pow_ne_zero 1 h.f7)) (pow_ne_zero 1 h.f9)) (pow_ne_zero 1 h.f13)) (pow_ne_zero 1 h.f14)) (pow_ne_zero 1 h.f15))
theorem common_product10_3 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator10_3)*(Recon.PolynomialCircuit.eval ![v,N,Z] multiplier10_3) = (Recon.PolynomialCircuit.eval ![v,N,Z] common10) := by
  have hh := clearing10_3_zero ![v,N,Z]
  apply sub_eq_zero.mp
  simpa only [clearing10_3,Recon.PolynomialCircuit.eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hh
#print axioms denominator_ne10_3
#print axioms common_product10_3
theorem denominator_ne10_4 (v N Z : K) (h : UpperRegular v N Z) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator10_4) ≠ 0 := by
  have he : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator10_4) = ((1 : K)/(1 : K))*(Recon.PolynomialCircuit.eval ![v,N,Z] factor1)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor2)^2*(Recon.PolynomialCircuit.eval ![v,N,Z] factor3)^2*(Recon.PolynomialCircuit.eval ![v,N,Z] factor4)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor6)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor7)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor8)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor9)^1 := by
    simp only [denominator10_4,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,factor0,factor1,factor2,factor3,factor4,factor5,factor6,factor7,factor8,factor9,factor10,factor11,factor12,factor13,factor14,factor15,factor16] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K)/(1 : K) ≠ 0) (pow_ne_zero 1 h.f1)) (pow_ne_zero 2 h.f2)) (pow_ne_zero 2 h.f3)) (pow_ne_zero 1 h.f4)) (pow_ne_zero 1 h.f6)) (pow_ne_zero 1 h.f7)) (pow_ne_zero 1 h.f8)) (pow_ne_zero 1 h.f9))
theorem common_product10_4 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator10_4)*(Recon.PolynomialCircuit.eval ![v,N,Z] multiplier10_4) = (Recon.PolynomialCircuit.eval ![v,N,Z] common10) := by
  have hh := clearing10_4_zero ![v,N,Z]
  apply sub_eq_zero.mp
  simpa only [clearing10_4,Recon.PolynomialCircuit.eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hh
#print axioms denominator_ne10_4
#print axioms common_product10_4
theorem fraction_sum_zero10 (v N Z : K) (h : UpperRegular v N Z) : (((((0+(Recon.PolynomialCircuit.eval ![v,N,Z] numerator10_0)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator10_0))+(Recon.PolynomialCircuit.eval ![v,N,Z] numerator10_1)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator10_1))+(Recon.PolynomialCircuit.eval ![v,N,Z] numerator10_2)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator10_2))+(Recon.PolynomialCircuit.eval ![v,N,Z] numerator10_3)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator10_3))+(Recon.PolynomialCircuit.eval ![v,N,Z] numerator10_4)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator10_4)) = 0 := by
  have hc := common_ne10 v N Z h
  have hs0 := Holonomic.FirstFluxCommonDenominator.fraction (Recon.PolynomialCircuit.eval ![v,N,Z] numerator10_0) (Recon.PolynomialCircuit.eval ![v,N,Z] denominator10_0) (Recon.PolynomialCircuit.eval ![v,N,Z] multiplier10_0) (Recon.PolynomialCircuit.eval ![v,N,Z] common10) (denominator_ne10_0 v N Z h) hc (common_product10_0 v N Z)
  have hs1 := Holonomic.FirstFluxCommonDenominator.fraction (Recon.PolynomialCircuit.eval ![v,N,Z] numerator10_1) (Recon.PolynomialCircuit.eval ![v,N,Z] denominator10_1) (Recon.PolynomialCircuit.eval ![v,N,Z] multiplier10_1) (Recon.PolynomialCircuit.eval ![v,N,Z] common10) (denominator_ne10_1 v N Z h) hc (common_product10_1 v N Z)
  have hs2 := Holonomic.FirstFluxCommonDenominator.fraction (Recon.PolynomialCircuit.eval ![v,N,Z] numerator10_2) (Recon.PolynomialCircuit.eval ![v,N,Z] denominator10_2) (Recon.PolynomialCircuit.eval ![v,N,Z] multiplier10_2) (Recon.PolynomialCircuit.eval ![v,N,Z] common10) (denominator_ne10_2 v N Z h) hc (common_product10_2 v N Z)
  have hs3 := Holonomic.FirstFluxCommonDenominator.fraction (Recon.PolynomialCircuit.eval ![v,N,Z] numerator10_3) (Recon.PolynomialCircuit.eval ![v,N,Z] denominator10_3) (Recon.PolynomialCircuit.eval ![v,N,Z] multiplier10_3) (Recon.PolynomialCircuit.eval ![v,N,Z] common10) (denominator_ne10_3 v N Z h) hc (common_product10_3 v N Z)
  have hs4 := Holonomic.FirstFluxCommonDenominator.fraction (Recon.PolynomialCircuit.eval ![v,N,Z] numerator10_4) (Recon.PolynomialCircuit.eval ![v,N,Z] denominator10_4) (Recon.PolynomialCircuit.eval ![v,N,Z] multiplier10_4) (Recon.PolynomialCircuit.eval ![v,N,Z] common10) (denominator_ne10_4 v N Z h) hc (common_product10_4 v N Z)
  rw [hs0,hs1,hs2,hs3,hs4]
  calc
    _ = (Recon.PolynomialCircuit.eval ![v,N,Z] combined10)/(Recon.PolynomialCircuit.eval ![v,N,Z] common10) := by
      simp only [combined10,Recon.PolynomialCircuit.eval]
      ring
    _ = 0 := by rw [combined10_zero,zero_div]
#print axioms fraction_sum_zero10
theorem common_ne11 (v N Z : K) (h : UpperRegular v N Z) : (Recon.PolynomialCircuit.eval ![v,N,Z] common11) ≠ 0 := by
  have he : (Recon.PolynomialCircuit.eval ![v,N,Z] common11) = ((1 : K)/(1 : K))*(Recon.PolynomialCircuit.eval ![v,N,Z] factor0)^4*(Recon.PolynomialCircuit.eval ![v,N,Z] factor1)^6*(Recon.PolynomialCircuit.eval ![v,N,Z] factor2)^2*(Recon.PolynomialCircuit.eval ![v,N,Z] factor3)^2*(Recon.PolynomialCircuit.eval ![v,N,Z] factor4)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor6)^2*(Recon.PolynomialCircuit.eval ![v,N,Z] factor7)^2*(Recon.PolynomialCircuit.eval ![v,N,Z] factor8)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor9)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor13)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor14)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor15)^1 := by
    simp only [common11,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,factor0,factor1,factor2,factor3,factor4,factor5,factor6,factor7,factor8,factor9,factor10,factor11,factor12,factor13,factor14,factor15,factor16] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K)/(1 : K) ≠ 0) (pow_ne_zero 4 h.f0)) (pow_ne_zero 6 h.f1)) (pow_ne_zero 2 h.f2)) (pow_ne_zero 2 h.f3)) (pow_ne_zero 1 h.f4)) (pow_ne_zero 2 h.f6)) (pow_ne_zero 2 h.f7)) (pow_ne_zero 1 h.f8)) (pow_ne_zero 1 h.f9)) (pow_ne_zero 1 h.f13)) (pow_ne_zero 1 h.f14)) (pow_ne_zero 1 h.f15))
#print axioms common_ne11
theorem denominator_ne11_0 (v N Z : K) (h : UpperRegular v N Z) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator11_0) ≠ 0 := by
  have he : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator11_0) = ((-1 : K)/(1 : K))*(Recon.PolynomialCircuit.eval ![v,N,Z] factor1)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor2)^2*(Recon.PolynomialCircuit.eval ![v,N,Z] factor3)^2*(Recon.PolynomialCircuit.eval ![v,N,Z] factor4)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor8)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor9)^1 := by
    simp only [denominator11_0,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,factor0,factor1,factor2,factor3,factor4,factor5,factor6,factor7,factor8,factor9,factor10,factor11,factor12,factor13,factor14,factor15,factor16] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K)/(1 : K) ≠ 0) (pow_ne_zero 1 h.f1)) (pow_ne_zero 2 h.f2)) (pow_ne_zero 2 h.f3)) (pow_ne_zero 1 h.f4)) (pow_ne_zero 1 h.f8)) (pow_ne_zero 1 h.f9))
theorem common_product11_0 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator11_0)*(Recon.PolynomialCircuit.eval ![v,N,Z] multiplier11_0) = (Recon.PolynomialCircuit.eval ![v,N,Z] common11) := by
  have hh := clearing11_0_zero ![v,N,Z]
  apply sub_eq_zero.mp
  simpa only [clearing11_0,Recon.PolynomialCircuit.eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hh
#print axioms denominator_ne11_0
#print axioms common_product11_0
theorem denominator_ne11_1 (v N Z : K) (h : UpperRegular v N Z) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator11_1) ≠ 0 := by
  have he : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator11_1) = ((1 : K)/(1 : K))*(Recon.PolynomialCircuit.eval ![v,N,Z] factor1)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor2)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor3)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor4)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor6)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor7)^1 := by
    simp only [denominator11_1,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,factor0,factor1,factor2,factor3,factor4,factor5,factor6,factor7,factor8,factor9,factor10,factor11,factor12,factor13,factor14,factor15,factor16] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K)/(1 : K) ≠ 0) (pow_ne_zero 1 h.f1)) (pow_ne_zero 1 h.f2)) (pow_ne_zero 1 h.f3)) (pow_ne_zero 1 h.f4)) (pow_ne_zero 1 h.f6)) (pow_ne_zero 1 h.f7))
theorem common_product11_1 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator11_1)*(Recon.PolynomialCircuit.eval ![v,N,Z] multiplier11_1) = (Recon.PolynomialCircuit.eval ![v,N,Z] common11) := by
  have hh := clearing11_1_zero ![v,N,Z]
  apply sub_eq_zero.mp
  simpa only [clearing11_1,Recon.PolynomialCircuit.eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hh
#print axioms denominator_ne11_1
#print axioms common_product11_1
theorem denominator_ne11_2 (v N Z : K) (h : UpperRegular v N Z) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator11_2) ≠ 0 := by
  have he : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator11_2) = ((1 : K)/(1 : K))*(Recon.PolynomialCircuit.eval ![v,N,Z] factor0)^4*(Recon.PolynomialCircuit.eval ![v,N,Z] factor1)^6*(Recon.PolynomialCircuit.eval ![v,N,Z] factor2)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor3)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor4)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor6)^2*(Recon.PolynomialCircuit.eval ![v,N,Z] factor7)^2*(Recon.PolynomialCircuit.eval ![v,N,Z] factor8)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor9)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor13)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor14)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor15)^1 := by
    simp only [denominator11_2,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,factor0,factor1,factor2,factor3,factor4,factor5,factor6,factor7,factor8,factor9,factor10,factor11,factor12,factor13,factor14,factor15,factor16] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K)/(1 : K) ≠ 0) (pow_ne_zero 4 h.f0)) (pow_ne_zero 6 h.f1)) (pow_ne_zero 1 h.f2)) (pow_ne_zero 1 h.f3)) (pow_ne_zero 1 h.f4)) (pow_ne_zero 2 h.f6)) (pow_ne_zero 2 h.f7)) (pow_ne_zero 1 h.f8)) (pow_ne_zero 1 h.f9)) (pow_ne_zero 1 h.f13)) (pow_ne_zero 1 h.f14)) (pow_ne_zero 1 h.f15))
theorem common_product11_2 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator11_2)*(Recon.PolynomialCircuit.eval ![v,N,Z] multiplier11_2) = (Recon.PolynomialCircuit.eval ![v,N,Z] common11) := by
  have hh := clearing11_2_zero ![v,N,Z]
  apply sub_eq_zero.mp
  simpa only [clearing11_2,Recon.PolynomialCircuit.eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hh
#print axioms denominator_ne11_2
#print axioms common_product11_2
theorem denominator_ne11_3 (v N Z : K) (h : UpperRegular v N Z) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator11_3) ≠ 0 := by
  have he : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator11_3) = ((1 : K)/(1 : K))*(Recon.PolynomialCircuit.eval ![v,N,Z] factor0)^4*(Recon.PolynomialCircuit.eval ![v,N,Z] factor1)^6*(Recon.PolynomialCircuit.eval ![v,N,Z] factor2)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor3)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor4)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor6)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor7)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor9)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor13)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor14)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor15)^1 := by
    simp only [denominator11_3,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,factor0,factor1,factor2,factor3,factor4,factor5,factor6,factor7,factor8,factor9,factor10,factor11,factor12,factor13,factor14,factor15,factor16] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K)/(1 : K) ≠ 0) (pow_ne_zero 4 h.f0)) (pow_ne_zero 6 h.f1)) (pow_ne_zero 1 h.f2)) (pow_ne_zero 1 h.f3)) (pow_ne_zero 1 h.f4)) (pow_ne_zero 1 h.f6)) (pow_ne_zero 1 h.f7)) (pow_ne_zero 1 h.f9)) (pow_ne_zero 1 h.f13)) (pow_ne_zero 1 h.f14)) (pow_ne_zero 1 h.f15))
theorem common_product11_3 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator11_3)*(Recon.PolynomialCircuit.eval ![v,N,Z] multiplier11_3) = (Recon.PolynomialCircuit.eval ![v,N,Z] common11) := by
  have hh := clearing11_3_zero ![v,N,Z]
  apply sub_eq_zero.mp
  simpa only [clearing11_3,Recon.PolynomialCircuit.eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hh
#print axioms denominator_ne11_3
#print axioms common_product11_3
theorem denominator_ne11_4 (v N Z : K) (h : UpperRegular v N Z) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator11_4) ≠ 0 := by
  have he : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator11_4) = ((1 : K)/(1 : K))*(Recon.PolynomialCircuit.eval ![v,N,Z] factor1)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor2)^2*(Recon.PolynomialCircuit.eval ![v,N,Z] factor3)^2*(Recon.PolynomialCircuit.eval ![v,N,Z] factor4)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor6)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor7)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor8)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor9)^1 := by
    simp only [denominator11_4,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,factor0,factor1,factor2,factor3,factor4,factor5,factor6,factor7,factor8,factor9,factor10,factor11,factor12,factor13,factor14,factor15,factor16] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K)/(1 : K) ≠ 0) (pow_ne_zero 1 h.f1)) (pow_ne_zero 2 h.f2)) (pow_ne_zero 2 h.f3)) (pow_ne_zero 1 h.f4)) (pow_ne_zero 1 h.f6)) (pow_ne_zero 1 h.f7)) (pow_ne_zero 1 h.f8)) (pow_ne_zero 1 h.f9))
theorem common_product11_4 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator11_4)*(Recon.PolynomialCircuit.eval ![v,N,Z] multiplier11_4) = (Recon.PolynomialCircuit.eval ![v,N,Z] common11) := by
  have hh := clearing11_4_zero ![v,N,Z]
  apply sub_eq_zero.mp
  simpa only [clearing11_4,Recon.PolynomialCircuit.eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hh
#print axioms denominator_ne11_4
#print axioms common_product11_4
theorem fraction_sum_zero11 (v N Z : K) (h : UpperRegular v N Z) : (((((0+(Recon.PolynomialCircuit.eval ![v,N,Z] numerator11_0)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator11_0))+(Recon.PolynomialCircuit.eval ![v,N,Z] numerator11_1)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator11_1))+(Recon.PolynomialCircuit.eval ![v,N,Z] numerator11_2)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator11_2))+(Recon.PolynomialCircuit.eval ![v,N,Z] numerator11_3)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator11_3))+(Recon.PolynomialCircuit.eval ![v,N,Z] numerator11_4)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator11_4)) = 0 := by
  have hc := common_ne11 v N Z h
  have hs0 := Holonomic.FirstFluxCommonDenominator.fraction (Recon.PolynomialCircuit.eval ![v,N,Z] numerator11_0) (Recon.PolynomialCircuit.eval ![v,N,Z] denominator11_0) (Recon.PolynomialCircuit.eval ![v,N,Z] multiplier11_0) (Recon.PolynomialCircuit.eval ![v,N,Z] common11) (denominator_ne11_0 v N Z h) hc (common_product11_0 v N Z)
  have hs1 := Holonomic.FirstFluxCommonDenominator.fraction (Recon.PolynomialCircuit.eval ![v,N,Z] numerator11_1) (Recon.PolynomialCircuit.eval ![v,N,Z] denominator11_1) (Recon.PolynomialCircuit.eval ![v,N,Z] multiplier11_1) (Recon.PolynomialCircuit.eval ![v,N,Z] common11) (denominator_ne11_1 v N Z h) hc (common_product11_1 v N Z)
  have hs2 := Holonomic.FirstFluxCommonDenominator.fraction (Recon.PolynomialCircuit.eval ![v,N,Z] numerator11_2) (Recon.PolynomialCircuit.eval ![v,N,Z] denominator11_2) (Recon.PolynomialCircuit.eval ![v,N,Z] multiplier11_2) (Recon.PolynomialCircuit.eval ![v,N,Z] common11) (denominator_ne11_2 v N Z h) hc (common_product11_2 v N Z)
  have hs3 := Holonomic.FirstFluxCommonDenominator.fraction (Recon.PolynomialCircuit.eval ![v,N,Z] numerator11_3) (Recon.PolynomialCircuit.eval ![v,N,Z] denominator11_3) (Recon.PolynomialCircuit.eval ![v,N,Z] multiplier11_3) (Recon.PolynomialCircuit.eval ![v,N,Z] common11) (denominator_ne11_3 v N Z h) hc (common_product11_3 v N Z)
  have hs4 := Holonomic.FirstFluxCommonDenominator.fraction (Recon.PolynomialCircuit.eval ![v,N,Z] numerator11_4) (Recon.PolynomialCircuit.eval ![v,N,Z] denominator11_4) (Recon.PolynomialCircuit.eval ![v,N,Z] multiplier11_4) (Recon.PolynomialCircuit.eval ![v,N,Z] common11) (denominator_ne11_4 v N Z h) hc (common_product11_4 v N Z)
  rw [hs0,hs1,hs2,hs3,hs4]
  calc
    _ = (Recon.PolynomialCircuit.eval ![v,N,Z] combined11)/(Recon.PolynomialCircuit.eval ![v,N,Z] common11) := by
      simp only [combined11,Recon.PolynomialCircuit.eval]
      ring
    _ = 0 := by rw [combined11_zero,zero_div]
#print axioms fraction_sum_zero11
end
end JonesRec.Skein.K811PhysicalColorUpperSharedFractions
