import JonesRec.Skein.K811PhysicalOriginalFFlatActual
import JonesRec.Skein.K811PhysicalTerminalOriginalDomain
import JonesRec.Skein.K811PhysicalTerminalSparse03
import JonesRec.Skein.K811PhysicalTerminalBalances
namespace JonesRec.Skein.K811PhysicalTerminalQuotient03
open K811PhysicalColorUpperSharedFractions
open K811PhysicalOriginalFFlatData
open Holonomic.TerminalOriginalTensor811.Data
noncomputable section
variable {K : Type*} [Field K] [Algebra ℚ K]
local instance : CharZero K := algebraRat.charZero K
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
def Fn0part0 (v N Y Z : K) : K := ((((Z)+((-1 : K)*v^(2 : ℕ)*N^(2 : ℕ)))+(((-1 : K)*v^(2 : ℕ)*N^(2 : ℕ)*Z)+(v^(4 : ℕ)*N^(4 : ℕ))))+((((-1 : K)*v^(6 : ℕ)*N^(4 : ℕ)*Z)+(v^(8 : ℕ)*N^(6 : ℕ)))+((v^(8 : ℕ)*N^(6 : ℕ)*Z)+((-1 : K)*v^(10 : ℕ)*N^(8 : ℕ)))))
def Fn0 (v N Y Z : K) : K := Fn0part0 v N Y Z
def Fd0part0 (v N Y Z : K) : K := (((v^(14 : ℕ)*N^(10 : ℕ))+((-1 : K)*v^(18 : ℕ)*N^(12 : ℕ)))+(((-1 : K)*v^(18 : ℕ)*N^(12 : ℕ)*Z)+(v^(22 : ℕ)*N^(14 : ℕ)*Z)))
def Fd0 (v N Y Z : K) : K := Fd0part0 v N Y Z
def Sn0part0 (v N Y Z : K) : K := (v^(4 : ℕ)*N^(2 : ℕ))
def Sn0 (v N Y Z : K) : K := Sn0part0 v N Y Z
def Sd0part0 (v N Y Z : K) : K := (((-1 : K))+(v^(4 : ℕ)*N^(4 : ℕ)))
def Sd0 (v N Y Z : K) : K := Sd0part0 v N Y Z
def En0part0 (v N Y Z : K) : K := ((1 : K))
def En0 (v N Y Z : K) : K := En0part0 v N Y Z
def Ed0part0 (v N Y Z : K) : K := ((1 : K))
def Ed0 (v N Y Z : K) : K := Ed0part0 v N Y Z
def Pn0part0 (v N Y Z : K) : K := ((((Z)+((-1 : K)*v^(2 : ℕ)*N^(2 : ℕ)))+(((-1 : K)*v^(2 : ℕ)*N^(2 : ℕ)*Z)+(v^(4 : ℕ)*N^(4 : ℕ))))+((((-1 : K)*v^(6 : ℕ)*N^(4 : ℕ)*Z)+(v^(8 : ℕ)*N^(6 : ℕ)))+((v^(8 : ℕ)*N^(6 : ℕ)*Z)+((-1 : K)*v^(10 : ℕ)*N^(8 : ℕ)))))
def Pn0 (v N Y Z : K) : K := Pn0part0 v N Y Z
def Pd0part0 (v N Y Z : K) : K := (((((-1 : K)*v^(10 : ℕ)*N^(8 : ℕ))+(v^(14 : ℕ)*N^(10 : ℕ)))+((v^(14 : ℕ)*N^(10 : ℕ)*Z)+(v^(14 : ℕ)*N^(12 : ℕ))))+((((-1 : K)*v^(18 : ℕ)*N^(12 : ℕ)*Z)+((-1 : K)*v^(18 : ℕ)*N^(14 : ℕ)))+(((-1 : K)*v^(18 : ℕ)*N^(14 : ℕ)*Z)+(v^(22 : ℕ)*N^(16 : ℕ)*Z))))
def Pd0 (v N Y Z : K) : K := Pd0part0 v N Y Z
theorem Fd0_ne (v N Z : K) (h : UpperRegular v N Z) : (Fd0 v N (N^2) Z) ≠ 0 := by
  have he : (Fd0 v N (N^2) Z) = (1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor0)^10*(Recon.PolynomialCircuit.eval ![v,N,Z] factor1)^14*(Recon.PolynomialCircuit.eval ![v,N,Z] factor2)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor3)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor4)^1 := by simp only [Fd0,Fd0part0,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor0,factor1,factor2,factor3,factor4] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 10 h.f0)) (pow_ne_zero 14 h.f1)) (pow_ne_zero 1 h.f2)) (pow_ne_zero 1 h.f3)) (pow_ne_zero 1 h.f4))
theorem Sd0_ne (v N Z : K) (h : UpperRegular v N Z) : (Sd0 v N (N^2) Z) ≠ 0 := by
  have he : (Sd0 v N (N^2) Z) = (1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor11)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor12)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor15)^1 := by simp only [Sd0,Sd0part0,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor11,factor12,factor15] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 1 h.f11)) (pow_ne_zero 1 h.f12)) (pow_ne_zero 1 h.f15))
theorem Ed0_ne (v N Z : K) (h : UpperRegular v N Z) : (Ed0 v N (N^2) Z) ≠ 0 := by
  have he : (Ed0 v N (N^2) Z) = (1 : K) := by simp only [Ed0,Ed0part0,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons] <;> ring
  rw [he]
  exact (by norm_num : (1 : K) ≠ 0)
theorem Pd0_ne (v N Z : K) (h : UpperRegular v N Z) : (Pd0 v N (N^2) Z) ≠ 0 := by
  have he : (Pd0 v N (N^2) Z) = (1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor0)^8*(Recon.PolynomialCircuit.eval ![v,N,Z] factor1)^10*(Recon.PolynomialCircuit.eval ![v,N,Z] factor2)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor3)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor4)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor11)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor12)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor15)^1 := by simp only [Pd0,Pd0part0,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor0,factor1,factor2,factor3,factor4,factor11,factor12,factor15] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 8 h.f0)) (pow_ne_zero 10 h.f1)) (pow_ne_zero 1 h.f2)) (pow_ne_zero 1 h.f3)) (pow_ne_zero 1 h.f4)) (pow_ne_zero 1 h.f11)) (pow_ne_zero 1 h.f12)) (pow_ne_zero 1 h.f15))
theorem q0_source (v N Z : K) : K811PhysicalInteriorModel.q1 v N Z = (Fn0 v N (N^2) Z)/(Fd0 v N (N^2) Z) := by
  simp only [K811PhysicalInteriorModel.q1,K811PhysicalOffset1Literals.fraction1,K811PhysicalOffset1Literals.numerator1,K811PhysicalOffset1Literals.denominator1,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,div_eq_mul_inv]
  congr 1 <;> simp only [Fn0,Fn0part0,Fd0,Fd0part0] <;> ring
theorem s0_source (v N Z : K) : Holonomic.ThirdSourceMoments811.literalShape v N (N^2) 1 = (Sn0 v N (N^2) Z)/(Sd0 v N (N^2) Z) := by
  simp only [Holonomic.ThirdSourceMoments811.literalShape,Holonomic.ThirdSourceMoments811.literalNumerator,Holonomic.ThirdSourceMoments811.literalDenominator]
  change v^4*N^2/(v^4*N^2*N^2-1) = (Sn0 v N (N^2) Z)/(Sd0 v N (N^2) Z)
  congr 1 <;> simp only [Sn0,Sn0part0,Sd0,Sd0part0] <;> ring
theorem En0_source (v N Z : K) : Recon.PolynomialCircuit.eval ![v,N,N^2,Z] originalNumerator10 = (En0 v N (N^2) Z) := by
  simp only [originalNumerator10,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,En0,En0part0] <;> ring
theorem Ed0_source (v N Z : K) : Recon.PolynomialCircuit.eval ![v,N,N^2,Z] originalDenominator10 = (Ed0 v N (N^2) Z) := by
  simp only [originalDenominator10,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Ed0,Ed0part0] <;> ring
theorem product0 (v N Z : K) (h : UpperRegular v N Z) : (K811PhysicalInteriorModel.q1 v N Z * Holonomic.ThirdSourceMoments811.literalShape v N (N^2) 1) * originalValue10 v N (N^2) Z = (Pn0 v N (N^2) Z)/(Pd0 v N (N^2) Z) := by
  rw [q0_source,s0_source,originalValue10,En0_source,Ed0_source,div_mul_div_comm,div_mul_div_comm]
  apply (div_eq_div_iff (mul_ne_zero (mul_ne_zero (Fd0_ne v N Z h) (Sd0_ne v N Z h)) (Ed0_ne v N Z h)) (Pd0_ne v N Z h)).mpr
  simp only [Fn0,Fn0part0,Fd0,Fd0part0,Sn0,Sn0part0,Sd0,Sd0part0,En0,En0part0,Ed0,Ed0part0,Pn0,Pn0part0,Pd0,Pd0part0] <;> ring
#print axioms product0
def Fn1part0 (v N Y Z : K) : K := ((((Z)+((-1 : K)*v^(2 : ℕ)*N^(2 : ℕ)))+(((-1 : K)*v^(2 : ℕ)*N^(2 : ℕ)*Z)+(v^(4 : ℕ)*N^(4 : ℕ))))+((((-1 : K)*v^(6 : ℕ)*N^(4 : ℕ)*Z)+(v^(8 : ℕ)*N^(6 : ℕ)))+((v^(8 : ℕ)*N^(6 : ℕ)*Z)+((-1 : K)*v^(10 : ℕ)*N^(8 : ℕ)))))
def Fn1 (v N Y Z : K) : K := Fn1part0 v N Y Z
def Fd1part0 (v N Y Z : K) : K := (((v^(14 : ℕ)*N^(10 : ℕ))+((-1 : K)*v^(18 : ℕ)*N^(12 : ℕ)))+(((-1 : K)*v^(18 : ℕ)*N^(12 : ℕ)*Z)+(v^(22 : ℕ)*N^(14 : ℕ)*Z)))
def Fd1 (v N Y Z : K) : K := Fd1part0 v N Y Z
def Sn1part0 (v N Y Z : K) : K := (v^(4 : ℕ)*N^(2 : ℕ))
def Sn1 (v N Y Z : K) : K := Sn1part0 v N Y Z
def Sd1part0 (v N Y Z : K) : K := (((-1 : K))+(v^(4 : ℕ)*N^(4 : ℕ)))
def Sd1 (v N Y Z : K) : K := Sd1part0 v N Y Z
def En1part0 (v N Y Z : K) : K := (((v^(2 : ℕ)*N^(2 : ℕ))+((-1 : K)*v^(4 : ℕ)*N^(4 : ℕ)*Z))+(((-1 : K)*v^(8 : ℕ)*N^(6 : ℕ))+(v^(10 : ℕ)*N^(8 : ℕ)*Z)))
def En1 (v N Y Z : K) : K := En1part0 v N Y Z
def Ed1part0 (v N Y Z : K) : K := (((Z)+((-1 : K)*v^(2 : ℕ)*Z))+(((-1 : K)*v^(2 : ℕ)*N^(2 : ℕ))+(v^(4 : ℕ)*N^(2 : ℕ))))
def Ed1 (v N Y Z : K) : K := Ed1part0 v N Y Z
def Pn1part0 (v N Y Z : K) : K := (((((-1 : K))+((v^(2 : ℕ)*N^(2 : ℕ))+(v^(2 : ℕ)*N^(2 : ℕ)*Z)))+(((-1 : K)*v^(4 : ℕ)*N^(4 : ℕ)*Z)+(((2 : K)*v^(6 : ℕ)*N^(4 : ℕ))+((-2 : K)*v^(8 : ℕ)*N^(6 : ℕ)))))+((((-2 : K)*v^(8 : ℕ)*N^(6 : ℕ)*Z)+(((2 : K)*v^(10 : ℕ)*N^(8 : ℕ)*Z)+((-1 : K)*v^(12 : ℕ)*N^(8 : ℕ))))+((v^(14 : ℕ)*N^(10 : ℕ))+((v^(14 : ℕ)*N^(10 : ℕ)*Z)+((-1 : K)*v^(16 : ℕ)*N^(12 : ℕ)*Z)))))
def Pn1 (v N Y Z : K) : K := Pn1part0 v N Y Z
def Pd1part0 (v N Y Z : K) : K := (((((v^(8 : ℕ)*N^(6 : ℕ))+((-1 : K)*v^(10 : ℕ)*N^(6 : ℕ)))+(((-1 : K)*v^(12 : ℕ)*N^(8 : ℕ))+((-1 : K)*v^(12 : ℕ)*N^(8 : ℕ)*Z)))+((((-1 : K)*v^(12 : ℕ)*N^(10 : ℕ))+(v^(14 : ℕ)*N^(8 : ℕ)))+((v^(14 : ℕ)*N^(8 : ℕ)*Z)+(v^(14 : ℕ)*N^(10 : ℕ)))))+((((v^(16 : ℕ)*N^(10 : ℕ)*Z)+(v^(16 : ℕ)*N^(12 : ℕ)))+((v^(16 : ℕ)*N^(12 : ℕ)*Z)+((-1 : K)*v^(18 : ℕ)*N^(10 : ℕ)*Z)))+((((-1 : K)*v^(18 : ℕ)*N^(12 : ℕ))+((-1 : K)*v^(18 : ℕ)*N^(12 : ℕ)*Z))+(((-1 : K)*v^(20 : ℕ)*N^(14 : ℕ)*Z)+(v^(22 : ℕ)*N^(14 : ℕ)*Z)))))
def Pd1 (v N Y Z : K) : K := Pd1part0 v N Y Z
theorem Fd1_ne (v N Z : K) (h : UpperRegular v N Z) : (Fd1 v N (N^2) Z) ≠ 0 := by
  have he : (Fd1 v N (N^2) Z) = (1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor0)^10*(Recon.PolynomialCircuit.eval ![v,N,Z] factor1)^14*(Recon.PolynomialCircuit.eval ![v,N,Z] factor2)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor3)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor4)^1 := by simp only [Fd1,Fd1part0,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor0,factor1,factor2,factor3,factor4] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 10 h.f0)) (pow_ne_zero 14 h.f1)) (pow_ne_zero 1 h.f2)) (pow_ne_zero 1 h.f3)) (pow_ne_zero 1 h.f4))
theorem Sd1_ne (v N Z : K) (h : UpperRegular v N Z) : (Sd1 v N (N^2) Z) ≠ 0 := by
  have he : (Sd1 v N (N^2) Z) = (1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor11)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor12)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor15)^1 := by simp only [Sd1,Sd1part0,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor11,factor12,factor15] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 1 h.f11)) (pow_ne_zero 1 h.f12)) (pow_ne_zero 1 h.f15))
theorem Ed1_ne (v N Z : K) (h : UpperRegular v N Z) : (Ed1 v N (N^2) Z) ≠ 0 := by
  have he : (Ed1 v N (N^2) Z) = (1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor13)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor14)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor16)^1 := by simp only [Ed1,Ed1part0,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor13,factor14,factor16] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 1 h.f13)) (pow_ne_zero 1 h.f14)) (pow_ne_zero 1 h.f16))
theorem Pd1_ne (v N Z : K) (h : UpperRegular v N Z) : (Pd1 v N (N^2) Z) ≠ 0 := by
  have he : (Pd1 v N (N^2) Z) = (1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor0)^6*(Recon.PolynomialCircuit.eval ![v,N,Z] factor1)^8*(Recon.PolynomialCircuit.eval ![v,N,Z] factor2)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor3)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor4)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor11)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor12)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor13)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor14)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor15)^1 := by simp only [Pd1,Pd1part0,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor0,factor1,factor2,factor3,factor4,factor11,factor12,factor13,factor14,factor15] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 6 h.f0)) (pow_ne_zero 8 h.f1)) (pow_ne_zero 1 h.f2)) (pow_ne_zero 1 h.f3)) (pow_ne_zero 1 h.f4)) (pow_ne_zero 1 h.f11)) (pow_ne_zero 1 h.f12)) (pow_ne_zero 1 h.f13)) (pow_ne_zero 1 h.f14)) (pow_ne_zero 1 h.f15))
theorem q1_source (v N Z : K) : K811PhysicalInteriorModel.q1 v N Z = (Fn1 v N (N^2) Z)/(Fd1 v N (N^2) Z) := by
  simp only [K811PhysicalInteriorModel.q1,K811PhysicalOffset1Literals.fraction1,K811PhysicalOffset1Literals.numerator1,K811PhysicalOffset1Literals.denominator1,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,div_eq_mul_inv]
  congr 1 <;> simp only [Fn1,Fn1part0,Fd1,Fd1part0] <;> ring
theorem s1_source (v N Z : K) : Holonomic.ThirdSourceMoments811.literalShape v N (N^2) 1 = (Sn1 v N (N^2) Z)/(Sd1 v N (N^2) Z) := by
  simp only [Holonomic.ThirdSourceMoments811.literalShape,Holonomic.ThirdSourceMoments811.literalNumerator,Holonomic.ThirdSourceMoments811.literalDenominator]
  change v^4*N^2/(v^4*N^2*N^2-1) = (Sn1 v N (N^2) Z)/(Sd1 v N (N^2) Z)
  congr 1 <;> simp only [Sn1,Sn1part0,Sd1,Sd1part0] <;> ring
theorem En1_source (v N Z : K) : Recon.PolynomialCircuit.eval ![v,N,N^2,Z] originalNumerator11 = (En1 v N (N^2) Z) := by
  simp only [originalNumerator11,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,En1,En1part0] <;> ring
theorem Ed1_source (v N Z : K) : Recon.PolynomialCircuit.eval ![v,N,N^2,Z] originalDenominator11 = (Ed1 v N (N^2) Z) := by
  simp only [originalDenominator11,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Ed1,Ed1part0] <;> ring
theorem product1 (v N Z : K) (h : UpperRegular v N Z) : (K811PhysicalInteriorModel.q1 v N Z * Holonomic.ThirdSourceMoments811.literalShape v N (N^2) 1) * originalValue11 v N (N^2) Z = (Pn1 v N (N^2) Z)/(Pd1 v N (N^2) Z) := by
  rw [q1_source,s1_source,originalValue11,En1_source,Ed1_source,div_mul_div_comm,div_mul_div_comm]
  apply (div_eq_div_iff (mul_ne_zero (mul_ne_zero (Fd1_ne v N Z h) (Sd1_ne v N Z h)) (Ed1_ne v N Z h)) (Pd1_ne v N Z h)).mpr
  simp only [Fn1,Fn1part0,Fd1,Fd1part0,Sn1,Sn1part0,Sd1,Sd1part0,En1,En1part0,Ed1,Ed1part0,Pn1,Pn1part0,Pd1,Pd1part0] <;> ring
#print axioms product1
def Fn2part0 (v N Y Z : K) : K := ((((Z)+(((-1 : K)*v^(2 : ℕ)*N^(2 : ℕ))+((-1 : K)*v^(2 : ℕ)*N^(2 : ℕ)*Z)))+((v^(4 : ℕ)*N^(4 : ℕ))+(((-2 : K)*v^(6 : ℕ)*N^(4 : ℕ)*Z)+((2 : K)*v^(8 : ℕ)*N^(6 : ℕ)))))+((((2 : K)*v^(8 : ℕ)*N^(6 : ℕ)*Z)+(((-2 : K)*v^(10 : ℕ)*N^(8 : ℕ))+(v^(12 : ℕ)*N^(8 : ℕ)*Z)))+(((-1 : K)*v^(14 : ℕ)*N^(10 : ℕ))+(((-1 : K)*v^(14 : ℕ)*N^(10 : ℕ)*Z)+(v^(16 : ℕ)*N^(12 : ℕ))))))
def Fn2 (v N Y Z : K) : K := Fn2part0 v N Y Z
def Fd2part0 (v N Y Z : K) : K := (((v^(18 : ℕ)*N^(12 : ℕ))+((-1 : K)*v^(22 : ℕ)*N^(14 : ℕ)))+(((-1 : K)*v^(22 : ℕ)*N^(14 : ℕ)*Z)+(v^(26 : ℕ)*N^(16 : ℕ)*Z)))
def Fd2 (v N Y Z : K) : K := Fd2part0 v N Y Z
def Sn2part0 (v N Y Z : K) : K := (v^(4 : ℕ)*N^(2 : ℕ))
def Sn2 (v N Y Z : K) : K := Sn2part0 v N Y Z
def Sd2part0 (v N Y Z : K) : K := (((-1 : K))+(v^(4 : ℕ)*N^(4 : ℕ)))
def Sd2 (v N Y Z : K) : K := Sd2part0 v N Y Z
def En2part0 (v N Y Z : K) : K := ((-1 : K)*v^(4 : ℕ)*N^(2 : ℕ))
def En2 (v N Y Z : K) : K := En2part0 v N Y Z
def Ed2part0 (v N Y Z : K) : K := (((1 : K))+((-1 : K)*v^(6 : ℕ)*N^(4 : ℕ)))
def Ed2 (v N Y Z : K) : K := Ed2part0 v N Y Z
def Pn2part0 (v N Y Z : K) : K := ((((Z)+((-1 : K)*v^(2 : ℕ)*N^(2 : ℕ)))+(((-1 : K)*v^(2 : ℕ)*N^(2 : ℕ)*Z)+(v^(4 : ℕ)*N^(4 : ℕ))))+((((-1 : K)*v^(6 : ℕ)*N^(4 : ℕ)*Z)+(v^(8 : ℕ)*N^(6 : ℕ)))+((v^(8 : ℕ)*N^(6 : ℕ)*Z)+((-1 : K)*v^(10 : ℕ)*N^(8 : ℕ)))))
def Pn2 (v N Y Z : K) : K := Pn2part0 v N Y Z
def Pd2part0 (v N Y Z : K) : K := ((((v^(10 : ℕ)*N^(8 : ℕ))+((-1 : K)*v^(14 : ℕ)*N^(10 : ℕ)))+(((-1 : K)*v^(14 : ℕ)*N^(10 : ℕ)*Z)+((-1 : K)*v^(14 : ℕ)*N^(12 : ℕ))))+(((v^(18 : ℕ)*N^(12 : ℕ)*Z)+(v^(18 : ℕ)*N^(14 : ℕ)))+((v^(18 : ℕ)*N^(14 : ℕ)*Z)+((-1 : K)*v^(22 : ℕ)*N^(16 : ℕ)*Z))))
def Pd2 (v N Y Z : K) : K := Pd2part0 v N Y Z
theorem Fd2_ne (v N Z : K) (h : UpperRegular v N Z) : (Fd2 v N (N^2) Z) ≠ 0 := by
  have he : (Fd2 v N (N^2) Z) = (1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor0)^12*(Recon.PolynomialCircuit.eval ![v,N,Z] factor1)^18*(Recon.PolynomialCircuit.eval ![v,N,Z] factor2)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor3)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor4)^1 := by simp only [Fd2,Fd2part0,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor0,factor1,factor2,factor3,factor4] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 12 h.f0)) (pow_ne_zero 18 h.f1)) (pow_ne_zero 1 h.f2)) (pow_ne_zero 1 h.f3)) (pow_ne_zero 1 h.f4))
theorem Sd2_ne (v N Z : K) (h : UpperRegular v N Z) : (Sd2 v N (N^2) Z) ≠ 0 := by
  have he : (Sd2 v N (N^2) Z) = (1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor11)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor12)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor15)^1 := by simp only [Sd2,Sd2part0,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor11,factor12,factor15] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 1 h.f11)) (pow_ne_zero 1 h.f12)) (pow_ne_zero 1 h.f15))
theorem Ed2_ne (v N Z : K) (h : UpperRegular v N Z) : (Ed2 v N (N^2) Z) ≠ 0 := by
  have he : (Ed2 v N (N^2) Z) = (-1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor6)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor7)^1 := by simp only [Ed2,Ed2part0,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor6,factor7] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) ≠ 0) (pow_ne_zero 1 h.f6)) (pow_ne_zero 1 h.f7))
theorem Pd2_ne (v N Z : K) (h : UpperRegular v N Z) : (Pd2 v N (N^2) Z) ≠ 0 := by
  have he : (Pd2 v N (N^2) Z) = (-1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor0)^8*(Recon.PolynomialCircuit.eval ![v,N,Z] factor1)^10*(Recon.PolynomialCircuit.eval ![v,N,Z] factor2)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor3)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor4)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor11)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor12)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor15)^1 := by simp only [Pd2,Pd2part0,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor0,factor1,factor2,factor3,factor4,factor11,factor12,factor15] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) ≠ 0) (pow_ne_zero 8 h.f0)) (pow_ne_zero 10 h.f1)) (pow_ne_zero 1 h.f2)) (pow_ne_zero 1 h.f3)) (pow_ne_zero 1 h.f4)) (pow_ne_zero 1 h.f11)) (pow_ne_zero 1 h.f12)) (pow_ne_zero 1 h.f15))
theorem q2_source (v N Z : K) : K811PhysicalInteriorModel.q2 v N Z = (Fn2 v N (N^2) Z)/(Fd2 v N (N^2) Z) := by
  simp only [K811PhysicalInteriorModel.q2,K811PhysicalOffset1Literals.fraction2,K811PhysicalOffset1Literals.numerator2,K811PhysicalOffset1Literals.denominator2,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,div_eq_mul_inv]
  congr 1 <;> simp only [Fn2,Fn2part0,Fd2,Fd2part0] <;> ring
theorem s2_source (v N Z : K) : Holonomic.ThirdSourceMoments811.literalShape v N (N^2) 1 = (Sn2 v N (N^2) Z)/(Sd2 v N (N^2) Z) := by
  simp only [Holonomic.ThirdSourceMoments811.literalShape,Holonomic.ThirdSourceMoments811.literalNumerator,Holonomic.ThirdSourceMoments811.literalDenominator]
  change v^4*N^2/(v^4*N^2*N^2-1) = (Sn2 v N (N^2) Z)/(Sd2 v N (N^2) Z)
  congr 1 <;> simp only [Sn2,Sn2part0,Sd2,Sd2part0] <;> ring
theorem En2_source (v N Z : K) : Recon.PolynomialCircuit.eval ![v,N,N^2,Z] originalNumerator13 = (En2 v N (N^2) Z) := by
  simp only [originalNumerator13,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,En2,En2part0] <;> ring
theorem Ed2_source (v N Z : K) : Recon.PolynomialCircuit.eval ![v,N,N^2,Z] originalDenominator13 = (Ed2 v N (N^2) Z) := by
  simp only [originalDenominator13,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Ed2,Ed2part0] <;> ring
theorem product2 (v N Z : K) (h : UpperRegular v N Z) : (K811PhysicalInteriorModel.q2 v N Z * Holonomic.ThirdSourceMoments811.literalShape v N (N^2) 1) * originalValue13 v N (N^2) Z = (Pn2 v N (N^2) Z)/(Pd2 v N (N^2) Z) := by
  rw [q2_source,s2_source,originalValue13,En2_source,Ed2_source,div_mul_div_comm,div_mul_div_comm]
  apply (div_eq_div_iff (mul_ne_zero (mul_ne_zero (Fd2_ne v N Z h) (Sd2_ne v N Z h)) (Ed2_ne v N Z h)) (Pd2_ne v N Z h)).mpr
  simp only [Fn2,Fn2part0,Fd2,Fd2part0,Sn2,Sn2part0,Sd2,Sd2part0,En2,En2part0,Ed2,Ed2part0,Pn2,Pn2part0,Pd2,Pd2part0] <;> ring
#print axioms product2
def Fn3part0 (v N Y Z : K) : K := ((((Z)+(((-1 : K)*v^(2 : ℕ)*N^(2 : ℕ))+((-1 : K)*v^(2 : ℕ)*N^(2 : ℕ)*Z)))+((v^(4 : ℕ)*N^(4 : ℕ))+(((-2 : K)*v^(6 : ℕ)*N^(4 : ℕ)*Z)+((2 : K)*v^(8 : ℕ)*N^(6 : ℕ)))))+((((2 : K)*v^(8 : ℕ)*N^(6 : ℕ)*Z)+(((-2 : K)*v^(10 : ℕ)*N^(8 : ℕ))+(v^(12 : ℕ)*N^(8 : ℕ)*Z)))+(((-1 : K)*v^(14 : ℕ)*N^(10 : ℕ))+(((-1 : K)*v^(14 : ℕ)*N^(10 : ℕ)*Z)+(v^(16 : ℕ)*N^(12 : ℕ))))))
def Fn3 (v N Y Z : K) : K := Fn3part0 v N Y Z
def Fd3part0 (v N Y Z : K) : K := (((v^(18 : ℕ)*N^(12 : ℕ))+((-1 : K)*v^(22 : ℕ)*N^(14 : ℕ)))+(((-1 : K)*v^(22 : ℕ)*N^(14 : ℕ)*Z)+(v^(26 : ℕ)*N^(16 : ℕ)*Z)))
def Fd3 (v N Y Z : K) : K := Fd3part0 v N Y Z
def Sn3part0 (v N Y Z : K) : K := (v^(4 : ℕ)*N^(2 : ℕ))
def Sn3 (v N Y Z : K) : K := Sn3part0 v N Y Z
def Sd3part0 (v N Y Z : K) : K := (((-1 : K))+(v^(4 : ℕ)*N^(4 : ℕ)))
def Sd3 (v N Y Z : K) : K := Sd3part0 v N Y Z
def En3part0 (v N Y Z : K) : K := ((v^(6 : ℕ)*N^(4 : ℕ))+((-1 : K)*v^(8 : ℕ)*N^(6 : ℕ)*Z))
def En3 (v N Y Z : K) : K := En3part0 v N Y Z
def Ed3part0 (v N Y Z : K) : K := ((((-1 : K)*Z)+(v^(2 : ℕ)*Z))+((v^(2 : ℕ)*N^(2 : ℕ))+((-1 : K)*v^(4 : ℕ)*N^(2 : ℕ))))
def Ed3 (v N Y Z : K) : K := Ed3part0 v N Y Z
def Pn3part0 (v N Y Z : K) : K := (((((-1 : K))+((v^(2 : ℕ)*N^(2 : ℕ))+(v^(2 : ℕ)*N^(2 : ℕ)*Z)))+(((-1 : K)*v^(4 : ℕ)*N^(4 : ℕ)*Z)+(((2 : K)*v^(6 : ℕ)*N^(4 : ℕ))+((-2 : K)*v^(8 : ℕ)*N^(6 : ℕ)))))+((((-2 : K)*v^(8 : ℕ)*N^(6 : ℕ)*Z)+(((2 : K)*v^(10 : ℕ)*N^(8 : ℕ)*Z)+((-1 : K)*v^(12 : ℕ)*N^(8 : ℕ))))+((v^(14 : ℕ)*N^(10 : ℕ))+((v^(14 : ℕ)*N^(10 : ℕ)*Z)+((-1 : K)*v^(16 : ℕ)*N^(12 : ℕ)*Z)))))
def Pn3 (v N Y Z : K) : K := Pn3part0 v N Y Z
def Pd3part0 (v N Y Z : K) : K := ((((((-1 : K)*v^(8 : ℕ)*N^(6 : ℕ))+(v^(10 : ℕ)*N^(6 : ℕ)))+((v^(12 : ℕ)*N^(8 : ℕ))+(v^(12 : ℕ)*N^(8 : ℕ)*Z)))+(((v^(12 : ℕ)*N^(10 : ℕ))+((-1 : K)*v^(14 : ℕ)*N^(8 : ℕ)))+(((-1 : K)*v^(14 : ℕ)*N^(8 : ℕ)*Z)+((-1 : K)*v^(14 : ℕ)*N^(10 : ℕ)))))+(((((-1 : K)*v^(16 : ℕ)*N^(10 : ℕ)*Z)+((-1 : K)*v^(16 : ℕ)*N^(12 : ℕ)))+(((-1 : K)*v^(16 : ℕ)*N^(12 : ℕ)*Z)+(v^(18 : ℕ)*N^(10 : ℕ)*Z)))+(((v^(18 : ℕ)*N^(12 : ℕ))+(v^(18 : ℕ)*N^(12 : ℕ)*Z))+((v^(20 : ℕ)*N^(14 : ℕ)*Z)+((-1 : K)*v^(22 : ℕ)*N^(14 : ℕ)*Z)))))
def Pd3 (v N Y Z : K) : K := Pd3part0 v N Y Z
theorem Fd3_ne (v N Z : K) (h : UpperRegular v N Z) : (Fd3 v N (N^2) Z) ≠ 0 := by
  have he : (Fd3 v N (N^2) Z) = (1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor0)^12*(Recon.PolynomialCircuit.eval ![v,N,Z] factor1)^18*(Recon.PolynomialCircuit.eval ![v,N,Z] factor2)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor3)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor4)^1 := by simp only [Fd3,Fd3part0,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor0,factor1,factor2,factor3,factor4] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 12 h.f0)) (pow_ne_zero 18 h.f1)) (pow_ne_zero 1 h.f2)) (pow_ne_zero 1 h.f3)) (pow_ne_zero 1 h.f4))
theorem Sd3_ne (v N Z : K) (h : UpperRegular v N Z) : (Sd3 v N (N^2) Z) ≠ 0 := by
  have he : (Sd3 v N (N^2) Z) = (1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor11)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor12)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor15)^1 := by simp only [Sd3,Sd3part0,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor11,factor12,factor15] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 1 h.f11)) (pow_ne_zero 1 h.f12)) (pow_ne_zero 1 h.f15))
theorem Ed3_ne (v N Z : K) (h : UpperRegular v N Z) : (Ed3 v N (N^2) Z) ≠ 0 := by
  have he : (Ed3 v N (N^2) Z) = (-1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor13)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor14)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor16)^1 := by simp only [Ed3,Ed3part0,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor13,factor14,factor16] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) ≠ 0) (pow_ne_zero 1 h.f13)) (pow_ne_zero 1 h.f14)) (pow_ne_zero 1 h.f16))
theorem Pd3_ne (v N Z : K) (h : UpperRegular v N Z) : (Pd3 v N (N^2) Z) ≠ 0 := by
  have he : (Pd3 v N (N^2) Z) = (-1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor0)^6*(Recon.PolynomialCircuit.eval ![v,N,Z] factor1)^8*(Recon.PolynomialCircuit.eval ![v,N,Z] factor2)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor3)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor4)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor11)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor12)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor13)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor14)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor15)^1 := by simp only [Pd3,Pd3part0,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor0,factor1,factor2,factor3,factor4,factor11,factor12,factor13,factor14,factor15] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) ≠ 0) (pow_ne_zero 6 h.f0)) (pow_ne_zero 8 h.f1)) (pow_ne_zero 1 h.f2)) (pow_ne_zero 1 h.f3)) (pow_ne_zero 1 h.f4)) (pow_ne_zero 1 h.f11)) (pow_ne_zero 1 h.f12)) (pow_ne_zero 1 h.f13)) (pow_ne_zero 1 h.f14)) (pow_ne_zero 1 h.f15))
theorem q3_source (v N Z : K) : K811PhysicalInteriorModel.q2 v N Z = (Fn3 v N (N^2) Z)/(Fd3 v N (N^2) Z) := by
  simp only [K811PhysicalInteriorModel.q2,K811PhysicalOffset1Literals.fraction2,K811PhysicalOffset1Literals.numerator2,K811PhysicalOffset1Literals.denominator2,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,div_eq_mul_inv]
  congr 1 <;> simp only [Fn3,Fn3part0,Fd3,Fd3part0] <;> ring
theorem s3_source (v N Z : K) : Holonomic.ThirdSourceMoments811.literalShape v N (N^2) 1 = (Sn3 v N (N^2) Z)/(Sd3 v N (N^2) Z) := by
  simp only [Holonomic.ThirdSourceMoments811.literalShape,Holonomic.ThirdSourceMoments811.literalNumerator,Holonomic.ThirdSourceMoments811.literalDenominator]
  change v^4*N^2/(v^4*N^2*N^2-1) = (Sn3 v N (N^2) Z)/(Sd3 v N (N^2) Z)
  congr 1 <;> simp only [Sn3,Sn3part0,Sd3,Sd3part0] <;> ring
theorem En3_source (v N Z : K) : Recon.PolynomialCircuit.eval ![v,N,N^2,Z] originalNumerator21 = (En3 v N (N^2) Z) := by
  simp only [originalNumerator21,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,En3,En3part0] <;> ring
theorem Ed3_source (v N Z : K) : Recon.PolynomialCircuit.eval ![v,N,N^2,Z] originalDenominator21 = (Ed3 v N (N^2) Z) := by
  simp only [originalDenominator21,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Ed3,Ed3part0] <;> ring
theorem product3 (v N Z : K) (h : UpperRegular v N Z) : (K811PhysicalInteriorModel.q2 v N Z * Holonomic.ThirdSourceMoments811.literalShape v N (N^2) 1) * originalValue21 v N (N^2) Z = (Pn3 v N (N^2) Z)/(Pd3 v N (N^2) Z) := by
  rw [q3_source,s3_source,originalValue21,En3_source,Ed3_source,div_mul_div_comm,div_mul_div_comm]
  apply (div_eq_div_iff (mul_ne_zero (mul_ne_zero (Fd3_ne v N Z h) (Sd3_ne v N Z h)) (Ed3_ne v N Z h)) (Pd3_ne v N Z h)).mpr
  simp only [Fn3,Fn3part0,Fd3,Fd3part0,Sn3,Sn3part0,Sd3,Sd3part0,En3,En3part0,Ed3,Ed3part0,Pn3,Pn3part0,Pd3,Pd3part0] <;> ring
#print axioms product3
def Fn4part0 (v N Y Z : K) : K := (((((32 : K)*Z)+(((-48 : K)*Z^(2 : ℕ))+((-32 : K)*v^(2 : ℕ)*N^(2 : ℕ))))+((((16 : K)*v^(2 : ℕ)*N^(2 : ℕ)*Z)+((48 : K)*v^(2 : ℕ)*N^(2 : ℕ)*Z^(2 : ℕ)))+(((-16 : K)*v^(4 : ℕ)*N^(2 : ℕ)*Z)+((32 : K)*v^(4 : ℕ)*N^(2 : ℕ)*Z^(2 : ℕ)))))+((((32 : K)*v^(4 : ℕ)*N^(4 : ℕ))+(((-48 : K)*v^(4 : ℕ)*N^(4 : ℕ)*Z)+((16 : K)*v^(6 : ℕ)*N^(4 : ℕ))))+((((-16 : K)*v^(6 : ℕ)*N^(4 : ℕ)*Z)+((-32 : K)*v^(6 : ℕ)*N^(4 : ℕ)*Z^(2 : ℕ)))+(((-16 : K)*v^(8 : ℕ)*N^(6 : ℕ))+((32 : K)*v^(8 : ℕ)*N^(6 : ℕ)*Z)))))
def Fn4 (v N Y Z : K) : K := Fn4part0 v N Y Z
def Fd4part0 (v N Y Z : K) : K := ((((-16 : K)*v^(12 : ℕ)*N^(8 : ℕ))+(((32 : K)*v^(12 : ℕ)*N^(8 : ℕ)*Z)+((16 : K)*v^(16 : ℕ)*N^(10 : ℕ))))+((((-16 : K)*v^(16 : ℕ)*N^(10 : ℕ)*Z)+((-32 : K)*v^(16 : ℕ)*N^(10 : ℕ)*Z^(2 : ℕ)))+(((-16 : K)*v^(20 : ℕ)*N^(12 : ℕ)*Z)+((32 : K)*v^(20 : ℕ)*N^(12 : ℕ)*Z^(2 : ℕ)))))
def Fd4 (v N Y Z : K) : K := Fd4part0 v N Y Z
def Sn4part0 (v N Y Z : K) : K := (v^(2 : ℕ))
def Sn4 (v N Y Z : K) : K := Sn4part0 v N Y Z
def Sd4part0 (v N Y Z : K) : K := (((-1 : K))+(v^(2 : ℕ)*N^(2 : ℕ)))
def Sd4 (v N Y Z : K) : K := Sd4part0 v N Y Z
def En4part0 (v N Y Z : K) : K := ((1 : K))
def En4 (v N Y Z : K) : K := En4part0 v N Y Z
def Ed4part0 (v N Y Z : K) : K := ((1 : K))
def Ed4 (v N Y Z : K) : K := Ed4part0 v N Y Z
def Pn4part0 (v N Y Z : K) : K := (((((32 : K)*Z)+(((-48 : K)*Z^(2 : ℕ))+((-32 : K)*v^(2 : ℕ)*N^(2 : ℕ))))+((((16 : K)*v^(2 : ℕ)*N^(2 : ℕ)*Z)+((48 : K)*v^(2 : ℕ)*N^(2 : ℕ)*Z^(2 : ℕ)))+(((-16 : K)*v^(4 : ℕ)*N^(2 : ℕ)*Z)+((32 : K)*v^(4 : ℕ)*N^(2 : ℕ)*Z^(2 : ℕ)))))+((((32 : K)*v^(4 : ℕ)*N^(4 : ℕ))+(((-48 : K)*v^(4 : ℕ)*N^(4 : ℕ)*Z)+((16 : K)*v^(6 : ℕ)*N^(4 : ℕ))))+((((-16 : K)*v^(6 : ℕ)*N^(4 : ℕ)*Z)+((-32 : K)*v^(6 : ℕ)*N^(4 : ℕ)*Z^(2 : ℕ)))+(((-16 : K)*v^(8 : ℕ)*N^(6 : ℕ))+((32 : K)*v^(8 : ℕ)*N^(6 : ℕ)*Z)))))
def Pn4 (v N Y Z : K) : K := Pn4part0 v N Y Z
def Pd4part0 (v N Y Z : K) : K := (((((16 : K)*v^(10 : ℕ)*N^(8 : ℕ))+(((-32 : K)*v^(10 : ℕ)*N^(8 : ℕ)*Z)+((-16 : K)*v^(12 : ℕ)*N^(10 : ℕ))))+((((32 : K)*v^(12 : ℕ)*N^(10 : ℕ)*Z)+((-16 : K)*v^(14 : ℕ)*N^(10 : ℕ)))+(((16 : K)*v^(14 : ℕ)*N^(10 : ℕ)*Z)+((32 : K)*v^(14 : ℕ)*N^(10 : ℕ)*Z^(2 : ℕ)))))+((((16 : K)*v^(16 : ℕ)*N^(12 : ℕ))+(((-16 : K)*v^(16 : ℕ)*N^(12 : ℕ)*Z)+((-32 : K)*v^(16 : ℕ)*N^(12 : ℕ)*Z^(2 : ℕ))))+((((16 : K)*v^(18 : ℕ)*N^(12 : ℕ)*Z)+((-32 : K)*v^(18 : ℕ)*N^(12 : ℕ)*Z^(2 : ℕ)))+(((-16 : K)*v^(20 : ℕ)*N^(14 : ℕ)*Z)+((32 : K)*v^(20 : ℕ)*N^(14 : ℕ)*Z^(2 : ℕ))))))
def Pd4 (v N Y Z : K) : K := Pd4part0 v N Y Z
theorem Fd4_ne (v N Z : K) (h : UpperRegular v N Z) : (Fd4 v N (N^2) Z) ≠ 0 := by
  have he : (Fd4 v N (N^2) Z) = (16 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor0)^8*(Recon.PolynomialCircuit.eval ![v,N,Z] factor1)^12*(Recon.PolynomialCircuit.eval ![v,N,Z] factor2)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor3)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor4)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor5)^1 := by simp only [Fd4,Fd4part0,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor0,factor1,factor2,factor3,factor4,factor5] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (16 : K) ≠ 0) (pow_ne_zero 8 h.f0)) (pow_ne_zero 12 h.f1)) (pow_ne_zero 1 h.f2)) (pow_ne_zero 1 h.f3)) (pow_ne_zero 1 h.f4)) (pow_ne_zero 1 h.f5))
theorem Sd4_ne (v N Z : K) (h : UpperRegular v N Z) : (Sd4 v N (N^2) Z) ≠ 0 := by
  have he : (Sd4 v N (N^2) Z) = (1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor11)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor12)^1 := by simp only [Sd4,Sd4part0,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor11,factor12] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 1 h.f11)) (pow_ne_zero 1 h.f12))
theorem Ed4_ne (v N Z : K) (h : UpperRegular v N Z) : (Ed4 v N (N^2) Z) ≠ 0 := by
  have he : (Ed4 v N (N^2) Z) = (1 : K) := by simp only [Ed4,Ed4part0,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons] <;> ring
  rw [he]
  exact (by norm_num : (1 : K) ≠ 0)
theorem Pd4_ne (v N Z : K) (h : UpperRegular v N Z) : (Pd4 v N (N^2) Z) ≠ 0 := by
  have he : (Pd4 v N (N^2) Z) = (16 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor0)^8*(Recon.PolynomialCircuit.eval ![v,N,Z] factor1)^10*(Recon.PolynomialCircuit.eval ![v,N,Z] factor2)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor3)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor4)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor5)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor11)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor12)^1 := by simp only [Pd4,Pd4part0,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor0,factor1,factor2,factor3,factor4,factor5,factor11,factor12] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (16 : K) ≠ 0) (pow_ne_zero 8 h.f0)) (pow_ne_zero 10 h.f1)) (pow_ne_zero 1 h.f2)) (pow_ne_zero 1 h.f3)) (pow_ne_zero 1 h.f4)) (pow_ne_zero 1 h.f5)) (pow_ne_zero 1 h.f11)) (pow_ne_zero 1 h.f12))
theorem q4_source (v N Z : K) : K811PhysicalInteriorModel.q6 v N Z = (Fn4 v N (N^2) Z)/(Fd4 v N (N^2) Z) := by
  simp only [K811PhysicalInteriorModel.q6,K811PhysicalOffset1Literals.fraction6,K811PhysicalOffset1Literals.numerator6,K811PhysicalOffset1Literals.denominator6,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,div_eq_mul_inv]
  congr 1 <;> simp only [Fn4,Fn4part0,Fd4,Fd4part0] <;> ring
theorem s4_source (v N Z : K) : Holonomic.ThirdSourceMoments811.literalShape v N (N^2) 2 = (Sn4 v N (N^2) Z)/(Sd4 v N (N^2) Z) := by
  simp only [Holonomic.ThirdSourceMoments811.literalShape,Holonomic.ThirdSourceMoments811.literalNumerator,Holonomic.ThirdSourceMoments811.literalDenominator]
  change v^2/(v^2*N^2-1) = (Sn4 v N (N^2) Z)/(Sd4 v N (N^2) Z)
  congr 1 <;> simp only [Sn4,Sn4part0,Sd4,Sd4part0] <;> ring
theorem En4_source (v N Z : K) : Recon.PolynomialCircuit.eval ![v,N,N^2,Z] originalNumerator10 = (En4 v N (N^2) Z) := by
  simp only [originalNumerator10,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,En4,En4part0] <;> ring
theorem Ed4_source (v N Z : K) : Recon.PolynomialCircuit.eval ![v,N,N^2,Z] originalDenominator10 = (Ed4 v N (N^2) Z) := by
  simp only [originalDenominator10,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Ed4,Ed4part0] <;> ring
theorem product4 (v N Z : K) (h : UpperRegular v N Z) : (K811PhysicalInteriorModel.q6 v N Z * Holonomic.ThirdSourceMoments811.literalShape v N (N^2) 2) * originalValue10 v N (N^2) Z = (Pn4 v N (N^2) Z)/(Pd4 v N (N^2) Z) := by
  rw [q4_source,s4_source,originalValue10,En4_source,Ed4_source,div_mul_div_comm,div_mul_div_comm]
  apply (div_eq_div_iff (mul_ne_zero (mul_ne_zero (Fd4_ne v N Z h) (Sd4_ne v N Z h)) (Ed4_ne v N Z h)) (Pd4_ne v N Z h)).mpr
  simp only [Fn4,Fn4part0,Fd4,Fd4part0,Sn4,Sn4part0,Sd4,Sd4part0,En4,En4part0,Ed4,Ed4part0,Pn4,Pn4part0,Pd4,Pd4part0] <;> ring
#print axioms product4
def Fn5part0 (v N Y Z : K) : K := ((((((32 : K)*Z)+((-48 : K)*Z^(2 : ℕ)))+(((-32 : K)*v^(2 : ℕ)*N^(2 : ℕ))+((16 : K)*v^(2 : ℕ)*N^(2 : ℕ)*Z)))+((((48 : K)*v^(2 : ℕ)*N^(2 : ℕ)*Z^(2 : ℕ))+((-16 : K)*v^(4 : ℕ)*N^(2 : ℕ)*Z))+(((32 : K)*v^(4 : ℕ)*N^(2 : ℕ)*Z^(2 : ℕ))+((32 : K)*v^(4 : ℕ)*N^(4 : ℕ)))))+(((((-48 : K)*v^(4 : ℕ)*N^(4 : ℕ)*Z)+((16 : K)*v^(6 : ℕ)*N^(4 : ℕ)))+(((-48 : K)*v^(6 : ℕ)*N^(4 : ℕ)*Z)+((16 : K)*v^(6 : ℕ)*N^(4 : ℕ)*Z^(2 : ℕ))))+((((16 : K)*v^(8 : ℕ)*N^(6 : ℕ))+((16 : K)*v^(8 : ℕ)*N^(6 : ℕ)*Z))+(((-48 : K)*v^(8 : ℕ)*N^(6 : ℕ)*Z^(2 : ℕ))+((16 : K)*v^(10 : ℕ)*N^(6 : ℕ)*Z)))))
def Fn5part1 (v N Y Z : K) : K := (((((-32 : K)*v^(10 : ℕ)*N^(6 : ℕ)*Z^(2 : ℕ))+((-32 : K)*v^(10 : ℕ)*N^(8 : ℕ)))+(((48 : K)*v^(10 : ℕ)*N^(8 : ℕ)*Z)+((-16 : K)*v^(12 : ℕ)*N^(8 : ℕ))))+((((16 : K)*v^(12 : ℕ)*N^(8 : ℕ)*Z)+((32 : K)*v^(12 : ℕ)*N^(8 : ℕ)*Z^(2 : ℕ)))+(((16 : K)*v^(14 : ℕ)*N^(10 : ℕ))+((-32 : K)*v^(14 : ℕ)*N^(10 : ℕ)*Z))))
def Fn5 (v N Y Z : K) : K := (Fn5part0 v N Y Z+Fn5part1 v N Y Z)
def Fd5part0 (v N Y Z : K) : K := ((((-16 : K)*v^(16 : ℕ)*N^(10 : ℕ))+(((32 : K)*v^(16 : ℕ)*N^(10 : ℕ)*Z)+((16 : K)*v^(20 : ℕ)*N^(12 : ℕ))))+((((-16 : K)*v^(20 : ℕ)*N^(12 : ℕ)*Z)+((-32 : K)*v^(20 : ℕ)*N^(12 : ℕ)*Z^(2 : ℕ)))+(((-16 : K)*v^(24 : ℕ)*N^(14 : ℕ)*Z)+((32 : K)*v^(24 : ℕ)*N^(14 : ℕ)*Z^(2 : ℕ)))))
def Fd5 (v N Y Z : K) : K := Fd5part0 v N Y Z
def Sn5part0 (v N Y Z : K) : K := (v^(2 : ℕ))
def Sn5 (v N Y Z : K) : K := Sn5part0 v N Y Z
def Sd5part0 (v N Y Z : K) : K := (((-1 : K))+(v^(2 : ℕ)*N^(2 : ℕ)))
def Sd5 (v N Y Z : K) : K := Sd5part0 v N Y Z
def En5part0 (v N Y Z : K) : K := ((-1 : K)*v^(4 : ℕ)*N^(2 : ℕ))
def En5 (v N Y Z : K) : K := En5part0 v N Y Z
def Ed5part0 (v N Y Z : K) : K := (((1 : K))+((-1 : K)*v^(6 : ℕ)*N^(4 : ℕ)))
def Ed5 (v N Y Z : K) : K := Ed5part0 v N Y Z
def Pn5part0 (v N Y Z : K) : K := (((((32 : K)*Z)+(((-48 : K)*Z^(2 : ℕ))+((-32 : K)*v^(2 : ℕ)*N^(2 : ℕ))))+((((16 : K)*v^(2 : ℕ)*N^(2 : ℕ)*Z)+((48 : K)*v^(2 : ℕ)*N^(2 : ℕ)*Z^(2 : ℕ)))+(((-16 : K)*v^(4 : ℕ)*N^(2 : ℕ)*Z)+((32 : K)*v^(4 : ℕ)*N^(2 : ℕ)*Z^(2 : ℕ)))))+((((32 : K)*v^(4 : ℕ)*N^(4 : ℕ))+(((-48 : K)*v^(4 : ℕ)*N^(4 : ℕ)*Z)+((16 : K)*v^(6 : ℕ)*N^(4 : ℕ))))+((((-16 : K)*v^(6 : ℕ)*N^(4 : ℕ)*Z)+((-32 : K)*v^(6 : ℕ)*N^(4 : ℕ)*Z^(2 : ℕ)))+(((-16 : K)*v^(8 : ℕ)*N^(6 : ℕ))+((32 : K)*v^(8 : ℕ)*N^(6 : ℕ)*Z)))))
def Pn5 (v N Y Z : K) : K := Pn5part0 v N Y Z
def Pd5part0 (v N Y Z : K) : K := (((((-16 : K)*v^(10 : ℕ)*N^(8 : ℕ))+(((32 : K)*v^(10 : ℕ)*N^(8 : ℕ)*Z)+((16 : K)*v^(12 : ℕ)*N^(10 : ℕ))))+((((-32 : K)*v^(12 : ℕ)*N^(10 : ℕ)*Z)+((16 : K)*v^(14 : ℕ)*N^(10 : ℕ)))+(((-16 : K)*v^(14 : ℕ)*N^(10 : ℕ)*Z)+((-32 : K)*v^(14 : ℕ)*N^(10 : ℕ)*Z^(2 : ℕ)))))+((((-16 : K)*v^(16 : ℕ)*N^(12 : ℕ))+(((16 : K)*v^(16 : ℕ)*N^(12 : ℕ)*Z)+((32 : K)*v^(16 : ℕ)*N^(12 : ℕ)*Z^(2 : ℕ))))+((((-16 : K)*v^(18 : ℕ)*N^(12 : ℕ)*Z)+((32 : K)*v^(18 : ℕ)*N^(12 : ℕ)*Z^(2 : ℕ)))+(((16 : K)*v^(20 : ℕ)*N^(14 : ℕ)*Z)+((-32 : K)*v^(20 : ℕ)*N^(14 : ℕ)*Z^(2 : ℕ))))))
def Pd5 (v N Y Z : K) : K := Pd5part0 v N Y Z
theorem Fd5_ne (v N Z : K) (h : UpperRegular v N Z) : (Fd5 v N (N^2) Z) ≠ 0 := by
  have he : (Fd5 v N (N^2) Z) = (16 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor0)^10*(Recon.PolynomialCircuit.eval ![v,N,Z] factor1)^16*(Recon.PolynomialCircuit.eval ![v,N,Z] factor2)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor3)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor4)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor5)^1 := by simp only [Fd5,Fd5part0,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor0,factor1,factor2,factor3,factor4,factor5] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (16 : K) ≠ 0) (pow_ne_zero 10 h.f0)) (pow_ne_zero 16 h.f1)) (pow_ne_zero 1 h.f2)) (pow_ne_zero 1 h.f3)) (pow_ne_zero 1 h.f4)) (pow_ne_zero 1 h.f5))
theorem Sd5_ne (v N Z : K) (h : UpperRegular v N Z) : (Sd5 v N (N^2) Z) ≠ 0 := by
  have he : (Sd5 v N (N^2) Z) = (1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor11)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor12)^1 := by simp only [Sd5,Sd5part0,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor11,factor12] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 1 h.f11)) (pow_ne_zero 1 h.f12))
theorem Ed5_ne (v N Z : K) (h : UpperRegular v N Z) : (Ed5 v N (N^2) Z) ≠ 0 := by
  have he : (Ed5 v N (N^2) Z) = (-1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor6)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor7)^1 := by simp only [Ed5,Ed5part0,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor6,factor7] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) ≠ 0) (pow_ne_zero 1 h.f6)) (pow_ne_zero 1 h.f7))
theorem Pd5_ne (v N Z : K) (h : UpperRegular v N Z) : (Pd5 v N (N^2) Z) ≠ 0 := by
  have he : (Pd5 v N (N^2) Z) = (-16 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor0)^8*(Recon.PolynomialCircuit.eval ![v,N,Z] factor1)^10*(Recon.PolynomialCircuit.eval ![v,N,Z] factor2)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor3)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor4)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor5)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor11)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor12)^1 := by simp only [Pd5,Pd5part0,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor0,factor1,factor2,factor3,factor4,factor5,factor11,factor12] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-16 : K) ≠ 0) (pow_ne_zero 8 h.f0)) (pow_ne_zero 10 h.f1)) (pow_ne_zero 1 h.f2)) (pow_ne_zero 1 h.f3)) (pow_ne_zero 1 h.f4)) (pow_ne_zero 1 h.f5)) (pow_ne_zero 1 h.f11)) (pow_ne_zero 1 h.f12))
theorem q5_source (v N Z : K) : K811PhysicalInteriorModel.q7 v N Z = (Fn5 v N (N^2) Z)/(Fd5 v N (N^2) Z) := by
  simp only [K811PhysicalInteriorModel.q7,K811PhysicalOffset1Literals.fraction7,K811PhysicalOffset1Literals.numerator7,K811PhysicalOffset1Literals.denominator7,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,div_eq_mul_inv]
  congr 1 <;> simp only [Fn5,Fn5part0,Fn5part1,Fd5,Fd5part0] <;> ring
theorem s5_source (v N Z : K) : Holonomic.ThirdSourceMoments811.literalShape v N (N^2) 2 = (Sn5 v N (N^2) Z)/(Sd5 v N (N^2) Z) := by
  simp only [Holonomic.ThirdSourceMoments811.literalShape,Holonomic.ThirdSourceMoments811.literalNumerator,Holonomic.ThirdSourceMoments811.literalDenominator]
  change v^2/(v^2*N^2-1) = (Sn5 v N (N^2) Z)/(Sd5 v N (N^2) Z)
  congr 1 <;> simp only [Sn5,Sn5part0,Sd5,Sd5part0] <;> ring
theorem En5_source (v N Z : K) : Recon.PolynomialCircuit.eval ![v,N,N^2,Z] originalNumerator13 = (En5 v N (N^2) Z) := by
  simp only [originalNumerator13,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,En5,En5part0] <;> ring
theorem Ed5_source (v N Z : K) : Recon.PolynomialCircuit.eval ![v,N,N^2,Z] originalDenominator13 = (Ed5 v N (N^2) Z) := by
  simp only [originalDenominator13,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Ed5,Ed5part0] <;> ring
theorem product5 (v N Z : K) (h : UpperRegular v N Z) : (K811PhysicalInteriorModel.q7 v N Z * Holonomic.ThirdSourceMoments811.literalShape v N (N^2) 2) * originalValue13 v N (N^2) Z = (Pn5 v N (N^2) Z)/(Pd5 v N (N^2) Z) := by
  rw [q5_source,s5_source,originalValue13,En5_source,Ed5_source,div_mul_div_comm,div_mul_div_comm]
  apply (div_eq_div_iff (mul_ne_zero (mul_ne_zero (Fd5_ne v N Z h) (Sd5_ne v N Z h)) (Ed5_ne v N Z h)) (Pd5_ne v N Z h)).mpr
  simp only [Fn5,Fn5part0,Fn5part1,Fd5,Fd5part0,Sn5,Sn5part0,Sd5,Sd5part0,En5,En5part0,Ed5,Ed5part0,Pn5,Pn5part0,Pd5,Pd5part0] <;> ring
#print axioms product5
def Fn6part0 (v N Y Z : K) : K := ((((-16 : K)*Z)+(((16 : K)*Z^(2 : ℕ))+((16 : K)*v^(2 : ℕ)*N^(2 : ℕ))))+(((-16 : K)*v^(2 : ℕ)*N^(2 : ℕ)*Z^(2 : ℕ))+(((-16 : K)*v^(4 : ℕ)*N^(4 : ℕ))+((16 : K)*v^(4 : ℕ)*N^(4 : ℕ)*Z))))
def Fn6 (v N Y Z : K) : K := Fn6part0 v N Y Z
def Fd6part0 (v N Y Z : K) : K := ((((16 : K)*v^(14 : ℕ)*N^(8 : ℕ))+((-32 : K)*v^(14 : ℕ)*N^(8 : ℕ)*Z))+(((-16 : K)*v^(18 : ℕ)*N^(10 : ℕ)*Z)+((32 : K)*v^(18 : ℕ)*N^(10 : ℕ)*Z^(2 : ℕ))))
def Fd6 (v N Y Z : K) : K := Fd6part0 v N Y Z
def Sn6part0 (v N Y Z : K) : K := (v^(4 : ℕ))
def Sn6 (v N Y Z : K) : K := Sn6part0 v N Y Z
def Sd6part0 (v N Y Z : K) : K := (((1 : K))+(((-2 : K)*v^(2 : ℕ)*N^(2 : ℕ))+(v^(4 : ℕ)*N^(4 : ℕ))))
def Sd6 (v N Y Z : K) : K := Sd6part0 v N Y Z
def En6part0 (v N Y Z : K) : K := ((1 : K))
def En6 (v N Y Z : K) : K := En6part0 v N Y Z
def Ed6part0 (v N Y Z : K) : K := ((1 : K))
def Ed6 (v N Y Z : K) : K := Ed6part0 v N Y Z
def Pn6part0 (v N Y Z : K) : K := ((((-16 : K)*Z)+(((16 : K)*Z^(2 : ℕ))+((16 : K)*v^(2 : ℕ)*N^(2 : ℕ))))+(((-16 : K)*v^(2 : ℕ)*N^(2 : ℕ)*Z^(2 : ℕ))+(((-16 : K)*v^(4 : ℕ)*N^(4 : ℕ))+((16 : K)*v^(4 : ℕ)*N^(4 : ℕ)*Z))))
def Pn6 (v N Y Z : K) : K := Pn6part0 v N Y Z
def Pd6part0 (v N Y Z : K) : K := (((((16 : K)*v^(10 : ℕ)*N^(8 : ℕ))+(((-32 : K)*v^(10 : ℕ)*N^(8 : ℕ)*Z)+((-32 : K)*v^(12 : ℕ)*N^(10 : ℕ))))+(((64 : K)*v^(12 : ℕ)*N^(10 : ℕ)*Z)+(((-16 : K)*v^(14 : ℕ)*N^(10 : ℕ)*Z)+((32 : K)*v^(14 : ℕ)*N^(10 : ℕ)*Z^(2 : ℕ)))))+((((16 : K)*v^(14 : ℕ)*N^(12 : ℕ))+(((-32 : K)*v^(14 : ℕ)*N^(12 : ℕ)*Z)+((32 : K)*v^(16 : ℕ)*N^(12 : ℕ)*Z)))+(((-64 : K)*v^(16 : ℕ)*N^(12 : ℕ)*Z^(2 : ℕ))+(((-16 : K)*v^(18 : ℕ)*N^(14 : ℕ)*Z)+((32 : K)*v^(18 : ℕ)*N^(14 : ℕ)*Z^(2 : ℕ))))))
def Pd6 (v N Y Z : K) : K := Pd6part0 v N Y Z
theorem Fd6_ne (v N Z : K) (h : UpperRegular v N Z) : (Fd6 v N (N^2) Z) ≠ 0 := by
  have he : (Fd6 v N (N^2) Z) = (16 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor0)^8*(Recon.PolynomialCircuit.eval ![v,N,Z] factor1)^14*(Recon.PolynomialCircuit.eval ![v,N,Z] factor4)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor5)^1 := by simp only [Fd6,Fd6part0,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor0,factor1,factor4,factor5] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (16 : K) ≠ 0) (pow_ne_zero 8 h.f0)) (pow_ne_zero 14 h.f1)) (pow_ne_zero 1 h.f4)) (pow_ne_zero 1 h.f5))
theorem Sd6_ne (v N Z : K) (h : UpperRegular v N Z) : (Sd6 v N (N^2) Z) ≠ 0 := by
  have he : (Sd6 v N (N^2) Z) = (1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor11)^2*(Recon.PolynomialCircuit.eval ![v,N,Z] factor12)^2 := by simp only [Sd6,Sd6part0,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor11,factor12] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 2 h.f11)) (pow_ne_zero 2 h.f12))
theorem Ed6_ne (v N Z : K) (h : UpperRegular v N Z) : (Ed6 v N (N^2) Z) ≠ 0 := by
  have he : (Ed6 v N (N^2) Z) = (1 : K) := by simp only [Ed6,Ed6part0,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons] <;> ring
  rw [he]
  exact (by norm_num : (1 : K) ≠ 0)
theorem Pd6_ne (v N Z : K) (h : UpperRegular v N Z) : (Pd6 v N (N^2) Z) ≠ 0 := by
  have he : (Pd6 v N (N^2) Z) = (16 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor0)^8*(Recon.PolynomialCircuit.eval ![v,N,Z] factor1)^10*(Recon.PolynomialCircuit.eval ![v,N,Z] factor4)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor5)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor11)^2*(Recon.PolynomialCircuit.eval ![v,N,Z] factor12)^2 := by simp only [Pd6,Pd6part0,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor0,factor1,factor4,factor5,factor11,factor12] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (16 : K) ≠ 0) (pow_ne_zero 8 h.f0)) (pow_ne_zero 10 h.f1)) (pow_ne_zero 1 h.f4)) (pow_ne_zero 1 h.f5)) (pow_ne_zero 2 h.f11)) (pow_ne_zero 2 h.f12))
theorem q6_source (v N Z : K) : K811PhysicalInteriorModel.q13 v N Z = (Fn6 v N (N^2) Z)/(Fd6 v N (N^2) Z) := by
  simp only [K811PhysicalInteriorModel.q13,K811PhysicalOffset1Literals.fraction13,K811PhysicalOffset1Literals.numerator13,K811PhysicalOffset1Literals.denominator13,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,div_eq_mul_inv]
  congr 1 <;> simp only [Fn6,Fn6part0,Fd6,Fd6part0] <;> ring
theorem s6_source (v N Z : K) : Holonomic.ThirdSourceMoments811.literalShape v N (N^2) 3 = (Sn6 v N (N^2) Z)/(Sd6 v N (N^2) Z) := by
  simp only [Holonomic.ThirdSourceMoments811.literalShape,Holonomic.ThirdSourceMoments811.literalNumerator,Holonomic.ThirdSourceMoments811.literalDenominator]
  change v^4/(v^4*(N^2)^2-2*v^2*N^2+1) = (Sn6 v N (N^2) Z)/(Sd6 v N (N^2) Z)
  congr 1 <;> simp only [Sn6,Sn6part0,Sd6,Sd6part0] <;> ring
theorem En6_source (v N Z : K) : Recon.PolynomialCircuit.eval ![v,N,N^2,Z] originalNumerator10 = (En6 v N (N^2) Z) := by
  simp only [originalNumerator10,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,En6,En6part0] <;> ring
theorem Ed6_source (v N Z : K) : Recon.PolynomialCircuit.eval ![v,N,N^2,Z] originalDenominator10 = (Ed6 v N (N^2) Z) := by
  simp only [originalDenominator10,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Ed6,Ed6part0] <;> ring
theorem product6 (v N Z : K) (h : UpperRegular v N Z) : (K811PhysicalInteriorModel.q13 v N Z * Holonomic.ThirdSourceMoments811.literalShape v N (N^2) 3) * originalValue10 v N (N^2) Z = (Pn6 v N (N^2) Z)/(Pd6 v N (N^2) Z) := by
  rw [q6_source,s6_source,originalValue10,En6_source,Ed6_source,div_mul_div_comm,div_mul_div_comm]
  apply (div_eq_div_iff (mul_ne_zero (mul_ne_zero (Fd6_ne v N Z h) (Sd6_ne v N Z h)) (Ed6_ne v N Z h)) (Pd6_ne v N Z h)).mpr
  simp only [Fn6,Fn6part0,Fd6,Fd6part0,Sn6,Sn6part0,Sd6,Sd6part0,En6,En6part0,Ed6,Ed6part0,Pn6,Pn6part0,Pd6,Pd6part0] <;> ring
#print axioms product6
def Fn7part0 (v N Y Z : K) : K := (((((-1 : K)*Z)+(v^(2 : ℕ)*N^(2 : ℕ)))+((v^(2 : ℕ)*N^(2 : ℕ)*Z)+(v^(4 : ℕ)*N^(2 : ℕ)*Z)))+((((-1 : K)*v^(4 : ℕ)*N^(4 : ℕ))+((-1 : K)*v^(6 : ℕ)*N^(4 : ℕ)))+(((-1 : K)*v^(6 : ℕ)*N^(4 : ℕ)*Z)+(v^(8 : ℕ)*N^(6 : ℕ)))))
def Fn7 (v N Y Z : K) : K := Fn7part0 v N Y Z
def Fd7part0 (v N Y Z : K) : K := (((-1 : K)*v^(14 : ℕ)*N^(8 : ℕ))+(v^(18 : ℕ)*N^(10 : ℕ)*Z))
def Fd7 (v N Y Z : K) : K := Fd7part0 v N Y Z
def Sn7part0 (v N Y Z : K) : K := (v^(4 : ℕ))
def Sn7 (v N Y Z : K) : K := Sn7part0 v N Y Z
def Sd7part0 (v N Y Z : K) : K := (((1 : K))+(((-2 : K)*v^(2 : ℕ)*N^(2 : ℕ))+(v^(4 : ℕ)*N^(4 : ℕ))))
def Sd7 (v N Y Z : K) : K := Sd7part0 v N Y Z
def En7part0 (v N Y Z : K) : K := (((v^(2 : ℕ)*N^(2 : ℕ))+((-1 : K)*v^(4 : ℕ)*N^(4 : ℕ)*Z))+(((-1 : K)*v^(8 : ℕ)*N^(6 : ℕ))+(v^(10 : ℕ)*N^(8 : ℕ)*Z)))
def En7 (v N Y Z : K) : K := En7part0 v N Y Z
def Ed7part0 (v N Y Z : K) : K := (((Z)+((-1 : K)*v^(2 : ℕ)*Z))+(((-1 : K)*v^(2 : ℕ)*N^(2 : ℕ))+(v^(4 : ℕ)*N^(2 : ℕ))))
def Ed7 (v N Y Z : K) : K := Ed7part0 v N Y Z
def Pn7part0 (v N Y Z : K) : K := (((((1 : K))+(((-1 : K)*v^(2 : ℕ)*N^(2 : ℕ))+((-1 : K)*v^(2 : ℕ)*N^(2 : ℕ)*Z)))+(((-1 : K)*v^(4 : ℕ)*N^(2 : ℕ))+((v^(4 : ℕ)*N^(4 : ℕ)*Z)+(v^(6 : ℕ)*N^(4 : ℕ)*Z))))+(((v^(8 : ℕ)*N^(6 : ℕ))+((v^(10 : ℕ)*N^(6 : ℕ))+((-1 : K)*v^(10 : ℕ)*N^(8 : ℕ)*Z)))+(((-1 : K)*v^(12 : ℕ)*N^(8 : ℕ))+(((-1 : K)*v^(12 : ℕ)*N^(8 : ℕ)*Z)+(v^(14 : ℕ)*N^(10 : ℕ)*Z)))))
def Pn7 (v N Y Z : K) : K := Pn7part0 v N Y Z
def Pd7part0 (v N Y Z : K) : K := ((((v^(8 : ℕ)*N^(6 : ℕ))+(((-1 : K)*v^(10 : ℕ)*N^(6 : ℕ))+((-2 : K)*v^(10 : ℕ)*N^(8 : ℕ))))+(((2 : K)*v^(12 : ℕ)*N^(8 : ℕ))+(((-1 : K)*v^(12 : ℕ)*N^(8 : ℕ)*Z)+(v^(12 : ℕ)*N^(10 : ℕ)))))+(((v^(14 : ℕ)*N^(8 : ℕ)*Z)+(((-1 : K)*v^(14 : ℕ)*N^(10 : ℕ))+((2 : K)*v^(14 : ℕ)*N^(10 : ℕ)*Z)))+(((-2 : K)*v^(16 : ℕ)*N^(10 : ℕ)*Z)+(((-1 : K)*v^(16 : ℕ)*N^(12 : ℕ)*Z)+(v^(18 : ℕ)*N^(12 : ℕ)*Z)))))
def Pd7 (v N Y Z : K) : K := Pd7part0 v N Y Z
theorem Fd7_ne (v N Z : K) (h : UpperRegular v N Z) : (Fd7 v N (N^2) Z) ≠ 0 := by
  have he : (Fd7 v N (N^2) Z) = (1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor0)^8*(Recon.PolynomialCircuit.eval ![v,N,Z] factor1)^14*(Recon.PolynomialCircuit.eval ![v,N,Z] factor4)^1 := by simp only [Fd7,Fd7part0,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor0,factor1,factor4] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 8 h.f0)) (pow_ne_zero 14 h.f1)) (pow_ne_zero 1 h.f4))
theorem Sd7_ne (v N Z : K) (h : UpperRegular v N Z) : (Sd7 v N (N^2) Z) ≠ 0 := by
  have he : (Sd7 v N (N^2) Z) = (1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor11)^2*(Recon.PolynomialCircuit.eval ![v,N,Z] factor12)^2 := by simp only [Sd7,Sd7part0,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor11,factor12] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 2 h.f11)) (pow_ne_zero 2 h.f12))
theorem Ed7_ne (v N Z : K) (h : UpperRegular v N Z) : (Ed7 v N (N^2) Z) ≠ 0 := by
  have he : (Ed7 v N (N^2) Z) = (1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor13)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor14)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor16)^1 := by simp only [Ed7,Ed7part0,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor13,factor14,factor16] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 1 h.f13)) (pow_ne_zero 1 h.f14)) (pow_ne_zero 1 h.f16))
theorem Pd7_ne (v N Z : K) (h : UpperRegular v N Z) : (Pd7 v N (N^2) Z) ≠ 0 := by
  have he : (Pd7 v N (N^2) Z) = (1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor0)^6*(Recon.PolynomialCircuit.eval ![v,N,Z] factor1)^8*(Recon.PolynomialCircuit.eval ![v,N,Z] factor4)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor11)^2*(Recon.PolynomialCircuit.eval ![v,N,Z] factor12)^2*(Recon.PolynomialCircuit.eval ![v,N,Z] factor13)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor14)^1 := by simp only [Pd7,Pd7part0,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor0,factor1,factor4,factor11,factor12,factor13,factor14] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 6 h.f0)) (pow_ne_zero 8 h.f1)) (pow_ne_zero 1 h.f4)) (pow_ne_zero 2 h.f11)) (pow_ne_zero 2 h.f12)) (pow_ne_zero 1 h.f13)) (pow_ne_zero 1 h.f14))
theorem q7_source (v N Z : K) : K811PhysicalInteriorModel.q14 v N Z = (Fn7 v N (N^2) Z)/(Fd7 v N (N^2) Z) := by
  simp only [K811PhysicalInteriorModel.q14,K811PhysicalOffset1Literals.fraction14,K811PhysicalOffset1Literals.numerator14,K811PhysicalOffset1Literals.denominator14,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,div_eq_mul_inv]
  congr 1 <;> simp only [Fn7,Fn7part0,Fd7,Fd7part0] <;> ring
theorem s7_source (v N Z : K) : Holonomic.ThirdSourceMoments811.literalShape v N (N^2) 3 = (Sn7 v N (N^2) Z)/(Sd7 v N (N^2) Z) := by
  simp only [Holonomic.ThirdSourceMoments811.literalShape,Holonomic.ThirdSourceMoments811.literalNumerator,Holonomic.ThirdSourceMoments811.literalDenominator]
  change v^4/(v^4*(N^2)^2-2*v^2*N^2+1) = (Sn7 v N (N^2) Z)/(Sd7 v N (N^2) Z)
  congr 1 <;> simp only [Sn7,Sn7part0,Sd7,Sd7part0] <;> ring
theorem En7_source (v N Z : K) : Recon.PolynomialCircuit.eval ![v,N,N^2,Z] originalNumerator11 = (En7 v N (N^2) Z) := by
  simp only [originalNumerator11,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,En7,En7part0] <;> ring
theorem Ed7_source (v N Z : K) : Recon.PolynomialCircuit.eval ![v,N,N^2,Z] originalDenominator11 = (Ed7 v N (N^2) Z) := by
  simp only [originalDenominator11,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Ed7,Ed7part0] <;> ring
theorem product7 (v N Z : K) (h : UpperRegular v N Z) : (K811PhysicalInteriorModel.q14 v N Z * Holonomic.ThirdSourceMoments811.literalShape v N (N^2) 3) * originalValue11 v N (N^2) Z = (Pn7 v N (N^2) Z)/(Pd7 v N (N^2) Z) := by
  rw [q7_source,s7_source,originalValue11,En7_source,Ed7_source,div_mul_div_comm,div_mul_div_comm]
  apply (div_eq_div_iff (mul_ne_zero (mul_ne_zero (Fd7_ne v N Z h) (Sd7_ne v N Z h)) (Ed7_ne v N Z h)) (Pd7_ne v N Z h)).mpr
  simp only [Fn7,Fn7part0,Fd7,Fd7part0,Sn7,Sn7part0,Sd7,Sd7part0,En7,En7part0,Ed7,Ed7part0,Pn7,Pn7part0,Pd7,Pd7part0] <;> ring
#print axioms product7
def Fn8part0 (v N Y Z : K) : K := (((((-16 : K)*Z)+(((16 : K)*Z^(2 : ℕ))+((16 : K)*v^(2 : ℕ)*N^(2 : ℕ))))+(((-16 : K)*v^(2 : ℕ)*N^(2 : ℕ)*Z^(2 : ℕ))+(((-16 : K)*v^(4 : ℕ)*N^(4 : ℕ))+((16 : K)*v^(4 : ℕ)*N^(4 : ℕ)*Z))))+((((16 : K)*v^(6 : ℕ)*N^(4 : ℕ)*Z)+(((-16 : K)*v^(6 : ℕ)*N^(4 : ℕ)*Z^(2 : ℕ))+((-16 : K)*v^(8 : ℕ)*N^(6 : ℕ))))+(((16 : K)*v^(8 : ℕ)*N^(6 : ℕ)*Z^(2 : ℕ))+(((16 : K)*v^(10 : ℕ)*N^(8 : ℕ))+((-16 : K)*v^(10 : ℕ)*N^(8 : ℕ)*Z)))))
def Fn8 (v N Y Z : K) : K := Fn8part0 v N Y Z
def Fd8part0 (v N Y Z : K) : K := ((((16 : K)*v^(18 : ℕ)*N^(10 : ℕ))+((-32 : K)*v^(18 : ℕ)*N^(10 : ℕ)*Z))+(((-16 : K)*v^(22 : ℕ)*N^(12 : ℕ)*Z)+((32 : K)*v^(22 : ℕ)*N^(12 : ℕ)*Z^(2 : ℕ))))
def Fd8 (v N Y Z : K) : K := Fd8part0 v N Y Z
def Sn8part0 (v N Y Z : K) : K := (v^(4 : ℕ))
def Sn8 (v N Y Z : K) : K := Sn8part0 v N Y Z
def Sd8part0 (v N Y Z : K) : K := (((1 : K))+(((-2 : K)*v^(2 : ℕ)*N^(2 : ℕ))+(v^(4 : ℕ)*N^(4 : ℕ))))
def Sd8 (v N Y Z : K) : K := Sd8part0 v N Y Z
def En8part0 (v N Y Z : K) : K := ((-1 : K)*v^(4 : ℕ)*N^(2 : ℕ))
def En8 (v N Y Z : K) : K := En8part0 v N Y Z
def Ed8part0 (v N Y Z : K) : K := (((1 : K))+((-1 : K)*v^(6 : ℕ)*N^(4 : ℕ)))
def Ed8 (v N Y Z : K) : K := Ed8part0 v N Y Z
def Pn8part0 (v N Y Z : K) : K := ((((-16 : K)*Z)+(((16 : K)*Z^(2 : ℕ))+((16 : K)*v^(2 : ℕ)*N^(2 : ℕ))))+(((-16 : K)*v^(2 : ℕ)*N^(2 : ℕ)*Z^(2 : ℕ))+(((-16 : K)*v^(4 : ℕ)*N^(4 : ℕ))+((16 : K)*v^(4 : ℕ)*N^(4 : ℕ)*Z))))
def Pn8 (v N Y Z : K) : K := Pn8part0 v N Y Z
def Pd8part0 (v N Y Z : K) : K := (((((-16 : K)*v^(10 : ℕ)*N^(8 : ℕ))+(((32 : K)*v^(10 : ℕ)*N^(8 : ℕ)*Z)+((32 : K)*v^(12 : ℕ)*N^(10 : ℕ))))+(((-64 : K)*v^(12 : ℕ)*N^(10 : ℕ)*Z)+(((16 : K)*v^(14 : ℕ)*N^(10 : ℕ)*Z)+((-32 : K)*v^(14 : ℕ)*N^(10 : ℕ)*Z^(2 : ℕ)))))+((((-16 : K)*v^(14 : ℕ)*N^(12 : ℕ))+(((32 : K)*v^(14 : ℕ)*N^(12 : ℕ)*Z)+((-32 : K)*v^(16 : ℕ)*N^(12 : ℕ)*Z)))+(((64 : K)*v^(16 : ℕ)*N^(12 : ℕ)*Z^(2 : ℕ))+(((16 : K)*v^(18 : ℕ)*N^(14 : ℕ)*Z)+((-32 : K)*v^(18 : ℕ)*N^(14 : ℕ)*Z^(2 : ℕ))))))
def Pd8 (v N Y Z : K) : K := Pd8part0 v N Y Z
theorem Fd8_ne (v N Z : K) (h : UpperRegular v N Z) : (Fd8 v N (N^2) Z) ≠ 0 := by
  have he : (Fd8 v N (N^2) Z) = (16 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor0)^10*(Recon.PolynomialCircuit.eval ![v,N,Z] factor1)^18*(Recon.PolynomialCircuit.eval ![v,N,Z] factor4)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor5)^1 := by simp only [Fd8,Fd8part0,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor0,factor1,factor4,factor5] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (16 : K) ≠ 0) (pow_ne_zero 10 h.f0)) (pow_ne_zero 18 h.f1)) (pow_ne_zero 1 h.f4)) (pow_ne_zero 1 h.f5))
theorem Sd8_ne (v N Z : K) (h : UpperRegular v N Z) : (Sd8 v N (N^2) Z) ≠ 0 := by
  have he : (Sd8 v N (N^2) Z) = (1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor11)^2*(Recon.PolynomialCircuit.eval ![v,N,Z] factor12)^2 := by simp only [Sd8,Sd8part0,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor11,factor12] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 2 h.f11)) (pow_ne_zero 2 h.f12))
theorem Ed8_ne (v N Z : K) (h : UpperRegular v N Z) : (Ed8 v N (N^2) Z) ≠ 0 := by
  have he : (Ed8 v N (N^2) Z) = (-1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor6)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor7)^1 := by simp only [Ed8,Ed8part0,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor6,factor7] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) ≠ 0) (pow_ne_zero 1 h.f6)) (pow_ne_zero 1 h.f7))
theorem Pd8_ne (v N Z : K) (h : UpperRegular v N Z) : (Pd8 v N (N^2) Z) ≠ 0 := by
  have he : (Pd8 v N (N^2) Z) = (-16 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor0)^8*(Recon.PolynomialCircuit.eval ![v,N,Z] factor1)^10*(Recon.PolynomialCircuit.eval ![v,N,Z] factor4)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor5)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor11)^2*(Recon.PolynomialCircuit.eval ![v,N,Z] factor12)^2 := by simp only [Pd8,Pd8part0,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor0,factor1,factor4,factor5,factor11,factor12] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-16 : K) ≠ 0) (pow_ne_zero 8 h.f0)) (pow_ne_zero 10 h.f1)) (pow_ne_zero 1 h.f4)) (pow_ne_zero 1 h.f5)) (pow_ne_zero 2 h.f11)) (pow_ne_zero 2 h.f12))
theorem q8_source (v N Z : K) : K811PhysicalInteriorModel.q15 v N Z = (Fn8 v N (N^2) Z)/(Fd8 v N (N^2) Z) := by
  simp only [K811PhysicalInteriorModel.q15,K811PhysicalOffset1Literals.fraction15,K811PhysicalOffset1Literals.numerator15,K811PhysicalOffset1Literals.denominator15,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,div_eq_mul_inv]
  congr 1 <;> simp only [Fn8,Fn8part0,Fd8,Fd8part0] <;> ring
theorem s8_source (v N Z : K) : Holonomic.ThirdSourceMoments811.literalShape v N (N^2) 3 = (Sn8 v N (N^2) Z)/(Sd8 v N (N^2) Z) := by
  simp only [Holonomic.ThirdSourceMoments811.literalShape,Holonomic.ThirdSourceMoments811.literalNumerator,Holonomic.ThirdSourceMoments811.literalDenominator]
  change v^4/(v^4*(N^2)^2-2*v^2*N^2+1) = (Sn8 v N (N^2) Z)/(Sd8 v N (N^2) Z)
  congr 1 <;> simp only [Sn8,Sn8part0,Sd8,Sd8part0] <;> ring
theorem En8_source (v N Z : K) : Recon.PolynomialCircuit.eval ![v,N,N^2,Z] originalNumerator13 = (En8 v N (N^2) Z) := by
  simp only [originalNumerator13,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,En8,En8part0] <;> ring
theorem Ed8_source (v N Z : K) : Recon.PolynomialCircuit.eval ![v,N,N^2,Z] originalDenominator13 = (Ed8 v N (N^2) Z) := by
  simp only [originalDenominator13,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Ed8,Ed8part0] <;> ring
theorem product8 (v N Z : K) (h : UpperRegular v N Z) : (K811PhysicalInteriorModel.q15 v N Z * Holonomic.ThirdSourceMoments811.literalShape v N (N^2) 3) * originalValue13 v N (N^2) Z = (Pn8 v N (N^2) Z)/(Pd8 v N (N^2) Z) := by
  rw [q8_source,s8_source,originalValue13,En8_source,Ed8_source,div_mul_div_comm,div_mul_div_comm]
  apply (div_eq_div_iff (mul_ne_zero (mul_ne_zero (Fd8_ne v N Z h) (Sd8_ne v N Z h)) (Ed8_ne v N Z h)) (Pd8_ne v N Z h)).mpr
  simp only [Fn8,Fn8part0,Fd8,Fd8part0,Sn8,Sn8part0,Sd8,Sd8part0,En8,En8part0,Ed8,Ed8part0,Pn8,Pn8part0,Pd8,Pd8part0] <;> ring
#print axioms product8
def Fn9part0 (v N Y Z : K) : K := (((((-1 : K)*Z)+((v^(2 : ℕ)*N^(2 : ℕ))+(v^(2 : ℕ)*N^(2 : ℕ)*Z)))+((v^(4 : ℕ)*N^(2 : ℕ)*Z)+(((-1 : K)*v^(4 : ℕ)*N^(4 : ℕ))+((-1 : K)*v^(6 : ℕ)*N^(4 : ℕ)))))+((((-1 : K)*v^(8 : ℕ)*N^(6 : ℕ)*Z)+(((-1 : K)*v^(10 : ℕ)*N^(6 : ℕ)*Z)+(v^(10 : ℕ)*N^(8 : ℕ))))+((v^(12 : ℕ)*N^(8 : ℕ))+((v^(12 : ℕ)*N^(8 : ℕ)*Z)+((-1 : K)*v^(14 : ℕ)*N^(10 : ℕ))))))
def Fn9 (v N Y Z : K) : K := Fn9part0 v N Y Z
def Fd9part0 (v N Y Z : K) : K := (((-1 : K)*v^(18 : ℕ)*N^(10 : ℕ))+(v^(22 : ℕ)*N^(12 : ℕ)*Z))
def Fd9 (v N Y Z : K) : K := Fd9part0 v N Y Z
def Sn9part0 (v N Y Z : K) : K := (v^(4 : ℕ))
def Sn9 (v N Y Z : K) : K := Sn9part0 v N Y Z
def Sd9part0 (v N Y Z : K) : K := (((1 : K))+(((-2 : K)*v^(2 : ℕ)*N^(2 : ℕ))+(v^(4 : ℕ)*N^(4 : ℕ))))
def Sd9 (v N Y Z : K) : K := Sd9part0 v N Y Z
def En9part0 (v N Y Z : K) : K := ((v^(6 : ℕ)*N^(4 : ℕ))+((-1 : K)*v^(8 : ℕ)*N^(6 : ℕ)*Z))
def En9 (v N Y Z : K) : K := En9part0 v N Y Z
def Ed9part0 (v N Y Z : K) : K := ((((-1 : K)*Z)+(v^(2 : ℕ)*Z))+((v^(2 : ℕ)*N^(2 : ℕ))+((-1 : K)*v^(4 : ℕ)*N^(2 : ℕ))))
def Ed9 (v N Y Z : K) : K := Ed9part0 v N Y Z
def Pn9part0 (v N Y Z : K) : K := (((((1 : K))+(((-1 : K)*v^(2 : ℕ)*N^(2 : ℕ))+((-1 : K)*v^(2 : ℕ)*N^(2 : ℕ)*Z)))+(((-1 : K)*v^(4 : ℕ)*N^(2 : ℕ))+((v^(4 : ℕ)*N^(4 : ℕ)*Z)+(v^(6 : ℕ)*N^(4 : ℕ)*Z))))+(((v^(8 : ℕ)*N^(6 : ℕ))+((v^(10 : ℕ)*N^(6 : ℕ))+((-1 : K)*v^(10 : ℕ)*N^(8 : ℕ)*Z)))+(((-1 : K)*v^(12 : ℕ)*N^(8 : ℕ))+(((-1 : K)*v^(12 : ℕ)*N^(8 : ℕ)*Z)+(v^(14 : ℕ)*N^(10 : ℕ)*Z)))))
def Pn9 (v N Y Z : K) : K := Pn9part0 v N Y Z
def Pd9part0 (v N Y Z : K) : K := (((((-1 : K)*v^(8 : ℕ)*N^(6 : ℕ))+((v^(10 : ℕ)*N^(6 : ℕ))+((2 : K)*v^(10 : ℕ)*N^(8 : ℕ))))+(((-2 : K)*v^(12 : ℕ)*N^(8 : ℕ))+((v^(12 : ℕ)*N^(8 : ℕ)*Z)+((-1 : K)*v^(12 : ℕ)*N^(10 : ℕ)))))+((((-1 : K)*v^(14 : ℕ)*N^(8 : ℕ)*Z)+((v^(14 : ℕ)*N^(10 : ℕ))+((-2 : K)*v^(14 : ℕ)*N^(10 : ℕ)*Z)))+(((2 : K)*v^(16 : ℕ)*N^(10 : ℕ)*Z)+((v^(16 : ℕ)*N^(12 : ℕ)*Z)+((-1 : K)*v^(18 : ℕ)*N^(12 : ℕ)*Z)))))
def Pd9 (v N Y Z : K) : K := Pd9part0 v N Y Z
theorem Fd9_ne (v N Z : K) (h : UpperRegular v N Z) : (Fd9 v N (N^2) Z) ≠ 0 := by
  have he : (Fd9 v N (N^2) Z) = (1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor0)^10*(Recon.PolynomialCircuit.eval ![v,N,Z] factor1)^18*(Recon.PolynomialCircuit.eval ![v,N,Z] factor4)^1 := by simp only [Fd9,Fd9part0,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor0,factor1,factor4] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 10 h.f0)) (pow_ne_zero 18 h.f1)) (pow_ne_zero 1 h.f4))
theorem Sd9_ne (v N Z : K) (h : UpperRegular v N Z) : (Sd9 v N (N^2) Z) ≠ 0 := by
  have he : (Sd9 v N (N^2) Z) = (1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor11)^2*(Recon.PolynomialCircuit.eval ![v,N,Z] factor12)^2 := by simp only [Sd9,Sd9part0,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor11,factor12] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 2 h.f11)) (pow_ne_zero 2 h.f12))
theorem Ed9_ne (v N Z : K) (h : UpperRegular v N Z) : (Ed9 v N (N^2) Z) ≠ 0 := by
  have he : (Ed9 v N (N^2) Z) = (-1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor13)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor14)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor16)^1 := by simp only [Ed9,Ed9part0,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor13,factor14,factor16] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) ≠ 0) (pow_ne_zero 1 h.f13)) (pow_ne_zero 1 h.f14)) (pow_ne_zero 1 h.f16))
theorem Pd9_ne (v N Z : K) (h : UpperRegular v N Z) : (Pd9 v N (N^2) Z) ≠ 0 := by
  have he : (Pd9 v N (N^2) Z) = (-1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor0)^6*(Recon.PolynomialCircuit.eval ![v,N,Z] factor1)^8*(Recon.PolynomialCircuit.eval ![v,N,Z] factor4)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor11)^2*(Recon.PolynomialCircuit.eval ![v,N,Z] factor12)^2*(Recon.PolynomialCircuit.eval ![v,N,Z] factor13)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor14)^1 := by simp only [Pd9,Pd9part0,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor0,factor1,factor4,factor11,factor12,factor13,factor14] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) ≠ 0) (pow_ne_zero 6 h.f0)) (pow_ne_zero 8 h.f1)) (pow_ne_zero 1 h.f4)) (pow_ne_zero 2 h.f11)) (pow_ne_zero 2 h.f12)) (pow_ne_zero 1 h.f13)) (pow_ne_zero 1 h.f14))
theorem q9_source (v N Z : K) : K811PhysicalInteriorModel.q16 v N Z = (Fn9 v N (N^2) Z)/(Fd9 v N (N^2) Z) := by
  simp only [K811PhysicalInteriorModel.q16,K811PhysicalOffset1Literals.fraction16,K811PhysicalOffset1Literals.numerator16,K811PhysicalOffset1Literals.denominator16,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,div_eq_mul_inv]
  congr 1 <;> simp only [Fn9,Fn9part0,Fd9,Fd9part0] <;> ring
theorem s9_source (v N Z : K) : Holonomic.ThirdSourceMoments811.literalShape v N (N^2) 3 = (Sn9 v N (N^2) Z)/(Sd9 v N (N^2) Z) := by
  simp only [Holonomic.ThirdSourceMoments811.literalShape,Holonomic.ThirdSourceMoments811.literalNumerator,Holonomic.ThirdSourceMoments811.literalDenominator]
  change v^4/(v^4*(N^2)^2-2*v^2*N^2+1) = (Sn9 v N (N^2) Z)/(Sd9 v N (N^2) Z)
  congr 1 <;> simp only [Sn9,Sn9part0,Sd9,Sd9part0] <;> ring
theorem En9_source (v N Z : K) : Recon.PolynomialCircuit.eval ![v,N,N^2,Z] originalNumerator21 = (En9 v N (N^2) Z) := by
  simp only [originalNumerator21,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,En9,En9part0] <;> ring
theorem Ed9_source (v N Z : K) : Recon.PolynomialCircuit.eval ![v,N,N^2,Z] originalDenominator21 = (Ed9 v N (N^2) Z) := by
  simp only [originalDenominator21,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Ed9,Ed9part0] <;> ring
theorem product9 (v N Z : K) (h : UpperRegular v N Z) : (K811PhysicalInteriorModel.q16 v N Z * Holonomic.ThirdSourceMoments811.literalShape v N (N^2) 3) * originalValue21 v N (N^2) Z = (Pn9 v N (N^2) Z)/(Pd9 v N (N^2) Z) := by
  rw [q9_source,s9_source,originalValue21,En9_source,Ed9_source,div_mul_div_comm,div_mul_div_comm]
  apply (div_eq_div_iff (mul_ne_zero (mul_ne_zero (Fd9_ne v N Z h) (Sd9_ne v N Z h)) (Ed9_ne v N Z h)) (Pd9_ne v N Z h)).mpr
  simp only [Fn9,Fn9part0,Fd9,Fd9part0,Sn9,Sn9part0,Sd9,Sd9part0,En9,En9part0,Ed9,Ed9part0,Pn9,Pn9part0,Pd9,Pd9part0] <;> ring
#print axioms product9
def commonDpart0 (v N Y Z : K) : K := ((((((65536 : K)*v^(10 : ℕ)*N^(8 : ℕ))+((-131072 : K)*v^(10 : ℕ)*N^(8 : ℕ)*Z))+(((-65536 : K)*v^(12 : ℕ)*N^(8 : ℕ))+((131072 : K)*v^(12 : ℕ)*N^(8 : ℕ)*Z)))+((((-131072 : K)*v^(12 : ℕ)*N^(10 : ℕ))+((262144 : K)*v^(12 : ℕ)*N^(10 : ℕ)*Z))+(((65536 : K)*v^(14 : ℕ)*N^(10 : ℕ))+((-196608 : K)*v^(14 : ℕ)*N^(10 : ℕ)*Z))))+(((((131072 : K)*v^(14 : ℕ)*N^(10 : ℕ)*Z^(2 : ℕ))+((65536 : K)*v^(16 : ℕ)*N^(10 : ℕ)))+(((-65536 : K)*v^(16 : ℕ)*N^(10 : ℕ)*Z)+((-131072 : K)*v^(16 : ℕ)*N^(10 : ℕ)*Z^(2 : ℕ))))+((((131072 : K)*v^(16 : ℕ)*N^(12 : ℕ))+((-131072 : K)*v^(16 : ℕ)*N^(12 : ℕ)*Z))+(((-262144 : K)*v^(16 : ℕ)*N^(12 : ℕ)*Z^(2 : ℕ))+((131072 : K)*v^(16 : ℕ)*N^(14 : ℕ))))))
def commonDpart1 (v N Y Z : K) : K := ((((((-262144 : K)*v^(16 : ℕ)*N^(14 : ℕ)*Z)+((-131072 : K)*v^(18 : ℕ)*N^(12 : ℕ)))+(((196608 : K)*v^(18 : ℕ)*N^(12 : ℕ)*Z)+((131072 : K)*v^(18 : ℕ)*N^(12 : ℕ)*Z^(2 : ℕ))))+((((-131072 : K)*v^(18 : ℕ)*N^(14 : ℕ))+((262144 : K)*v^(18 : ℕ)*N^(14 : ℕ)*Z))+(((-65536 : K)*v^(18 : ℕ)*N^(16 : ℕ))+((131072 : K)*v^(18 : ℕ)*N^(16 : ℕ)*Z))))+(((((-65536 : K)*v^(20 : ℕ)*N^(12 : ℕ)*Z)+((131072 : K)*v^(20 : ℕ)*N^(12 : ℕ)*Z^(2 : ℕ)))+(((-131072 : K)*v^(20 : ℕ)*N^(14 : ℕ)*Z)+((262144 : K)*v^(20 : ℕ)*N^(14 : ℕ)*Z^(2 : ℕ))))+((((-65536 : K)*v^(20 : ℕ)*N^(16 : ℕ))+((262144 : K)*v^(20 : ℕ)*N^(16 : ℕ)*Z^(2 : ℕ)))+(((131072 : K)*v^(22 : ℕ)*N^(14 : ℕ)*Z)+((-262144 : K)*v^(22 : ℕ)*N^(14 : ℕ)*Z^(2 : ℕ))))))
def commonDpart2 (v N Y Z : K) : K := (((((131072 : K)*v^(22 : ℕ)*N^(16 : ℕ))+(((-131072 : K)*v^(22 : ℕ)*N^(16 : ℕ)*Z)+((-262144 : K)*v^(22 : ℕ)*N^(16 : ℕ)*Z^(2 : ℕ))))+((((65536 : K)*v^(22 : ℕ)*N^(18 : ℕ))+((-65536 : K)*v^(22 : ℕ)*N^(18 : ℕ)*Z))+(((-131072 : K)*v^(22 : ℕ)*N^(18 : ℕ)*Z^(2 : ℕ))+((-65536 : K)*v^(24 : ℕ)*N^(18 : ℕ)))))+(((((196608 : K)*v^(24 : ℕ)*N^(18 : ℕ)*Z)+((-131072 : K)*v^(24 : ℕ)*N^(18 : ℕ)*Z^(2 : ℕ)))+(((-131072 : K)*v^(26 : ℕ)*N^(18 : ℕ)*Z)+((262144 : K)*v^(26 : ℕ)*N^(18 : ℕ)*Z^(2 : ℕ))))+((((-65536 : K)*v^(26 : ℕ)*N^(20 : ℕ)*Z)+((131072 : K)*v^(26 : ℕ)*N^(20 : ℕ)*Z^(2 : ℕ)))+(((65536 : K)*v^(28 : ℕ)*N^(20 : ℕ)*Z)+((-131072 : K)*v^(28 : ℕ)*N^(20 : ℕ)*Z^(2 : ℕ))))))
def commonD (v N Y Z : K) : K := (commonDpart0 v N Y Z+(commonDpart1 v N Y Z+commonDpart2 v N Y Z))
theorem commonD_ne (v N Z : K) (h : UpperRegular v N Z) : (commonD v N (N^2) Z) ≠ 0 := by
  have he : (commonD v N (N^2) Z) = (-65536 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor0)^8*(Recon.PolynomialCircuit.eval ![v,N,Z] factor1)^10*(Recon.PolynomialCircuit.eval ![v,N,Z] factor2)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor3)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor4)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor5)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor11)^3*(Recon.PolynomialCircuit.eval ![v,N,Z] factor12)^3*(Recon.PolynomialCircuit.eval ![v,N,Z] factor13)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor14)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor15)^1 := by simp only [commonD,commonDpart0,commonDpart1,commonDpart2,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor0,factor1,factor2,factor3,factor4,factor5,factor11,factor12,factor13,factor14,factor15] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-65536 : K) ≠ 0) (pow_ne_zero 8 h.f0)) (pow_ne_zero 10 h.f1)) (pow_ne_zero 1 h.f2)) (pow_ne_zero 1 h.f3)) (pow_ne_zero 1 h.f4)) (pow_ne_zero 1 h.f5)) (pow_ne_zero 3 h.f11)) (pow_ne_zero 3 h.f12)) (pow_ne_zero 1 h.f13)) (pow_ne_zero 1 h.f14)) (pow_ne_zero 1 h.f15))
def multiplier0part0 (v N Y Z : K) : K := (((((-65536 : K))+(((131072 : K)*Z)+((65536 : K)*v^(2 : ℕ))))+(((-131072 : K)*v^(2 : ℕ)*Z)+(((131072 : K)*v^(2 : ℕ)*N^(2 : ℕ))+((-262144 : K)*v^(2 : ℕ)*N^(2 : ℕ)*Z))))+((((-131072 : K)*v^(4 : ℕ)*N^(2 : ℕ))+(((262144 : K)*v^(4 : ℕ)*N^(2 : ℕ)*Z)+((-65536 : K)*v^(4 : ℕ)*N^(4 : ℕ))))+(((131072 : K)*v^(4 : ℕ)*N^(4 : ℕ)*Z)+(((65536 : K)*v^(6 : ℕ)*N^(4 : ℕ))+((-131072 : K)*v^(6 : ℕ)*N^(4 : ℕ)*Z)))))
def multiplier0 (v N Y Z : K) : K := multiplier0part0 v N Y Z
theorem clearing0 (v N Z : K) : (Pd0 v N (N^2) Z)*(multiplier0 v N (N^2) Z) = (commonD v N (N^2) Z) := by
  simp only [Pd0,Pd0part0,multiplier0,multiplier0part0,commonD,commonDpart0,commonDpart1,commonDpart2] <;> ring
def multiplier1part0 (v N Y Z : K) : K := ((((65536 : K)*v^(2 : ℕ)*N^(2 : ℕ))+(((-131072 : K)*v^(2 : ℕ)*N^(2 : ℕ)*Z)+((-131072 : K)*v^(4 : ℕ)*N^(4 : ℕ))))+(((262144 : K)*v^(4 : ℕ)*N^(4 : ℕ)*Z)+(((65536 : K)*v^(6 : ℕ)*N^(6 : ℕ))+((-131072 : K)*v^(6 : ℕ)*N^(6 : ℕ)*Z))))
def multiplier1 (v N Y Z : K) : K := multiplier1part0 v N Y Z
theorem clearing1 (v N Z : K) : (Pd1 v N (N^2) Z)*(multiplier1 v N (N^2) Z) = (commonD v N (N^2) Z) := by
  simp only [Pd1,Pd1part0,multiplier1,multiplier1part0,commonD,commonDpart0,commonDpart1,commonDpart2] <;> ring
def multiplier2part0 (v N Y Z : K) : K := (((((65536 : K))+(((-131072 : K)*Z)+((-65536 : K)*v^(2 : ℕ))))+(((131072 : K)*v^(2 : ℕ)*Z)+(((-131072 : K)*v^(2 : ℕ)*N^(2 : ℕ))+((262144 : K)*v^(2 : ℕ)*N^(2 : ℕ)*Z))))+((((131072 : K)*v^(4 : ℕ)*N^(2 : ℕ))+(((-262144 : K)*v^(4 : ℕ)*N^(2 : ℕ)*Z)+((65536 : K)*v^(4 : ℕ)*N^(4 : ℕ))))+(((-131072 : K)*v^(4 : ℕ)*N^(4 : ℕ)*Z)+(((-65536 : K)*v^(6 : ℕ)*N^(4 : ℕ))+((131072 : K)*v^(6 : ℕ)*N^(4 : ℕ)*Z)))))
def multiplier2 (v N Y Z : K) : K := multiplier2part0 v N Y Z
theorem clearing2 (v N Z : K) : (Pd2 v N (N^2) Z)*(multiplier2 v N (N^2) Z) = (commonD v N (N^2) Z) := by
  simp only [Pd2,Pd2part0,multiplier2,multiplier2part0,commonD,commonDpart0,commonDpart1,commonDpart2] <;> ring
def multiplier3part0 (v N Y Z : K) : K := ((((-65536 : K)*v^(2 : ℕ)*N^(2 : ℕ))+(((131072 : K)*v^(2 : ℕ)*N^(2 : ℕ)*Z)+((131072 : K)*v^(4 : ℕ)*N^(4 : ℕ))))+(((-262144 : K)*v^(4 : ℕ)*N^(4 : ℕ)*Z)+(((-65536 : K)*v^(6 : ℕ)*N^(6 : ℕ))+((131072 : K)*v^(6 : ℕ)*N^(6 : ℕ)*Z))))
def multiplier3 (v N Y Z : K) : K := multiplier3part0 v N Y Z
theorem clearing3 (v N Z : K) : (Pd3 v N (N^2) Z)*(multiplier3 v N (N^2) Z) = (commonD v N (N^2) Z) := by
  simp only [Pd3,Pd3part0,multiplier3,multiplier3part0,commonD,commonDpart0,commonDpart1,commonDpart2] <;> ring
def multiplier4part0 (v N Y Z : K) : K := (((((4096 : K))+((-4096 : K)*v^(2 : ℕ)))+(((-4096 : K)*v^(2 : ℕ)*N^(2 : ℕ))+((4096 : K)*v^(4 : ℕ)*N^(2 : ℕ))))+((((-4096 : K)*v^(4 : ℕ)*N^(4 : ℕ))+((4096 : K)*v^(6 : ℕ)*N^(4 : ℕ)))+(((4096 : K)*v^(6 : ℕ)*N^(6 : ℕ))+((-4096 : K)*v^(8 : ℕ)*N^(6 : ℕ)))))
def multiplier4 (v N Y Z : K) : K := multiplier4part0 v N Y Z
theorem clearing4 (v N Z : K) : (Pd4 v N (N^2) Z)*(multiplier4 v N (N^2) Z) = (commonD v N (N^2) Z) := by
  simp only [Pd4,Pd4part0,multiplier4,multiplier4part0,commonD,commonDpart0,commonDpart1,commonDpart2] <;> ring
def multiplier5part0 (v N Y Z : K) : K := (((((-4096 : K))+((4096 : K)*v^(2 : ℕ)))+(((4096 : K)*v^(2 : ℕ)*N^(2 : ℕ))+((-4096 : K)*v^(4 : ℕ)*N^(2 : ℕ))))+((((4096 : K)*v^(4 : ℕ)*N^(4 : ℕ))+((-4096 : K)*v^(6 : ℕ)*N^(4 : ℕ)))+(((-4096 : K)*v^(6 : ℕ)*N^(6 : ℕ))+((4096 : K)*v^(8 : ℕ)*N^(6 : ℕ)))))
def multiplier5 (v N Y Z : K) : K := multiplier5part0 v N Y Z
theorem clearing5 (v N Z : K) : (Pd5 v N (N^2) Z)*(multiplier5 v N (N^2) Z) = (commonD v N (N^2) Z) := by
  simp only [Pd5,Pd5part0,multiplier5,multiplier5part0,commonD,commonDpart0,commonDpart1,commonDpart2] <;> ring
def multiplier6part0 (v N Y Z : K) : K := (((((4096 : K))+((-4096 : K)*v^(2 : ℕ)))+(((-4096 : K)*v^(4 : ℕ)*N^(2 : ℕ))+((-4096 : K)*v^(4 : ℕ)*N^(4 : ℕ))))+((((4096 : K)*v^(6 : ℕ)*N^(2 : ℕ))+((4096 : K)*v^(6 : ℕ)*N^(4 : ℕ)))+(((4096 : K)*v^(8 : ℕ)*N^(6 : ℕ))+((-4096 : K)*v^(10 : ℕ)*N^(6 : ℕ)))))
def multiplier6 (v N Y Z : K) : K := multiplier6part0 v N Y Z
theorem clearing6 (v N Z : K) : (Pd6 v N (N^2) Z)*(multiplier6 v N (N^2) Z) = (commonD v N (N^2) Z) := by
  simp only [Pd6,Pd6part0,multiplier6,multiplier6part0,commonD,commonDpart0,commonDpart1,commonDpart2] <;> ring
def multiplier7part0 (v N Y Z : K) : K := (((((65536 : K)*v^(2 : ℕ)*N^(2 : ℕ))+((-131072 : K)*v^(2 : ℕ)*N^(2 : ℕ)*Z))+(((-65536 : K)*v^(6 : ℕ)*N^(4 : ℕ))+((131072 : K)*v^(6 : ℕ)*N^(4 : ℕ)*Z)))+((((-65536 : K)*v^(6 : ℕ)*N^(6 : ℕ))+((131072 : K)*v^(6 : ℕ)*N^(6 : ℕ)*Z))+(((65536 : K)*v^(10 : ℕ)*N^(8 : ℕ))+((-131072 : K)*v^(10 : ℕ)*N^(8 : ℕ)*Z))))
def multiplier7 (v N Y Z : K) : K := multiplier7part0 v N Y Z
theorem clearing7 (v N Z : K) : (Pd7 v N (N^2) Z)*(multiplier7 v N (N^2) Z) = (commonD v N (N^2) Z) := by
  simp only [Pd7,Pd7part0,multiplier7,multiplier7part0,commonD,commonDpart0,commonDpart1,commonDpart2] <;> ring
def multiplier8part0 (v N Y Z : K) : K := (((((-4096 : K))+((4096 : K)*v^(2 : ℕ)))+(((4096 : K)*v^(4 : ℕ)*N^(2 : ℕ))+((4096 : K)*v^(4 : ℕ)*N^(4 : ℕ))))+((((-4096 : K)*v^(6 : ℕ)*N^(2 : ℕ))+((-4096 : K)*v^(6 : ℕ)*N^(4 : ℕ)))+(((-4096 : K)*v^(8 : ℕ)*N^(6 : ℕ))+((4096 : K)*v^(10 : ℕ)*N^(6 : ℕ)))))
def multiplier8 (v N Y Z : K) : K := multiplier8part0 v N Y Z
theorem clearing8 (v N Z : K) : (Pd8 v N (N^2) Z)*(multiplier8 v N (N^2) Z) = (commonD v N (N^2) Z) := by
  simp only [Pd8,Pd8part0,multiplier8,multiplier8part0,commonD,commonDpart0,commonDpart1,commonDpart2] <;> ring
def multiplier9part0 (v N Y Z : K) : K := (((((-65536 : K)*v^(2 : ℕ)*N^(2 : ℕ))+((131072 : K)*v^(2 : ℕ)*N^(2 : ℕ)*Z))+(((65536 : K)*v^(6 : ℕ)*N^(4 : ℕ))+((-131072 : K)*v^(6 : ℕ)*N^(4 : ℕ)*Z)))+((((65536 : K)*v^(6 : ℕ)*N^(6 : ℕ))+((-131072 : K)*v^(6 : ℕ)*N^(6 : ℕ)*Z))+(((-65536 : K)*v^(10 : ℕ)*N^(8 : ℕ))+((131072 : K)*v^(10 : ℕ)*N^(8 : ℕ)*Z))))
def multiplier9 (v N Y Z : K) : K := multiplier9part0 v N Y Z
theorem clearing9 (v N Z : K) : (Pd9 v N (N^2) Z)*(multiplier9 v N (N^2) Z) = (commonD v N (N^2) Z) := by
  simp only [Pd9,Pd9part0,multiplier9,multiplier9part0,commonD,commonDpart0,commonDpart1,commonDpart2] <;> ring
def targetN (v N Y Z : K) : K := (0 : K)
def targetDpart0 (v N Y Z : K) : K := ((1 : K))
def targetD (v N Y Z : K) : K := targetDpart0 v N Y Z
theorem targetD_ne (v N Z : K) (h : UpperRegular v N Z) : (targetD v N (N^2) Z) ≠ 0 := by
  have he : (targetD v N (N^2) Z) = (1 : K) := by simp only [targetD,targetDpart0,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons] <;> ring
  rw [he]
  exact (by norm_num : (1 : K) ≠ 0)
def targetMultiplierpart0 (v N Y Z : K) : K := ((((((65536 : K)*v^(10 : ℕ)*N^(8 : ℕ))+((-131072 : K)*v^(10 : ℕ)*N^(8 : ℕ)*Z))+(((-65536 : K)*v^(12 : ℕ)*N^(8 : ℕ))+((131072 : K)*v^(12 : ℕ)*N^(8 : ℕ)*Z)))+((((-131072 : K)*v^(12 : ℕ)*N^(10 : ℕ))+((262144 : K)*v^(12 : ℕ)*N^(10 : ℕ)*Z))+(((65536 : K)*v^(14 : ℕ)*N^(10 : ℕ))+((-196608 : K)*v^(14 : ℕ)*N^(10 : ℕ)*Z))))+(((((131072 : K)*v^(14 : ℕ)*N^(10 : ℕ)*Z^(2 : ℕ))+((65536 : K)*v^(16 : ℕ)*N^(10 : ℕ)))+(((-65536 : K)*v^(16 : ℕ)*N^(10 : ℕ)*Z)+((-131072 : K)*v^(16 : ℕ)*N^(10 : ℕ)*Z^(2 : ℕ))))+((((131072 : K)*v^(16 : ℕ)*N^(12 : ℕ))+((-131072 : K)*v^(16 : ℕ)*N^(12 : ℕ)*Z))+(((-262144 : K)*v^(16 : ℕ)*N^(12 : ℕ)*Z^(2 : ℕ))+((131072 : K)*v^(16 : ℕ)*N^(14 : ℕ))))))
def targetMultiplierpart1 (v N Y Z : K) : K := ((((((-262144 : K)*v^(16 : ℕ)*N^(14 : ℕ)*Z)+((-131072 : K)*v^(18 : ℕ)*N^(12 : ℕ)))+(((196608 : K)*v^(18 : ℕ)*N^(12 : ℕ)*Z)+((131072 : K)*v^(18 : ℕ)*N^(12 : ℕ)*Z^(2 : ℕ))))+((((-131072 : K)*v^(18 : ℕ)*N^(14 : ℕ))+((262144 : K)*v^(18 : ℕ)*N^(14 : ℕ)*Z))+(((-65536 : K)*v^(18 : ℕ)*N^(16 : ℕ))+((131072 : K)*v^(18 : ℕ)*N^(16 : ℕ)*Z))))+(((((-65536 : K)*v^(20 : ℕ)*N^(12 : ℕ)*Z)+((131072 : K)*v^(20 : ℕ)*N^(12 : ℕ)*Z^(2 : ℕ)))+(((-131072 : K)*v^(20 : ℕ)*N^(14 : ℕ)*Z)+((262144 : K)*v^(20 : ℕ)*N^(14 : ℕ)*Z^(2 : ℕ))))+((((-65536 : K)*v^(20 : ℕ)*N^(16 : ℕ))+((262144 : K)*v^(20 : ℕ)*N^(16 : ℕ)*Z^(2 : ℕ)))+(((131072 : K)*v^(22 : ℕ)*N^(14 : ℕ)*Z)+((-262144 : K)*v^(22 : ℕ)*N^(14 : ℕ)*Z^(2 : ℕ))))))
def targetMultiplierpart2 (v N Y Z : K) : K := (((((131072 : K)*v^(22 : ℕ)*N^(16 : ℕ))+(((-131072 : K)*v^(22 : ℕ)*N^(16 : ℕ)*Z)+((-262144 : K)*v^(22 : ℕ)*N^(16 : ℕ)*Z^(2 : ℕ))))+((((65536 : K)*v^(22 : ℕ)*N^(18 : ℕ))+((-65536 : K)*v^(22 : ℕ)*N^(18 : ℕ)*Z))+(((-131072 : K)*v^(22 : ℕ)*N^(18 : ℕ)*Z^(2 : ℕ))+((-65536 : K)*v^(24 : ℕ)*N^(18 : ℕ)))))+(((((196608 : K)*v^(24 : ℕ)*N^(18 : ℕ)*Z)+((-131072 : K)*v^(24 : ℕ)*N^(18 : ℕ)*Z^(2 : ℕ)))+(((-131072 : K)*v^(26 : ℕ)*N^(18 : ℕ)*Z)+((262144 : K)*v^(26 : ℕ)*N^(18 : ℕ)*Z^(2 : ℕ))))+((((-65536 : K)*v^(26 : ℕ)*N^(20 : ℕ)*Z)+((131072 : K)*v^(26 : ℕ)*N^(20 : ℕ)*Z^(2 : ℕ)))+(((65536 : K)*v^(28 : ℕ)*N^(20 : ℕ)*Z)+((-131072 : K)*v^(28 : ℕ)*N^(20 : ℕ)*Z^(2 : ℕ))))))
def targetMultiplier (v N Y Z : K) : K := (targetMultiplierpart0 v N Y Z+(targetMultiplierpart1 v N Y Z+targetMultiplierpart2 v N Y Z))
theorem target_clearing (v N Z : K) : (targetD v N (N^2) Z)*(targetMultiplier v N (N^2) Z) = (commonD v N (N^2) Z) := by
  simp only [targetD,targetDpart0,targetMultiplier,targetMultiplierpart0,targetMultiplierpart1,targetMultiplierpart2,commonD,commonDpart0,commonDpart1,commonDpart2] <;> ring
theorem source_role (v N Z : K) (h : UpperRegular v N Z) : K811PhysicalTerminalSparse03.quotientSparse v N (N^2) Z = (targetN v N (N^2) Z)/(targetD v N (N^2) Z) := by
  unfold K811PhysicalTerminalSparse03.quotientSparse
  rw [product0 v N Z h,product1 v N Z h,product2 v N Z h,product3 v N Z h,product4 v N Z h,product5 v N Z h,product6 v N Z h,product7 v N Z h,product8 v N Z h,product9 v N Z h]
  have e0 := Holonomic.FirstFluxCommonDenominator.fraction (Pn0 v N (N^2) Z) (Pd0 v N (N^2) Z) (multiplier0 v N (N^2) Z) (commonD v N (N^2) Z) (Pd0_ne v N Z h) (commonD_ne v N Z h) (clearing0 v N Z)
  have e1 := Holonomic.FirstFluxCommonDenominator.fraction (Pn1 v N (N^2) Z) (Pd1 v N (N^2) Z) (multiplier1 v N (N^2) Z) (commonD v N (N^2) Z) (Pd1_ne v N Z h) (commonD_ne v N Z h) (clearing1 v N Z)
  have e2 := Holonomic.FirstFluxCommonDenominator.fraction (Pn2 v N (N^2) Z) (Pd2 v N (N^2) Z) (multiplier2 v N (N^2) Z) (commonD v N (N^2) Z) (Pd2_ne v N Z h) (commonD_ne v N Z h) (clearing2 v N Z)
  have e3 := Holonomic.FirstFluxCommonDenominator.fraction (Pn3 v N (N^2) Z) (Pd3 v N (N^2) Z) (multiplier3 v N (N^2) Z) (commonD v N (N^2) Z) (Pd3_ne v N Z h) (commonD_ne v N Z h) (clearing3 v N Z)
  have e4 := Holonomic.FirstFluxCommonDenominator.fraction (Pn4 v N (N^2) Z) (Pd4 v N (N^2) Z) (multiplier4 v N (N^2) Z) (commonD v N (N^2) Z) (Pd4_ne v N Z h) (commonD_ne v N Z h) (clearing4 v N Z)
  have e5 := Holonomic.FirstFluxCommonDenominator.fraction (Pn5 v N (N^2) Z) (Pd5 v N (N^2) Z) (multiplier5 v N (N^2) Z) (commonD v N (N^2) Z) (Pd5_ne v N Z h) (commonD_ne v N Z h) (clearing5 v N Z)
  have e6 := Holonomic.FirstFluxCommonDenominator.fraction (Pn6 v N (N^2) Z) (Pd6 v N (N^2) Z) (multiplier6 v N (N^2) Z) (commonD v N (N^2) Z) (Pd6_ne v N Z h) (commonD_ne v N Z h) (clearing6 v N Z)
  have e7 := Holonomic.FirstFluxCommonDenominator.fraction (Pn7 v N (N^2) Z) (Pd7 v N (N^2) Z) (multiplier7 v N (N^2) Z) (commonD v N (N^2) Z) (Pd7_ne v N Z h) (commonD_ne v N Z h) (clearing7 v N Z)
  have e8 := Holonomic.FirstFluxCommonDenominator.fraction (Pn8 v N (N^2) Z) (Pd8 v N (N^2) Z) (multiplier8 v N (N^2) Z) (commonD v N (N^2) Z) (Pd8_ne v N Z h) (commonD_ne v N Z h) (clearing8 v N Z)
  have e9 := Holonomic.FirstFluxCommonDenominator.fraction (Pn9 v N (N^2) Z) (Pd9 v N (N^2) Z) (multiplier9 v N (N^2) Z) (commonD v N (N^2) Z) (Pd9_ne v N Z h) (commonD_ne v N Z h) (clearing9 v N Z)
  rw [e0,e1,e2,e3,e4,e5,e6,e7,e8,e9]
  simp only [← add_div]
  have et := Holonomic.FirstFluxCommonDenominator.fraction (targetN v N (N^2) Z) (targetD v N (N^2) Z) (targetMultiplier v N (N^2) Z) (commonD v N (N^2) Z) (targetD_ne v N Z h) (commonD_ne v N Z h) (target_clearing v N Z)
  rw [et]
  congr 1
  simp only [targetN,targetMultiplier,targetMultiplierpart0,targetMultiplierpart1,targetMultiplierpart2,Pn0,Pn0part0,multiplier0,multiplier0part0,Pn1,Pn1part0,multiplier1,multiplier1part0,Pn2,Pn2part0,multiplier2,multiplier2part0,Pn3,Pn3part0,multiplier3,multiplier3part0,Pn4,Pn4part0,multiplier4,multiplier4part0,Pn5,Pn5part0,multiplier5,multiplier5part0,Pn6,Pn6part0,multiplier6,multiplier6part0,Pn7,Pn7part0,multiplier7,multiplier7part0,Pn8,Pn8part0,multiplier8,multiplier8part0,Pn9,Pn9part0,multiplier9,multiplier9part0] <;> ring
#print axioms source_role
theorem signed_source_role (v N Z : K) (h : UpperRegular v N Z) : K811PhysicalTerminalSparse03.quotientSparse v N (N^2) Z = Recon.PolynomialCircuit.eval ![v,N,Z] K811PhysicalTerminalBalances.p23 / Recon.PolynomialCircuit.eval ![v,N,Z] K811PhysicalTerminalBalances.p24 := by
  rw [source_role v N Z h]
  apply (div_eq_div_iff (targetD_ne v N Z h) (K811PhysicalTerminalBalances.denominator_ne24 v N Z h)).mpr
  simp only [targetN,targetD,targetDpart0,K811PhysicalTerminalBalances.p23,K811PhysicalTerminalBalances.p24,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three] <;> ring
#print axioms signed_source_role
end
end JonesRec.Skein.K811PhysicalTerminalQuotient03
