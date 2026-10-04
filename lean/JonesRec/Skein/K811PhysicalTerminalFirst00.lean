import JonesRec.Skein.K811PhysicalOriginalFFlatActual
import JonesRec.Skein.K811PhysicalTerminalOriginalDomain
import JonesRec.Skein.K811PhysicalTerminalSparse00
import JonesRec.Skein.K811PhysicalTerminalBalances
namespace JonesRec.Skein.K811PhysicalTerminalFirst00
open K811PhysicalColorUpperSharedFractions
open K811PhysicalOriginalFFlatData
open Holonomic.TerminalOriginalTensor811.Data
noncomputable section
variable {K : Type*} [Field K] [Algebra ℚ K]
local instance : CharZero K := algebraRat.charZero K
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
def Fn0part0 (v N Y Z : K) : K := ((((N^(2 : ℕ)*Z)+((-1 : K)*v^(2 : ℕ)*N^(2 : ℕ)*Z))+(((-1 : K)*v^(2 : ℕ)*N^(4 : ℕ))+((-1 : K)*v^(2 : ℕ)*N^(4 : ℕ)*Z)))+(((v^(4 : ℕ)*N^(4 : ℕ))+(v^(4 : ℕ)*N^(4 : ℕ)*Z))+((v^(4 : ℕ)*N^(6 : ℕ))+((-1 : K)*v^(6 : ℕ)*N^(6 : ℕ)))))
def Fn0 (v N Y Z : K) : K := Fn0part0 v N Y Z
def Fd0part0 (v N Y Z : K) : K := (((((-1 : K)*v^(6 : ℕ)*N^(6 : ℕ))+(v^(10 : ℕ)*N^(8 : ℕ)))+((v^(10 : ℕ)*N^(8 : ℕ)*Z)+(v^(10 : ℕ)*N^(10 : ℕ))))+((((-1 : K)*v^(14 : ℕ)*N^(10 : ℕ)*Z)+((-1 : K)*v^(14 : ℕ)*N^(12 : ℕ)))+(((-1 : K)*v^(14 : ℕ)*N^(12 : ℕ)*Z)+(v^(18 : ℕ)*N^(14 : ℕ)*Z))))
def Fd0 (v N Y Z : K) : K := Fd0part0 v N Y Z
def En0part0 (v N Y Z : K) : K := (((-1 : K))+(v^(2 : ℕ)))
def En0 (v N Y Z : K) : K := En0part0 v N Y Z
def Ed0part0 (v N Y Z : K) : K := ((v^(4 : ℕ)*N^(2 : ℕ))+(((-1 : K)*v^(6 : ℕ)*N^(2 : ℕ))+(v^(8 : ℕ)*N^(4 : ℕ))))
def Ed0 (v N Y Z : K) : K := Ed0part0 v N Y Z
def Pn0part0 (v N Y Z : K) : K := (((((-1 : K)*N^(2 : ℕ)*Z)+(((2 : K)*v^(2 : ℕ)*N^(2 : ℕ)*Z)+(v^(2 : ℕ)*N^(4 : ℕ))))+((v^(2 : ℕ)*N^(4 : ℕ)*Z)+(((-1 : K)*v^(4 : ℕ)*N^(2 : ℕ)*Z)+((-2 : K)*v^(4 : ℕ)*N^(4 : ℕ)))))+((((-2 : K)*v^(4 : ℕ)*N^(4 : ℕ)*Z)+(((-1 : K)*v^(4 : ℕ)*N^(6 : ℕ))+(v^(6 : ℕ)*N^(4 : ℕ))))+((v^(6 : ℕ)*N^(4 : ℕ)*Z)+(((2 : K)*v^(6 : ℕ)*N^(6 : ℕ))+((-1 : K)*v^(8 : ℕ)*N^(6 : ℕ))))))
def Pn0 (v N Y Z : K) : K := Pn0part0 v N Y Z
def Pd0part0 (v N Y Z : K) : K := ((((((-1 : K)*v^(10 : ℕ)*N^(8 : ℕ))+(v^(12 : ℕ)*N^(8 : ℕ)))+((v^(14 : ℕ)*N^(10 : ℕ)*Z)+(v^(14 : ℕ)*N^(12 : ℕ))))+((((-1 : K)*v^(16 : ℕ)*N^(10 : ℕ))+((-1 : K)*v^(16 : ℕ)*N^(10 : ℕ)*Z))+(((-1 : K)*v^(16 : ℕ)*N^(12 : ℕ))+(v^(18 : ℕ)*N^(12 : ℕ)))))+(((((-1 : K)*v^(18 : ℕ)*N^(14 : ℕ)*Z)+(v^(20 : ℕ)*N^(12 : ℕ)*Z))+((v^(20 : ℕ)*N^(14 : ℕ))+(v^(20 : ℕ)*N^(14 : ℕ)*Z)))+((((-1 : K)*v^(22 : ℕ)*N^(14 : ℕ)*Z)+((-1 : K)*v^(22 : ℕ)*N^(16 : ℕ)))+(((-1 : K)*v^(24 : ℕ)*N^(16 : ℕ)*Z)+(v^(26 : ℕ)*N^(18 : ℕ)*Z)))))
def Pd0 (v N Y Z : K) : K := Pd0part0 v N Y Z
theorem Fd0_ne (v N Z : K) (h : UpperRegular v N Z) : (Fd0 v N (N^2) Z) ≠ 0 := by
  have he : (Fd0 v N (N^2) Z) = (1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor0)^6*(Recon.PolynomialCircuit.eval ![v,N,Z] factor1)^6*(Recon.PolynomialCircuit.eval ![v,N,Z] factor2)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor3)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor4)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor11)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor12)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor15)^1 := by simp only [Fd0,Fd0part0,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor0,factor1,factor2,factor3,factor4,factor11,factor12,factor15] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 6 h.f0)) (pow_ne_zero 6 h.f1)) (pow_ne_zero 1 h.f2)) (pow_ne_zero 1 h.f3)) (pow_ne_zero 1 h.f4)) (pow_ne_zero 1 h.f11)) (pow_ne_zero 1 h.f12)) (pow_ne_zero 1 h.f15))
theorem Ed0_ne (v N Z : K) (h : UpperRegular v N Z) : (Ed0 v N (N^2) Z) ≠ 0 := by
  have he : (Ed0 v N (N^2) Z) = (1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor0)^2*(Recon.PolynomialCircuit.eval ![v,N,Z] factor1)^4*(Recon.PolynomialCircuit.eval ![v,N,Z] factor8)^1 := by simp only [Ed0,Ed0part0,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor0,factor1,factor8] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 2 h.f0)) (pow_ne_zero 4 h.f1)) (pow_ne_zero 1 h.f8))
theorem Pd0_ne (v N Z : K) (h : UpperRegular v N Z) : (Pd0 v N (N^2) Z) ≠ 0 := by
  have he : (Pd0 v N (N^2) Z) = (1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor0)^8*(Recon.PolynomialCircuit.eval ![v,N,Z] factor1)^10*(Recon.PolynomialCircuit.eval ![v,N,Z] factor2)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor3)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor4)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor8)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor11)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor12)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor15)^1 := by simp only [Pd0,Pd0part0,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor0,factor1,factor2,factor3,factor4,factor8,factor11,factor12,factor15] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 8 h.f0)) (pow_ne_zero 10 h.f1)) (pow_ne_zero 1 h.f2)) (pow_ne_zero 1 h.f3)) (pow_ne_zero 1 h.f4)) (pow_ne_zero 1 h.f8)) (pow_ne_zero 1 h.f11)) (pow_ne_zero 1 h.f12)) (pow_ne_zero 1 h.f15))
theorem Fn0_source (v N Z : K) : K811PhysicalSecondLocal08Data811.p2 v N (N^2) Z = (Fn0 v N (N^2) Z) := by
  simp only [K811PhysicalSecondLocal08Data811.p2,Fn0,Fn0part0] <;> ring
theorem Fd0_source (v N Z : K) : K811PhysicalSecondLocal08Data811.p3 v N (N^2) Z = (Fd0 v N (N^2) Z) := by
  simp only [K811PhysicalSecondLocal08Data811.p3,Fd0,Fd0part0] <;> ring
theorem En0_source (v N Z : K) : Recon.PolynomialCircuit.eval ![v,N,N^2,Z] originalNumerator0 = (En0 v N (N^2) Z) := by
  simp only [originalNumerator0,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,En0,En0part0] <;> ring
theorem Ed0_source (v N Z : K) : Recon.PolynomialCircuit.eval ![v,N,N^2,Z] originalDenominator0 = (Ed0 v N (N^2) Z) := by
  simp only [originalDenominator0,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Ed0,Ed0part0] <;> ring
theorem product0 (v N Z : K) (h : UpperRegular v N Z) : K811PhysicalFirstCompactAliases.compact0 v N (N^2) Z * originalValue0 v N (N^2) Z = (Pn0 v N (N^2) Z)/(Pd0 v N (N^2) Z) := by
  rw [K811PhysicalFirstCompactAliases.compact0,K811PhysicalSecondLocal08Data811.originalNode2,originalValue0,Fn0_source,Fd0_source,En0_source,Ed0_source,div_mul_div_comm]
  apply (div_eq_div_iff (mul_ne_zero (Fd0_ne v N Z h) (Ed0_ne v N Z h)) (Pd0_ne v N Z h)).mpr
  simp only [Fn0,Fn0part0,Fd0,Fd0part0,En0,En0part0,Ed0,Ed0part0,Pn0,Pn0part0,Pd0,Pd0part0] <;> ring
#print axioms product0
def Fn1part0 (v N Y Z : K) : K := ((((N^(2 : ℕ)*Z)+((-1 : K)*v^(2 : ℕ)*N^(2 : ℕ)*Z))+(((-1 : K)*v^(2 : ℕ)*N^(4 : ℕ))+((-1 : K)*v^(2 : ℕ)*N^(4 : ℕ)*Z)))+(((v^(4 : ℕ)*N^(4 : ℕ))+(v^(4 : ℕ)*N^(4 : ℕ)*Z))+((v^(4 : ℕ)*N^(6 : ℕ))+((-1 : K)*v^(6 : ℕ)*N^(6 : ℕ)))))
def Fn1 (v N Y Z : K) : K := Fn1part0 v N Y Z
def Fd1part0 (v N Y Z : K) : K := (((((-1 : K)*v^(6 : ℕ)*N^(6 : ℕ))+(v^(10 : ℕ)*N^(8 : ℕ)))+((v^(10 : ℕ)*N^(8 : ℕ)*Z)+(v^(10 : ℕ)*N^(10 : ℕ))))+((((-1 : K)*v^(14 : ℕ)*N^(10 : ℕ)*Z)+((-1 : K)*v^(14 : ℕ)*N^(12 : ℕ)))+(((-1 : K)*v^(14 : ℕ)*N^(12 : ℕ)*Z)+(v^(18 : ℕ)*N^(14 : ℕ)*Z))))
def Fd1 (v N Y Z : K) : K := Fd1part0 v N Y Z
def En1part0 (v N Y Z : K) : K := ((((1 : K))+((-1 : K)*v^(2 : ℕ)*N^(2 : ℕ)*Z))+(((-1 : K)*v^(6 : ℕ)*N^(4 : ℕ))+(v^(8 : ℕ)*N^(6 : ℕ)*Z)))
def En1 (v N Y Z : K) : K := En1part0 v N Y Z
def Ed1part0 (v N Y Z : K) : K := ((((-1 : K)*v^(2 : ℕ)*Z)+((v^(4 : ℕ)*Z)+(v^(4 : ℕ)*N^(2 : ℕ))))+(((-1 : K)*v^(6 : ℕ)*N^(2 : ℕ))+(((-1 : K)*v^(6 : ℕ)*N^(2 : ℕ)*Z)+(v^(8 : ℕ)*N^(4 : ℕ)))))
def Ed1 (v N Y Z : K) : K := Ed1part0 v N Y Z
def Pn1part0 (v N Y Z : K) : K := ((((((-1 : K)*N^(2 : ℕ))+(v^(2 : ℕ)*N^(2 : ℕ)))+((v^(2 : ℕ)*N^(4 : ℕ))+(v^(2 : ℕ)*N^(4 : ℕ)*Z)))+((((-1 : K)*v^(4 : ℕ)*N^(4 : ℕ))+((-1 : K)*v^(4 : ℕ)*N^(4 : ℕ)*Z))+(((-1 : K)*v^(4 : ℕ)*N^(6 : ℕ)*Z)+(v^(6 : ℕ)*N^(6 : ℕ)))))+((((v^(6 : ℕ)*N^(6 : ℕ)*Z)+((-1 : K)*v^(8 : ℕ)*N^(6 : ℕ)))+(((-1 : K)*v^(8 : ℕ)*N^(8 : ℕ))+((-1 : K)*v^(8 : ℕ)*N^(8 : ℕ)*Z)))+(((v^(10 : ℕ)*N^(8 : ℕ))+(v^(10 : ℕ)*N^(8 : ℕ)*Z))+((v^(10 : ℕ)*N^(10 : ℕ)*Z)+((-1 : K)*v^(12 : ℕ)*N^(10 : ℕ)*Z)))))
def Pn1 (v N Y Z : K) : K := Pn1part0 v N Y Z
def Pd1part0 (v N Y Z : K) : K := ((((((-1 : K)*v^(8 : ℕ)*N^(6 : ℕ))+(v^(10 : ℕ)*N^(6 : ℕ)))+((v^(12 : ℕ)*N^(8 : ℕ)*Z)+(v^(12 : ℕ)*N^(10 : ℕ))))+((((-1 : K)*v^(14 : ℕ)*N^(8 : ℕ))+((-1 : K)*v^(14 : ℕ)*N^(8 : ℕ)*Z))+(((-1 : K)*v^(14 : ℕ)*N^(10 : ℕ))+(v^(16 : ℕ)*N^(10 : ℕ)))))+(((((-1 : K)*v^(16 : ℕ)*N^(12 : ℕ)*Z)+(v^(18 : ℕ)*N^(10 : ℕ)*Z))+((v^(18 : ℕ)*N^(12 : ℕ))+(v^(18 : ℕ)*N^(12 : ℕ)*Z)))+((((-1 : K)*v^(20 : ℕ)*N^(12 : ℕ)*Z)+((-1 : K)*v^(20 : ℕ)*N^(14 : ℕ)))+(((-1 : K)*v^(22 : ℕ)*N^(14 : ℕ)*Z)+(v^(24 : ℕ)*N^(16 : ℕ)*Z)))))
def Pd1 (v N Y Z : K) : K := Pd1part0 v N Y Z
theorem Fd1_ne (v N Z : K) (h : UpperRegular v N Z) : (Fd1 v N (N^2) Z) ≠ 0 := by
  have he : (Fd1 v N (N^2) Z) = (1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor0)^6*(Recon.PolynomialCircuit.eval ![v,N,Z] factor1)^6*(Recon.PolynomialCircuit.eval ![v,N,Z] factor2)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor3)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor4)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor11)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor12)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor15)^1 := by simp only [Fd1,Fd1part0,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor0,factor1,factor2,factor3,factor4,factor11,factor12,factor15] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 6 h.f0)) (pow_ne_zero 6 h.f1)) (pow_ne_zero 1 h.f2)) (pow_ne_zero 1 h.f3)) (pow_ne_zero 1 h.f4)) (pow_ne_zero 1 h.f11)) (pow_ne_zero 1 h.f12)) (pow_ne_zero 1 h.f15))
theorem Ed1_ne (v N Z : K) (h : UpperRegular v N Z) : (Ed1 v N (N^2) Z) ≠ 0 := by
  have he : (Ed1 v N (N^2) Z) = (1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor1)^2*(Recon.PolynomialCircuit.eval ![v,N,Z] factor8)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor16)^1 := by simp only [Ed1,Ed1part0,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor1,factor8,factor16] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 2 h.f1)) (pow_ne_zero 1 h.f8)) (pow_ne_zero 1 h.f16))
theorem Pd1_ne (v N Z : K) (h : UpperRegular v N Z) : (Pd1 v N (N^2) Z) ≠ 0 := by
  have he : (Pd1 v N (N^2) Z) = (1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor0)^6*(Recon.PolynomialCircuit.eval ![v,N,Z] factor1)^8*(Recon.PolynomialCircuit.eval ![v,N,Z] factor2)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor3)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor4)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor8)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor11)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor12)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor15)^1 := by simp only [Pd1,Pd1part0,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor0,factor1,factor2,factor3,factor4,factor8,factor11,factor12,factor15] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 6 h.f0)) (pow_ne_zero 8 h.f1)) (pow_ne_zero 1 h.f2)) (pow_ne_zero 1 h.f3)) (pow_ne_zero 1 h.f4)) (pow_ne_zero 1 h.f8)) (pow_ne_zero 1 h.f11)) (pow_ne_zero 1 h.f12)) (pow_ne_zero 1 h.f15))
theorem Fn1_source (v N Z : K) : K811PhysicalSecondLocal08Data811.p2 v N (N^2) Z = (Fn1 v N (N^2) Z) := by
  simp only [K811PhysicalSecondLocal08Data811.p2,Fn1,Fn1part0] <;> ring
theorem Fd1_source (v N Z : K) : K811PhysicalSecondLocal08Data811.p3 v N (N^2) Z = (Fd1 v N (N^2) Z) := by
  simp only [K811PhysicalSecondLocal08Data811.p3,Fd1,Fd1part0] <;> ring
theorem En1_source (v N Z : K) : Recon.PolynomialCircuit.eval ![v,N,N^2,Z] originalNumerator5 = (En1 v N (N^2) Z) := by
  simp only [originalNumerator5,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,En1,En1part0] <;> ring
theorem Ed1_source (v N Z : K) : Recon.PolynomialCircuit.eval ![v,N,N^2,Z] originalDenominator5 = (Ed1 v N (N^2) Z) := by
  simp only [originalDenominator5,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Ed1,Ed1part0] <;> ring
theorem product1 (v N Z : K) (h : UpperRegular v N Z) : K811PhysicalFirstCompactAliases.compact0 v N (N^2) Z * originalValue5 v N (N^2) Z = (Pn1 v N (N^2) Z)/(Pd1 v N (N^2) Z) := by
  rw [K811PhysicalFirstCompactAliases.compact0,K811PhysicalSecondLocal08Data811.originalNode2,originalValue5,Fn1_source,Fd1_source,En1_source,Ed1_source,div_mul_div_comm]
  apply (div_eq_div_iff (mul_ne_zero (Fd1_ne v N Z h) (Ed1_ne v N Z h)) (Pd1_ne v N Z h)).mpr
  simp only [Fn1,Fn1part0,Fd1,Fd1part0,En1,En1part0,Ed1,Ed1part0,Pn1,Pn1part0,Pd1,Pd1part0] <;> ring
#print axioms product1
def Fn2part0 (v N Y Z : K) : K := (((((N^(2 : ℕ)*Z)+((-1 : K)*v^(2 : ℕ)*N^(2 : ℕ)*Z))+(((-1 : K)*v^(2 : ℕ)*N^(4 : ℕ))+((-1 : K)*v^(2 : ℕ)*N^(4 : ℕ)*Z)))+(((v^(4 : ℕ)*N^(4 : ℕ))+(v^(4 : ℕ)*N^(4 : ℕ)*Z))+((v^(4 : ℕ)*N^(6 : ℕ))+((-1 : K)*v^(6 : ℕ)*N^(6 : ℕ)))))+(((((-1 : K)*v^(6 : ℕ)*N^(6 : ℕ)*Z)+(v^(8 : ℕ)*N^(6 : ℕ)*Z))+((v^(8 : ℕ)*N^(8 : ℕ))+(v^(8 : ℕ)*N^(8 : ℕ)*Z)))+((((-1 : K)*v^(10 : ℕ)*N^(8 : ℕ))+((-1 : K)*v^(10 : ℕ)*N^(8 : ℕ)*Z))+(((-1 : K)*v^(10 : ℕ)*N^(10 : ℕ))+(v^(12 : ℕ)*N^(10 : ℕ))))))
def Fn2 (v N Y Z : K) : K := Fn2part0 v N Y Z
def Fd2part0 (v N Y Z : K) : K := (((((-1 : K)*v^(10 : ℕ)*N^(8 : ℕ))+(v^(14 : ℕ)*N^(10 : ℕ)))+((v^(14 : ℕ)*N^(10 : ℕ)*Z)+(v^(14 : ℕ)*N^(12 : ℕ))))+((((-1 : K)*v^(18 : ℕ)*N^(12 : ℕ)*Z)+((-1 : K)*v^(18 : ℕ)*N^(14 : ℕ)))+(((-1 : K)*v^(18 : ℕ)*N^(14 : ℕ)*Z)+(v^(22 : ℕ)*N^(16 : ℕ)*Z))))
def Fd2 (v N Y Z : K) : K := Fd2part0 v N Y Z
def En2part0 (v N Y Z : K) : K := ((1 : K))
def En2 (v N Y Z : K) : K := En2part0 v N Y Z
def Ed2part0 (v N Y Z : K) : K := ((1 : K))
def Ed2 (v N Y Z : K) : K := Ed2part0 v N Y Z
def Pn2part0 (v N Y Z : K) : K := (((((N^(2 : ℕ)*Z)+((-1 : K)*v^(2 : ℕ)*N^(2 : ℕ)*Z))+(((-1 : K)*v^(2 : ℕ)*N^(4 : ℕ))+((-1 : K)*v^(2 : ℕ)*N^(4 : ℕ)*Z)))+(((v^(4 : ℕ)*N^(4 : ℕ))+(v^(4 : ℕ)*N^(4 : ℕ)*Z))+((v^(4 : ℕ)*N^(6 : ℕ))+((-1 : K)*v^(6 : ℕ)*N^(6 : ℕ)))))+(((((-1 : K)*v^(6 : ℕ)*N^(6 : ℕ)*Z)+(v^(8 : ℕ)*N^(6 : ℕ)*Z))+((v^(8 : ℕ)*N^(8 : ℕ))+(v^(8 : ℕ)*N^(8 : ℕ)*Z)))+((((-1 : K)*v^(10 : ℕ)*N^(8 : ℕ))+((-1 : K)*v^(10 : ℕ)*N^(8 : ℕ)*Z))+(((-1 : K)*v^(10 : ℕ)*N^(10 : ℕ))+(v^(12 : ℕ)*N^(10 : ℕ))))))
def Pn2 (v N Y Z : K) : K := Pn2part0 v N Y Z
def Pd2part0 (v N Y Z : K) : K := (((((-1 : K)*v^(10 : ℕ)*N^(8 : ℕ))+(v^(14 : ℕ)*N^(10 : ℕ)))+((v^(14 : ℕ)*N^(10 : ℕ)*Z)+(v^(14 : ℕ)*N^(12 : ℕ))))+((((-1 : K)*v^(18 : ℕ)*N^(12 : ℕ)*Z)+((-1 : K)*v^(18 : ℕ)*N^(14 : ℕ)))+(((-1 : K)*v^(18 : ℕ)*N^(14 : ℕ)*Z)+(v^(22 : ℕ)*N^(16 : ℕ)*Z))))
def Pd2 (v N Y Z : K) : K := Pd2part0 v N Y Z
theorem Fd2_ne (v N Z : K) (h : UpperRegular v N Z) : (Fd2 v N (N^2) Z) ≠ 0 := by
  have he : (Fd2 v N (N^2) Z) = (1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor0)^8*(Recon.PolynomialCircuit.eval ![v,N,Z] factor1)^10*(Recon.PolynomialCircuit.eval ![v,N,Z] factor2)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor3)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor4)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor11)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor12)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor15)^1 := by simp only [Fd2,Fd2part0,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor0,factor1,factor2,factor3,factor4,factor11,factor12,factor15] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 8 h.f0)) (pow_ne_zero 10 h.f1)) (pow_ne_zero 1 h.f2)) (pow_ne_zero 1 h.f3)) (pow_ne_zero 1 h.f4)) (pow_ne_zero 1 h.f11)) (pow_ne_zero 1 h.f12)) (pow_ne_zero 1 h.f15))
theorem Ed2_ne (v N Z : K) (h : UpperRegular v N Z) : (Ed2 v N (N^2) Z) ≠ 0 := by
  have he : (Ed2 v N (N^2) Z) = (1 : K) := by simp only [Ed2,Ed2part0,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons] <;> ring
  rw [he]
  exact (by norm_num : (1 : K) ≠ 0)
theorem Pd2_ne (v N Z : K) (h : UpperRegular v N Z) : (Pd2 v N (N^2) Z) ≠ 0 := by
  have he : (Pd2 v N (N^2) Z) = (1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor0)^8*(Recon.PolynomialCircuit.eval ![v,N,Z] factor1)^10*(Recon.PolynomialCircuit.eval ![v,N,Z] factor2)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor3)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor4)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor11)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor12)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor15)^1 := by simp only [Pd2,Pd2part0,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor0,factor1,factor2,factor3,factor4,factor11,factor12,factor15] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 8 h.f0)) (pow_ne_zero 10 h.f1)) (pow_ne_zero 1 h.f2)) (pow_ne_zero 1 h.f3)) (pow_ne_zero 1 h.f4)) (pow_ne_zero 1 h.f11)) (pow_ne_zero 1 h.f12)) (pow_ne_zero 1 h.f15))
theorem Fn2_source (v N Z : K) : K811PhysicalSecondLocal12Data811.p2 v N (N^2) Z = (Fn2 v N (N^2) Z) := by
  simp only [K811PhysicalSecondLocal12Data811.p2,Fn2,Fn2part0] <;> ring
theorem Fd2_source (v N Z : K) : K811PhysicalSecondLocal12Data811.p3 v N (N^2) Z = (Fd2 v N (N^2) Z) := by
  simp only [K811PhysicalSecondLocal12Data811.p3,Fd2,Fd2part0] <;> ring
theorem En2_source (v N Z : K) : Recon.PolynomialCircuit.eval ![v,N,N^2,Z] originalNumerator10 = (En2 v N (N^2) Z) := by
  simp only [originalNumerator10,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,En2,En2part0] <;> ring
theorem Ed2_source (v N Z : K) : Recon.PolynomialCircuit.eval ![v,N,N^2,Z] originalDenominator10 = (Ed2 v N (N^2) Z) := by
  simp only [originalDenominator10,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Ed2,Ed2part0] <;> ring
theorem product2 (v N Z : K) (h : UpperRegular v N Z) : K811PhysicalFirstCompactAliases.compact1 v N (N^2) Z * originalValue10 v N (N^2) Z = (Pn2 v N (N^2) Z)/(Pd2 v N (N^2) Z) := by
  rw [K811PhysicalFirstCompactAliases.compact1,K811PhysicalSecondLocal12Data811.originalNode2,originalValue10,Fn2_source,Fd2_source,En2_source,Ed2_source,div_mul_div_comm]
  apply (div_eq_div_iff (mul_ne_zero (Fd2_ne v N Z h) (Ed2_ne v N Z h)) (Pd2_ne v N Z h)).mpr
  simp only [Fn2,Fn2part0,Fd2,Fd2part0,En2,En2part0,Ed2,Ed2part0,Pn2,Pn2part0,Pd2,Pd2part0] <;> ring
#print axioms product2
def Fn3part0 (v N Y Z : K) : K := (((((N^(2 : ℕ)*Z)+((-1 : K)*v^(2 : ℕ)*N^(2 : ℕ)*Z))+(((-1 : K)*v^(2 : ℕ)*N^(4 : ℕ))+((-1 : K)*v^(2 : ℕ)*N^(4 : ℕ)*Z)))+(((v^(4 : ℕ)*N^(4 : ℕ))+(v^(4 : ℕ)*N^(4 : ℕ)*Z))+((v^(4 : ℕ)*N^(6 : ℕ))+((-1 : K)*v^(6 : ℕ)*N^(6 : ℕ)))))+(((((-1 : K)*v^(6 : ℕ)*N^(6 : ℕ)*Z)+(v^(8 : ℕ)*N^(6 : ℕ)*Z))+((v^(8 : ℕ)*N^(8 : ℕ))+(v^(8 : ℕ)*N^(8 : ℕ)*Z)))+((((-1 : K)*v^(10 : ℕ)*N^(8 : ℕ))+((-1 : K)*v^(10 : ℕ)*N^(8 : ℕ)*Z))+(((-1 : K)*v^(10 : ℕ)*N^(10 : ℕ))+(v^(12 : ℕ)*N^(10 : ℕ))))))
def Fn3 (v N Y Z : K) : K := Fn3part0 v N Y Z
def Fd3part0 (v N Y Z : K) : K := (((((-1 : K)*v^(10 : ℕ)*N^(8 : ℕ))+(v^(14 : ℕ)*N^(10 : ℕ)))+((v^(14 : ℕ)*N^(10 : ℕ)*Z)+(v^(14 : ℕ)*N^(12 : ℕ))))+((((-1 : K)*v^(18 : ℕ)*N^(12 : ℕ)*Z)+((-1 : K)*v^(18 : ℕ)*N^(14 : ℕ)))+(((-1 : K)*v^(18 : ℕ)*N^(14 : ℕ)*Z)+(v^(22 : ℕ)*N^(16 : ℕ)*Z))))
def Fd3 (v N Y Z : K) : K := Fd3part0 v N Y Z
def En3part0 (v N Y Z : K) : K := (((v^(2 : ℕ)*N^(2 : ℕ))+((-1 : K)*v^(4 : ℕ)*N^(4 : ℕ)*Z))+(((-1 : K)*v^(8 : ℕ)*N^(6 : ℕ))+(v^(10 : ℕ)*N^(8 : ℕ)*Z)))
def En3 (v N Y Z : K) : K := En3part0 v N Y Z
def Ed3part0 (v N Y Z : K) : K := (((Z)+((-1 : K)*v^(2 : ℕ)*Z))+(((-1 : K)*v^(2 : ℕ)*N^(2 : ℕ))+(v^(4 : ℕ)*N^(2 : ℕ))))
def Ed3 (v N Y Z : K) : K := Ed3part0 v N Y Z
def Pn3part0 (v N Y Z : K) : K := ((((((-1 : K)*N^(2 : ℕ))+(v^(2 : ℕ)*N^(2 : ℕ)))+((v^(2 : ℕ)*N^(4 : ℕ))+(v^(2 : ℕ)*N^(4 : ℕ)*Z)))+((((-1 : K)*v^(4 : ℕ)*N^(4 : ℕ))+((-1 : K)*v^(4 : ℕ)*N^(4 : ℕ)*Z))+(((-1 : K)*v^(4 : ℕ)*N^(6 : ℕ)*Z)+((2 : K)*v^(6 : ℕ)*N^(6 : ℕ)))))+((((v^(6 : ℕ)*N^(6 : ℕ)*Z)+((-2 : K)*v^(8 : ℕ)*N^(6 : ℕ)))+(((-2 : K)*v^(8 : ℕ)*N^(8 : ℕ))+((-2 : K)*v^(8 : ℕ)*N^(8 : ℕ)*Z)))+((((2 : K)*v^(10 : ℕ)*N^(8 : ℕ))+((2 : K)*v^(10 : ℕ)*N^(8 : ℕ)*Z))+(((2 : K)*v^(10 : ℕ)*N^(10 : ℕ)*Z)+((-1 : K)*v^(12 : ℕ)*N^(10 : ℕ))))))
def Pn3part1 (v N Y Z : K) : K := (((((-2 : K)*v^(12 : ℕ)*N^(10 : ℕ)*Z)+(v^(14 : ℕ)*N^(10 : ℕ)))+((v^(14 : ℕ)*N^(12 : ℕ))+(v^(14 : ℕ)*N^(12 : ℕ)*Z)))+((((-1 : K)*v^(16 : ℕ)*N^(12 : ℕ))+((-1 : K)*v^(16 : ℕ)*N^(12 : ℕ)*Z))+(((-1 : K)*v^(16 : ℕ)*N^(14 : ℕ)*Z)+(v^(18 : ℕ)*N^(14 : ℕ)*Z))))
def Pn3 (v N Y Z : K) : K := (Pn3part0 v N Y Z+Pn3part1 v N Y Z)
def Pd3part0 (v N Y Z : K) : K := (((((v^(8 : ℕ)*N^(6 : ℕ))+((-1 : K)*v^(10 : ℕ)*N^(6 : ℕ)))+(((-1 : K)*v^(12 : ℕ)*N^(8 : ℕ))+((-1 : K)*v^(12 : ℕ)*N^(8 : ℕ)*Z)))+((((-1 : K)*v^(12 : ℕ)*N^(10 : ℕ))+(v^(14 : ℕ)*N^(8 : ℕ)))+((v^(14 : ℕ)*N^(8 : ℕ)*Z)+(v^(14 : ℕ)*N^(10 : ℕ)))))+((((v^(16 : ℕ)*N^(10 : ℕ)*Z)+(v^(16 : ℕ)*N^(12 : ℕ)))+((v^(16 : ℕ)*N^(12 : ℕ)*Z)+((-1 : K)*v^(18 : ℕ)*N^(10 : ℕ)*Z)))+((((-1 : K)*v^(18 : ℕ)*N^(12 : ℕ))+((-1 : K)*v^(18 : ℕ)*N^(12 : ℕ)*Z))+(((-1 : K)*v^(20 : ℕ)*N^(14 : ℕ)*Z)+(v^(22 : ℕ)*N^(14 : ℕ)*Z)))))
def Pd3 (v N Y Z : K) : K := Pd3part0 v N Y Z
theorem Fd3_ne (v N Z : K) (h : UpperRegular v N Z) : (Fd3 v N (N^2) Z) ≠ 0 := by
  have he : (Fd3 v N (N^2) Z) = (1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor0)^8*(Recon.PolynomialCircuit.eval ![v,N,Z] factor1)^10*(Recon.PolynomialCircuit.eval ![v,N,Z] factor2)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor3)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor4)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor11)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor12)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor15)^1 := by simp only [Fd3,Fd3part0,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor0,factor1,factor2,factor3,factor4,factor11,factor12,factor15] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 8 h.f0)) (pow_ne_zero 10 h.f1)) (pow_ne_zero 1 h.f2)) (pow_ne_zero 1 h.f3)) (pow_ne_zero 1 h.f4)) (pow_ne_zero 1 h.f11)) (pow_ne_zero 1 h.f12)) (pow_ne_zero 1 h.f15))
theorem Ed3_ne (v N Z : K) (h : UpperRegular v N Z) : (Ed3 v N (N^2) Z) ≠ 0 := by
  have he : (Ed3 v N (N^2) Z) = (1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor13)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor14)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor16)^1 := by simp only [Ed3,Ed3part0,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor13,factor14,factor16] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 1 h.f13)) (pow_ne_zero 1 h.f14)) (pow_ne_zero 1 h.f16))
theorem Pd3_ne (v N Z : K) (h : UpperRegular v N Z) : (Pd3 v N (N^2) Z) ≠ 0 := by
  have he : (Pd3 v N (N^2) Z) = (1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor0)^6*(Recon.PolynomialCircuit.eval ![v,N,Z] factor1)^8*(Recon.PolynomialCircuit.eval ![v,N,Z] factor2)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor3)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor4)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor11)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor12)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor13)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor14)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor15)^1 := by simp only [Pd3,Pd3part0,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor0,factor1,factor2,factor3,factor4,factor11,factor12,factor13,factor14,factor15] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 6 h.f0)) (pow_ne_zero 8 h.f1)) (pow_ne_zero 1 h.f2)) (pow_ne_zero 1 h.f3)) (pow_ne_zero 1 h.f4)) (pow_ne_zero 1 h.f11)) (pow_ne_zero 1 h.f12)) (pow_ne_zero 1 h.f13)) (pow_ne_zero 1 h.f14)) (pow_ne_zero 1 h.f15))
theorem Fn3_source (v N Z : K) : K811PhysicalSecondLocal12Data811.p2 v N (N^2) Z = (Fn3 v N (N^2) Z) := by
  simp only [K811PhysicalSecondLocal12Data811.p2,Fn3,Fn3part0] <;> ring
theorem Fd3_source (v N Z : K) : K811PhysicalSecondLocal12Data811.p3 v N (N^2) Z = (Fd3 v N (N^2) Z) := by
  simp only [K811PhysicalSecondLocal12Data811.p3,Fd3,Fd3part0] <;> ring
theorem En3_source (v N Z : K) : Recon.PolynomialCircuit.eval ![v,N,N^2,Z] originalNumerator11 = (En3 v N (N^2) Z) := by
  simp only [originalNumerator11,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,En3,En3part0] <;> ring
theorem Ed3_source (v N Z : K) : Recon.PolynomialCircuit.eval ![v,N,N^2,Z] originalDenominator11 = (Ed3 v N (N^2) Z) := by
  simp only [originalDenominator11,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Ed3,Ed3part0] <;> ring
theorem product3 (v N Z : K) (h : UpperRegular v N Z) : K811PhysicalFirstCompactAliases.compact1 v N (N^2) Z * originalValue11 v N (N^2) Z = (Pn3 v N (N^2) Z)/(Pd3 v N (N^2) Z) := by
  rw [K811PhysicalFirstCompactAliases.compact1,K811PhysicalSecondLocal12Data811.originalNode2,originalValue11,Fn3_source,Fd3_source,En3_source,Ed3_source,div_mul_div_comm]
  apply (div_eq_div_iff (mul_ne_zero (Fd3_ne v N Z h) (Ed3_ne v N Z h)) (Pd3_ne v N Z h)).mpr
  simp only [Fn3,Fn3part0,Fd3,Fd3part0,En3,En3part0,Ed3,Ed3part0,Pn3,Pn3part0,Pn3part1,Pd3,Pd3part0] <;> ring
#print axioms product3
def Fn4part0 (v N Y Z : K) : K := (((((N^(2 : ℕ)*Z)+((-1 : K)*v^(2 : ℕ)*N^(2 : ℕ)*Z))+(((-1 : K)*v^(2 : ℕ)*N^(4 : ℕ))+((-1 : K)*v^(2 : ℕ)*N^(4 : ℕ)*Z)))+(((v^(4 : ℕ)*N^(4 : ℕ))+(v^(4 : ℕ)*N^(4 : ℕ)*Z))+((v^(4 : ℕ)*N^(6 : ℕ))+((-1 : K)*v^(6 : ℕ)*N^(6 : ℕ)))))+(((((-1 : K)*v^(6 : ℕ)*N^(6 : ℕ)*Z)+(v^(8 : ℕ)*N^(6 : ℕ)*Z))+((v^(8 : ℕ)*N^(8 : ℕ))+(v^(8 : ℕ)*N^(8 : ℕ)*Z)))+((((-1 : K)*v^(10 : ℕ)*N^(8 : ℕ))+((-1 : K)*v^(10 : ℕ)*N^(8 : ℕ)*Z))+(((-1 : K)*v^(10 : ℕ)*N^(10 : ℕ))+(v^(12 : ℕ)*N^(10 : ℕ))))))
def Fn4 (v N Y Z : K) : K := Fn4part0 v N Y Z
def Fd4part0 (v N Y Z : K) : K := (((((-1 : K)*v^(10 : ℕ)*N^(8 : ℕ))+(v^(14 : ℕ)*N^(10 : ℕ)))+((v^(14 : ℕ)*N^(10 : ℕ)*Z)+(v^(14 : ℕ)*N^(12 : ℕ))))+((((-1 : K)*v^(18 : ℕ)*N^(12 : ℕ)*Z)+((-1 : K)*v^(18 : ℕ)*N^(14 : ℕ)))+(((-1 : K)*v^(18 : ℕ)*N^(14 : ℕ)*Z)+(v^(22 : ℕ)*N^(16 : ℕ)*Z))))
def Fd4 (v N Y Z : K) : K := Fd4part0 v N Y Z
def En4part0 (v N Y Z : K) : K := (((1 : K))+((-1 : K)*v^(2 : ℕ)*N^(2 : ℕ)))
def En4 (v N Y Z : K) : K := En4part0 v N Y Z
def Ed4part0 (v N Y Z : K) : K := (((-1 : K)*N^(2 : ℕ))+((v^(2 : ℕ)*N^(2 : ℕ))+((-1 : K)*v^(4 : ℕ)*N^(4 : ℕ))))
def Ed4 (v N Y Z : K) : K := Ed4part0 v N Y Z
def Pn4part0 (v N Y Z : K) : K := (((((N^(2 : ℕ)*Z)+((-1 : K)*v^(2 : ℕ)*N^(2 : ℕ)*Z))+(((-1 : K)*v^(2 : ℕ)*N^(4 : ℕ))+((-2 : K)*v^(2 : ℕ)*N^(4 : ℕ)*Z)))+(((v^(4 : ℕ)*N^(4 : ℕ))+((2 : K)*v^(4 : ℕ)*N^(4 : ℕ)*Z))+(((2 : K)*v^(4 : ℕ)*N^(6 : ℕ))+(v^(4 : ℕ)*N^(6 : ℕ)*Z))))+(((((-2 : K)*v^(6 : ℕ)*N^(6 : ℕ))+((-2 : K)*v^(6 : ℕ)*N^(6 : ℕ)*Z))+(((-1 : K)*v^(6 : ℕ)*N^(8 : ℕ))+(v^(8 : ℕ)*N^(6 : ℕ)*Z)))+((((2 : K)*v^(8 : ℕ)*N^(8 : ℕ))+((2 : K)*v^(8 : ℕ)*N^(8 : ℕ)*Z))+(((-1 : K)*v^(10 : ℕ)*N^(8 : ℕ))+((-2 : K)*v^(10 : ℕ)*N^(8 : ℕ)*Z)))))
def Pn4part1 (v N Y Z : K) : K := ((((-2 : K)*v^(10 : ℕ)*N^(10 : ℕ))+(((-1 : K)*v^(10 : ℕ)*N^(10 : ℕ)*Z)+((2 : K)*v^(12 : ℕ)*N^(10 : ℕ))))+((v^(12 : ℕ)*N^(10 : ℕ)*Z)+((v^(12 : ℕ)*N^(12 : ℕ))+((-1 : K)*v^(14 : ℕ)*N^(12 : ℕ)))))
def Pn4 (v N Y Z : K) : K := (Pn4part0 v N Y Z+Pn4part1 v N Y Z)
def Pd4part0 (v N Y Z : K) : K := (((((v^(10 : ℕ)*N^(10 : ℕ))+((-1 : K)*v^(12 : ℕ)*N^(10 : ℕ)))+(((-1 : K)*v^(14 : ℕ)*N^(12 : ℕ)*Z)+((-1 : K)*v^(14 : ℕ)*N^(14 : ℕ))))+(((v^(16 : ℕ)*N^(12 : ℕ))+(v^(16 : ℕ)*N^(12 : ℕ)*Z))+((v^(16 : ℕ)*N^(14 : ℕ))+((-1 : K)*v^(18 : ℕ)*N^(14 : ℕ)))))+((((v^(18 : ℕ)*N^(16 : ℕ)*Z)+((-1 : K)*v^(20 : ℕ)*N^(14 : ℕ)*Z))+(((-1 : K)*v^(20 : ℕ)*N^(16 : ℕ))+((-1 : K)*v^(20 : ℕ)*N^(16 : ℕ)*Z)))+(((v^(22 : ℕ)*N^(16 : ℕ)*Z)+(v^(22 : ℕ)*N^(18 : ℕ)))+((v^(24 : ℕ)*N^(18 : ℕ)*Z)+((-1 : K)*v^(26 : ℕ)*N^(20 : ℕ)*Z)))))
def Pd4 (v N Y Z : K) : K := Pd4part0 v N Y Z
theorem Fd4_ne (v N Z : K) (h : UpperRegular v N Z) : (Fd4 v N (N^2) Z) ≠ 0 := by
  have he : (Fd4 v N (N^2) Z) = (1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor0)^8*(Recon.PolynomialCircuit.eval ![v,N,Z] factor1)^10*(Recon.PolynomialCircuit.eval ![v,N,Z] factor2)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor3)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor4)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor11)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor12)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor15)^1 := by simp only [Fd4,Fd4part0,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor0,factor1,factor2,factor3,factor4,factor11,factor12,factor15] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 8 h.f0)) (pow_ne_zero 10 h.f1)) (pow_ne_zero 1 h.f2)) (pow_ne_zero 1 h.f3)) (pow_ne_zero 1 h.f4)) (pow_ne_zero 1 h.f11)) (pow_ne_zero 1 h.f12)) (pow_ne_zero 1 h.f15))
theorem Ed4_ne (v N Z : K) (h : UpperRegular v N Z) : (Ed4 v N (N^2) Z) ≠ 0 := by
  have he : (Ed4 v N (N^2) Z) = (-1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor0)^2*(Recon.PolynomialCircuit.eval ![v,N,Z] factor8)^1 := by simp only [Ed4,Ed4part0,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor0,factor8] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) ≠ 0) (pow_ne_zero 2 h.f0)) (pow_ne_zero 1 h.f8))
theorem Pd4_ne (v N Z : K) (h : UpperRegular v N Z) : (Pd4 v N (N^2) Z) ≠ 0 := by
  have he : (Pd4 v N (N^2) Z) = (-1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor0)^10*(Recon.PolynomialCircuit.eval ![v,N,Z] factor1)^10*(Recon.PolynomialCircuit.eval ![v,N,Z] factor2)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor3)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor4)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor8)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor11)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor12)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor15)^1 := by simp only [Pd4,Pd4part0,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor0,factor1,factor2,factor3,factor4,factor8,factor11,factor12,factor15] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) ≠ 0) (pow_ne_zero 10 h.f0)) (pow_ne_zero 10 h.f1)) (pow_ne_zero 1 h.f2)) (pow_ne_zero 1 h.f3)) (pow_ne_zero 1 h.f4)) (pow_ne_zero 1 h.f8)) (pow_ne_zero 1 h.f11)) (pow_ne_zero 1 h.f12)) (pow_ne_zero 1 h.f15))
theorem Fn4_source (v N Z : K) : K811PhysicalSecondLocal12Data811.p2 v N (N^2) Z = (Fn4 v N (N^2) Z) := by
  simp only [K811PhysicalSecondLocal12Data811.p2,Fn4,Fn4part0] <;> ring
theorem Fd4_source (v N Z : K) : K811PhysicalSecondLocal12Data811.p3 v N (N^2) Z = (Fd4 v N (N^2) Z) := by
  simp only [K811PhysicalSecondLocal12Data811.p3,Fd4,Fd4part0] <;> ring
theorem En4_source (v N Z : K) : Recon.PolynomialCircuit.eval ![v,N,N^2,Z] originalNumerator12 = (En4 v N (N^2) Z) := by
  simp only [originalNumerator12,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,En4,En4part0] <;> ring
theorem Ed4_source (v N Z : K) : Recon.PolynomialCircuit.eval ![v,N,N^2,Z] originalDenominator12 = (Ed4 v N (N^2) Z) := by
  simp only [originalDenominator12,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Ed4,Ed4part0] <;> ring
theorem product4 (v N Z : K) (h : UpperRegular v N Z) : K811PhysicalFirstCompactAliases.compact1 v N (N^2) Z * originalValue12 v N (N^2) Z = (Pn4 v N (N^2) Z)/(Pd4 v N (N^2) Z) := by
  rw [K811PhysicalFirstCompactAliases.compact1,K811PhysicalSecondLocal12Data811.originalNode2,originalValue12,Fn4_source,Fd4_source,En4_source,Ed4_source,div_mul_div_comm]
  apply (div_eq_div_iff (mul_ne_zero (Fd4_ne v N Z h) (Ed4_ne v N Z h)) (Pd4_ne v N Z h)).mpr
  simp only [Fn4,Fn4part0,Fd4,Fd4part0,En4,En4part0,Ed4,Ed4part0,Pn4,Pn4part0,Pn4part1,Pd4,Pd4part0] <;> ring
#print axioms product4
def Fn5part0 (v N Y Z : K) : K := (((((N^(2 : ℕ)*Z)+((-1 : K)*v^(2 : ℕ)*N^(2 : ℕ)*Z))+(((-1 : K)*v^(2 : ℕ)*N^(4 : ℕ))+((-1 : K)*v^(2 : ℕ)*N^(4 : ℕ)*Z)))+(((v^(4 : ℕ)*N^(4 : ℕ))+(v^(4 : ℕ)*N^(4 : ℕ)*Z))+((v^(4 : ℕ)*N^(6 : ℕ))+((-1 : K)*v^(6 : ℕ)*N^(6 : ℕ)))))+(((((-1 : K)*v^(6 : ℕ)*N^(6 : ℕ)*Z)+(v^(8 : ℕ)*N^(6 : ℕ)*Z))+((v^(8 : ℕ)*N^(8 : ℕ))+(v^(8 : ℕ)*N^(8 : ℕ)*Z)))+((((-1 : K)*v^(10 : ℕ)*N^(8 : ℕ))+((-1 : K)*v^(10 : ℕ)*N^(8 : ℕ)*Z))+(((-1 : K)*v^(10 : ℕ)*N^(10 : ℕ))+(v^(12 : ℕ)*N^(10 : ℕ))))))
def Fn5 (v N Y Z : K) : K := Fn5part0 v N Y Z
def Fd5part0 (v N Y Z : K) : K := (((((-1 : K)*v^(10 : ℕ)*N^(8 : ℕ))+(v^(14 : ℕ)*N^(10 : ℕ)))+((v^(14 : ℕ)*N^(10 : ℕ)*Z)+(v^(14 : ℕ)*N^(12 : ℕ))))+((((-1 : K)*v^(18 : ℕ)*N^(12 : ℕ)*Z)+((-1 : K)*v^(18 : ℕ)*N^(14 : ℕ)))+(((-1 : K)*v^(18 : ℕ)*N^(14 : ℕ)*Z)+(v^(22 : ℕ)*N^(16 : ℕ)*Z))))
def Fd5 (v N Y Z : K) : K := Fd5part0 v N Y Z
def En5part0 (v N Y Z : K) : K := ((((v^(2 : ℕ))+((-1 : K)*v^(4 : ℕ)*N^(2 : ℕ)))+(((-1 : K)*v^(4 : ℕ)*N^(2 : ℕ)*Z)+(v^(6 : ℕ)*N^(4 : ℕ)*Z)))+((((-1 : K)*v^(8 : ℕ)*N^(4 : ℕ))+(v^(10 : ℕ)*N^(6 : ℕ)))+((v^(10 : ℕ)*N^(6 : ℕ)*Z)+((-1 : K)*v^(12 : ℕ)*N^(8 : ℕ)*Z))))
def En5 (v N Y Z : K) : K := En5part0 v N Y Z
def Ed5part0 (v N Y Z : K) : K := (((((-1 : K)*Z)+((2 : K)*v^(2 : ℕ)*Z))+((v^(2 : ℕ)*N^(2 : ℕ))+(((-1 : K)*v^(4 : ℕ)*Z)+((-2 : K)*v^(4 : ℕ)*N^(2 : ℕ)))))+((((-1 : K)*v^(4 : ℕ)*N^(2 : ℕ)*Z)+(v^(6 : ℕ)*N^(2 : ℕ)))+((v^(6 : ℕ)*N^(2 : ℕ)*Z)+((v^(6 : ℕ)*N^(4 : ℕ))+((-1 : K)*v^(8 : ℕ)*N^(4 : ℕ))))))
def Ed5 (v N Y Z : K) : K := Ed5part0 v N Y Z
def Pn5part0 (v N Y Z : K) : K := ((((((-1 : K)*N^(2 : ℕ))+(v^(2 : ℕ)*N^(2 : ℕ)))+(((2 : K)*v^(2 : ℕ)*N^(4 : ℕ))+(v^(2 : ℕ)*N^(4 : ℕ)*Z)))+((((-2 : K)*v^(4 : ℕ)*N^(4 : ℕ))+((-1 : K)*v^(4 : ℕ)*N^(4 : ℕ)*Z))+(((-1 : K)*v^(4 : ℕ)*N^(6 : ℕ))+((-2 : K)*v^(4 : ℕ)*N^(6 : ℕ)*Z))))+(((((3 : K)*v^(6 : ℕ)*N^(6 : ℕ))+((2 : K)*v^(6 : ℕ)*N^(6 : ℕ)*Z))+((v^(6 : ℕ)*N^(8 : ℕ)*Z)+((-2 : K)*v^(8 : ℕ)*N^(6 : ℕ))))+((((-4 : K)*v^(8 : ℕ)*N^(8 : ℕ))+((-3 : K)*v^(8 : ℕ)*N^(8 : ℕ)*Z))+(((4 : K)*v^(10 : ℕ)*N^(8 : ℕ))+((2 : K)*v^(10 : ℕ)*N^(8 : ℕ)*Z)))))
def Pn5part1 (v N Y Z : K) : K := ((((((2 : K)*v^(10 : ℕ)*N^(10 : ℕ))+((4 : K)*v^(10 : ℕ)*N^(10 : ℕ)*Z))+(((-3 : K)*v^(12 : ℕ)*N^(10 : ℕ))+((-4 : K)*v^(12 : ℕ)*N^(10 : ℕ)*Z)))+((((-2 : K)*v^(12 : ℕ)*N^(12 : ℕ)*Z)+(v^(14 : ℕ)*N^(10 : ℕ)))+(((2 : K)*v^(14 : ℕ)*N^(12 : ℕ))+((3 : K)*v^(14 : ℕ)*N^(12 : ℕ)*Z))))+(((((-2 : K)*v^(16 : ℕ)*N^(12 : ℕ))+((-1 : K)*v^(16 : ℕ)*N^(12 : ℕ)*Z))+(((-1 : K)*v^(16 : ℕ)*N^(14 : ℕ))+((-2 : K)*v^(16 : ℕ)*N^(14 : ℕ)*Z)))+(((v^(18 : ℕ)*N^(14 : ℕ))+((2 : K)*v^(18 : ℕ)*N^(14 : ℕ)*Z))+((v^(18 : ℕ)*N^(16 : ℕ)*Z)+((-1 : K)*v^(20 : ℕ)*N^(16 : ℕ)*Z)))))
def Pn5 (v N Y Z : K) : K := (Pn5part0 v N Y Z+Pn5part1 v N Y Z)
def Pd5part0 (v N Y Z : K) : K := ((((((-1 : K)*v^(8 : ℕ)*N^(8 : ℕ))+((2 : K)*v^(10 : ℕ)*N^(8 : ℕ)))+(((-1 : K)*v^(12 : ℕ)*N^(8 : ℕ))+(v^(12 : ℕ)*N^(10 : ℕ)*Z)))+(((v^(12 : ℕ)*N^(12 : ℕ))+((-1 : K)*v^(14 : ℕ)*N^(10 : ℕ)))+(((-2 : K)*v^(14 : ℕ)*N^(10 : ℕ)*Z)+((-2 : K)*v^(14 : ℕ)*N^(12 : ℕ)))))+((((v^(16 : ℕ)*N^(10 : ℕ))+(v^(16 : ℕ)*N^(10 : ℕ)*Z))+(((2 : K)*v^(16 : ℕ)*N^(12 : ℕ))+((-1 : K)*v^(16 : ℕ)*N^(14 : ℕ)*Z)))+((((-1 : K)*v^(18 : ℕ)*N^(12 : ℕ))+(v^(18 : ℕ)*N^(12 : ℕ)*Z))+((v^(18 : ℕ)*N^(14 : ℕ))+((2 : K)*v^(18 : ℕ)*N^(14 : ℕ)*Z)))))
def Pd5part1 (v N Y Z : K) : K := (((((-1 : K)*v^(20 : ℕ)*N^(12 : ℕ)*Z)+((-1 : K)*v^(20 : ℕ)*N^(14 : ℕ)))+(((-2 : K)*v^(20 : ℕ)*N^(14 : ℕ)*Z)+(((-1 : K)*v^(20 : ℕ)*N^(16 : ℕ))+(v^(22 : ℕ)*N^(14 : ℕ)*Z))))+(((v^(22 : ℕ)*N^(16 : ℕ))+((-1 : K)*v^(22 : ℕ)*N^(16 : ℕ)*Z))+((v^(24 : ℕ)*N^(16 : ℕ)*Z)+((v^(24 : ℕ)*N^(18 : ℕ)*Z)+((-1 : K)*v^(26 : ℕ)*N^(18 : ℕ)*Z)))))
def Pd5 (v N Y Z : K) : K := (Pd5part0 v N Y Z+Pd5part1 v N Y Z)
theorem Fd5_ne (v N Z : K) (h : UpperRegular v N Z) : (Fd5 v N (N^2) Z) ≠ 0 := by
  have he : (Fd5 v N (N^2) Z) = (1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor0)^8*(Recon.PolynomialCircuit.eval ![v,N,Z] factor1)^10*(Recon.PolynomialCircuit.eval ![v,N,Z] factor2)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor3)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor4)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor11)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor12)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor15)^1 := by simp only [Fd5,Fd5part0,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor0,factor1,factor2,factor3,factor4,factor11,factor12,factor15] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 8 h.f0)) (pow_ne_zero 10 h.f1)) (pow_ne_zero 1 h.f2)) (pow_ne_zero 1 h.f3)) (pow_ne_zero 1 h.f4)) (pow_ne_zero 1 h.f11)) (pow_ne_zero 1 h.f12)) (pow_ne_zero 1 h.f15))
theorem Ed5_ne (v N Z : K) (h : UpperRegular v N Z) : (Ed5 v N (N^2) Z) ≠ 0 := by
  have he : (Ed5 v N (N^2) Z) = (-1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor8)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor13)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor14)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor16)^1 := by simp only [Ed5,Ed5part0,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor8,factor13,factor14,factor16] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) ≠ 0) (pow_ne_zero 1 h.f8)) (pow_ne_zero 1 h.f13)) (pow_ne_zero 1 h.f14)) (pow_ne_zero 1 h.f16))
theorem Pd5_ne (v N Z : K) (h : UpperRegular v N Z) : (Pd5 v N (N^2) Z) ≠ 0 := by
  have he : (Pd5 v N (N^2) Z) = (-1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor0)^8*(Recon.PolynomialCircuit.eval ![v,N,Z] factor1)^8*(Recon.PolynomialCircuit.eval ![v,N,Z] factor2)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor3)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor4)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor8)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor11)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor12)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor13)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor14)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor15)^1 := by simp only [Pd5,Pd5part0,Pd5part1,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor0,factor1,factor2,factor3,factor4,factor8,factor11,factor12,factor13,factor14,factor15] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) ≠ 0) (pow_ne_zero 8 h.f0)) (pow_ne_zero 8 h.f1)) (pow_ne_zero 1 h.f2)) (pow_ne_zero 1 h.f3)) (pow_ne_zero 1 h.f4)) (pow_ne_zero 1 h.f8)) (pow_ne_zero 1 h.f11)) (pow_ne_zero 1 h.f12)) (pow_ne_zero 1 h.f13)) (pow_ne_zero 1 h.f14)) (pow_ne_zero 1 h.f15))
theorem Fn5_source (v N Z : K) : K811PhysicalSecondLocal12Data811.p2 v N (N^2) Z = (Fn5 v N (N^2) Z) := by
  simp only [K811PhysicalSecondLocal12Data811.p2,Fn5,Fn5part0] <;> ring
theorem Fd5_source (v N Z : K) : K811PhysicalSecondLocal12Data811.p3 v N (N^2) Z = (Fd5 v N (N^2) Z) := by
  simp only [K811PhysicalSecondLocal12Data811.p3,Fd5,Fd5part0] <;> ring
theorem En5_source (v N Z : K) : Recon.PolynomialCircuit.eval ![v,N,N^2,Z] originalNumerator20 = (En5 v N (N^2) Z) := by
  simp only [originalNumerator20,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,En5,En5part0] <;> ring
theorem Ed5_source (v N Z : K) : Recon.PolynomialCircuit.eval ![v,N,N^2,Z] originalDenominator20 = (Ed5 v N (N^2) Z) := by
  simp only [originalDenominator20,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Ed5,Ed5part0] <;> ring
theorem product5 (v N Z : K) (h : UpperRegular v N Z) : K811PhysicalFirstCompactAliases.compact1 v N (N^2) Z * originalValue20 v N (N^2) Z = (Pn5 v N (N^2) Z)/(Pd5 v N (N^2) Z) := by
  rw [K811PhysicalFirstCompactAliases.compact1,K811PhysicalSecondLocal12Data811.originalNode2,originalValue20,Fn5_source,Fd5_source,En5_source,Ed5_source,div_mul_div_comm]
  apply (div_eq_div_iff (mul_ne_zero (Fd5_ne v N Z h) (Ed5_ne v N Z h)) (Pd5_ne v N Z h)).mpr
  simp only [Fn5,Fn5part0,Fd5,Fd5part0,En5,En5part0,Ed5,Ed5part0,Pn5,Pn5part0,Pn5part1,Pd5,Pd5part0,Pd5part1] <;> ring
#print axioms product5
def commonDpart0 (v N Y Z : K) : K := (((((v^(10 : ℕ)*N^(10 : ℕ))+((-2 : K)*v^(12 : ℕ)*N^(10 : ℕ)))+((v^(14 : ℕ)*N^(10 : ℕ))+((-1 : K)*v^(14 : ℕ)*N^(12 : ℕ)*Z)))+((((-1 : K)*v^(14 : ℕ)*N^(14 : ℕ))+(v^(16 : ℕ)*N^(12 : ℕ)))+(((2 : K)*v^(16 : ℕ)*N^(12 : ℕ)*Z)+((2 : K)*v^(16 : ℕ)*N^(14 : ℕ)))))+(((((-1 : K)*v^(18 : ℕ)*N^(12 : ℕ))+((-1 : K)*v^(18 : ℕ)*N^(12 : ℕ)*Z))+(((-2 : K)*v^(18 : ℕ)*N^(14 : ℕ))+(v^(18 : ℕ)*N^(16 : ℕ)*Z)))+(((v^(20 : ℕ)*N^(14 : ℕ))+((-1 : K)*v^(20 : ℕ)*N^(14 : ℕ)*Z))+(((-1 : K)*v^(20 : ℕ)*N^(16 : ℕ))+((-2 : K)*v^(20 : ℕ)*N^(16 : ℕ)*Z)))))
def commonDpart1 (v N Y Z : K) : K := ((((v^(22 : ℕ)*N^(14 : ℕ)*Z)+(v^(22 : ℕ)*N^(16 : ℕ)))+(((2 : K)*v^(22 : ℕ)*N^(16 : ℕ)*Z)+((v^(22 : ℕ)*N^(18 : ℕ))+((-1 : K)*v^(24 : ℕ)*N^(16 : ℕ)*Z))))+((((-1 : K)*v^(24 : ℕ)*N^(18 : ℕ))+(v^(24 : ℕ)*N^(18 : ℕ)*Z))+(((-1 : K)*v^(26 : ℕ)*N^(18 : ℕ)*Z)+(((-1 : K)*v^(26 : ℕ)*N^(20 : ℕ)*Z)+(v^(28 : ℕ)*N^(20 : ℕ)*Z)))))
def commonD (v N Y Z : K) : K := (commonDpart0 v N Y Z+commonDpart1 v N Y Z)
theorem commonD_ne (v N Z : K) (h : UpperRegular v N Z) : (commonD v N (N^2) Z) ≠ 0 := by
  have he : (commonD v N (N^2) Z) = (1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor0)^10*(Recon.PolynomialCircuit.eval ![v,N,Z] factor1)^10*(Recon.PolynomialCircuit.eval ![v,N,Z] factor2)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor3)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor4)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor8)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor11)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor12)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor13)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor14)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor15)^1 := by simp only [commonD,commonDpart0,commonDpart1,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor0,factor1,factor2,factor3,factor4,factor8,factor11,factor12,factor13,factor14,factor15] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 10 h.f0)) (pow_ne_zero 10 h.f1)) (pow_ne_zero 1 h.f2)) (pow_ne_zero 1 h.f3)) (pow_ne_zero 1 h.f4)) (pow_ne_zero 1 h.f8)) (pow_ne_zero 1 h.f11)) (pow_ne_zero 1 h.f12)) (pow_ne_zero 1 h.f13)) (pow_ne_zero 1 h.f14)) (pow_ne_zero 1 h.f15))
def multiplier0part0 (v N Y Z : K) : K := (((-1 : K)*N^(2 : ℕ))+(v^(2 : ℕ)*N^(2 : ℕ)))
def multiplier0 (v N Y Z : K) : K := multiplier0part0 v N Y Z
theorem clearing0 (v N Z : K) : (Pd0 v N (N^2) Z)*(multiplier0 v N (N^2) Z) = (commonD v N (N^2) Z) := by
  simp only [Pd0,Pd0part0,multiplier0,multiplier0part0,commonD,commonDpart0,commonDpart1] <;> ring
def multiplier1part0 (v N Y Z : K) : K := (((-1 : K)*v^(2 : ℕ)*N^(4 : ℕ))+(v^(4 : ℕ)*N^(4 : ℕ)))
def multiplier1 (v N Y Z : K) : K := multiplier1part0 v N Y Z
theorem clearing1 (v N Z : K) : (Pd1 v N (N^2) Z)*(multiplier1 v N (N^2) Z) = (commonD v N (N^2) Z) := by
  simp only [Pd1,Pd1part0,multiplier1,multiplier1part0,commonD,commonDpart0,commonDpart1] <;> ring
def multiplier2part0 (v N Y Z : K) : K := ((((-1 : K)*N^(2 : ℕ))+((2 : K)*v^(2 : ℕ)*N^(2 : ℕ)))+(((-1 : K)*v^(4 : ℕ)*N^(2 : ℕ))+(((-1 : K)*v^(4 : ℕ)*N^(4 : ℕ))+(v^(6 : ℕ)*N^(4 : ℕ)))))
def multiplier2 (v N Y Z : K) : K := multiplier2part0 v N Y Z
theorem clearing2 (v N Z : K) : (Pd2 v N (N^2) Z)*(multiplier2 v N (N^2) Z) = (commonD v N (N^2) Z) := by
  simp only [Pd2,Pd2part0,multiplier2,multiplier2part0,commonD,commonDpart0,commonDpart1] <;> ring
def multiplier3part0 (v N Y Z : K) : K := ((v^(2 : ℕ)*N^(4 : ℕ))+(((-1 : K)*v^(4 : ℕ)*N^(4 : ℕ))+(v^(6 : ℕ)*N^(6 : ℕ))))
def multiplier3 (v N Y Z : K) : K := multiplier3part0 v N Y Z
theorem clearing3 (v N Z : K) : (Pd3 v N (N^2) Z)*(multiplier3 v N (N^2) Z) = (commonD v N (N^2) Z) := by
  simp only [Pd3,Pd3part0,multiplier3,multiplier3part0,commonD,commonDpart0,commonDpart1] <;> ring
def multiplier4part0 (v N Y Z : K) : K := (((1 : K))+((-1 : K)*v^(2 : ℕ)))
def multiplier4 (v N Y Z : K) : K := multiplier4part0 v N Y Z
theorem clearing4 (v N Z : K) : (Pd4 v N (N^2) Z)*(multiplier4 v N (N^2) Z) = (commonD v N (N^2) Z) := by
  simp only [Pd4,Pd4part0,multiplier4,multiplier4part0,commonD,commonDpart0,commonDpart1] <;> ring
def multiplier5part0 (v N Y Z : K) : K := ((-1 : K)*v^(2 : ℕ)*N^(2 : ℕ))
def multiplier5 (v N Y Z : K) : K := multiplier5part0 v N Y Z
theorem clearing5 (v N Z : K) : (Pd5 v N (N^2) Z)*(multiplier5 v N (N^2) Z) = (commonD v N (N^2) Z) := by
  simp only [Pd5,Pd5part0,Pd5part1,multiplier5,multiplier5part0,commonD,commonDpart0,commonDpart1] <;> ring
def targetNpart0 (v N Y Z : K) : K := (((((N^(2 : ℕ)*Z)+((-2 : K)*v^(2 : ℕ)*N^(2 : ℕ)*Z))+(((-2 : K)*v^(2 : ℕ)*N^(4 : ℕ)*Z)+(v^(4 : ℕ)*N^(2 : ℕ)*Z)))+(((v^(4 : ℕ)*N^(4 : ℕ))+((4 : K)*v^(4 : ℕ)*N^(4 : ℕ)*Z))+(((-1 : K)*v^(4 : ℕ)*N^(6 : ℕ)*Z)+((-1 : K)*v^(6 : ℕ)*N^(4 : ℕ)))))+(((((-2 : K)*v^(6 : ℕ)*N^(4 : ℕ)*Z)+((-2 : K)*v^(6 : ℕ)*N^(6 : ℕ)))+(((4 : K)*v^(6 : ℕ)*N^(8 : ℕ)*Z)+((2 : K)*v^(8 : ℕ)*N^(6 : ℕ))))+((((2 : K)*v^(8 : ℕ)*N^(6 : ℕ)*Z)+((-1 : K)*v^(8 : ℕ)*N^(8 : ℕ)))+(((-5 : K)*v^(8 : ℕ)*N^(8 : ℕ)*Z)+((-1 : K)*v^(8 : ℕ)*N^(10 : ℕ)*Z)))))
def targetNpart1 (v N Y Z : K) : K := ((((((-1 : K)*v^(10 : ℕ)*N^(6 : ℕ)*Z)+((4 : K)*v^(10 : ℕ)*N^(10 : ℕ)))+(((5 : K)*v^(10 : ℕ)*N^(10 : ℕ)*Z)+((-2 : K)*v^(10 : ℕ)*N^(12 : ℕ)*Z)))+(((v^(12 : ℕ)*N^(8 : ℕ))+(v^(12 : ℕ)*N^(8 : ℕ)*Z))+(((-3 : K)*v^(12 : ℕ)*N^(10 : ℕ))+((-5 : K)*v^(12 : ℕ)*N^(10 : ℕ)*Z))))+(((((-1 : K)*v^(12 : ℕ)*N^(12 : ℕ))+((-2 : K)*v^(12 : ℕ)*N^(12 : ℕ)*Z))+((v^(12 : ℕ)*N^(14 : ℕ)*Z)+((-1 : K)*v^(14 : ℕ)*N^(10 : ℕ))))+(((v^(14 : ℕ)*N^(10 : ℕ)*Z)+((3 : K)*v^(14 : ℕ)*N^(12 : ℕ)))+(((5 : K)*v^(14 : ℕ)*N^(12 : ℕ)*Z)+((-2 : K)*v^(14 : ℕ)*N^(14 : ℕ))))))
def targetNpart2 (v N Y Z : K) : K := ((((((-2 : K)*v^(14 : ℕ)*N^(14 : ℕ)*Z)+((-2 : K)*v^(16 : ℕ)*N^(12 : ℕ)))+(((-1 : K)*v^(16 : ℕ)*N^(12 : ℕ)*Z)+(v^(16 : ℕ)*N^(16 : ℕ))))+((((3 : K)*v^(16 : ℕ)*N^(16 : ℕ)*Z)+((2 : K)*v^(18 : ℕ)*N^(14 : ℕ)))+((v^(18 : ℕ)*N^(14 : ℕ)*Z)+((-2 : K)*v^(18 : ℕ)*N^(16 : ℕ)))))+(((((-2 : K)*v^(18 : ℕ)*N^(16 : ℕ)*Z)+((-1 : K)*v^(18 : ℕ)*N^(18 : ℕ)*Z))+((v^(20 : ℕ)*N^(16 : ℕ))+((-1 : K)*v^(20 : ℕ)*N^(16 : ℕ)*Z)))+(((v^(20 : ℕ)*N^(18 : ℕ))+((2 : K)*v^(20 : ℕ)*N^(18 : ℕ)*Z))+(((-1 : K)*v^(22 : ℕ)*N^(18 : ℕ))+((-1 : K)*v^(22 : ℕ)*N^(18 : ℕ)*Z)))))
def targetNpart3 (v N Y Z : K) : K := (((-1 : K)*v^(22 : ℕ)*N^(20 : ℕ)*Z)+(v^(24 : ℕ)*N^(20 : ℕ)*Z))
def targetN (v N Y Z : K) : K := ((targetNpart0 v N Y Z+targetNpart1 v N Y Z)+(targetNpart2 v N Y Z+targetNpart3 v N Y Z))
def targetDpart0 (v N Y Z : K) : K := (((((v^(10 : ℕ)*N^(10 : ℕ))+((-2 : K)*v^(12 : ℕ)*N^(10 : ℕ)))+((v^(14 : ℕ)*N^(10 : ℕ))+((-1 : K)*v^(14 : ℕ)*N^(12 : ℕ)*Z)))+((((-1 : K)*v^(14 : ℕ)*N^(14 : ℕ))+(v^(16 : ℕ)*N^(12 : ℕ)))+(((2 : K)*v^(16 : ℕ)*N^(12 : ℕ)*Z)+((2 : K)*v^(16 : ℕ)*N^(14 : ℕ)))))+(((((-1 : K)*v^(18 : ℕ)*N^(12 : ℕ))+((-1 : K)*v^(18 : ℕ)*N^(12 : ℕ)*Z))+(((-2 : K)*v^(18 : ℕ)*N^(14 : ℕ))+(v^(18 : ℕ)*N^(16 : ℕ)*Z)))+(((v^(20 : ℕ)*N^(14 : ℕ))+((-1 : K)*v^(20 : ℕ)*N^(14 : ℕ)*Z))+(((-1 : K)*v^(20 : ℕ)*N^(16 : ℕ))+((-2 : K)*v^(20 : ℕ)*N^(16 : ℕ)*Z)))))
def targetDpart1 (v N Y Z : K) : K := ((((v^(22 : ℕ)*N^(14 : ℕ)*Z)+(v^(22 : ℕ)*N^(16 : ℕ)))+(((2 : K)*v^(22 : ℕ)*N^(16 : ℕ)*Z)+((v^(22 : ℕ)*N^(18 : ℕ))+((-1 : K)*v^(24 : ℕ)*N^(16 : ℕ)*Z))))+((((-1 : K)*v^(24 : ℕ)*N^(18 : ℕ))+(v^(24 : ℕ)*N^(18 : ℕ)*Z))+(((-1 : K)*v^(26 : ℕ)*N^(18 : ℕ)*Z)+(((-1 : K)*v^(26 : ℕ)*N^(20 : ℕ)*Z)+(v^(28 : ℕ)*N^(20 : ℕ)*Z)))))
def targetD (v N Y Z : K) : K := (targetDpart0 v N Y Z+targetDpart1 v N Y Z)
theorem targetD_ne (v N Z : K) (h : UpperRegular v N Z) : (targetD v N (N^2) Z) ≠ 0 := by
  have he : (targetD v N (N^2) Z) = (1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor0)^10*(Recon.PolynomialCircuit.eval ![v,N,Z] factor1)^10*(Recon.PolynomialCircuit.eval ![v,N,Z] factor2)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor3)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor4)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor8)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor11)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor12)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor13)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor14)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor15)^1 := by simp only [targetD,targetDpart0,targetDpart1,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor0,factor1,factor2,factor3,factor4,factor8,factor11,factor12,factor13,factor14,factor15] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 10 h.f0)) (pow_ne_zero 10 h.f1)) (pow_ne_zero 1 h.f2)) (pow_ne_zero 1 h.f3)) (pow_ne_zero 1 h.f4)) (pow_ne_zero 1 h.f8)) (pow_ne_zero 1 h.f11)) (pow_ne_zero 1 h.f12)) (pow_ne_zero 1 h.f13)) (pow_ne_zero 1 h.f14)) (pow_ne_zero 1 h.f15))
theorem source_role (v N Z : K) (h : UpperRegular v N Z) : K811PhysicalTerminalSparse00.firstSparse v N (N^2) Z = (targetN v N (N^2) Z)/(targetD v N (N^2) Z) := by
  unfold K811PhysicalTerminalSparse00.firstSparse
  rw [product0 v N Z h,product1 v N Z h,product2 v N Z h,product3 v N Z h,product4 v N Z h,product5 v N Z h]
  have e0 := Holonomic.FirstFluxCommonDenominator.fraction (Pn0 v N (N^2) Z) (Pd0 v N (N^2) Z) (multiplier0 v N (N^2) Z) (commonD v N (N^2) Z) (Pd0_ne v N Z h) (commonD_ne v N Z h) (clearing0 v N Z)
  have e1 := Holonomic.FirstFluxCommonDenominator.fraction (Pn1 v N (N^2) Z) (Pd1 v N (N^2) Z) (multiplier1 v N (N^2) Z) (commonD v N (N^2) Z) (Pd1_ne v N Z h) (commonD_ne v N Z h) (clearing1 v N Z)
  have e2 := Holonomic.FirstFluxCommonDenominator.fraction (Pn2 v N (N^2) Z) (Pd2 v N (N^2) Z) (multiplier2 v N (N^2) Z) (commonD v N (N^2) Z) (Pd2_ne v N Z h) (commonD_ne v N Z h) (clearing2 v N Z)
  have e3 := Holonomic.FirstFluxCommonDenominator.fraction (Pn3 v N (N^2) Z) (Pd3 v N (N^2) Z) (multiplier3 v N (N^2) Z) (commonD v N (N^2) Z) (Pd3_ne v N Z h) (commonD_ne v N Z h) (clearing3 v N Z)
  have e4 := Holonomic.FirstFluxCommonDenominator.fraction (Pn4 v N (N^2) Z) (Pd4 v N (N^2) Z) (multiplier4 v N (N^2) Z) (commonD v N (N^2) Z) (Pd4_ne v N Z h) (commonD_ne v N Z h) (clearing4 v N Z)
  have e5 := Holonomic.FirstFluxCommonDenominator.fraction (Pn5 v N (N^2) Z) (Pd5 v N (N^2) Z) (multiplier5 v N (N^2) Z) (commonD v N (N^2) Z) (Pd5_ne v N Z h) (commonD_ne v N Z h) (clearing5 v N Z)
  rw [e0,e1,e2,e3,e4,e5]
  simp only [← add_div]
  have he : (targetD v N (N^2) Z) = (commonD v N (N^2) Z) := by rfl
  rw [he]
  congr 1
  simp only [targetN,targetNpart0,targetNpart1,targetNpart2,targetNpart3,Pn0,Pn0part0,multiplier0,multiplier0part0,Pn1,Pn1part0,multiplier1,multiplier1part0,Pn2,Pn2part0,multiplier2,multiplier2part0,Pn3,Pn3part0,Pn3part1,multiplier3,multiplier3part0,Pn4,Pn4part0,Pn4part1,multiplier4,multiplier4part0,Pn5,Pn5part0,Pn5part1,multiplier5,multiplier5part0] <;> ring
#print axioms source_role
theorem signed_source_role (v N Z : K) (h : UpperRegular v N Z) : -(K811PhysicalTerminalSparse00.firstSparse v N (N^2) Z) = Recon.PolynomialCircuit.eval ![v,N,Z] K811PhysicalTerminalBalances.p0 / Recon.PolynomialCircuit.eval ![v,N,Z] K811PhysicalTerminalBalances.p1 := by
  rw [source_role v N Z h,← neg_div]
  apply (div_eq_div_iff (targetD_ne v N Z h) (K811PhysicalTerminalBalances.denominator_ne1 v N Z h)).mpr
  simp only [targetN,targetNpart0,targetNpart1,targetNpart2,targetNpart3,targetD,targetDpart0,targetDpart1,K811PhysicalTerminalBalances.p0,K811PhysicalTerminalBalances.p1,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three] <;> ring
#print axioms signed_source_role
end
end JonesRec.Skein.K811PhysicalTerminalFirst00
