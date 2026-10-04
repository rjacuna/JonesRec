import JonesRec.Skein.K811PhysicalOriginalFFlatActual
import JonesRec.Skein.K811PhysicalTerminalOriginalDomain
import JonesRec.Skein.K811PhysicalTerminalSparse02
import JonesRec.Skein.K811PhysicalTerminalBalances
namespace JonesRec.Skein.K811PhysicalTerminalOldFlux02
open K811PhysicalColorUpperSharedFractions
open K811PhysicalOriginalFFlatData
open Holonomic.TerminalOriginalTensor811.Data
noncomputable section
variable {K : Type*} [Field K] [Algebra ℚ K]
local instance : CharZero K := algebraRat.charZero K
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
def Fn0part0 (v N Y Z : K) : K := ((((N^(2 : ℕ)*Z^(2 : ℕ))+((-1 : K)*v^(2 : ℕ)*N^(2 : ℕ)*Z^(2 : ℕ)))+(((-1 : K)*v^(2 : ℕ)*N^(4 : ℕ)*Z)+((-1 : K)*v^(2 : ℕ)*N^(4 : ℕ)*Z^(2 : ℕ))))+(((v^(4 : ℕ)*N^(4 : ℕ)*Z)+(v^(4 : ℕ)*N^(4 : ℕ)*Z^(2 : ℕ)))+((v^(4 : ℕ)*N^(6 : ℕ)*Z)+((-1 : K)*v^(6 : ℕ)*N^(6 : ℕ)*Z))))
def Fn0 (v N Y Z : K) : K := Fn0part0 v N Y Z
def Fd0part0 (v N Y Z : K) : K := ((((-1 : K)*v^(8 : ℕ)*N^(8 : ℕ))+(((2 : K)*v^(8 : ℕ)*N^(8 : ℕ)*Z)+(v^(12 : ℕ)*N^(10 : ℕ))))+((((-1 : K)*v^(12 : ℕ)*N^(10 : ℕ)*Z)+((-2 : K)*v^(12 : ℕ)*N^(10 : ℕ)*Z^(2 : ℕ)))+(((-1 : K)*v^(16 : ℕ)*N^(12 : ℕ)*Z)+((2 : K)*v^(16 : ℕ)*N^(12 : ℕ)*Z^(2 : ℕ)))))
def Fd0 (v N Y Z : K) : K := Fd0part0 v N Y Z
def En0part0 (v N Y Z : K) : K := ((1 : K))
def En0 (v N Y Z : K) : K := En0part0 v N Y Z
def Ed0part0 (v N Y Z : K) : K := ((1 : K))
def Ed0 (v N Y Z : K) : K := Ed0part0 v N Y Z
def Pn0part0 (v N Y Z : K) : K := ((((N^(2 : ℕ)*Z^(2 : ℕ))+((-1 : K)*v^(2 : ℕ)*N^(2 : ℕ)*Z^(2 : ℕ)))+(((-1 : K)*v^(2 : ℕ)*N^(4 : ℕ)*Z)+((-1 : K)*v^(2 : ℕ)*N^(4 : ℕ)*Z^(2 : ℕ))))+(((v^(4 : ℕ)*N^(4 : ℕ)*Z)+(v^(4 : ℕ)*N^(4 : ℕ)*Z^(2 : ℕ)))+((v^(4 : ℕ)*N^(6 : ℕ)*Z)+((-1 : K)*v^(6 : ℕ)*N^(6 : ℕ)*Z))))
def Pn0 (v N Y Z : K) : K := Pn0part0 v N Y Z
def Pd0part0 (v N Y Z : K) : K := ((((-1 : K)*v^(8 : ℕ)*N^(8 : ℕ))+(((2 : K)*v^(8 : ℕ)*N^(8 : ℕ)*Z)+(v^(12 : ℕ)*N^(10 : ℕ))))+((((-1 : K)*v^(12 : ℕ)*N^(10 : ℕ)*Z)+((-2 : K)*v^(12 : ℕ)*N^(10 : ℕ)*Z^(2 : ℕ)))+(((-1 : K)*v^(16 : ℕ)*N^(12 : ℕ)*Z)+((2 : K)*v^(16 : ℕ)*N^(12 : ℕ)*Z^(2 : ℕ)))))
def Pd0 (v N Y Z : K) : K := Pd0part0 v N Y Z
theorem Fd0_ne (v N Z : K) (h : UpperRegular v N Z) : (Fd0 v N (N^2) Z) ≠ 0 := by
  have he : (Fd0 v N (N^2) Z) = (1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor0)^8*(Recon.PolynomialCircuit.eval ![v,N,Z] factor1)^8*(Recon.PolynomialCircuit.eval ![v,N,Z] factor2)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor3)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor4)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor5)^1 := by simp only [Fd0,Fd0part0,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor0,factor1,factor2,factor3,factor4,factor5] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 8 h.f0)) (pow_ne_zero 8 h.f1)) (pow_ne_zero 1 h.f2)) (pow_ne_zero 1 h.f3)) (pow_ne_zero 1 h.f4)) (pow_ne_zero 1 h.f5))
theorem Ed0_ne (v N Z : K) (h : UpperRegular v N Z) : (Ed0 v N (N^2) Z) ≠ 0 := by
  have he : (Ed0 v N (N^2) Z) = (1 : K) := by simp only [Ed0,Ed0part0,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons] <;> ring
  rw [he]
  exact (by norm_num : (1 : K) ≠ 0)
theorem Pd0_ne (v N Z : K) (h : UpperRegular v N Z) : (Pd0 v N (N^2) Z) ≠ 0 := by
  have he : (Pd0 v N (N^2) Z) = (1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor0)^8*(Recon.PolynomialCircuit.eval ![v,N,Z] factor1)^8*(Recon.PolynomialCircuit.eval ![v,N,Z] factor2)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor3)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor4)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor5)^1 := by simp only [Pd0,Pd0part0,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor0,factor1,factor2,factor3,factor4,factor5] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 8 h.f0)) (pow_ne_zero 8 h.f1)) (pow_ne_zero 1 h.f2)) (pow_ne_zero 1 h.f3)) (pow_ne_zero 1 h.f4)) (pow_ne_zero 1 h.f5))
theorem Fn0_source (v N Z : K) : flatNumerator2 v N (N^2) Z = (Fn0 v N (N^2) Z) := by
  simp only [flatNumerator2,flatNumerator2part0,Fn0,Fn0part0] <;> ring
theorem Fd0_source (v N Z : K) : flatDenominator2 v N (N^2) Z = (Fd0 v N (N^2) Z) := by
  simp only [flatDenominator2,flatDenominator2part0,Fd0,Fd0part0] <;> ring
theorem En0_source (v N Z : K) : Recon.PolynomialCircuit.eval ![v,N,N^2,Z] originalNumerator10 = (En0 v N (N^2) Z) := by
  simp only [originalNumerator10,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,En0,En0part0] <;> ring
theorem Ed0_source (v N Z : K) : Recon.PolynomialCircuit.eval ![v,N,N^2,Z] originalDenominator10 = (Ed0 v N (N^2) Z) := by
  simp only [originalDenominator10,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Ed0,Ed0part0] <;> ring
theorem product0 (v N Z : K) (h : UpperRegular v N Z) : Holonomic.PhysicalSecondPrimitiveData811.originalPrimitive2 v N (N^2) Z * originalValue10 v N (N^2) Z = (Pn0 v N (N^2) Z)/(Pd0 v N (N^2) Z) := by
  rw [K811PhysicalOriginalFFlat02.source_flat v N (N^2) Z (K811PhysicalTerminalOriginalDomain.original_regular v N Z h),flatValue2,originalValue10,Fn0_source,Fd0_source,En0_source,Ed0_source,div_mul_div_comm]
  apply (div_eq_div_iff (mul_ne_zero (Fd0_ne v N Z h) (Ed0_ne v N Z h)) (Pd0_ne v N Z h)).mpr
  simp only [Fn0,Fn0part0,Fd0,Fd0part0,En0,En0part0,Ed0,Ed0part0,Pn0,Pn0part0,Pd0,Pd0part0] <;> ring
#print axioms product0
def Fn1part0 (v N Y Z : K) : K := ((((((-1 : K)*N^(4 : ℕ)*Z^(2 : ℕ))+(N^(6 : ℕ)*Z))+(((-2 : K)*N^(6 : ℕ)*Z^(2 : ℕ))+((2 : K)*v^(2 : ℕ)*N^(4 : ℕ)*Z)))+((((-2 : K)*v^(2 : ℕ)*N^(4 : ℕ)*Z^(2 : ℕ))+((-1 : K)*v^(2 : ℕ)*N^(6 : ℕ)*Z))+(((6 : K)*v^(2 : ℕ)*N^(6 : ℕ)*Z^(2 : ℕ))+((-1 : K)*v^(2 : ℕ)*N^(8 : ℕ)))))+((((v^(2 : ℕ)*N^(8 : ℕ)*Z)+((2 : K)*v^(2 : ℕ)*N^(8 : ℕ)*Z^(2 : ℕ)))+(((-2 : K)*v^(4 : ℕ)*N^(4 : ℕ)*Z)+((3 : K)*v^(4 : ℕ)*N^(4 : ℕ)*Z^(2 : ℕ))))+((((-2 : K)*v^(4 : ℕ)*N^(6 : ℕ))+((-1 : K)*v^(4 : ℕ)*N^(6 : ℕ)*Z))+(((3 : K)*v^(4 : ℕ)*N^(6 : ℕ)*Z^(2 : ℕ))+((2 : K)*v^(4 : ℕ)*N^(8 : ℕ))))))
def Fn1part1 (v N Y Z : K) : K := ((((((-2 : K)*v^(4 : ℕ)*N^(8 : ℕ)*Z)+((-8 : K)*v^(4 : ℕ)*N^(8 : ℕ)*Z^(2 : ℕ)))+((v^(4 : ℕ)*N^(10 : ℕ))+((-2 : K)*v^(4 : ℕ)*N^(10 : ℕ)*Z)))+((((2 : K)*v^(6 : ℕ)*N^(6 : ℕ))+(v^(6 : ℕ)*N^(6 : ℕ)*Z))+(((-8 : K)*v^(6 : ℕ)*N^(6 : ℕ)*Z^(2 : ℕ))+((3 : K)*v^(6 : ℕ)*N^(8 : ℕ)))))+(((((-8 : K)*v^(6 : ℕ)*N^(8 : ℕ)*Z)+((8 : K)*v^(6 : ℕ)*N^(8 : ℕ)*Z^(2 : ℕ)))+(((-4 : K)*v^(6 : ℕ)*N^(10 : ℕ))+((8 : K)*v^(6 : ℕ)*N^(10 : ℕ)*Z)))+(((v^(8 : ℕ)*N^(6 : ℕ)*Z^(2 : ℕ))+((-4 : K)*v^(8 : ℕ)*N^(8 : ℕ)))+(((10 : K)*v^(8 : ℕ)*N^(8 : ℕ)*Z)+((5 : K)*v^(8 : ℕ)*N^(10 : ℕ))))))
def Fn1part2 (v N Y Z : K) : K := ((((((-8 : K)*v^(8 : ℕ)*N^(10 : ℕ)*Z)+((-1 : K)*v^(10 : ℕ)*N^(8 : ℕ)*Z))+(((-2 : K)*v^(10 : ℕ)*N^(8 : ℕ)*Z^(2 : ℕ))+((-2 : K)*v^(10 : ℕ)*N^(10 : ℕ))))+((((4 : K)*v^(10 : ℕ)*N^(10 : ℕ)*Z)+((-8 : K)*v^(10 : ℕ)*N^(10 : ℕ)*Z^(2 : ℕ)))+(((-1 : K)*v^(10 : ℕ)*N^(12 : ℕ)*Z)+((2 : K)*v^(10 : ℕ)*N^(12 : ℕ)*Z^(2 : ℕ)))))+(((((-2 : K)*v^(12 : ℕ)*N^(10 : ℕ)*Z)+((8 : K)*v^(12 : ℕ)*N^(10 : ℕ)*Z^(2 : ℕ)))+(((-4 : K)*v^(12 : ℕ)*N^(12 : ℕ))+((9 : K)*v^(12 : ℕ)*N^(12 : ℕ)*Z)))+((((-2 : K)*v^(12 : ℕ)*N^(12 : ℕ)*Z^(2 : ℕ))+(v^(12 : ℕ)*N^(14 : ℕ)))+(((-2 : K)*v^(12 : ℕ)*N^(14 : ℕ)*Z)+((4 : K)*v^(14 : ℕ)*N^(12 : ℕ))))))
def Fn1part3 (v N Y Z : K) : K := (((((-9 : K)*v^(14 : ℕ)*N^(12 : ℕ)*Z)+((2 : K)*v^(14 : ℕ)*N^(12 : ℕ)*Z^(2 : ℕ)))+(((-1 : K)*v^(14 : ℕ)*N^(14 : ℕ))+(((2 : K)*v^(14 : ℕ)*N^(14 : ℕ)*Z)+(v^(16 : ℕ)*N^(12 : ℕ)*Z))))+((((-2 : K)*v^(16 : ℕ)*N^(12 : ℕ)*Z^(2 : ℕ))+(v^(16 : ℕ)*N^(14 : ℕ)))+(((-2 : K)*v^(16 : ℕ)*N^(14 : ℕ)*Z)+(((-1 : K)*v^(18 : ℕ)*N^(14 : ℕ))+((2 : K)*v^(18 : ℕ)*N^(14 : ℕ)*Z)))))
def Fn1 (v N Y Z : K) : K := ((Fn1part0 v N Y Z+Fn1part1 v N Y Z)+(Fn1part2 v N Y Z+Fn1part3 v N Y Z))
def Fd1part0 (v N Y Z : K) : K := (((((v^(8 : ℕ)*N^(10 : ℕ))+((-2 : K)*v^(8 : ℕ)*N^(10 : ℕ)*Z))+(((-1 : K)*v^(10 : ℕ)*N^(12 : ℕ))+((2 : K)*v^(10 : ℕ)*N^(12 : ℕ)*Z)))+((((-2 : K)*v^(12 : ℕ)*N^(12 : ℕ))+((3 : K)*v^(12 : ℕ)*N^(12 : ℕ)*Z))+(((2 : K)*v^(12 : ℕ)*N^(12 : ℕ)*Z^(2 : ℕ))+(v^(14 : ℕ)*N^(14 : ℕ)))))+(((((-1 : K)*v^(14 : ℕ)*N^(14 : ℕ)*Z)+((-2 : K)*v^(14 : ℕ)*N^(14 : ℕ)*Z^(2 : ℕ)))+((v^(16 : ℕ)*N^(14 : ℕ))+((-4 : K)*v^(16 : ℕ)*N^(14 : ℕ)*Z^(2 : ℕ))))+(((v^(16 : ℕ)*N^(16 : ℕ))+((-2 : K)*v^(16 : ℕ)*N^(16 : ℕ)*Z))+((v^(18 : ℕ)*N^(16 : ℕ))+((-3 : K)*v^(18 : ℕ)*N^(16 : ℕ)*Z)))))
def Fd1part1 (v N Y Z : K) : K := (((((2 : K)*v^(18 : ℕ)*N^(16 : ℕ)*Z^(2 : ℕ))+(((-1 : K)*v^(20 : ℕ)*N^(16 : ℕ)*Z)+((2 : K)*v^(20 : ℕ)*N^(16 : ℕ)*Z^(2 : ℕ))))+((((-2 : K)*v^(20 : ℕ)*N^(18 : ℕ))+((3 : K)*v^(20 : ℕ)*N^(18 : ℕ)*Z))+(((2 : K)*v^(20 : ℕ)*N^(18 : ℕ)*Z^(2 : ℕ))+((-1 : K)*v^(22 : ℕ)*N^(18 : ℕ)))))+((((v^(22 : ℕ)*N^(18 : ℕ)*Z)+((2 : K)*v^(22 : ℕ)*N^(18 : ℕ)*Z^(2 : ℕ)))+((v^(24 : ℕ)*N^(20 : ℕ))+((-4 : K)*v^(24 : ℕ)*N^(20 : ℕ)*Z^(2 : ℕ))))+(((v^(26 : ℕ)*N^(20 : ℕ)*Z)+((-2 : K)*v^(26 : ℕ)*N^(20 : ℕ)*Z^(2 : ℕ)))+(((-1 : K)*v^(28 : ℕ)*N^(22 : ℕ)*Z)+((2 : K)*v^(28 : ℕ)*N^(22 : ℕ)*Z^(2 : ℕ))))))
def Fd1 (v N Y Z : K) : K := (Fd1part0 v N Y Z+Fd1part1 v N Y Z)
def En1part0 (v N Y Z : K) : K := (((v^(2 : ℕ)*N^(2 : ℕ))+((-1 : K)*v^(4 : ℕ)*N^(4 : ℕ)*Z))+(((-1 : K)*v^(8 : ℕ)*N^(6 : ℕ))+(v^(10 : ℕ)*N^(8 : ℕ)*Z)))
def En1 (v N Y Z : K) : K := En1part0 v N Y Z
def Ed1part0 (v N Y Z : K) : K := (((Z)+((-1 : K)*v^(2 : ℕ)*Z))+(((-1 : K)*v^(2 : ℕ)*N^(2 : ℕ))+(v^(4 : ℕ)*N^(2 : ℕ))))
def Ed1 (v N Y Z : K) : K := Ed1part0 v N Y Z
def Pn1part0 (v N Y Z : K) : K := ((((((-1 : K)*N^(4 : ℕ)*Z)+(N^(6 : ℕ)))+(((-2 : K)*N^(6 : ℕ)*Z)+((2 : K)*v^(2 : ℕ)*N^(4 : ℕ))))+((((-2 : K)*v^(2 : ℕ)*N^(4 : ℕ)*Z)+((-2 : K)*v^(2 : ℕ)*N^(6 : ℕ)))+(((6 : K)*v^(2 : ℕ)*N^(6 : ℕ)*Z)+(v^(2 : ℕ)*N^(6 : ℕ)*Z^(2 : ℕ)))))+(((((-1 : K)*v^(2 : ℕ)*N^(8 : ℕ))+(v^(2 : ℕ)*N^(8 : ℕ)*Z))+(((2 : K)*v^(2 : ℕ)*N^(8 : ℕ)*Z^(2 : ℕ))+((-2 : K)*v^(4 : ℕ)*N^(4 : ℕ))))+((((3 : K)*v^(4 : ℕ)*N^(4 : ℕ)*Z)+((-3 : K)*v^(4 : ℕ)*N^(6 : ℕ)))+((v^(4 : ℕ)*N^(6 : ℕ)*Z)+((2 : K)*v^(4 : ℕ)*N^(6 : ℕ)*Z^(2 : ℕ))))))
def Pn1part1 (v N Y Z : K) : K := ((((((4 : K)*v^(4 : ℕ)*N^(8 : ℕ))+((-6 : K)*v^(4 : ℕ)*N^(8 : ℕ)*Z))+(((-6 : K)*v^(4 : ℕ)*N^(8 : ℕ)*Z^(2 : ℕ))+(v^(4 : ℕ)*N^(10 : ℕ)*Z)))+((((-2 : K)*v^(4 : ℕ)*N^(10 : ℕ)*Z^(2 : ℕ))+((4 : K)*v^(6 : ℕ)*N^(6 : ℕ)))+(((-6 : K)*v^(6 : ℕ)*N^(6 : ℕ)*Z)+((-3 : K)*v^(6 : ℕ)*N^(6 : ℕ)*Z^(2 : ℕ)))))+(((((-5 : K)*v^(6 : ℕ)*N^(8 : ℕ))+((11 : K)*v^(6 : ℕ)*N^(8 : ℕ)*Z))+(((-3 : K)*v^(6 : ℕ)*N^(8 : ℕ)*Z^(2 : ℕ))+((-4 : K)*v^(6 : ℕ)*N^(10 : ℕ)*Z)))+((((8 : K)*v^(6 : ℕ)*N^(10 : ℕ)*Z^(2 : ℕ))+(v^(8 : ℕ)*N^(6 : ℕ)*Z))+(((2 : K)*v^(8 : ℕ)*N^(8 : ℕ))+((-4 : K)*v^(8 : ℕ)*N^(8 : ℕ)*Z)))))
def Pn1part2 (v N Y Z : K) : K := ((((((8 : K)*v^(8 : ℕ)*N^(8 : ℕ)*Z^(2 : ℕ))+((5 : K)*v^(8 : ℕ)*N^(10 : ℕ)*Z))+(((-8 : K)*v^(8 : ℕ)*N^(10 : ℕ)*Z^(2 : ℕ))+((-2 : K)*v^(10 : ℕ)*N^(8 : ℕ)*Z)))+((((-1 : K)*v^(10 : ℕ)*N^(8 : ℕ)*Z^(2 : ℕ))+((4 : K)*v^(10 : ℕ)*N^(10 : ℕ)))+(((-10 : K)*v^(10 : ℕ)*N^(10 : ℕ)*Z)+((-1 : K)*v^(10 : ℕ)*N^(12 : ℕ)))))+(((((2 : K)*v^(10 : ℕ)*N^(12 : ℕ)*Z)+((-4 : K)*v^(12 : ℕ)*N^(10 : ℕ)))+(((8 : K)*v^(12 : ℕ)*N^(10 : ℕ)*Z)+((2 : K)*v^(12 : ℕ)*N^(10 : ℕ)*Z^(2 : ℕ))))+(((v^(12 : ℕ)*N^(12 : ℕ))+((-6 : K)*v^(12 : ℕ)*N^(12 : ℕ)*Z))+(((8 : K)*v^(12 : ℕ)*N^(12 : ℕ)*Z^(2 : ℕ))+(v^(12 : ℕ)*N^(14 : ℕ)*Z)))))
def Pn1part3 (v N Y Z : K) : K := (((((-2 : K)*v^(12 : ℕ)*N^(14 : ℕ)*Z^(2 : ℕ))+(((-1 : K)*v^(14 : ℕ)*N^(12 : ℕ))+((6 : K)*v^(14 : ℕ)*N^(12 : ℕ)*Z)))+(((-8 : K)*v^(14 : ℕ)*N^(12 : ℕ)*Z^(2 : ℕ))+(((-1 : K)*v^(14 : ℕ)*N^(14 : ℕ)*Z)+((2 : K)*v^(14 : ℕ)*N^(14 : ℕ)*Z^(2 : ℕ)))))+(((v^(16 : ℕ)*N^(12 : ℕ))+(((-2 : K)*v^(16 : ℕ)*N^(12 : ℕ)*Z)+(v^(16 : ℕ)*N^(14 : ℕ)*Z)))+(((-2 : K)*v^(16 : ℕ)*N^(14 : ℕ)*Z^(2 : ℕ))+(((-1 : K)*v^(18 : ℕ)*N^(14 : ℕ)*Z)+((2 : K)*v^(18 : ℕ)*N^(14 : ℕ)*Z^(2 : ℕ))))))
def Pn1 (v N Y Z : K) : K := ((Pn1part0 v N Y Z+Pn1part1 v N Y Z)+(Pn1part2 v N Y Z+Pn1part3 v N Y Z))
def Pd1part0 (v N Y Z : K) : K := (((((v^(6 : ℕ)*N^(8 : ℕ))+((-2 : K)*v^(6 : ℕ)*N^(8 : ℕ)*Z))+(((-1 : K)*v^(8 : ℕ)*N^(8 : ℕ))+((2 : K)*v^(8 : ℕ)*N^(8 : ℕ)*Z)))+((((-1 : K)*v^(8 : ℕ)*N^(10 : ℕ))+((2 : K)*v^(8 : ℕ)*N^(10 : ℕ)*Z))+(((-1 : K)*v^(10 : ℕ)*N^(10 : ℕ))+(v^(10 : ℕ)*N^(10 : ℕ)*Z))))+(((((2 : K)*v^(10 : ℕ)*N^(10 : ℕ)*Z^(2 : ℕ))+((2 : K)*v^(12 : ℕ)*N^(10 : ℕ)))+(((-3 : K)*v^(12 : ℕ)*N^(10 : ℕ)*Z)+((-2 : K)*v^(12 : ℕ)*N^(10 : ℕ)*Z^(2 : ℕ))))+((((2 : K)*v^(12 : ℕ)*N^(12 : ℕ))+((-3 : K)*v^(12 : ℕ)*N^(12 : ℕ)*Z))+(((-2 : K)*v^(12 : ℕ)*N^(12 : ℕ)*Z^(2 : ℕ))+((-1 : K)*v^(14 : ℕ)*N^(12 : ℕ))))))
def Pd1part1 (v N Y Z : K) : K := (((((3 : K)*v^(14 : ℕ)*N^(12 : ℕ)*Z)+(((-2 : K)*v^(14 : ℕ)*N^(12 : ℕ)*Z^(2 : ℕ))+((-1 : K)*v^(16 : ℕ)*N^(12 : ℕ))))+((((4 : K)*v^(16 : ℕ)*N^(12 : ℕ)*Z^(2 : ℕ))+((-1 : K)*v^(16 : ℕ)*N^(14 : ℕ)))+(((4 : K)*v^(16 : ℕ)*N^(14 : ℕ)*Z^(2 : ℕ))+(v^(18 : ℕ)*N^(14 : ℕ)))))+(((((-1 : K)*v^(18 : ℕ)*N^(14 : ℕ)*Z)+((-2 : K)*v^(18 : ℕ)*N^(14 : ℕ)*Z^(2 : ℕ)))+((v^(20 : ℕ)*N^(14 : ℕ)*Z)+((-2 : K)*v^(20 : ℕ)*N^(14 : ℕ)*Z^(2 : ℕ))))+(((v^(20 : ℕ)*N^(16 : ℕ)*Z)+((-2 : K)*v^(20 : ℕ)*N^(16 : ℕ)*Z^(2 : ℕ)))+(((-1 : K)*v^(22 : ℕ)*N^(16 : ℕ)*Z)+((2 : K)*v^(22 : ℕ)*N^(16 : ℕ)*Z^(2 : ℕ))))))
def Pd1 (v N Y Z : K) : K := (Pd1part0 v N Y Z+Pd1part1 v N Y Z)
theorem Fd1_ne (v N Z : K) (h : UpperRegular v N Z) : (Fd1 v N (N^2) Z) ≠ 0 := by
  have he : (Fd1 v N (N^2) Z) = (1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor0)^10*(Recon.PolynomialCircuit.eval ![v,N,Z] factor1)^8*(Recon.PolynomialCircuit.eval ![v,N,Z] factor2)^2*(Recon.PolynomialCircuit.eval ![v,N,Z] factor3)^2*(Recon.PolynomialCircuit.eval ![v,N,Z] factor4)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor5)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor6)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor7)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor11)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor12)^1 := by simp only [Fd1,Fd1part0,Fd1part1,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor0,factor1,factor2,factor3,factor4,factor5,factor6,factor7,factor11,factor12] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 10 h.f0)) (pow_ne_zero 8 h.f1)) (pow_ne_zero 2 h.f2)) (pow_ne_zero 2 h.f3)) (pow_ne_zero 1 h.f4)) (pow_ne_zero 1 h.f5)) (pow_ne_zero 1 h.f6)) (pow_ne_zero 1 h.f7)) (pow_ne_zero 1 h.f11)) (pow_ne_zero 1 h.f12))
theorem Ed1_ne (v N Z : K) (h : UpperRegular v N Z) : (Ed1 v N (N^2) Z) ≠ 0 := by
  have he : (Ed1 v N (N^2) Z) = (1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor13)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor14)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor16)^1 := by simp only [Ed1,Ed1part0,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor13,factor14,factor16] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 1 h.f13)) (pow_ne_zero 1 h.f14)) (pow_ne_zero 1 h.f16))
theorem Pd1_ne (v N Z : K) (h : UpperRegular v N Z) : (Pd1 v N (N^2) Z) ≠ 0 := by
  have he : (Pd1 v N (N^2) Z) = (1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor0)^8*(Recon.PolynomialCircuit.eval ![v,N,Z] factor1)^6*(Recon.PolynomialCircuit.eval ![v,N,Z] factor2)^2*(Recon.PolynomialCircuit.eval ![v,N,Z] factor3)^2*(Recon.PolynomialCircuit.eval ![v,N,Z] factor4)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor5)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor11)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor12)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor13)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor14)^1 := by simp only [Pd1,Pd1part0,Pd1part1,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor0,factor1,factor2,factor3,factor4,factor5,factor11,factor12,factor13,factor14] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 8 h.f0)) (pow_ne_zero 6 h.f1)) (pow_ne_zero 2 h.f2)) (pow_ne_zero 2 h.f3)) (pow_ne_zero 1 h.f4)) (pow_ne_zero 1 h.f5)) (pow_ne_zero 1 h.f11)) (pow_ne_zero 1 h.f12)) (pow_ne_zero 1 h.f13)) (pow_ne_zero 1 h.f14))
theorem Fn1_source (v N Z : K) : flatNumerator3 v N (N^2) Z = (Fn1 v N (N^2) Z) := by
  simp only [flatNumerator3,flatNumerator3part0,flatNumerator3part1,flatNumerator3part2,flatNumerator3part3,flatNumerator3part4,flatNumerator3part5,Fn1,Fn1part0,Fn1part1,Fn1part2,Fn1part3] <;> ring
theorem Fd1_source (v N Z : K) : flatDenominator3 v N (N^2) Z = (Fd1 v N (N^2) Z) := by
  simp only [flatDenominator3,flatDenominator3part0,flatDenominator3part1,Fd1,Fd1part0,Fd1part1] <;> ring
theorem En1_source (v N Z : K) : Recon.PolynomialCircuit.eval ![v,N,N^2,Z] originalNumerator11 = (En1 v N (N^2) Z) := by
  simp only [originalNumerator11,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,En1,En1part0] <;> ring
theorem Ed1_source (v N Z : K) : Recon.PolynomialCircuit.eval ![v,N,N^2,Z] originalDenominator11 = (Ed1 v N (N^2) Z) := by
  simp only [originalDenominator11,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Ed1,Ed1part0] <;> ring
theorem product1 (v N Z : K) (h : UpperRegular v N Z) : Holonomic.PhysicalSecondPrimitiveData811.originalPrimitive3 v N (N^2) Z * originalValue11 v N (N^2) Z = (Pn1 v N (N^2) Z)/(Pd1 v N (N^2) Z) := by
  rw [K811PhysicalOriginalFFlat03.source_flat v N (N^2) Z (K811PhysicalTerminalOriginalDomain.original_regular v N Z h),flatValue3,originalValue11,Fn1_source,Fd1_source,En1_source,Ed1_source,div_mul_div_comm]
  apply (div_eq_div_iff (mul_ne_zero (Fd1_ne v N Z h) (Ed1_ne v N Z h)) (Pd1_ne v N Z h)).mpr
  simp only [Fn1,Fn1part0,Fn1part1,Fn1part2,Fn1part3,Fd1,Fd1part0,Fd1part1,En1,En1part0,Ed1,Ed1part0,Pn1,Pn1part0,Pn1part1,Pn1part2,Pn1part3,Pd1,Pd1part0,Pd1part1] <;> ring
#print axioms product1
def Fn2part0 (v N Y Z : K) : K := (((((N^(2 : ℕ)*Z^(2 : ℕ))+((-1 : K)*v^(2 : ℕ)*N^(2 : ℕ)*Z^(2 : ℕ)))+(((-1 : K)*v^(2 : ℕ)*N^(4 : ℕ)*Z)+((-1 : K)*v^(2 : ℕ)*N^(4 : ℕ)*Z^(2 : ℕ))))+(((v^(4 : ℕ)*N^(4 : ℕ)*Z)+(v^(4 : ℕ)*N^(4 : ℕ)*Z^(2 : ℕ)))+((v^(4 : ℕ)*N^(6 : ℕ)*Z)+((-1 : K)*v^(6 : ℕ)*N^(6 : ℕ)*Z))))+(((((-1 : K)*v^(6 : ℕ)*N^(6 : ℕ)*Z^(2 : ℕ))+(v^(8 : ℕ)*N^(6 : ℕ)*Z^(2 : ℕ)))+((v^(8 : ℕ)*N^(8 : ℕ)*Z)+(v^(8 : ℕ)*N^(8 : ℕ)*Z^(2 : ℕ))))+((((-1 : K)*v^(10 : ℕ)*N^(8 : ℕ)*Z)+((-1 : K)*v^(10 : ℕ)*N^(8 : ℕ)*Z^(2 : ℕ)))+(((-1 : K)*v^(10 : ℕ)*N^(10 : ℕ)*Z)+(v^(12 : ℕ)*N^(10 : ℕ)*Z)))))
def Fn2 (v N Y Z : K) : K := Fn2part0 v N Y Z
def Fd2part0 (v N Y Z : K) : K := ((((-1 : K)*v^(12 : ℕ)*N^(10 : ℕ))+(((2 : K)*v^(12 : ℕ)*N^(10 : ℕ)*Z)+(v^(16 : ℕ)*N^(12 : ℕ))))+((((-1 : K)*v^(16 : ℕ)*N^(12 : ℕ)*Z)+((-2 : K)*v^(16 : ℕ)*N^(12 : ℕ)*Z^(2 : ℕ)))+(((-1 : K)*v^(20 : ℕ)*N^(14 : ℕ)*Z)+((2 : K)*v^(20 : ℕ)*N^(14 : ℕ)*Z^(2 : ℕ)))))
def Fd2 (v N Y Z : K) : K := Fd2part0 v N Y Z
def En2part0 (v N Y Z : K) : K := ((-1 : K)*v^(4 : ℕ)*N^(2 : ℕ))
def En2 (v N Y Z : K) : K := En2part0 v N Y Z
def Ed2part0 (v N Y Z : K) : K := (((1 : K))+((-1 : K)*v^(6 : ℕ)*N^(4 : ℕ)))
def Ed2 (v N Y Z : K) : K := Ed2part0 v N Y Z
def Pn2part0 (v N Y Z : K) : K := ((((N^(2 : ℕ)*Z^(2 : ℕ))+((-1 : K)*v^(2 : ℕ)*N^(2 : ℕ)*Z^(2 : ℕ)))+(((-1 : K)*v^(2 : ℕ)*N^(4 : ℕ)*Z)+((-1 : K)*v^(2 : ℕ)*N^(4 : ℕ)*Z^(2 : ℕ))))+(((v^(4 : ℕ)*N^(4 : ℕ)*Z)+(v^(4 : ℕ)*N^(4 : ℕ)*Z^(2 : ℕ)))+((v^(4 : ℕ)*N^(6 : ℕ)*Z)+((-1 : K)*v^(6 : ℕ)*N^(6 : ℕ)*Z))))
def Pn2 (v N Y Z : K) : K := Pn2part0 v N Y Z
def Pd2part0 (v N Y Z : K) : K := (((v^(8 : ℕ)*N^(8 : ℕ))+(((-2 : K)*v^(8 : ℕ)*N^(8 : ℕ)*Z)+((-1 : K)*v^(12 : ℕ)*N^(10 : ℕ))))+(((v^(12 : ℕ)*N^(10 : ℕ)*Z)+((2 : K)*v^(12 : ℕ)*N^(10 : ℕ)*Z^(2 : ℕ)))+((v^(16 : ℕ)*N^(12 : ℕ)*Z)+((-2 : K)*v^(16 : ℕ)*N^(12 : ℕ)*Z^(2 : ℕ)))))
def Pd2 (v N Y Z : K) : K := Pd2part0 v N Y Z
theorem Fd2_ne (v N Z : K) (h : UpperRegular v N Z) : (Fd2 v N (N^2) Z) ≠ 0 := by
  have he : (Fd2 v N (N^2) Z) = (1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor0)^10*(Recon.PolynomialCircuit.eval ![v,N,Z] factor1)^12*(Recon.PolynomialCircuit.eval ![v,N,Z] factor2)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor3)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor4)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor5)^1 := by simp only [Fd2,Fd2part0,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor0,factor1,factor2,factor3,factor4,factor5] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 10 h.f0)) (pow_ne_zero 12 h.f1)) (pow_ne_zero 1 h.f2)) (pow_ne_zero 1 h.f3)) (pow_ne_zero 1 h.f4)) (pow_ne_zero 1 h.f5))
theorem Ed2_ne (v N Z : K) (h : UpperRegular v N Z) : (Ed2 v N (N^2) Z) ≠ 0 := by
  have he : (Ed2 v N (N^2) Z) = (-1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor6)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor7)^1 := by simp only [Ed2,Ed2part0,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor6,factor7] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) ≠ 0) (pow_ne_zero 1 h.f6)) (pow_ne_zero 1 h.f7))
theorem Pd2_ne (v N Z : K) (h : UpperRegular v N Z) : (Pd2 v N (N^2) Z) ≠ 0 := by
  have he : (Pd2 v N (N^2) Z) = (-1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor0)^8*(Recon.PolynomialCircuit.eval ![v,N,Z] factor1)^8*(Recon.PolynomialCircuit.eval ![v,N,Z] factor2)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor3)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor4)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor5)^1 := by simp only [Pd2,Pd2part0,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor0,factor1,factor2,factor3,factor4,factor5] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) ≠ 0) (pow_ne_zero 8 h.f0)) (pow_ne_zero 8 h.f1)) (pow_ne_zero 1 h.f2)) (pow_ne_zero 1 h.f3)) (pow_ne_zero 1 h.f4)) (pow_ne_zero 1 h.f5))
theorem Fn2_source (v N Z : K) : flatNumerator4 v N (N^2) Z = (Fn2 v N (N^2) Z) := by
  simp only [flatNumerator4,flatNumerator4part0,Fn2,Fn2part0] <;> ring
theorem Fd2_source (v N Z : K) : flatDenominator4 v N (N^2) Z = (Fd2 v N (N^2) Z) := by
  simp only [flatDenominator4,flatDenominator4part0,Fd2,Fd2part0] <;> ring
theorem En2_source (v N Z : K) : Recon.PolynomialCircuit.eval ![v,N,N^2,Z] originalNumerator13 = (En2 v N (N^2) Z) := by
  simp only [originalNumerator13,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,En2,En2part0] <;> ring
theorem Ed2_source (v N Z : K) : Recon.PolynomialCircuit.eval ![v,N,N^2,Z] originalDenominator13 = (Ed2 v N (N^2) Z) := by
  simp only [originalDenominator13,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Ed2,Ed2part0] <;> ring
theorem product2 (v N Z : K) (h : UpperRegular v N Z) : Holonomic.PhysicalSecondPrimitiveData811.originalPrimitive4 v N (N^2) Z * originalValue13 v N (N^2) Z = (Pn2 v N (N^2) Z)/(Pd2 v N (N^2) Z) := by
  rw [K811PhysicalOriginalFFlat04.source_flat v N (N^2) Z (K811PhysicalTerminalOriginalDomain.original_regular v N Z h),flatValue4,originalValue13,Fn2_source,Fd2_source,En2_source,Ed2_source,div_mul_div_comm]
  apply (div_eq_div_iff (mul_ne_zero (Fd2_ne v N Z h) (Ed2_ne v N Z h)) (Pd2_ne v N Z h)).mpr
  simp only [Fn2,Fn2part0,Fd2,Fd2part0,En2,En2part0,Ed2,Ed2part0,Pn2,Pn2part0,Pd2,Pd2part0] <;> ring
#print axioms product2
def Fn3part0 (v N Y Z : K) : K := (((((N^(4 : ℕ)*Z^(2 : ℕ))+((-1 : K)*N^(6 : ℕ)*Z))+(((2 : K)*N^(6 : ℕ)*Z^(2 : ℕ))+((-2 : K)*v^(2 : ℕ)*N^(4 : ℕ)*Z)))+((((2 : K)*v^(2 : ℕ)*N^(4 : ℕ)*Z^(2 : ℕ))+(v^(2 : ℕ)*N^(6 : ℕ)*Z))+(((-6 : K)*v^(2 : ℕ)*N^(6 : ℕ)*Z^(2 : ℕ))+(v^(2 : ℕ)*N^(8 : ℕ)))))+(((((-1 : K)*v^(2 : ℕ)*N^(8 : ℕ)*Z)+((-2 : K)*v^(2 : ℕ)*N^(8 : ℕ)*Z^(2 : ℕ)))+(((2 : K)*v^(4 : ℕ)*N^(4 : ℕ)*Z)+((-3 : K)*v^(4 : ℕ)*N^(4 : ℕ)*Z^(2 : ℕ))))+((((2 : K)*v^(4 : ℕ)*N^(6 : ℕ))+(v^(4 : ℕ)*N^(6 : ℕ)*Z))+(((-3 : K)*v^(4 : ℕ)*N^(6 : ℕ)*Z^(2 : ℕ))+((-2 : K)*v^(4 : ℕ)*N^(8 : ℕ))))))
def Fn3part1 (v N Y Z : K) : K := ((((((2 : K)*v^(4 : ℕ)*N^(8 : ℕ)*Z)+((8 : K)*v^(4 : ℕ)*N^(8 : ℕ)*Z^(2 : ℕ)))+(((-1 : K)*v^(4 : ℕ)*N^(10 : ℕ))+((2 : K)*v^(4 : ℕ)*N^(10 : ℕ)*Z)))+((((-2 : K)*v^(6 : ℕ)*N^(6 : ℕ))+((-1 : K)*v^(6 : ℕ)*N^(6 : ℕ)*Z))+(((8 : K)*v^(6 : ℕ)*N^(6 : ℕ)*Z^(2 : ℕ))+((-3 : K)*v^(6 : ℕ)*N^(8 : ℕ)))))+(((((8 : K)*v^(6 : ℕ)*N^(8 : ℕ)*Z)+((-8 : K)*v^(6 : ℕ)*N^(8 : ℕ)*Z^(2 : ℕ)))+(((4 : K)*v^(6 : ℕ)*N^(10 : ℕ))+((-8 : K)*v^(6 : ℕ)*N^(10 : ℕ)*Z)))+((((-1 : K)*v^(8 : ℕ)*N^(6 : ℕ)*Z^(2 : ℕ))+((4 : K)*v^(8 : ℕ)*N^(8 : ℕ)))+(((-10 : K)*v^(8 : ℕ)*N^(8 : ℕ)*Z)+((-5 : K)*v^(8 : ℕ)*N^(10 : ℕ))))))
def Fn3part2 (v N Y Z : K) : K := ((((((8 : K)*v^(8 : ℕ)*N^(10 : ℕ)*Z)+(v^(10 : ℕ)*N^(8 : ℕ)*Z))+(((2 : K)*v^(10 : ℕ)*N^(8 : ℕ)*Z^(2 : ℕ))+((2 : K)*v^(10 : ℕ)*N^(10 : ℕ))))+((((-4 : K)*v^(10 : ℕ)*N^(10 : ℕ)*Z)+((8 : K)*v^(10 : ℕ)*N^(10 : ℕ)*Z^(2 : ℕ)))+((v^(10 : ℕ)*N^(12 : ℕ)*Z)+((-2 : K)*v^(10 : ℕ)*N^(12 : ℕ)*Z^(2 : ℕ)))))+(((((2 : K)*v^(12 : ℕ)*N^(10 : ℕ)*Z)+((-8 : K)*v^(12 : ℕ)*N^(10 : ℕ)*Z^(2 : ℕ)))+(((4 : K)*v^(12 : ℕ)*N^(12 : ℕ))+((-9 : K)*v^(12 : ℕ)*N^(12 : ℕ)*Z)))+((((2 : K)*v^(12 : ℕ)*N^(12 : ℕ)*Z^(2 : ℕ))+((-1 : K)*v^(12 : ℕ)*N^(14 : ℕ)))+(((2 : K)*v^(12 : ℕ)*N^(14 : ℕ)*Z)+((-4 : K)*v^(14 : ℕ)*N^(12 : ℕ))))))
def Fn3part3 (v N Y Z : K) : K := (((((9 : K)*v^(14 : ℕ)*N^(12 : ℕ)*Z)+((-2 : K)*v^(14 : ℕ)*N^(12 : ℕ)*Z^(2 : ℕ)))+((v^(14 : ℕ)*N^(14 : ℕ))+(((-2 : K)*v^(14 : ℕ)*N^(14 : ℕ)*Z)+((-1 : K)*v^(16 : ℕ)*N^(12 : ℕ)*Z))))+((((2 : K)*v^(16 : ℕ)*N^(12 : ℕ)*Z^(2 : ℕ))+((-1 : K)*v^(16 : ℕ)*N^(14 : ℕ)))+(((2 : K)*v^(16 : ℕ)*N^(14 : ℕ)*Z)+((v^(18 : ℕ)*N^(14 : ℕ))+((-2 : K)*v^(18 : ℕ)*N^(14 : ℕ)*Z)))))
def Fn3 (v N Y Z : K) : K := ((Fn3part0 v N Y Z+Fn3part1 v N Y Z)+(Fn3part2 v N Y Z+Fn3part3 v N Y Z))
def Fd3part0 (v N Y Z : K) : K := ((((((-1 : K)*v^(12 : ℕ)*N^(12 : ℕ))+((2 : K)*v^(12 : ℕ)*N^(12 : ℕ)*Z))+((v^(14 : ℕ)*N^(14 : ℕ))+((-2 : K)*v^(14 : ℕ)*N^(14 : ℕ)*Z)))+((((2 : K)*v^(16 : ℕ)*N^(14 : ℕ))+((-3 : K)*v^(16 : ℕ)*N^(14 : ℕ)*Z))+(((-2 : K)*v^(16 : ℕ)*N^(14 : ℕ)*Z^(2 : ℕ))+((-2 : K)*v^(18 : ℕ)*N^(16 : ℕ)))))+(((((3 : K)*v^(18 : ℕ)*N^(16 : ℕ)*Z)+((2 : K)*v^(18 : ℕ)*N^(16 : ℕ)*Z^(2 : ℕ)))+(((-1 : K)*v^(20 : ℕ)*N^(16 : ℕ))+((4 : K)*v^(20 : ℕ)*N^(16 : ℕ)*Z^(2 : ℕ))))+(((v^(22 : ℕ)*N^(18 : ℕ))+((-4 : K)*v^(22 : ℕ)*N^(18 : ℕ)*Z^(2 : ℕ)))+((v^(24 : ℕ)*N^(18 : ℕ)*Z)+((-2 : K)*v^(24 : ℕ)*N^(18 : ℕ)*Z^(2 : ℕ))))))
def Fd3part1 (v N Y Z : K) : K := (((-1 : K)*v^(26 : ℕ)*N^(20 : ℕ)*Z)+((2 : K)*v^(26 : ℕ)*N^(20 : ℕ)*Z^(2 : ℕ)))
def Fd3 (v N Y Z : K) : K := (Fd3part0 v N Y Z+Fd3part1 v N Y Z)
def En3part0 (v N Y Z : K) : K := ((v^(6 : ℕ)*N^(4 : ℕ))+((-1 : K)*v^(8 : ℕ)*N^(6 : ℕ)*Z))
def En3 (v N Y Z : K) : K := En3part0 v N Y Z
def Ed3part0 (v N Y Z : K) : K := ((((-1 : K)*Z)+(v^(2 : ℕ)*Z))+((v^(2 : ℕ)*N^(2 : ℕ))+((-1 : K)*v^(4 : ℕ)*N^(2 : ℕ))))
def Ed3 (v N Y Z : K) : K := Ed3part0 v N Y Z
def Pn3part0 (v N Y Z : K) : K := ((((((-1 : K)*N^(4 : ℕ)*Z)+(N^(6 : ℕ)))+(((-2 : K)*N^(6 : ℕ)*Z)+((2 : K)*v^(2 : ℕ)*N^(4 : ℕ))))+((((-2 : K)*v^(2 : ℕ)*N^(4 : ℕ)*Z)+((-2 : K)*v^(2 : ℕ)*N^(6 : ℕ)))+(((6 : K)*v^(2 : ℕ)*N^(6 : ℕ)*Z)+(v^(2 : ℕ)*N^(6 : ℕ)*Z^(2 : ℕ)))))+(((((-1 : K)*v^(2 : ℕ)*N^(8 : ℕ))+(v^(2 : ℕ)*N^(8 : ℕ)*Z))+(((2 : K)*v^(2 : ℕ)*N^(8 : ℕ)*Z^(2 : ℕ))+((-2 : K)*v^(4 : ℕ)*N^(4 : ℕ))))+((((3 : K)*v^(4 : ℕ)*N^(4 : ℕ)*Z)+((-3 : K)*v^(4 : ℕ)*N^(6 : ℕ)))+((v^(4 : ℕ)*N^(6 : ℕ)*Z)+((2 : K)*v^(4 : ℕ)*N^(6 : ℕ)*Z^(2 : ℕ))))))
def Pn3part1 (v N Y Z : K) : K := ((((((4 : K)*v^(4 : ℕ)*N^(8 : ℕ))+((-6 : K)*v^(4 : ℕ)*N^(8 : ℕ)*Z))+(((-6 : K)*v^(4 : ℕ)*N^(8 : ℕ)*Z^(2 : ℕ))+(v^(4 : ℕ)*N^(10 : ℕ)*Z)))+((((-2 : K)*v^(4 : ℕ)*N^(10 : ℕ)*Z^(2 : ℕ))+((4 : K)*v^(6 : ℕ)*N^(6 : ℕ)))+(((-6 : K)*v^(6 : ℕ)*N^(6 : ℕ)*Z)+((-3 : K)*v^(6 : ℕ)*N^(6 : ℕ)*Z^(2 : ℕ)))))+(((((-5 : K)*v^(6 : ℕ)*N^(8 : ℕ))+((11 : K)*v^(6 : ℕ)*N^(8 : ℕ)*Z))+(((-3 : K)*v^(6 : ℕ)*N^(8 : ℕ)*Z^(2 : ℕ))+((-4 : K)*v^(6 : ℕ)*N^(10 : ℕ)*Z)))+((((8 : K)*v^(6 : ℕ)*N^(10 : ℕ)*Z^(2 : ℕ))+(v^(8 : ℕ)*N^(6 : ℕ)*Z))+(((2 : K)*v^(8 : ℕ)*N^(8 : ℕ))+((-4 : K)*v^(8 : ℕ)*N^(8 : ℕ)*Z)))))
def Pn3part2 (v N Y Z : K) : K := ((((((8 : K)*v^(8 : ℕ)*N^(8 : ℕ)*Z^(2 : ℕ))+((5 : K)*v^(8 : ℕ)*N^(10 : ℕ)*Z))+(((-8 : K)*v^(8 : ℕ)*N^(10 : ℕ)*Z^(2 : ℕ))+((-2 : K)*v^(10 : ℕ)*N^(8 : ℕ)*Z)))+((((-1 : K)*v^(10 : ℕ)*N^(8 : ℕ)*Z^(2 : ℕ))+((4 : K)*v^(10 : ℕ)*N^(10 : ℕ)))+(((-10 : K)*v^(10 : ℕ)*N^(10 : ℕ)*Z)+((-1 : K)*v^(10 : ℕ)*N^(12 : ℕ)))))+(((((2 : K)*v^(10 : ℕ)*N^(12 : ℕ)*Z)+((-4 : K)*v^(12 : ℕ)*N^(10 : ℕ)))+(((8 : K)*v^(12 : ℕ)*N^(10 : ℕ)*Z)+((2 : K)*v^(12 : ℕ)*N^(10 : ℕ)*Z^(2 : ℕ))))+(((v^(12 : ℕ)*N^(12 : ℕ))+((-6 : K)*v^(12 : ℕ)*N^(12 : ℕ)*Z))+(((8 : K)*v^(12 : ℕ)*N^(12 : ℕ)*Z^(2 : ℕ))+(v^(12 : ℕ)*N^(14 : ℕ)*Z)))))
def Pn3part3 (v N Y Z : K) : K := (((((-2 : K)*v^(12 : ℕ)*N^(14 : ℕ)*Z^(2 : ℕ))+(((-1 : K)*v^(14 : ℕ)*N^(12 : ℕ))+((6 : K)*v^(14 : ℕ)*N^(12 : ℕ)*Z)))+(((-8 : K)*v^(14 : ℕ)*N^(12 : ℕ)*Z^(2 : ℕ))+(((-1 : K)*v^(14 : ℕ)*N^(14 : ℕ)*Z)+((2 : K)*v^(14 : ℕ)*N^(14 : ℕ)*Z^(2 : ℕ)))))+(((v^(16 : ℕ)*N^(12 : ℕ))+(((-2 : K)*v^(16 : ℕ)*N^(12 : ℕ)*Z)+(v^(16 : ℕ)*N^(14 : ℕ)*Z)))+(((-2 : K)*v^(16 : ℕ)*N^(14 : ℕ)*Z^(2 : ℕ))+(((-1 : K)*v^(18 : ℕ)*N^(14 : ℕ)*Z)+((2 : K)*v^(18 : ℕ)*N^(14 : ℕ)*Z^(2 : ℕ))))))
def Pn3 (v N Y Z : K) : K := ((Pn3part0 v N Y Z+Pn3part1 v N Y Z)+(Pn3part2 v N Y Z+Pn3part3 v N Y Z))
def Pd3part0 (v N Y Z : K) : K := ((((((-1 : K)*v^(6 : ℕ)*N^(8 : ℕ))+((2 : K)*v^(6 : ℕ)*N^(8 : ℕ)*Z))+((v^(8 : ℕ)*N^(8 : ℕ))+((-2 : K)*v^(8 : ℕ)*N^(8 : ℕ)*Z)))+(((v^(8 : ℕ)*N^(10 : ℕ))+((-2 : K)*v^(8 : ℕ)*N^(10 : ℕ)*Z))+((v^(10 : ℕ)*N^(10 : ℕ))+((-1 : K)*v^(10 : ℕ)*N^(10 : ℕ)*Z))))+(((((-2 : K)*v^(10 : ℕ)*N^(10 : ℕ)*Z^(2 : ℕ))+((-2 : K)*v^(12 : ℕ)*N^(10 : ℕ)))+(((3 : K)*v^(12 : ℕ)*N^(10 : ℕ)*Z)+((2 : K)*v^(12 : ℕ)*N^(10 : ℕ)*Z^(2 : ℕ))))+((((-2 : K)*v^(12 : ℕ)*N^(12 : ℕ))+((3 : K)*v^(12 : ℕ)*N^(12 : ℕ)*Z))+(((2 : K)*v^(12 : ℕ)*N^(12 : ℕ)*Z^(2 : ℕ))+(v^(14 : ℕ)*N^(12 : ℕ))))))
def Pd3part1 (v N Y Z : K) : K := (((((-3 : K)*v^(14 : ℕ)*N^(12 : ℕ)*Z)+(((2 : K)*v^(14 : ℕ)*N^(12 : ℕ)*Z^(2 : ℕ))+(v^(16 : ℕ)*N^(12 : ℕ))))+((((-4 : K)*v^(16 : ℕ)*N^(12 : ℕ)*Z^(2 : ℕ))+(v^(16 : ℕ)*N^(14 : ℕ)))+(((-4 : K)*v^(16 : ℕ)*N^(14 : ℕ)*Z^(2 : ℕ))+((-1 : K)*v^(18 : ℕ)*N^(14 : ℕ)))))+((((v^(18 : ℕ)*N^(14 : ℕ)*Z)+((2 : K)*v^(18 : ℕ)*N^(14 : ℕ)*Z^(2 : ℕ)))+(((-1 : K)*v^(20 : ℕ)*N^(14 : ℕ)*Z)+((2 : K)*v^(20 : ℕ)*N^(14 : ℕ)*Z^(2 : ℕ))))+((((-1 : K)*v^(20 : ℕ)*N^(16 : ℕ)*Z)+((2 : K)*v^(20 : ℕ)*N^(16 : ℕ)*Z^(2 : ℕ)))+((v^(22 : ℕ)*N^(16 : ℕ)*Z)+((-2 : K)*v^(22 : ℕ)*N^(16 : ℕ)*Z^(2 : ℕ))))))
def Pd3 (v N Y Z : K) : K := (Pd3part0 v N Y Z+Pd3part1 v N Y Z)
theorem Fd3_ne (v N Z : K) (h : UpperRegular v N Z) : (Fd3 v N (N^2) Z) ≠ 0 := by
  have he : (Fd3 v N (N^2) Z) = (1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor0)^12*(Recon.PolynomialCircuit.eval ![v,N,Z] factor1)^12*(Recon.PolynomialCircuit.eval ![v,N,Z] factor2)^2*(Recon.PolynomialCircuit.eval ![v,N,Z] factor3)^2*(Recon.PolynomialCircuit.eval ![v,N,Z] factor4)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor5)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor11)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor12)^1 := by simp only [Fd3,Fd3part0,Fd3part1,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor0,factor1,factor2,factor3,factor4,factor5,factor11,factor12] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 12 h.f0)) (pow_ne_zero 12 h.f1)) (pow_ne_zero 2 h.f2)) (pow_ne_zero 2 h.f3)) (pow_ne_zero 1 h.f4)) (pow_ne_zero 1 h.f5)) (pow_ne_zero 1 h.f11)) (pow_ne_zero 1 h.f12))
theorem Ed3_ne (v N Z : K) (h : UpperRegular v N Z) : (Ed3 v N (N^2) Z) ≠ 0 := by
  have he : (Ed3 v N (N^2) Z) = (-1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor13)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor14)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor16)^1 := by simp only [Ed3,Ed3part0,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor13,factor14,factor16] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) ≠ 0) (pow_ne_zero 1 h.f13)) (pow_ne_zero 1 h.f14)) (pow_ne_zero 1 h.f16))
theorem Pd3_ne (v N Z : K) (h : UpperRegular v N Z) : (Pd3 v N (N^2) Z) ≠ 0 := by
  have he : (Pd3 v N (N^2) Z) = (-1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor0)^8*(Recon.PolynomialCircuit.eval ![v,N,Z] factor1)^6*(Recon.PolynomialCircuit.eval ![v,N,Z] factor2)^2*(Recon.PolynomialCircuit.eval ![v,N,Z] factor3)^2*(Recon.PolynomialCircuit.eval ![v,N,Z] factor4)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor5)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor11)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor12)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor13)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor14)^1 := by simp only [Pd3,Pd3part0,Pd3part1,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor0,factor1,factor2,factor3,factor4,factor5,factor11,factor12,factor13,factor14] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) ≠ 0) (pow_ne_zero 8 h.f0)) (pow_ne_zero 6 h.f1)) (pow_ne_zero 2 h.f2)) (pow_ne_zero 2 h.f3)) (pow_ne_zero 1 h.f4)) (pow_ne_zero 1 h.f5)) (pow_ne_zero 1 h.f11)) (pow_ne_zero 1 h.f12)) (pow_ne_zero 1 h.f13)) (pow_ne_zero 1 h.f14))
theorem Fn3_source (v N Z : K) : flatNumerator5 v N (N^2) Z = (Fn3 v N (N^2) Z) := by
  simp only [flatNumerator5,flatNumerator5part0,flatNumerator5part1,flatNumerator5part2,flatNumerator5part3,flatNumerator5part4,flatNumerator5part5,Fn3,Fn3part0,Fn3part1,Fn3part2,Fn3part3] <;> ring
theorem Fd3_source (v N Z : K) : flatDenominator5 v N (N^2) Z = (Fd3 v N (N^2) Z) := by
  simp only [flatDenominator5,flatDenominator5part0,flatDenominator5part1,Fd3,Fd3part0,Fd3part1] <;> ring
theorem En3_source (v N Z : K) : Recon.PolynomialCircuit.eval ![v,N,N^2,Z] originalNumerator21 = (En3 v N (N^2) Z) := by
  simp only [originalNumerator21,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,En3,En3part0] <;> ring
theorem Ed3_source (v N Z : K) : Recon.PolynomialCircuit.eval ![v,N,N^2,Z] originalDenominator21 = (Ed3 v N (N^2) Z) := by
  simp only [originalDenominator21,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Ed3,Ed3part0] <;> ring
theorem product3 (v N Z : K) (h : UpperRegular v N Z) : Holonomic.PhysicalSecondPrimitiveData811.originalPrimitive5 v N (N^2) Z * originalValue21 v N (N^2) Z = (Pn3 v N (N^2) Z)/(Pd3 v N (N^2) Z) := by
  rw [K811PhysicalOriginalFFlat05.source_flat v N (N^2) Z (K811PhysicalTerminalOriginalDomain.original_regular v N Z h),flatValue5,originalValue21,Fn3_source,Fd3_source,En3_source,Ed3_source,div_mul_div_comm]
  apply (div_eq_div_iff (mul_ne_zero (Fd3_ne v N Z h) (Ed3_ne v N Z h)) (Pd3_ne v N Z h)).mpr
  simp only [Fn3,Fn3part0,Fn3part1,Fn3part2,Fn3part3,Fd3,Fd3part0,Fd3part1,En3,En3part0,Ed3,Ed3part0,Pn3,Pn3part0,Pn3part1,Pn3part2,Pn3part3,Pd3,Pd3part0,Pd3part1] <;> ring
#print axioms product3
def commonDpart0 (v N Y Z : K) : K := (((((v^(8 : ℕ)*N^(10 : ℕ))+((-2 : K)*v^(8 : ℕ)*N^(10 : ℕ)*Z))+(((-1 : K)*v^(10 : ℕ)*N^(10 : ℕ))+((2 : K)*v^(10 : ℕ)*N^(10 : ℕ)*Z)))+((((-1 : K)*v^(10 : ℕ)*N^(12 : ℕ))+((2 : K)*v^(10 : ℕ)*N^(12 : ℕ)*Z))+(((-1 : K)*v^(12 : ℕ)*N^(12 : ℕ))+(v^(12 : ℕ)*N^(12 : ℕ)*Z))))+(((((2 : K)*v^(12 : ℕ)*N^(12 : ℕ)*Z^(2 : ℕ))+((2 : K)*v^(14 : ℕ)*N^(12 : ℕ)))+(((-3 : K)*v^(14 : ℕ)*N^(12 : ℕ)*Z)+((-2 : K)*v^(14 : ℕ)*N^(12 : ℕ)*Z^(2 : ℕ))))+((((2 : K)*v^(14 : ℕ)*N^(14 : ℕ))+((-3 : K)*v^(14 : ℕ)*N^(14 : ℕ)*Z))+(((-2 : K)*v^(14 : ℕ)*N^(14 : ℕ)*Z^(2 : ℕ))+((-1 : K)*v^(16 : ℕ)*N^(14 : ℕ))))))
def commonDpart1 (v N Y Z : K) : K := (((((3 : K)*v^(16 : ℕ)*N^(14 : ℕ)*Z)+(((-2 : K)*v^(16 : ℕ)*N^(14 : ℕ)*Z^(2 : ℕ))+((-1 : K)*v^(18 : ℕ)*N^(14 : ℕ))))+((((4 : K)*v^(18 : ℕ)*N^(14 : ℕ)*Z^(2 : ℕ))+((-1 : K)*v^(18 : ℕ)*N^(16 : ℕ)))+(((4 : K)*v^(18 : ℕ)*N^(16 : ℕ)*Z^(2 : ℕ))+(v^(20 : ℕ)*N^(16 : ℕ)))))+(((((-1 : K)*v^(20 : ℕ)*N^(16 : ℕ)*Z)+((-2 : K)*v^(20 : ℕ)*N^(16 : ℕ)*Z^(2 : ℕ)))+((v^(22 : ℕ)*N^(16 : ℕ)*Z)+((-2 : K)*v^(22 : ℕ)*N^(16 : ℕ)*Z^(2 : ℕ))))+(((v^(22 : ℕ)*N^(18 : ℕ)*Z)+((-2 : K)*v^(22 : ℕ)*N^(18 : ℕ)*Z^(2 : ℕ)))+(((-1 : K)*v^(24 : ℕ)*N^(18 : ℕ)*Z)+((2 : K)*v^(24 : ℕ)*N^(18 : ℕ)*Z^(2 : ℕ))))))
def commonD (v N Y Z : K) : K := (commonDpart0 v N Y Z+commonDpart1 v N Y Z)
theorem commonD_ne (v N Z : K) (h : UpperRegular v N Z) : (commonD v N (N^2) Z) ≠ 0 := by
  have he : (commonD v N (N^2) Z) = (1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor0)^10*(Recon.PolynomialCircuit.eval ![v,N,Z] factor1)^8*(Recon.PolynomialCircuit.eval ![v,N,Z] factor2)^2*(Recon.PolynomialCircuit.eval ![v,N,Z] factor3)^2*(Recon.PolynomialCircuit.eval ![v,N,Z] factor4)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor5)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor11)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor12)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor13)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor14)^1 := by simp only [commonD,commonDpart0,commonDpart1,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor0,factor1,factor2,factor3,factor4,factor5,factor11,factor12,factor13,factor14] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 10 h.f0)) (pow_ne_zero 8 h.f1)) (pow_ne_zero 2 h.f2)) (pow_ne_zero 2 h.f3)) (pow_ne_zero 1 h.f4)) (pow_ne_zero 1 h.f5)) (pow_ne_zero 1 h.f11)) (pow_ne_zero 1 h.f12)) (pow_ne_zero 1 h.f13)) (pow_ne_zero 1 h.f14))
def multiplier0part0 (v N Y Z : K) : K := ((((-1 : K)*N^(2 : ℕ))+((v^(2 : ℕ)*N^(2 : ℕ))+(v^(2 : ℕ)*N^(4 : ℕ))))+(((-1 : K)*v^(6 : ℕ)*N^(4 : ℕ))+(((-1 : K)*v^(6 : ℕ)*N^(6 : ℕ))+(v^(8 : ℕ)*N^(6 : ℕ)))))
def multiplier0 (v N Y Z : K) : K := multiplier0part0 v N Y Z
theorem clearing0 (v N Z : K) : (Pd0 v N (N^2) Z)*(multiplier0 v N (N^2) Z) = (commonD v N (N^2) Z) := by
  simp only [Pd0,Pd0part0,multiplier0,multiplier0part0,commonD,commonDpart0,commonDpart1] <;> ring
def multiplier1part0 (v N Y Z : K) : K := (v^(2 : ℕ)*N^(2 : ℕ))
def multiplier1 (v N Y Z : K) : K := multiplier1part0 v N Y Z
theorem clearing1 (v N Z : K) : (Pd1 v N (N^2) Z)*(multiplier1 v N (N^2) Z) = (commonD v N (N^2) Z) := by
  simp only [Pd1,Pd1part0,Pd1part1,multiplier1,multiplier1part0,commonD,commonDpart0,commonDpart1] <;> ring
def multiplier2part0 (v N Y Z : K) : K := (((N^(2 : ℕ))+(((-1 : K)*v^(2 : ℕ)*N^(2 : ℕ))+((-1 : K)*v^(2 : ℕ)*N^(4 : ℕ))))+((v^(6 : ℕ)*N^(4 : ℕ))+((v^(6 : ℕ)*N^(6 : ℕ))+((-1 : K)*v^(8 : ℕ)*N^(6 : ℕ)))))
def multiplier2 (v N Y Z : K) : K := multiplier2part0 v N Y Z
theorem clearing2 (v N Z : K) : (Pd2 v N (N^2) Z)*(multiplier2 v N (N^2) Z) = (commonD v N (N^2) Z) := by
  simp only [Pd2,Pd2part0,multiplier2,multiplier2part0,commonD,commonDpart0,commonDpart1] <;> ring
def multiplier3part0 (v N Y Z : K) : K := ((-1 : K)*v^(2 : ℕ)*N^(2 : ℕ))
def multiplier3 (v N Y Z : K) : K := multiplier3part0 v N Y Z
theorem clearing3 (v N Z : K) : (Pd3 v N (N^2) Z)*(multiplier3 v N (N^2) Z) = (commonD v N (N^2) Z) := by
  simp only [Pd3,Pd3part0,Pd3part1,multiplier3,multiplier3part0,commonD,commonDpart0,commonDpart1] <;> ring
def targetN (v N Y Z : K) : K := (0 : K)
def targetDpart0 (v N Y Z : K) : K := ((1 : K))
def targetD (v N Y Z : K) : K := targetDpart0 v N Y Z
theorem targetD_ne (v N Z : K) (h : UpperRegular v N Z) : (targetD v N (N^2) Z) ≠ 0 := by
  have he : (targetD v N (N^2) Z) = (1 : K) := by simp only [targetD,targetDpart0,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons] <;> ring
  rw [he]
  exact (by norm_num : (1 : K) ≠ 0)
def targetMultiplierpart0 (v N Y Z : K) : K := (((((v^(8 : ℕ)*N^(10 : ℕ))+((-2 : K)*v^(8 : ℕ)*N^(10 : ℕ)*Z))+(((-1 : K)*v^(10 : ℕ)*N^(10 : ℕ))+((2 : K)*v^(10 : ℕ)*N^(10 : ℕ)*Z)))+((((-1 : K)*v^(10 : ℕ)*N^(12 : ℕ))+((2 : K)*v^(10 : ℕ)*N^(12 : ℕ)*Z))+(((-1 : K)*v^(12 : ℕ)*N^(12 : ℕ))+(v^(12 : ℕ)*N^(12 : ℕ)*Z))))+(((((2 : K)*v^(12 : ℕ)*N^(12 : ℕ)*Z^(2 : ℕ))+((2 : K)*v^(14 : ℕ)*N^(12 : ℕ)))+(((-3 : K)*v^(14 : ℕ)*N^(12 : ℕ)*Z)+((-2 : K)*v^(14 : ℕ)*N^(12 : ℕ)*Z^(2 : ℕ))))+((((2 : K)*v^(14 : ℕ)*N^(14 : ℕ))+((-3 : K)*v^(14 : ℕ)*N^(14 : ℕ)*Z))+(((-2 : K)*v^(14 : ℕ)*N^(14 : ℕ)*Z^(2 : ℕ))+((-1 : K)*v^(16 : ℕ)*N^(14 : ℕ))))))
def targetMultiplierpart1 (v N Y Z : K) : K := (((((3 : K)*v^(16 : ℕ)*N^(14 : ℕ)*Z)+(((-2 : K)*v^(16 : ℕ)*N^(14 : ℕ)*Z^(2 : ℕ))+((-1 : K)*v^(18 : ℕ)*N^(14 : ℕ))))+((((4 : K)*v^(18 : ℕ)*N^(14 : ℕ)*Z^(2 : ℕ))+((-1 : K)*v^(18 : ℕ)*N^(16 : ℕ)))+(((4 : K)*v^(18 : ℕ)*N^(16 : ℕ)*Z^(2 : ℕ))+(v^(20 : ℕ)*N^(16 : ℕ)))))+(((((-1 : K)*v^(20 : ℕ)*N^(16 : ℕ)*Z)+((-2 : K)*v^(20 : ℕ)*N^(16 : ℕ)*Z^(2 : ℕ)))+((v^(22 : ℕ)*N^(16 : ℕ)*Z)+((-2 : K)*v^(22 : ℕ)*N^(16 : ℕ)*Z^(2 : ℕ))))+(((v^(22 : ℕ)*N^(18 : ℕ)*Z)+((-2 : K)*v^(22 : ℕ)*N^(18 : ℕ)*Z^(2 : ℕ)))+(((-1 : K)*v^(24 : ℕ)*N^(18 : ℕ)*Z)+((2 : K)*v^(24 : ℕ)*N^(18 : ℕ)*Z^(2 : ℕ))))))
def targetMultiplier (v N Y Z : K) : K := (targetMultiplierpart0 v N Y Z+targetMultiplierpart1 v N Y Z)
theorem target_clearing (v N Z : K) : (targetD v N (N^2) Z)*(targetMultiplier v N (N^2) Z) = (commonD v N (N^2) Z) := by
  simp only [targetD,targetDpart0,targetMultiplier,targetMultiplierpart0,targetMultiplierpart1,commonD,commonDpart0,commonDpart1] <;> ring
theorem source_role (v N Z : K) (h : UpperRegular v N Z) : K811PhysicalTerminalSparse02.old_fluxSparse v N (N^2) Z = (targetN v N (N^2) Z)/(targetD v N (N^2) Z) := by
  unfold K811PhysicalTerminalSparse02.old_fluxSparse
  rw [product0 v N Z h,product1 v N Z h,product2 v N Z h,product3 v N Z h]
  have e0 := Holonomic.FirstFluxCommonDenominator.fraction (Pn0 v N (N^2) Z) (Pd0 v N (N^2) Z) (multiplier0 v N (N^2) Z) (commonD v N (N^2) Z) (Pd0_ne v N Z h) (commonD_ne v N Z h) (clearing0 v N Z)
  have e1 := Holonomic.FirstFluxCommonDenominator.fraction (Pn1 v N (N^2) Z) (Pd1 v N (N^2) Z) (multiplier1 v N (N^2) Z) (commonD v N (N^2) Z) (Pd1_ne v N Z h) (commonD_ne v N Z h) (clearing1 v N Z)
  have e2 := Holonomic.FirstFluxCommonDenominator.fraction (Pn2 v N (N^2) Z) (Pd2 v N (N^2) Z) (multiplier2 v N (N^2) Z) (commonD v N (N^2) Z) (Pd2_ne v N Z h) (commonD_ne v N Z h) (clearing2 v N Z)
  have e3 := Holonomic.FirstFluxCommonDenominator.fraction (Pn3 v N (N^2) Z) (Pd3 v N (N^2) Z) (multiplier3 v N (N^2) Z) (commonD v N (N^2) Z) (Pd3_ne v N Z h) (commonD_ne v N Z h) (clearing3 v N Z)
  rw [e0,e1,e2,e3]
  simp only [← add_div]
  have et := Holonomic.FirstFluxCommonDenominator.fraction (targetN v N (N^2) Z) (targetD v N (N^2) Z) (targetMultiplier v N (N^2) Z) (commonD v N (N^2) Z) (targetD_ne v N Z h) (commonD_ne v N Z h) (target_clearing v N Z)
  rw [et]
  congr 1
  simp only [targetN,targetMultiplier,targetMultiplierpart0,targetMultiplierpart1,Pn0,Pn0part0,multiplier0,multiplier0part0,Pn1,Pn1part0,Pn1part1,Pn1part2,Pn1part3,multiplier1,multiplier1part0,Pn2,Pn2part0,multiplier2,multiplier2part0,Pn3,Pn3part0,Pn3part1,Pn3part2,Pn3part3,multiplier3,multiplier3part0] <;> ring
#print axioms source_role
theorem signed_source_role (v N Z : K) (h : UpperRegular v N Z) : -(K811PhysicalTerminalSparse02.old_fluxSparse v N (N^2) Z) = Recon.PolynomialCircuit.eval ![v,N,Z] K811PhysicalTerminalBalances.p23 / Recon.PolynomialCircuit.eval ![v,N,Z] K811PhysicalTerminalBalances.p24 := by
  rw [source_role v N Z h,← neg_div]
  apply (div_eq_div_iff (targetD_ne v N Z h) (K811PhysicalTerminalBalances.denominator_ne24 v N Z h)).mpr
  simp only [targetN,targetD,targetDpart0,K811PhysicalTerminalBalances.p23,K811PhysicalTerminalBalances.p24,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three] <;> ring
#print axioms signed_source_role
end
end JonesRec.Skein.K811PhysicalTerminalOldFlux02
