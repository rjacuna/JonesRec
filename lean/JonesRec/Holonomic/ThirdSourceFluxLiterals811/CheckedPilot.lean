import JonesRec.Holonomic.ThirdSourceFluxLiterals811.Batch0
import JonesRec.Holonomic.ThirdSourceFluxCoefficientGuards811.Batch0
import JonesRec.Holonomic.ThirdSourceFluxCoefficientGuards811.Batch1
import JonesRec.Holonomic.ThirdSourceFluxCoefficientGuards811.Batch2
import JonesRec.Holonomic.ThirdSourceFluxCoefficientGuards811.Batch3
import JonesRec.Holonomic.ThirdSourceFluxOriginalGuards811.Batch1
namespace JonesRec.Holonomic.ThirdSourceFluxLiterals811
open Recon.RationalCircuit TargetClosureKernelGuards811
noncomputable section
variable {K : Type*} [Field K] [Algebra ℚ K]
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
namespace CheckedE0
theorem denominator0_ne (v N Z : K) (h : SourceRegular v N)
    (ho : ThirdSourceGuard811.TransportRegular v N Z) (hz : Z ≠ 0) :
    eval ![v,N,Z] ((.int (1)) : RExpr) ≠ 0 := by
  have he : eval ![v,N,Z] ((.int (1)) : RExpr)=Recon.PolynomialCircuit.eval ![v,N,Z] ThirdSourceFluxCoefficientGuards811.Den0 := by
    simp [ThirdSourceFluxCoefficientGuards811.Den0,eval,Recon.PolynomialCircuit.eval] <;> ring
  rw [he]
  exact ThirdSourceFluxCoefficientGuards811.Den0_ne v N Z h ho hz
theorem denominator1_ne (v N Z : K) (h : SourceRegular v N)
    (ho : ThirdSourceGuard811.TransportRegular v N Z) (hz : Z ≠ 0) :
    eval ![v,N,Z] ((.add (.add (.add (.mul (.int (-1)) (.pow (.var 2) 1)) (.mul (.int (1)) (.pow (.var 1) 2))) (.add (.mul (.int (2)) (.mul (.pow (.var 0) 2) (.pow (.var 2) 2))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1))) (.mul (.int (-1)) (.mul (.pow (.var 0) 4) (.pow (.var 2) 3)))))) (.add (.add (.mul (.mul (.int (2)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))) (.mul (.mul (.int (-2)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 3))))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))) (.add (.mul (.mul (.int (1)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 4))) (.mul (.mul (.int (-1)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 3))))))) : RExpr) ≠ 0 := by
  have he : eval ![v,N,Z] ((.add (.add (.add (.mul (.int (-1)) (.pow (.var 2) 1)) (.mul (.int (1)) (.pow (.var 1) 2))) (.add (.mul (.int (2)) (.mul (.pow (.var 0) 2) (.pow (.var 2) 2))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1))) (.mul (.int (-1)) (.mul (.pow (.var 0) 4) (.pow (.var 2) 3)))))) (.add (.add (.mul (.mul (.int (2)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))) (.mul (.mul (.int (-2)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 3))))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))) (.add (.mul (.mul (.int (1)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 4))) (.mul (.mul (.int (-1)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 3))))))) : RExpr)=Recon.PolynomialCircuit.eval ![v,N,Z] ThirdSourceFluxCoefficientGuards811.Den7 := by
    simp [ThirdSourceFluxCoefficientGuards811.Den7,eval,Recon.PolynomialCircuit.eval] <;> ring
  rw [he]
  exact ThirdSourceFluxCoefficientGuards811.Den7_ne v N Z h ho hz
theorem coefficient0_balance (v N Z : K) (h : SourceRegular v N)
    (ho : ThirdSourceGuard811.TransportRegular v N Z) (hz : Z ≠ 0) :
    eval ![v,N,Z] E0.coefficient0=eval ![v,N,Z] E0.balance0 := by
  have hd0 := denominator0_ne v N Z h ho hz
  have hd1 := denominator1_ne v N Z h ho hz
  have hc : eval ![v,N,Z] (.mul (.pow (.var 0) 2) (.pow (.var 1) 2) : RExpr) ≠ 0 := by
    simpa [eval] using mul_ne_zero (pow_ne_zero 2 h.v_ne) (pow_ne_zero 2 h.N_ne)
  apply E0.coefficient0_eq
  · simpa only [E0.coefficient0,Recon.RationalCircuit.Regular,true_and,and_true] using hd1
  · simp only [E0.balance0,Recon.RationalCircuit.Regular,true_and,and_true]
    repeat' first | assumption | constructor
theorem coefficient1_balance (v N Z : K) (h : SourceRegular v N)
    (ho : ThirdSourceGuard811.TransportRegular v N Z) (hz : Z ≠ 0) :
    eval ![v,N,Z] E0.coefficient1=eval ![v,N,Z] E0.balance1 := by
  have hd0 := denominator0_ne v N Z h ho hz
  have hd1 := denominator1_ne v N Z h ho hz
  have hc : eval ![v,N,Z] (.mul (.pow (.var 0) 2) (.pow (.var 1) 2) : RExpr) ≠ 0 := by
    simpa [eval] using mul_ne_zero (pow_ne_zero 2 h.v_ne) (pow_ne_zero 2 h.N_ne)
  apply E0.coefficient1_eq
  · simpa only [E0.coefficient1,Recon.RationalCircuit.Regular,true_and,and_true] using hd1
  · simp only [E0.balance1,Recon.RationalCircuit.Regular,true_and,and_true]
    repeat' first | assumption | constructor
theorem coefficient2_balance (v N Z : K) (h : SourceRegular v N)
    (ho : ThirdSourceGuard811.TransportRegular v N Z) (hz : Z ≠ 0) :
    eval ![v,N,Z] E0.coefficient2=eval ![v,N,Z] E0.balance2 := by
  have hd0 := denominator0_ne v N Z h ho hz
  have hd1 := denominator1_ne v N Z h ho hz
  have hc : eval ![v,N,Z] (.mul (.pow (.var 0) 2) (.pow (.var 1) 2) : RExpr) ≠ 0 := by
    simpa [eval] using mul_ne_zero (pow_ne_zero 2 h.v_ne) (pow_ne_zero 2 h.N_ne)
  apply E0.coefficient2_eq
  · simpa only [E0.coefficient2,Recon.RationalCircuit.Regular,true_and,and_true] using hd0
  · simp only [E0.balance2,Recon.RationalCircuit.Regular,true_and,and_true]
    repeat' first | assumption | constructor
end CheckedE0
def originalFlux0 (v N Y Z : K) : K := (eval ![v,N,Z] E0.coefficient0*Y^0 + eval ![v,N,Z] E0.coefficient1*Y^1 + eval ![v,N,Z] E0.coefficient2*Y^2)/Y
theorem actual_literal_flux0 (v N Y Z : K) (h : SourceRegular v N)
    (ho : ThirdSourceGuard811.TransportRegular v N Z) (hz : Z ≠ 0) (hy : Y ≠ 0) :
    originalFlux0 v N Y Z=eval ![v,N,Z] E0.linear*(Y-v^2*N^2)+
      eval ![v,N,Z] E0.zero*(1/Y-1/(v^2*N^2)) := by
  have hp0 : eval ![v,N,Z] E0.coefficient0=eval ![v,N,Z] E0.zero := by
    simpa [E0.balance0,E0.linear,E0.zero,eval,div_eq_mul_inv] using CheckedE0.coefficient0_balance v N Z h ho hz
  have hp1 : eval ![v,N,Z] E0.coefficient1=-(eval ![v,N,Z] E0.linear*(v^2*N^2)+eval ![v,N,Z] E0.zero/(v^2*N^2)) := by
    simpa [E0.balance1,E0.linear,E0.zero,eval,div_eq_mul_inv] using CheckedE0.coefficient1_balance v N Z h ho hz
  have hp2 : eval ![v,N,Z] E0.coefficient2=eval ![v,N,Z] E0.linear := by
    simpa [E0.balance2,E0.linear,E0.zero,eval,div_eq_mul_inv] using CheckedE0.coefficient2_balance v N Z h ho hz
  simp only [originalFlux0,hp0,hp1,hp2]
  have hc : v^2*N^2 ≠ 0 := mul_ne_zero (pow_ne_zero _ h.v_ne) (pow_ne_zero _ h.N_ne)
  generalize eval ![v,N,Z] E0.linear = a
  generalize eval ![v,N,Z] E0.zero = b
  field_simp [h.v_ne,h.N_ne,hc,hy] <;> ring
namespace CheckedE1
theorem denominator0_ne (v N Z : K) (h : SourceRegular v N)
    (ho : ThirdSourceGuard811.TransportRegular v N Z) (hz : Z ≠ 0) :
    eval ![v,N,Z] ((.int (1)) : RExpr) ≠ 0 := by
  have he : eval ![v,N,Z] ((.int (1)) : RExpr)=Recon.PolynomialCircuit.eval ![v,N,Z] ThirdSourceFluxCoefficientGuards811.Den0 := by
    simp [ThirdSourceFluxCoefficientGuards811.Den0,eval,Recon.PolynomialCircuit.eval] <;> ring
  rw [he]
  exact ThirdSourceFluxCoefficientGuards811.Den0_ne v N Z h ho hz
theorem denominator1_ne (v N Z : K) (h : SourceRegular v N)
    (ho : ThirdSourceGuard811.TransportRegular v N Z) (hz : Z ≠ 0) :
    eval ![v,N,Z] ((.add (.add (.add (.add (.mul (.int (1)) (.pow (.var 2) 1)) (.mul (.int (-1)) (.pow (.var 1) 2))) (.add (.mul (.int (-2)) (.mul (.pow (.var 0) 2) (.pow (.var 2) 2))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1))) (.mul (.int (1)) (.mul (.pow (.var 0) 4) (.pow (.var 2) 3)))))) (.add (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2))) (.add (.mul (.mul (.int (1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))) (.mul (.mul (.int (2)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 3))))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))) (.mul (.int (1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 6))))))) (.add (.add (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 4))) (.mul (.mul (.int (2)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2)))) (.add (.mul (.mul (.int (1)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 3))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 3)))))) (.add (.add (.mul (.mul (.int (2)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 2))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 1))) (.mul (.mul (.int (-2)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 3))))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 2))) (.add (.mul (.mul (.int (1)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 4))) (.mul (.mul (.int (-1)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 3)))))))) : RExpr) ≠ 0 := by
  have he : eval ![v,N,Z] ((.add (.add (.add (.add (.mul (.int (1)) (.pow (.var 2) 1)) (.mul (.int (-1)) (.pow (.var 1) 2))) (.add (.mul (.int (-2)) (.mul (.pow (.var 0) 2) (.pow (.var 2) 2))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1))) (.mul (.int (1)) (.mul (.pow (.var 0) 4) (.pow (.var 2) 3)))))) (.add (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2))) (.add (.mul (.mul (.int (1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))) (.mul (.mul (.int (2)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 3))))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))) (.mul (.int (1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 6))))))) (.add (.add (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 4))) (.mul (.mul (.int (2)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2)))) (.add (.mul (.mul (.int (1)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 3))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 3)))))) (.add (.add (.mul (.mul (.int (2)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 2))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 1))) (.mul (.mul (.int (-2)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 3))))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 2))) (.add (.mul (.mul (.int (1)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 4))) (.mul (.mul (.int (-1)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 3)))))))) : RExpr)=Recon.PolynomialCircuit.eval ![v,N,Z] ThirdSourceFluxCoefficientGuards811.Den41 := by
    simp [ThirdSourceFluxCoefficientGuards811.Den41,eval,Recon.PolynomialCircuit.eval] <;> ring
  rw [he]
  exact ThirdSourceFluxCoefficientGuards811.Den41_ne v N Z h ho hz
theorem coefficient0_balance (v N Z : K) (h : SourceRegular v N)
    (ho : ThirdSourceGuard811.TransportRegular v N Z) (hz : Z ≠ 0) :
    eval ![v,N,Z] E1.coefficient0=eval ![v,N,Z] E1.balance0 := by
  have hd0 := denominator0_ne v N Z h ho hz
  have hd1 := denominator1_ne v N Z h ho hz
  have hc : eval ![v,N,Z] (.mul (.pow (.var 0) 2) (.pow (.var 1) 2) : RExpr) ≠ 0 := by
    simpa [eval] using mul_ne_zero (pow_ne_zero 2 h.v_ne) (pow_ne_zero 2 h.N_ne)
  apply E1.coefficient0_eq
  · simpa only [E1.coefficient0,Recon.RationalCircuit.Regular,true_and,and_true] using hd1
  · simp only [E1.balance0,Recon.RationalCircuit.Regular,true_and,and_true]
    repeat' first | assumption | constructor
theorem coefficient1_balance (v N Z : K) (h : SourceRegular v N)
    (ho : ThirdSourceGuard811.TransportRegular v N Z) (hz : Z ≠ 0) :
    eval ![v,N,Z] E1.coefficient1=eval ![v,N,Z] E1.balance1 := by
  have hd0 := denominator0_ne v N Z h ho hz
  have hd1 := denominator1_ne v N Z h ho hz
  have hc : eval ![v,N,Z] (.mul (.pow (.var 0) 2) (.pow (.var 1) 2) : RExpr) ≠ 0 := by
    simpa [eval] using mul_ne_zero (pow_ne_zero 2 h.v_ne) (pow_ne_zero 2 h.N_ne)
  apply E1.coefficient1_eq
  · simpa only [E1.coefficient1,Recon.RationalCircuit.Regular,true_and,and_true] using hd1
  · simp only [E1.balance1,Recon.RationalCircuit.Regular,true_and,and_true]
    repeat' first | assumption | constructor
theorem coefficient2_balance (v N Z : K) (h : SourceRegular v N)
    (ho : ThirdSourceGuard811.TransportRegular v N Z) (hz : Z ≠ 0) :
    eval ![v,N,Z] E1.coefficient2=eval ![v,N,Z] E1.balance2 := by
  have hd0 := denominator0_ne v N Z h ho hz
  have hd1 := denominator1_ne v N Z h ho hz
  have hc : eval ![v,N,Z] (.mul (.pow (.var 0) 2) (.pow (.var 1) 2) : RExpr) ≠ 0 := by
    simpa [eval] using mul_ne_zero (pow_ne_zero 2 h.v_ne) (pow_ne_zero 2 h.N_ne)
  apply E1.coefficient2_eq
  · simpa only [E1.coefficient2,Recon.RationalCircuit.Regular,true_and,and_true] using hd0
  · simp only [E1.balance2,Recon.RationalCircuit.Regular,true_and,and_true]
    repeat' first | assumption | constructor
end CheckedE1
def originalFlux1 (v N Y Z : K) : K := (eval ![v,N,Z] E1.coefficient0*Y^0 + eval ![v,N,Z] E1.coefficient1*Y^1 + eval ![v,N,Z] E1.coefficient2*Y^2)/Y
theorem actual_literal_flux1 (v N Y Z : K) (h : SourceRegular v N)
    (ho : ThirdSourceGuard811.TransportRegular v N Z) (hz : Z ≠ 0) (hy : Y ≠ 0) :
    originalFlux1 v N Y Z=eval ![v,N,Z] E1.linear*(Y-v^2*N^2)+
      eval ![v,N,Z] E1.zero*(1/Y-1/(v^2*N^2)) := by
  have hp0 : eval ![v,N,Z] E1.coefficient0=eval ![v,N,Z] E1.zero := by
    simpa [E1.balance0,E1.linear,E1.zero,eval,div_eq_mul_inv] using CheckedE1.coefficient0_balance v N Z h ho hz
  have hp1 : eval ![v,N,Z] E1.coefficient1=-(eval ![v,N,Z] E1.linear*(v^2*N^2)+eval ![v,N,Z] E1.zero/(v^2*N^2)) := by
    simpa [E1.balance1,E1.linear,E1.zero,eval,div_eq_mul_inv] using CheckedE1.coefficient1_balance v N Z h ho hz
  have hp2 : eval ![v,N,Z] E1.coefficient2=eval ![v,N,Z] E1.linear := by
    simpa [E1.balance2,E1.linear,E1.zero,eval,div_eq_mul_inv] using CheckedE1.coefficient2_balance v N Z h ho hz
  simp only [originalFlux1,hp0,hp1,hp2]
  have hc : v^2*N^2 ≠ 0 := mul_ne_zero (pow_ne_zero _ h.v_ne) (pow_ne_zero _ h.N_ne)
  generalize eval ![v,N,Z] E1.linear = a
  generalize eval ![v,N,Z] E1.zero = b
  field_simp [h.v_ne,h.N_ne,hc,hy] <;> ring
namespace CheckedE2
theorem denominator0_ne (v N Z : K) (h : SourceRegular v N)
    (ho : ThirdSourceGuard811.TransportRegular v N Z) (hz : Z ≠ 0) :
    eval ![v,N,Z] ((.int (1)) : RExpr) ≠ 0 := by
  have he : eval ![v,N,Z] ((.int (1)) : RExpr)=Recon.PolynomialCircuit.eval ![v,N,Z] ThirdSourceFluxCoefficientGuards811.Den0 := by
    simp [ThirdSourceFluxCoefficientGuards811.Den0,eval,Recon.PolynomialCircuit.eval] <;> ring
  rw [he]
  exact ThirdSourceFluxCoefficientGuards811.Den0_ne v N Z h ho hz
theorem denominator1_ne (v N Z : K) (h : SourceRegular v N)
    (ho : ThirdSourceGuard811.TransportRegular v N Z) (hz : Z ≠ 0) :
    eval ![v,N,Z] ((.add (.add (.add (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 2) (.pow (.var 2) 1))) (.mul (.int (1)) (.mul (.pow (.var 0) 2) (.pow (.var 1) 2)))) (.add (.mul (.int (2)) (.mul (.pow (.var 0) 4) (.pow (.var 2) 2))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1))) (.mul (.int (-1)) (.mul (.pow (.var 0) 6) (.pow (.var 2) 3)))))) (.add (.add (.mul (.mul (.int (2)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))) (.mul (.mul (.int (-2)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 3))))) (.add (.mul (.mul (.int (1)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))) (.mul (.int (-1)) (.mul (.pow (.var 0) 8) (.pow (.var 1) 6))))))) (.add (.add (.add (.mul (.mul (.int (1)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 4))) (.mul (.mul (.int (-2)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2)))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 3))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 3)))))) (.add (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 2))) (.add (.mul (.mul (.int (1)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 1))) (.mul (.mul (.int (2)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 3))))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 2))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 16)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 4))) (.mul (.mul (.int (1)) (.pow (.var 0) 16)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 3)))))))) : RExpr) ≠ 0 := by
  have he : eval ![v,N,Z] ((.add (.add (.add (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 2) (.pow (.var 2) 1))) (.mul (.int (1)) (.mul (.pow (.var 0) 2) (.pow (.var 1) 2)))) (.add (.mul (.int (2)) (.mul (.pow (.var 0) 4) (.pow (.var 2) 2))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1))) (.mul (.int (-1)) (.mul (.pow (.var 0) 6) (.pow (.var 2) 3)))))) (.add (.add (.mul (.mul (.int (2)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))) (.mul (.mul (.int (-2)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 3))))) (.add (.mul (.mul (.int (1)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))) (.mul (.int (-1)) (.mul (.pow (.var 0) 8) (.pow (.var 1) 6))))))) (.add (.add (.add (.mul (.mul (.int (1)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 4))) (.mul (.mul (.int (-2)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2)))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 3))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 3)))))) (.add (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 2))) (.add (.mul (.mul (.int (1)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 1))) (.mul (.mul (.int (2)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 3))))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 2))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 16)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 4))) (.mul (.mul (.int (1)) (.pow (.var 0) 16)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 3)))))))) : RExpr)=Recon.PolynomialCircuit.eval ![v,N,Z] ThirdSourceFluxCoefficientGuards811.Den52 := by
    simp [ThirdSourceFluxCoefficientGuards811.Den52,eval,Recon.PolynomialCircuit.eval] <;> ring
  rw [he]
  exact ThirdSourceFluxCoefficientGuards811.Den52_ne v N Z h ho hz
theorem denominator2_ne (v N Z : K) (h : SourceRegular v N)
    (ho : ThirdSourceGuard811.TransportRegular v N Z) (hz : Z ≠ 0) :
    eval ![v,N,Z] ((.add (.add (.add (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1))) (.mul (.int (1)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 4)))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 3)))))) (.add (.add (.mul (.mul (.int (2)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))) (.mul (.mul (.int (-2)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 3))))) (.add (.mul (.mul (.int (1)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 2))) (.mul (.int (-1)) (.mul (.pow (.var 0) 10) (.pow (.var 1) 8))))))) (.add (.add (.add (.mul (.mul (.int (1)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 4))) (.mul (.mul (.int (-2)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 2)))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 3))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 3)))))) (.add (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 2))) (.add (.mul (.mul (.int (1)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 1))) (.mul (.mul (.int (2)) (.pow (.var 0) 16)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 3))))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 16)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 2))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 18)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 4))) (.mul (.mul (.int (1)) (.pow (.var 0) 18)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 3)))))))) : RExpr) ≠ 0 := by
  have he : eval ![v,N,Z] ((.add (.add (.add (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1))) (.mul (.int (1)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 4)))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 3)))))) (.add (.add (.mul (.mul (.int (2)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))) (.mul (.mul (.int (-2)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 3))))) (.add (.mul (.mul (.int (1)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 2))) (.mul (.int (-1)) (.mul (.pow (.var 0) 10) (.pow (.var 1) 8))))))) (.add (.add (.add (.mul (.mul (.int (1)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 4))) (.mul (.mul (.int (-2)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 2)))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 3))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 3)))))) (.add (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 2))) (.add (.mul (.mul (.int (1)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 1))) (.mul (.mul (.int (2)) (.pow (.var 0) 16)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 3))))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 16)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 2))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 18)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 4))) (.mul (.mul (.int (1)) (.pow (.var 0) 18)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 3)))))))) : RExpr)=Recon.PolynomialCircuit.eval ![v,N,Z] ThirdSourceFluxOriginalGuards811.Den24 := by
    simp [ThirdSourceFluxOriginalGuards811.Den24,eval,Recon.PolynomialCircuit.eval] <;> ring
  rw [he]
  exact ThirdSourceFluxOriginalGuards811.Den24_ne v N Z h ho hz
theorem coefficient0_balance (v N Z : K) (h : SourceRegular v N)
    (ho : ThirdSourceGuard811.TransportRegular v N Z) (hz : Z ≠ 0) :
    eval ![v,N,Z] E2.coefficient0=eval ![v,N,Z] E2.balance0 := by
  have hd0 := denominator0_ne v N Z h ho hz
  have hd1 := denominator1_ne v N Z h ho hz
  have hd2 := denominator2_ne v N Z h ho hz
  have hc : eval ![v,N,Z] (.mul (.pow (.var 0) 2) (.pow (.var 1) 2) : RExpr) ≠ 0 := by
    simpa [eval] using mul_ne_zero (pow_ne_zero 2 h.v_ne) (pow_ne_zero 2 h.N_ne)
  apply E2.coefficient0_eq
  · simpa only [E2.coefficient0,Recon.RationalCircuit.Regular,true_and,and_true] using hd1
  · simp only [E2.balance0,Recon.RationalCircuit.Regular,true_and,and_true]
    repeat' first | assumption | constructor
theorem coefficient1_balance (v N Z : K) (h : SourceRegular v N)
    (ho : ThirdSourceGuard811.TransportRegular v N Z) (hz : Z ≠ 0) :
    eval ![v,N,Z] E2.coefficient1=eval ![v,N,Z] E2.balance1 := by
  have hd0 := denominator0_ne v N Z h ho hz
  have hd1 := denominator1_ne v N Z h ho hz
  have hd2 := denominator2_ne v N Z h ho hz
  have hc : eval ![v,N,Z] (.mul (.pow (.var 0) 2) (.pow (.var 1) 2) : RExpr) ≠ 0 := by
    simpa [eval] using mul_ne_zero (pow_ne_zero 2 h.v_ne) (pow_ne_zero 2 h.N_ne)
  apply E2.coefficient1_eq
  · simpa only [E2.coefficient1,Recon.RationalCircuit.Regular,true_and,and_true] using hd2
  · simp only [E2.balance1,Recon.RationalCircuit.Regular,true_and,and_true]
    repeat' first | assumption | constructor
theorem coefficient2_balance (v N Z : K) (h : SourceRegular v N)
    (ho : ThirdSourceGuard811.TransportRegular v N Z) (hz : Z ≠ 0) :
    eval ![v,N,Z] E2.coefficient2=eval ![v,N,Z] E2.balance2 := by
  have hd0 := denominator0_ne v N Z h ho hz
  have hd1 := denominator1_ne v N Z h ho hz
  have hd2 := denominator2_ne v N Z h ho hz
  have hc : eval ![v,N,Z] (.mul (.pow (.var 0) 2) (.pow (.var 1) 2) : RExpr) ≠ 0 := by
    simpa [eval] using mul_ne_zero (pow_ne_zero 2 h.v_ne) (pow_ne_zero 2 h.N_ne)
  apply E2.coefficient2_eq
  · simpa only [E2.coefficient2,Recon.RationalCircuit.Regular,true_and,and_true] using hd0
  · simp only [E2.balance2,Recon.RationalCircuit.Regular,true_and,and_true]
    repeat' first | assumption | constructor
end CheckedE2
def originalFlux2 (v N Y Z : K) : K := (eval ![v,N,Z] E2.coefficient0*Y^0 + eval ![v,N,Z] E2.coefficient1*Y^1 + eval ![v,N,Z] E2.coefficient2*Y^2)/Y
theorem actual_literal_flux2 (v N Y Z : K) (h : SourceRegular v N)
    (ho : ThirdSourceGuard811.TransportRegular v N Z) (hz : Z ≠ 0) (hy : Y ≠ 0) :
    originalFlux2 v N Y Z=eval ![v,N,Z] E2.linear*(Y-v^2*N^2)+
      eval ![v,N,Z] E2.zero*(1/Y-1/(v^2*N^2)) := by
  have hp0 : eval ![v,N,Z] E2.coefficient0=eval ![v,N,Z] E2.zero := by
    simpa [E2.balance0,E2.linear,E2.zero,eval,div_eq_mul_inv] using CheckedE2.coefficient0_balance v N Z h ho hz
  have hp1 : eval ![v,N,Z] E2.coefficient1=-(eval ![v,N,Z] E2.linear*(v^2*N^2)+eval ![v,N,Z] E2.zero/(v^2*N^2)) := by
    simpa [E2.balance1,E2.linear,E2.zero,eval,div_eq_mul_inv] using CheckedE2.coefficient1_balance v N Z h ho hz
  have hp2 : eval ![v,N,Z] E2.coefficient2=eval ![v,N,Z] E2.linear := by
    simpa [E2.balance2,E2.linear,E2.zero,eval,div_eq_mul_inv] using CheckedE2.coefficient2_balance v N Z h ho hz
  simp only [originalFlux2,hp0,hp1,hp2]
  have hc : v^2*N^2 ≠ 0 := mul_ne_zero (pow_ne_zero _ h.v_ne) (pow_ne_zero _ h.N_ne)
  generalize eval ![v,N,Z] E2.linear = a
  generalize eval ![v,N,Z] E2.zero = b
  field_simp [h.v_ne,h.N_ne,hc,hy] <;> ring
namespace CheckedE3
theorem denominator0_ne (v N Z : K) (h : SourceRegular v N)
    (ho : ThirdSourceGuard811.TransportRegular v N Z) (hz : Z ≠ 0) :
    eval ![v,N,Z] ((.int (1)) : RExpr) ≠ 0 := by
  have he : eval ![v,N,Z] ((.int (1)) : RExpr)=Recon.PolynomialCircuit.eval ![v,N,Z] ThirdSourceFluxCoefficientGuards811.Den0 := by
    simp [ThirdSourceFluxCoefficientGuards811.Den0,eval,Recon.PolynomialCircuit.eval] <;> ring
  rw [he]
  exact ThirdSourceFluxCoefficientGuards811.Den0_ne v N Z h ho hz
theorem denominator1_ne (v N Z : K) (h : SourceRegular v N)
    (ho : ThirdSourceGuard811.TransportRegular v N Z) (hz : Z ≠ 0) :
    eval ![v,N,Z] ((.add (.add (.add (.add (.add (.mul (.int (1)) (.pow (.var 2) 1)) (.mul (.int (-1)) (.pow (.var 1) 2))) (.add (.mul (.int (-2)) (.mul (.pow (.var 0) 2) (.pow (.var 2) 2))) (.mul (.mul (.int (2)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1))))) (.add (.add (.mul (.int (1)) (.mul (.pow (.var 0) 4) (.pow (.var 2) 3))) (.mul (.mul (.int (-2)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2)))) (.add (.mul (.mul (.int (1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))) (.mul (.mul (.int (2)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 3)))))) (.add (.add (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))) (.mul (.mul (.int (-2)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2)))) (.add (.mul (.int (2)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 6))) (.mul (.mul (.int (-1)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 4))))) (.add (.add (.mul (.mul (.int (4)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))) (.mul (.mul (.int (1)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 3)))) (.add (.mul (.mul (.int (-4)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))) (.mul (.mul (.int (-2)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 3))))))) (.add (.add (.add (.add (.mul (.mul (.int (4)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 2))) (.mul (.mul (.int (-2)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 1)))) (.add (.mul (.mul (.int (-4)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 3))) (.mul (.mul (.int (1)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 1))))) (.add (.add (.mul (.mul (.int (4)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 2))) (.mul (.int (-1)) (.mul (.pow (.var 0) 12) (.pow (.var 1) 10)))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 4))) (.mul (.mul (.int (-2)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 2)))))) (.add (.add (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 3))) (.mul (.mul (.int (2)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 1)))) (.add (.mul (.mul (.int (1)) (.pow (.var 0) 16)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 3))) (.mul (.mul (.int (-2)) (.pow (.var 0) 16)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 2))))) (.add (.add (.mul (.mul (.int (1)) (.pow (.var 0) 16)) (.mul (.pow (.var 1) 12) (.pow (.var 2) 1))) (.mul (.mul (.int (2)) (.pow (.var 0) 18)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 3)))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 18)) (.mul (.pow (.var 1) 12) (.pow (.var 2) 2))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 20)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 4))) (.mul (.mul (.int (1)) (.pow (.var 0) 20)) (.mul (.pow (.var 1) 12) (.pow (.var 2) 3))))))))) : RExpr) ≠ 0 := by
  have he : eval ![v,N,Z] ((.add (.add (.add (.add (.add (.mul (.int (1)) (.pow (.var 2) 1)) (.mul (.int (-1)) (.pow (.var 1) 2))) (.add (.mul (.int (-2)) (.mul (.pow (.var 0) 2) (.pow (.var 2) 2))) (.mul (.mul (.int (2)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1))))) (.add (.add (.mul (.int (1)) (.mul (.pow (.var 0) 4) (.pow (.var 2) 3))) (.mul (.mul (.int (-2)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2)))) (.add (.mul (.mul (.int (1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))) (.mul (.mul (.int (2)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 3)))))) (.add (.add (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))) (.mul (.mul (.int (-2)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2)))) (.add (.mul (.int (2)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 6))) (.mul (.mul (.int (-1)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 4))))) (.add (.add (.mul (.mul (.int (4)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))) (.mul (.mul (.int (1)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 3)))) (.add (.mul (.mul (.int (-4)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))) (.mul (.mul (.int (-2)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 3))))))) (.add (.add (.add (.add (.mul (.mul (.int (4)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 2))) (.mul (.mul (.int (-2)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 1)))) (.add (.mul (.mul (.int (-4)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 3))) (.mul (.mul (.int (1)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 1))))) (.add (.add (.mul (.mul (.int (4)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 2))) (.mul (.int (-1)) (.mul (.pow (.var 0) 12) (.pow (.var 1) 10)))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 4))) (.mul (.mul (.int (-2)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 2)))))) (.add (.add (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 3))) (.mul (.mul (.int (2)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 1)))) (.add (.mul (.mul (.int (1)) (.pow (.var 0) 16)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 3))) (.mul (.mul (.int (-2)) (.pow (.var 0) 16)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 2))))) (.add (.add (.mul (.mul (.int (1)) (.pow (.var 0) 16)) (.mul (.pow (.var 1) 12) (.pow (.var 2) 1))) (.mul (.mul (.int (2)) (.pow (.var 0) 18)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 3)))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 18)) (.mul (.pow (.var 1) 12) (.pow (.var 2) 2))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 20)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 4))) (.mul (.mul (.int (1)) (.pow (.var 0) 20)) (.mul (.pow (.var 1) 12) (.pow (.var 2) 3))))))))) : RExpr)=Recon.PolynomialCircuit.eval ![v,N,Z] ThirdSourceFluxCoefficientGuards811.Den80 := by
    simp [ThirdSourceFluxCoefficientGuards811.Den80,eval,Recon.PolynomialCircuit.eval] <;> ring
  rw [he]
  exact ThirdSourceFluxCoefficientGuards811.Den80_ne v N Z h ho hz
theorem coefficient0_balance (v N Z : K) (h : SourceRegular v N)
    (ho : ThirdSourceGuard811.TransportRegular v N Z) (hz : Z ≠ 0) :
    eval ![v,N,Z] E3.coefficient0=eval ![v,N,Z] E3.balance0 := by
  have hd0 := denominator0_ne v N Z h ho hz
  have hd1 := denominator1_ne v N Z h ho hz
  have hc : eval ![v,N,Z] (.mul (.pow (.var 0) 2) (.pow (.var 1) 2) : RExpr) ≠ 0 := by
    simpa [eval] using mul_ne_zero (pow_ne_zero 2 h.v_ne) (pow_ne_zero 2 h.N_ne)
  apply E3.coefficient0_eq
  · simpa only [E3.coefficient0,Recon.RationalCircuit.Regular,true_and,and_true] using hd1
  · simp only [E3.balance0,Recon.RationalCircuit.Regular,true_and,and_true]
    repeat' first | assumption | constructor
theorem coefficient1_balance (v N Z : K) (h : SourceRegular v N)
    (ho : ThirdSourceGuard811.TransportRegular v N Z) (hz : Z ≠ 0) :
    eval ![v,N,Z] E3.coefficient1=eval ![v,N,Z] E3.balance1 := by
  have hd0 := denominator0_ne v N Z h ho hz
  have hd1 := denominator1_ne v N Z h ho hz
  have hc : eval ![v,N,Z] (.mul (.pow (.var 0) 2) (.pow (.var 1) 2) : RExpr) ≠ 0 := by
    simpa [eval] using mul_ne_zero (pow_ne_zero 2 h.v_ne) (pow_ne_zero 2 h.N_ne)
  apply E3.coefficient1_eq
  · simpa only [E3.coefficient1,Recon.RationalCircuit.Regular,true_and,and_true] using hd1
  · simp only [E3.balance1,Recon.RationalCircuit.Regular,true_and,and_true]
    repeat' first | assumption | constructor
theorem coefficient2_balance (v N Z : K) (h : SourceRegular v N)
    (ho : ThirdSourceGuard811.TransportRegular v N Z) (hz : Z ≠ 0) :
    eval ![v,N,Z] E3.coefficient2=eval ![v,N,Z] E3.balance2 := by
  have hd0 := denominator0_ne v N Z h ho hz
  have hd1 := denominator1_ne v N Z h ho hz
  have hc : eval ![v,N,Z] (.mul (.pow (.var 0) 2) (.pow (.var 1) 2) : RExpr) ≠ 0 := by
    simpa [eval] using mul_ne_zero (pow_ne_zero 2 h.v_ne) (pow_ne_zero 2 h.N_ne)
  apply E3.coefficient2_eq
  · simpa only [E3.coefficient2,Recon.RationalCircuit.Regular,true_and,and_true] using hd0
  · simp only [E3.balance2,Recon.RationalCircuit.Regular,true_and,and_true]
    repeat' first | assumption | constructor
end CheckedE3
def originalFlux3 (v N Y Z : K) : K := (eval ![v,N,Z] E3.coefficient0*Y^0 + eval ![v,N,Z] E3.coefficient1*Y^1 + eval ![v,N,Z] E3.coefficient2*Y^2)/Y
theorem actual_literal_flux3 (v N Y Z : K) (h : SourceRegular v N)
    (ho : ThirdSourceGuard811.TransportRegular v N Z) (hz : Z ≠ 0) (hy : Y ≠ 0) :
    originalFlux3 v N Y Z=eval ![v,N,Z] E3.linear*(Y-v^2*N^2)+
      eval ![v,N,Z] E3.zero*(1/Y-1/(v^2*N^2)) := by
  have hp0 : eval ![v,N,Z] E3.coefficient0=eval ![v,N,Z] E3.zero := by
    simpa [E3.balance0,E3.linear,E3.zero,eval,div_eq_mul_inv] using CheckedE3.coefficient0_balance v N Z h ho hz
  have hp1 : eval ![v,N,Z] E3.coefficient1=-(eval ![v,N,Z] E3.linear*(v^2*N^2)+eval ![v,N,Z] E3.zero/(v^2*N^2)) := by
    simpa [E3.balance1,E3.linear,E3.zero,eval,div_eq_mul_inv] using CheckedE3.coefficient1_balance v N Z h ho hz
  have hp2 : eval ![v,N,Z] E3.coefficient2=eval ![v,N,Z] E3.linear := by
    simpa [E3.balance2,E3.linear,E3.zero,eval,div_eq_mul_inv] using CheckedE3.coefficient2_balance v N Z h ho hz
  simp only [originalFlux3,hp0,hp1,hp2]
  have hc : v^2*N^2 ≠ 0 := mul_ne_zero (pow_ne_zero _ h.v_ne) (pow_ne_zero _ h.N_ne)
  generalize eval ![v,N,Z] E3.linear = a
  generalize eval ![v,N,Z] E3.zero = b
  field_simp [h.v_ne,h.N_ne,hc,hy] <;> ring
namespace CheckedE4
theorem denominator0_ne (v N Z : K) (h : SourceRegular v N)
    (ho : ThirdSourceGuard811.TransportRegular v N Z) (hz : Z ≠ 0) :
    eval ![v,N,Z] ((.int (1)) : RExpr) ≠ 0 := by
  have he : eval ![v,N,Z] ((.int (1)) : RExpr)=Recon.PolynomialCircuit.eval ![v,N,Z] ThirdSourceFluxCoefficientGuards811.Den0 := by
    simp [ThirdSourceFluxCoefficientGuards811.Den0,eval,Recon.PolynomialCircuit.eval] <;> ring
  rw [he]
  exact ThirdSourceFluxCoefficientGuards811.Den0_ne v N Z h ho hz
theorem denominator1_ne (v N Z : K) (h : SourceRegular v N)
    (ho : ThirdSourceGuard811.TransportRegular v N Z) (hz : Z ≠ 0) :
    eval ![v,N,Z] ((.add (.add (.add (.add (.mul (.mul (.int (1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1))) (.mul (.int (-1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 4)))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 3)))))) (.add (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))) (.add (.mul (.mul (.int (1)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))) (.mul (.mul (.int (2)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 3))))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 2))) (.mul (.int (1)) (.mul (.pow (.var 0) 12) (.pow (.var 1) 8))))))) (.add (.add (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 4))) (.mul (.mul (.int (2)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 2)))) (.add (.mul (.mul (.int (1)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 3))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 16)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 3)))))) (.add (.add (.mul (.mul (.int (2)) (.pow (.var 0) 16)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 2))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 16)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 1))) (.mul (.mul (.int (-2)) (.pow (.var 0) 18)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 3))))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 18)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 2))) (.add (.mul (.mul (.int (1)) (.pow (.var 0) 20)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 4))) (.mul (.mul (.int (-1)) (.pow (.var 0) 20)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 3)))))))) : RExpr) ≠ 0 := by
  have he : eval ![v,N,Z] ((.add (.add (.add (.add (.mul (.mul (.int (1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1))) (.mul (.int (-1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 4)))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 3)))))) (.add (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))) (.add (.mul (.mul (.int (1)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))) (.mul (.mul (.int (2)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 3))))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 2))) (.mul (.int (1)) (.mul (.pow (.var 0) 12) (.pow (.var 1) 8))))))) (.add (.add (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 4))) (.mul (.mul (.int (2)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 2)))) (.add (.mul (.mul (.int (1)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 3))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 16)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 3)))))) (.add (.add (.mul (.mul (.int (2)) (.pow (.var 0) 16)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 2))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 16)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 1))) (.mul (.mul (.int (-2)) (.pow (.var 0) 18)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 3))))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 18)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 2))) (.add (.mul (.mul (.int (1)) (.pow (.var 0) 20)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 4))) (.mul (.mul (.int (-1)) (.pow (.var 0) 20)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 3)))))))) : RExpr)=Recon.PolynomialCircuit.eval ![v,N,Z] ThirdSourceFluxCoefficientGuards811.Den72 := by
    simp [ThirdSourceFluxCoefficientGuards811.Den72,eval,Recon.PolynomialCircuit.eval] <;> ring
  rw [he]
  exact ThirdSourceFluxCoefficientGuards811.Den72_ne v N Z h ho hz
theorem denominator2_ne (v N Z : K) (h : SourceRegular v N)
    (ho : ThirdSourceGuard811.TransportRegular v N Z) (hz : Z ≠ 0) :
    eval ![v,N,Z] ((.add (.add (.add (.add (.mul (.mul (.int (1)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))) (.mul (.int (-1)) (.mul (.pow (.var 0) 8) (.pow (.var 1) 6)))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 3)))))) (.add (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 2))) (.add (.mul (.mul (.int (1)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 1))) (.mul (.mul (.int (2)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 3))))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 1))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 2))) (.mul (.int (1)) (.mul (.pow (.var 0) 14) (.pow (.var 1) 10))))))) (.add (.add (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 16)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 4))) (.mul (.mul (.int (2)) (.pow (.var 0) 16)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 2)))) (.add (.mul (.mul (.int (1)) (.pow (.var 0) 16)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 3))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 16)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 18)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 3)))))) (.add (.add (.mul (.mul (.int (2)) (.pow (.var 0) 18)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 2))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 18)) (.mul (.pow (.var 1) 12) (.pow (.var 2) 1))) (.mul (.mul (.int (-2)) (.pow (.var 0) 20)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 3))))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 20)) (.mul (.pow (.var 1) 12) (.pow (.var 2) 2))) (.add (.mul (.mul (.int (1)) (.pow (.var 0) 22)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 4))) (.mul (.mul (.int (-1)) (.pow (.var 0) 22)) (.mul (.pow (.var 1) 12) (.pow (.var 2) 3)))))))) : RExpr) ≠ 0 := by
  have he : eval ![v,N,Z] ((.add (.add (.add (.add (.mul (.mul (.int (1)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))) (.mul (.int (-1)) (.mul (.pow (.var 0) 8) (.pow (.var 1) 6)))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 3)))))) (.add (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 2))) (.add (.mul (.mul (.int (1)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 1))) (.mul (.mul (.int (2)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 3))))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 1))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 2))) (.mul (.int (1)) (.mul (.pow (.var 0) 14) (.pow (.var 1) 10))))))) (.add (.add (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 16)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 4))) (.mul (.mul (.int (2)) (.pow (.var 0) 16)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 2)))) (.add (.mul (.mul (.int (1)) (.pow (.var 0) 16)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 3))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 16)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 18)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 3)))))) (.add (.add (.mul (.mul (.int (2)) (.pow (.var 0) 18)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 2))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 18)) (.mul (.pow (.var 1) 12) (.pow (.var 2) 1))) (.mul (.mul (.int (-2)) (.pow (.var 0) 20)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 3))))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 20)) (.mul (.pow (.var 1) 12) (.pow (.var 2) 2))) (.add (.mul (.mul (.int (1)) (.pow (.var 0) 22)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 4))) (.mul (.mul (.int (-1)) (.pow (.var 0) 22)) (.mul (.pow (.var 1) 12) (.pow (.var 2) 3)))))))) : RExpr)=Recon.PolynomialCircuit.eval ![v,N,Z] ThirdSourceFluxOriginalGuards811.Den34 := by
    simp [ThirdSourceFluxOriginalGuards811.Den34,eval,Recon.PolynomialCircuit.eval] <;> ring
  rw [he]
  exact ThirdSourceFluxOriginalGuards811.Den34_ne v N Z h ho hz
theorem coefficient0_balance (v N Z : K) (h : SourceRegular v N)
    (ho : ThirdSourceGuard811.TransportRegular v N Z) (hz : Z ≠ 0) :
    eval ![v,N,Z] E4.coefficient0=eval ![v,N,Z] E4.balance0 := by
  have hd0 := denominator0_ne v N Z h ho hz
  have hd1 := denominator1_ne v N Z h ho hz
  have hd2 := denominator2_ne v N Z h ho hz
  have hc : eval ![v,N,Z] (.mul (.pow (.var 0) 2) (.pow (.var 1) 2) : RExpr) ≠ 0 := by
    simpa [eval] using mul_ne_zero (pow_ne_zero 2 h.v_ne) (pow_ne_zero 2 h.N_ne)
  apply E4.coefficient0_eq
  · simpa only [E4.coefficient0,Recon.RationalCircuit.Regular,true_and,and_true] using hd1
  · simp only [E4.balance0,Recon.RationalCircuit.Regular,true_and,and_true]
    repeat' first | assumption | constructor
theorem coefficient1_balance (v N Z : K) (h : SourceRegular v N)
    (ho : ThirdSourceGuard811.TransportRegular v N Z) (hz : Z ≠ 0) :
    eval ![v,N,Z] E4.coefficient1=eval ![v,N,Z] E4.balance1 := by
  have hd0 := denominator0_ne v N Z h ho hz
  have hd1 := denominator1_ne v N Z h ho hz
  have hd2 := denominator2_ne v N Z h ho hz
  have hc : eval ![v,N,Z] (.mul (.pow (.var 0) 2) (.pow (.var 1) 2) : RExpr) ≠ 0 := by
    simpa [eval] using mul_ne_zero (pow_ne_zero 2 h.v_ne) (pow_ne_zero 2 h.N_ne)
  apply E4.coefficient1_eq
  · simpa only [E4.coefficient1,Recon.RationalCircuit.Regular,true_and,and_true] using hd2
  · simp only [E4.balance1,Recon.RationalCircuit.Regular,true_and,and_true]
    repeat' first | assumption | constructor
theorem coefficient2_balance (v N Z : K) (h : SourceRegular v N)
    (ho : ThirdSourceGuard811.TransportRegular v N Z) (hz : Z ≠ 0) :
    eval ![v,N,Z] E4.coefficient2=eval ![v,N,Z] E4.balance2 := by
  have hd0 := denominator0_ne v N Z h ho hz
  have hd1 := denominator1_ne v N Z h ho hz
  have hd2 := denominator2_ne v N Z h ho hz
  have hc : eval ![v,N,Z] (.mul (.pow (.var 0) 2) (.pow (.var 1) 2) : RExpr) ≠ 0 := by
    simpa [eval] using mul_ne_zero (pow_ne_zero 2 h.v_ne) (pow_ne_zero 2 h.N_ne)
  apply E4.coefficient2_eq
  · simpa only [E4.coefficient2,Recon.RationalCircuit.Regular,true_and,and_true] using hd0
  · simp only [E4.balance2,Recon.RationalCircuit.Regular,true_and,and_true]
    repeat' first | assumption | constructor
end CheckedE4
def originalFlux4 (v N Y Z : K) : K := (eval ![v,N,Z] E4.coefficient0*Y^0 + eval ![v,N,Z] E4.coefficient1*Y^1 + eval ![v,N,Z] E4.coefficient2*Y^2)/Y
theorem actual_literal_flux4 (v N Y Z : K) (h : SourceRegular v N)
    (ho : ThirdSourceGuard811.TransportRegular v N Z) (hz : Z ≠ 0) (hy : Y ≠ 0) :
    originalFlux4 v N Y Z=eval ![v,N,Z] E4.linear*(Y-v^2*N^2)+
      eval ![v,N,Z] E4.zero*(1/Y-1/(v^2*N^2)) := by
  have hp0 : eval ![v,N,Z] E4.coefficient0=eval ![v,N,Z] E4.zero := by
    simpa [E4.balance0,E4.linear,E4.zero,eval,div_eq_mul_inv] using CheckedE4.coefficient0_balance v N Z h ho hz
  have hp1 : eval ![v,N,Z] E4.coefficient1=-(eval ![v,N,Z] E4.linear*(v^2*N^2)+eval ![v,N,Z] E4.zero/(v^2*N^2)) := by
    simpa [E4.balance1,E4.linear,E4.zero,eval,div_eq_mul_inv] using CheckedE4.coefficient1_balance v N Z h ho hz
  have hp2 : eval ![v,N,Z] E4.coefficient2=eval ![v,N,Z] E4.linear := by
    simpa [E4.balance2,E4.linear,E4.zero,eval,div_eq_mul_inv] using CheckedE4.coefficient2_balance v N Z h ho hz
  simp only [originalFlux4,hp0,hp1,hp2]
  have hc : v^2*N^2 ≠ 0 := mul_ne_zero (pow_ne_zero _ h.v_ne) (pow_ne_zero _ h.N_ne)
  generalize eval ![v,N,Z] E4.linear = a
  generalize eval ![v,N,Z] E4.zero = b
  field_simp [h.v_ne,h.N_ne,hc,hy] <;> ring
namespace CheckedE5
theorem denominator0_ne (v N Z : K) (h : SourceRegular v N)
    (ho : ThirdSourceGuard811.TransportRegular v N Z) (hz : Z ≠ 0) :
    eval ![v,N,Z] ((.int (1)) : RExpr) ≠ 0 := by
  have he : eval ![v,N,Z] ((.int (1)) : RExpr)=Recon.PolynomialCircuit.eval ![v,N,Z] ThirdSourceFluxCoefficientGuards811.Den0 := by
    simp [ThirdSourceFluxCoefficientGuards811.Den0,eval,Recon.PolynomialCircuit.eval] <;> ring
  rw [he]
  exact ThirdSourceFluxCoefficientGuards811.Den0_ne v N Z h ho hz
theorem denominator1_ne (v N Z : K) (h : SourceRegular v N)
    (ho : ThirdSourceGuard811.TransportRegular v N Z) (hz : Z ≠ 0) :
    eval ![v,N,Z] ((.add (.add (.add (.add (.add (.mul (.int (-1)) (.pow (.var 2) 1)) (.mul (.int (1)) (.pow (.var 1) 2))) (.add (.mul (.int (2)) (.mul (.pow (.var 0) 2) (.pow (.var 2) 2))) (.mul (.mul (.int (-2)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1))))) (.add (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 4) (.pow (.var 2) 3))) (.mul (.mul (.int (2)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2)))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))) (.mul (.mul (.int (-2)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 3)))))) (.add (.add (.add (.mul (.mul (.int (2)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))) (.mul (.mul (.int (2)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2)))) (.add (.mul (.int (-2)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 6))) (.mul (.mul (.int (1)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 4))))) (.add (.add (.mul (.mul (.int (-4)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 3)))) (.add (.mul (.mul (.int (4)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))) (.mul (.mul (.int (2)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 3))))))) (.add (.add (.add (.add (.mul (.mul (.int (-4)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 2))) (.mul (.mul (.int (2)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 1)))) (.add (.mul (.mul (.int (4)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 3))) (.mul (.mul (.int (-1)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 1))))) (.add (.add (.mul (.mul (.int (-4)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 2))) (.mul (.int (1)) (.mul (.pow (.var 0) 12) (.pow (.var 1) 10)))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 4))) (.mul (.mul (.int (2)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 2)))))) (.add (.add (.add (.mul (.mul (.int (2)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 3))) (.mul (.mul (.int (-2)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 1)))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 16)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 3))) (.mul (.mul (.int (2)) (.pow (.var 0) 16)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 2))))) (.add (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 16)) (.mul (.pow (.var 1) 12) (.pow (.var 2) 1))) (.mul (.mul (.int (-2)) (.pow (.var 0) 18)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 3)))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 18)) (.mul (.pow (.var 1) 12) (.pow (.var 2) 2))) (.add (.mul (.mul (.int (1)) (.pow (.var 0) 20)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 4))) (.mul (.mul (.int (-1)) (.pow (.var 0) 20)) (.mul (.pow (.var 1) 12) (.pow (.var 2) 3))))))))) : RExpr) ≠ 0 := by
  have he : eval ![v,N,Z] ((.add (.add (.add (.add (.add (.mul (.int (-1)) (.pow (.var 2) 1)) (.mul (.int (1)) (.pow (.var 1) 2))) (.add (.mul (.int (2)) (.mul (.pow (.var 0) 2) (.pow (.var 2) 2))) (.mul (.mul (.int (-2)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1))))) (.add (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 4) (.pow (.var 2) 3))) (.mul (.mul (.int (2)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2)))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))) (.mul (.mul (.int (-2)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 3)))))) (.add (.add (.add (.mul (.mul (.int (2)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))) (.mul (.mul (.int (2)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2)))) (.add (.mul (.int (-2)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 6))) (.mul (.mul (.int (1)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 4))))) (.add (.add (.mul (.mul (.int (-4)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 3)))) (.add (.mul (.mul (.int (4)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))) (.mul (.mul (.int (2)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 3))))))) (.add (.add (.add (.add (.mul (.mul (.int (-4)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 2))) (.mul (.mul (.int (2)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 1)))) (.add (.mul (.mul (.int (4)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 3))) (.mul (.mul (.int (-1)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 1))))) (.add (.add (.mul (.mul (.int (-4)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 2))) (.mul (.int (1)) (.mul (.pow (.var 0) 12) (.pow (.var 1) 10)))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 4))) (.mul (.mul (.int (2)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 2)))))) (.add (.add (.add (.mul (.mul (.int (2)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 3))) (.mul (.mul (.int (-2)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 1)))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 16)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 3))) (.mul (.mul (.int (2)) (.pow (.var 0) 16)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 2))))) (.add (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 16)) (.mul (.pow (.var 1) 12) (.pow (.var 2) 1))) (.mul (.mul (.int (-2)) (.pow (.var 0) 18)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 3)))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 18)) (.mul (.pow (.var 1) 12) (.pow (.var 2) 2))) (.add (.mul (.mul (.int (1)) (.pow (.var 0) 20)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 4))) (.mul (.mul (.int (-1)) (.pow (.var 0) 20)) (.mul (.pow (.var 1) 12) (.pow (.var 2) 3))))))))) : RExpr)=Recon.PolynomialCircuit.eval ![v,N,Z] ThirdSourceFluxCoefficientGuards811.Den78 := by
    simp [ThirdSourceFluxCoefficientGuards811.Den78,eval,Recon.PolynomialCircuit.eval] <;> ring
  rw [he]
  exact ThirdSourceFluxCoefficientGuards811.Den78_ne v N Z h ho hz
theorem coefficient0_balance (v N Z : K) (h : SourceRegular v N)
    (ho : ThirdSourceGuard811.TransportRegular v N Z) (hz : Z ≠ 0) :
    eval ![v,N,Z] E5.coefficient0=eval ![v,N,Z] E5.balance0 := by
  have hd0 := denominator0_ne v N Z h ho hz
  have hd1 := denominator1_ne v N Z h ho hz
  have hc : eval ![v,N,Z] (.mul (.pow (.var 0) 2) (.pow (.var 1) 2) : RExpr) ≠ 0 := by
    simpa [eval] using mul_ne_zero (pow_ne_zero 2 h.v_ne) (pow_ne_zero 2 h.N_ne)
  apply E5.coefficient0_eq
  · simpa only [E5.coefficient0,Recon.RationalCircuit.Regular,true_and,and_true] using hd1
  · simp only [E5.balance0,Recon.RationalCircuit.Regular,true_and,and_true]
    repeat' first | assumption | constructor
theorem coefficient1_balance (v N Z : K) (h : SourceRegular v N)
    (ho : ThirdSourceGuard811.TransportRegular v N Z) (hz : Z ≠ 0) :
    eval ![v,N,Z] E5.coefficient1=eval ![v,N,Z] E5.balance1 := by
  have hd0 := denominator0_ne v N Z h ho hz
  have hd1 := denominator1_ne v N Z h ho hz
  have hc : eval ![v,N,Z] (.mul (.pow (.var 0) 2) (.pow (.var 1) 2) : RExpr) ≠ 0 := by
    simpa [eval] using mul_ne_zero (pow_ne_zero 2 h.v_ne) (pow_ne_zero 2 h.N_ne)
  apply E5.coefficient1_eq
  · simpa only [E5.coefficient1,Recon.RationalCircuit.Regular,true_and,and_true] using hd1
  · simp only [E5.balance1,Recon.RationalCircuit.Regular,true_and,and_true]
    repeat' first | assumption | constructor
theorem coefficient2_balance (v N Z : K) (h : SourceRegular v N)
    (ho : ThirdSourceGuard811.TransportRegular v N Z) (hz : Z ≠ 0) :
    eval ![v,N,Z] E5.coefficient2=eval ![v,N,Z] E5.balance2 := by
  have hd0 := denominator0_ne v N Z h ho hz
  have hd1 := denominator1_ne v N Z h ho hz
  have hc : eval ![v,N,Z] (.mul (.pow (.var 0) 2) (.pow (.var 1) 2) : RExpr) ≠ 0 := by
    simpa [eval] using mul_ne_zero (pow_ne_zero 2 h.v_ne) (pow_ne_zero 2 h.N_ne)
  apply E5.coefficient2_eq
  · simpa only [E5.coefficient2,Recon.RationalCircuit.Regular,true_and,and_true] using hd0
  · simp only [E5.balance2,Recon.RationalCircuit.Regular,true_and,and_true]
    repeat' first | assumption | constructor
end CheckedE5
def originalFlux5 (v N Y Z : K) : K := (eval ![v,N,Z] E5.coefficient0*Y^0 + eval ![v,N,Z] E5.coefficient1*Y^1 + eval ![v,N,Z] E5.coefficient2*Y^2)/Y
theorem actual_literal_flux5 (v N Y Z : K) (h : SourceRegular v N)
    (ho : ThirdSourceGuard811.TransportRegular v N Z) (hz : Z ≠ 0) (hy : Y ≠ 0) :
    originalFlux5 v N Y Z=eval ![v,N,Z] E5.linear*(Y-v^2*N^2)+
      eval ![v,N,Z] E5.zero*(1/Y-1/(v^2*N^2)) := by
  have hp0 : eval ![v,N,Z] E5.coefficient0=eval ![v,N,Z] E5.zero := by
    simpa [E5.balance0,E5.linear,E5.zero,eval,div_eq_mul_inv] using CheckedE5.coefficient0_balance v N Z h ho hz
  have hp1 : eval ![v,N,Z] E5.coefficient1=-(eval ![v,N,Z] E5.linear*(v^2*N^2)+eval ![v,N,Z] E5.zero/(v^2*N^2)) := by
    simpa [E5.balance1,E5.linear,E5.zero,eval,div_eq_mul_inv] using CheckedE5.coefficient1_balance v N Z h ho hz
  have hp2 : eval ![v,N,Z] E5.coefficient2=eval ![v,N,Z] E5.linear := by
    simpa [E5.balance2,E5.linear,E5.zero,eval,div_eq_mul_inv] using CheckedE5.coefficient2_balance v N Z h ho hz
  simp only [originalFlux5,hp0,hp1,hp2]
  have hc : v^2*N^2 ≠ 0 := mul_ne_zero (pow_ne_zero _ h.v_ne) (pow_ne_zero _ h.N_ne)
  generalize eval ![v,N,Z] E5.linear = a
  generalize eval ![v,N,Z] E5.zero = b
  field_simp [h.v_ne,h.N_ne,hc,hy] <;> ring
namespace CheckedE6
theorem denominator0_ne (v N Z : K) (h : SourceRegular v N)
    (ho : ThirdSourceGuard811.TransportRegular v N Z) (hz : Z ≠ 0) :
    eval ![v,N,Z] ((.int (1)) : RExpr) ≠ 0 := by
  have he : eval ![v,N,Z] ((.int (1)) : RExpr)=Recon.PolynomialCircuit.eval ![v,N,Z] ThirdSourceFluxCoefficientGuards811.Den0 := by
    simp [ThirdSourceFluxCoefficientGuards811.Den0,eval,Recon.PolynomialCircuit.eval] <;> ring
  rw [he]
  exact ThirdSourceFluxCoefficientGuards811.Den0_ne v N Z h ho hz
theorem denominator1_ne (v N Z : K) (h : SourceRegular v N)
    (ho : ThirdSourceGuard811.TransportRegular v N Z) (hz : Z ≠ 0) :
    eval ![v,N,Z] ((.add (.add (.add (.add (.add (.mul (.int (-1)) (.pow (.var 2) 1)) (.mul (.int (2)) (.pow (.var 2) 2))) (.add (.mul (.int (1)) (.pow (.var 1) 2)) (.add (.mul (.int (-2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1))) (.mul (.int (2)) (.mul (.pow (.var 0) 2) (.pow (.var 2) 2)))))) (.add (.add (.mul (.int (-4)) (.mul (.pow (.var 0) 2) (.pow (.var 2) 3))) (.mul (.mul (.int (-2)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1)))) (.add (.mul (.mul (.int (4)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2))) (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 4) (.pow (.var 2) 3))) (.mul (.int (2)) (.mul (.pow (.var 0) 4) (.pow (.var 2) 4))))))) (.add (.add (.add (.mul (.mul (.int (2)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2))) (.mul (.mul (.int (-4)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 3)))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))) (.mul (.mul (.int (-2)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 3)))))) (.add (.add (.mul (.mul (.int (4)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 4))) (.mul (.mul (.int (1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1)))) (.add (.mul (.mul (.int (-4)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 3))) (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 6))) (.mul (.mul (.int (2)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1)))))))) (.add (.add (.add (.add (.mul (.mul (.int (1)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 4))) (.mul (.mul (.int (-2)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 5)))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))) (.add (.mul (.mul (.int (3)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 3))) (.mul (.mul (.int (2)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 4)))))) (.add (.add (.mul (.mul (.int (2)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))) (.mul (.mul (.int (-4)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 2)))) (.add (.mul (.mul (.int (1)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 3))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 4))) (.mul (.mul (.int (-2)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 2))))))) (.add (.add (.add (.mul (.mul (.int (4)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 3))) (.mul (.mul (.int (1)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 1)))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 2))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 3))) (.mul (.mul (.int (-4)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 4)))))) (.add (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 2))) (.add (.mul (.mul (.int (4)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 3))) (.mul (.mul (.int (-1)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 4))))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 5))) (.add (.mul (.mul (.int (1)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 3))) (.mul (.mul (.int (-2)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 4))))))))) : RExpr) ≠ 0 := by
  have he : eval ![v,N,Z] ((.add (.add (.add (.add (.add (.mul (.int (-1)) (.pow (.var 2) 1)) (.mul (.int (2)) (.pow (.var 2) 2))) (.add (.mul (.int (1)) (.pow (.var 1) 2)) (.add (.mul (.int (-2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1))) (.mul (.int (2)) (.mul (.pow (.var 0) 2) (.pow (.var 2) 2)))))) (.add (.add (.mul (.int (-4)) (.mul (.pow (.var 0) 2) (.pow (.var 2) 3))) (.mul (.mul (.int (-2)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1)))) (.add (.mul (.mul (.int (4)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2))) (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 4) (.pow (.var 2) 3))) (.mul (.int (2)) (.mul (.pow (.var 0) 4) (.pow (.var 2) 4))))))) (.add (.add (.add (.mul (.mul (.int (2)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2))) (.mul (.mul (.int (-4)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 3)))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))) (.mul (.mul (.int (-2)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 3)))))) (.add (.add (.mul (.mul (.int (4)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 4))) (.mul (.mul (.int (1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1)))) (.add (.mul (.mul (.int (-4)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 3))) (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 6))) (.mul (.mul (.int (2)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1)))))))) (.add (.add (.add (.add (.mul (.mul (.int (1)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 4))) (.mul (.mul (.int (-2)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 5)))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))) (.add (.mul (.mul (.int (3)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 3))) (.mul (.mul (.int (2)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 4)))))) (.add (.add (.mul (.mul (.int (2)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))) (.mul (.mul (.int (-4)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 2)))) (.add (.mul (.mul (.int (1)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 3))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 4))) (.mul (.mul (.int (-2)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 2))))))) (.add (.add (.add (.mul (.mul (.int (4)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 3))) (.mul (.mul (.int (1)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 1)))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 2))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 3))) (.mul (.mul (.int (-4)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 4)))))) (.add (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 2))) (.add (.mul (.mul (.int (4)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 3))) (.mul (.mul (.int (-1)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 4))))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 5))) (.add (.mul (.mul (.int (1)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 3))) (.mul (.mul (.int (-2)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 4))))))))) : RExpr)=Recon.PolynomialCircuit.eval ![v,N,Z] ThirdSourceFluxCoefficientGuards811.Den43 := by
    simp [ThirdSourceFluxCoefficientGuards811.Den43,eval,Recon.PolynomialCircuit.eval] <;> ring
  rw [he]
  exact ThirdSourceFluxCoefficientGuards811.Den43_ne v N Z h ho hz
theorem denominator2_ne (v N Z : K) (h : SourceRegular v N)
    (ho : ThirdSourceGuard811.TransportRegular v N Z) (hz : Z ≠ 0) :
    eval ![v,N,Z] ((.add (.add (.add (.add (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1))) (.mul (.mul (.int (2)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2)))) (.add (.mul (.int (1)) (.mul (.pow (.var 0) 2) (.pow (.var 1) 4))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))) (.mul (.mul (.int (2)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2)))))) (.add (.add (.mul (.mul (.int (-4)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 3))) (.mul (.mul (.int (-2)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1)))) (.add (.mul (.mul (.int (4)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 3))) (.mul (.mul (.int (2)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 4))))))) (.add (.add (.add (.mul (.mul (.int (2)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))) (.mul (.mul (.int (-4)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 3)))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 2))) (.mul (.mul (.int (-2)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 3)))))) (.add (.add (.mul (.mul (.int (4)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 4))) (.mul (.mul (.int (1)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1)))) (.add (.mul (.mul (.int (-4)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 3))) (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 8) (.pow (.var 1) 8))) (.mul (.mul (.int (2)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 1)))))))) (.add (.add (.add (.add (.mul (.mul (.int (1)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 4))) (.mul (.mul (.int (-2)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 5)))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 2))) (.add (.mul (.mul (.int (3)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 3))) (.mul (.mul (.int (2)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 4)))))) (.add (.add (.mul (.mul (.int (2)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 1))) (.mul (.mul (.int (-4)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 2)))) (.add (.mul (.mul (.int (1)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 3))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 4))) (.mul (.mul (.int (-2)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 2))))))) (.add (.add (.add (.mul (.mul (.int (4)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 3))) (.mul (.mul (.int (1)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 1)))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 2))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 3))) (.mul (.mul (.int (-4)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 4)))))) (.add (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 2))) (.add (.mul (.mul (.int (4)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 3))) (.mul (.mul (.int (-1)) (.pow (.var 0) 16)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 4))))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 16)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 5))) (.add (.mul (.mul (.int (1)) (.pow (.var 0) 16)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 3))) (.mul (.mul (.int (-2)) (.pow (.var 0) 16)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 4))))))))) : RExpr) ≠ 0 := by
  have he : eval ![v,N,Z] ((.add (.add (.add (.add (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1))) (.mul (.mul (.int (2)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2)))) (.add (.mul (.int (1)) (.mul (.pow (.var 0) 2) (.pow (.var 1) 4))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))) (.mul (.mul (.int (2)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2)))))) (.add (.add (.mul (.mul (.int (-4)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 3))) (.mul (.mul (.int (-2)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1)))) (.add (.mul (.mul (.int (4)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 3))) (.mul (.mul (.int (2)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 4))))))) (.add (.add (.add (.mul (.mul (.int (2)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))) (.mul (.mul (.int (-4)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 3)))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 2))) (.mul (.mul (.int (-2)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 3)))))) (.add (.add (.mul (.mul (.int (4)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 4))) (.mul (.mul (.int (1)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1)))) (.add (.mul (.mul (.int (-4)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 3))) (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 8) (.pow (.var 1) 8))) (.mul (.mul (.int (2)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 1)))))))) (.add (.add (.add (.add (.mul (.mul (.int (1)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 4))) (.mul (.mul (.int (-2)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 5)))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 2))) (.add (.mul (.mul (.int (3)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 3))) (.mul (.mul (.int (2)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 4)))))) (.add (.add (.mul (.mul (.int (2)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 1))) (.mul (.mul (.int (-4)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 2)))) (.add (.mul (.mul (.int (1)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 3))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 4))) (.mul (.mul (.int (-2)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 2))))))) (.add (.add (.add (.mul (.mul (.int (4)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 3))) (.mul (.mul (.int (1)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 1)))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 2))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 3))) (.mul (.mul (.int (-4)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 4)))))) (.add (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 2))) (.add (.mul (.mul (.int (4)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 3))) (.mul (.mul (.int (-1)) (.pow (.var 0) 16)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 4))))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 16)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 5))) (.add (.mul (.mul (.int (1)) (.pow (.var 0) 16)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 3))) (.mul (.mul (.int (-2)) (.pow (.var 0) 16)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 4))))))))) : RExpr)=Recon.PolynomialCircuit.eval ![v,N,Z] ThirdSourceFluxCoefficientGuards811.Den58 := by
    simp [ThirdSourceFluxCoefficientGuards811.Den58,eval,Recon.PolynomialCircuit.eval] <;> ring
  rw [he]
  exact ThirdSourceFluxCoefficientGuards811.Den58_ne v N Z h ho hz
theorem coefficient0_balance (v N Z : K) (h : SourceRegular v N)
    (ho : ThirdSourceGuard811.TransportRegular v N Z) (hz : Z ≠ 0) :
    eval ![v,N,Z] E6.coefficient0=eval ![v,N,Z] E6.balance0 := by
  have hd0 := denominator0_ne v N Z h ho hz
  have hd1 := denominator1_ne v N Z h ho hz
  have hd2 := denominator2_ne v N Z h ho hz
  have hc : eval ![v,N,Z] (.mul (.pow (.var 0) 2) (.pow (.var 1) 2) : RExpr) ≠ 0 := by
    simpa [eval] using mul_ne_zero (pow_ne_zero 2 h.v_ne) (pow_ne_zero 2 h.N_ne)
  apply E6.coefficient0_eq
  · simpa only [E6.coefficient0,Recon.RationalCircuit.Regular,true_and,and_true] using hd1
  · simp only [E6.balance0,Recon.RationalCircuit.Regular,true_and,and_true]
    repeat' first | assumption | constructor
theorem coefficient1_balance (v N Z : K) (h : SourceRegular v N)
    (ho : ThirdSourceGuard811.TransportRegular v N Z) (hz : Z ≠ 0) :
    eval ![v,N,Z] E6.coefficient1=eval ![v,N,Z] E6.balance1 := by
  have hd0 := denominator0_ne v N Z h ho hz
  have hd1 := denominator1_ne v N Z h ho hz
  have hd2 := denominator2_ne v N Z h ho hz
  have hc : eval ![v,N,Z] (.mul (.pow (.var 0) 2) (.pow (.var 1) 2) : RExpr) ≠ 0 := by
    simpa [eval] using mul_ne_zero (pow_ne_zero 2 h.v_ne) (pow_ne_zero 2 h.N_ne)
  apply E6.coefficient1_eq
  · simpa only [E6.coefficient1,Recon.RationalCircuit.Regular,true_and,and_true] using hd2
  · simp only [E6.balance1,Recon.RationalCircuit.Regular,true_and,and_true]
    repeat' first | assumption | constructor
end CheckedE6
def originalFlux6 (v N Y Z : K) : K := (eval ![v,N,Z] E6.coefficient0*Y^0 + eval ![v,N,Z] E6.coefficient1*Y^1)
theorem actual_literal_flux6 (v N Y Z : K) (h : SourceRegular v N)
    (ho : ThirdSourceGuard811.TransportRegular v N Z) (hz : Z ≠ 0) (hy : Y ≠ 0) :
    originalFlux6 v N Y Z=eval ![v,N,Z] E6.linear*(Y-v^2*N^2)+
      eval ![v,N,Z] E6.zero*(1/Y-1/(v^2*N^2)) := by
  have hp0 : eval ![v,N,Z] E6.coefficient0=-(eval ![v,N,Z] E6.linear*(v^2*N^2)+eval ![v,N,Z] E6.zero/(v^2*N^2)) := by
    simpa [E6.balance0,E6.linear,E6.zero,eval,div_eq_mul_inv] using CheckedE6.coefficient0_balance v N Z h ho hz
  have hp1 : eval ![v,N,Z] E6.coefficient1=eval ![v,N,Z] E6.linear := by
    simpa [E6.balance1,E6.linear,E6.zero,eval,div_eq_mul_inv] using CheckedE6.coefficient1_balance v N Z h ho hz
  simp only [originalFlux6,hp0,hp1]
  have hb : eval ![v,N,Z] E6.zero=0 := by simp [E6.zero,eval]
  simp only [hb]
  have hc : v^2*N^2 ≠ 0 := mul_ne_zero (pow_ne_zero _ h.v_ne) (pow_ne_zero _ h.N_ne)
  generalize eval ![v,N,Z] E6.linear = a
  field_simp [h.v_ne,h.N_ne,hc,hy] <;> ring
namespace CheckedE7
theorem denominator0_ne (v N Z : K) (h : SourceRegular v N)
    (ho : ThirdSourceGuard811.TransportRegular v N Z) (hz : Z ≠ 0) :
    eval ![v,N,Z] ((.int (1)) : RExpr) ≠ 0 := by
  have he : eval ![v,N,Z] ((.int (1)) : RExpr)=Recon.PolynomialCircuit.eval ![v,N,Z] ThirdSourceFluxCoefficientGuards811.Den0 := by
    simp [ThirdSourceFluxCoefficientGuards811.Den0,eval,Recon.PolynomialCircuit.eval] <;> ring
  rw [he]
  exact ThirdSourceFluxCoefficientGuards811.Den0_ne v N Z h ho hz
theorem denominator1_ne (v N Z : K) (h : SourceRegular v N)
    (ho : ThirdSourceGuard811.TransportRegular v N Z) (hz : Z ≠ 0) :
    eval ![v,N,Z] ((.add (.add (.add (.add (.add (.mul (.int (1)) (.pow (.var 2) 1)) (.add (.mul (.int (-2)) (.pow (.var 2) 2)) (.mul (.int (-1)) (.pow (.var 1) 2)))) (.add (.add (.mul (.int (2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1))) (.mul (.int (-2)) (.mul (.pow (.var 0) 2) (.pow (.var 2) 2)))) (.add (.mul (.int (4)) (.mul (.pow (.var 0) 2) (.pow (.var 2) 3))) (.mul (.mul (.int (2)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1)))))) (.add (.add (.add (.mul (.mul (.int (-4)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2))) (.mul (.int (1)) (.mul (.pow (.var 0) 4) (.pow (.var 2) 3)))) (.add (.mul (.int (-2)) (.mul (.pow (.var 0) 4) (.pow (.var 2) 4))) (.mul (.mul (.int (-2)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2))))) (.add (.add (.mul (.mul (.int (4)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 3))) (.mul (.mul (.int (1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1)))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))) (.mul (.mul (.int (2)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 3))))))) (.add (.add (.add (.add (.mul (.mul (.int (-4)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 4))) (.mul (.mul (.int (-2)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1)))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))) (.mul (.mul (.int (4)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 3))))) (.add (.add (.mul (.int (2)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 6))) (.mul (.mul (.int (-4)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1)))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 4))) (.mul (.mul (.int (2)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 5)))))) (.add (.add (.add (.mul (.mul (.int (4)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))) (.mul (.mul (.int (-7)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 3)))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 4))) (.mul (.mul (.int (-4)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))))) (.add (.add (.mul (.mul (.int (8)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 2))) (.mul (.mul (.int (-2)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 3)))) (.add (.mul (.mul (.int (4)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 4))) (.mul (.mul (.int (4)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 2)))))))) (.add (.add (.add (.add (.mul (.mul (.int (-8)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 3))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 1))) (.mul (.mul (.int (4)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 2))))) (.add (.add (.mul (.mul (.int (-4)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 3))) (.mul (.mul (.int (8)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 4)))) (.add (.mul (.mul (.int (1)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 1))) (.mul (.mul (.int (2)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 2)))))) (.add (.add (.add (.mul (.mul (.int (-8)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 3))) (.mul (.int (-1)) (.mul (.pow (.var 0) 12) (.pow (.var 1) 10)))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 1))) (.mul (.mul (.int (2)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 4))))) (.add (.add (.mul (.mul (.int (-4)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 5))) (.mul (.mul (.int (-2)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 2)))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 3))) (.mul (.mul (.int (4)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 4))))))) (.add (.add (.add (.add (.mul (.mul (.int (2)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 1))) (.mul (.mul (.int (-4)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 2)))) (.add (.mul (.mul (.int (1)) (.pow (.var 0) 16)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 3))) (.mul (.mul (.int (-2)) (.pow (.var 0) 16)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 4))))) (.add (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 16)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 2))) (.mul (.mul (.int (4)) (.pow (.var 0) 16)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 3)))) (.add (.mul (.mul (.int (1)) (.pow (.var 0) 16)) (.mul (.pow (.var 1) 12) (.pow (.var 2) 1))) (.mul (.mul (.int (-2)) (.pow (.var 0) 16)) (.mul (.pow (.var 1) 12) (.pow (.var 2) 2)))))) (.add (.add (.add (.mul (.mul (.int (2)) (.pow (.var 0) 18)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 3))) (.mul (.mul (.int (-4)) (.pow (.var 0) 18)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 4)))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 18)) (.mul (.pow (.var 1) 12) (.pow (.var 2) 2))) (.mul (.mul (.int (4)) (.pow (.var 0) 18)) (.mul (.pow (.var 1) 12) (.pow (.var 2) 3))))) (.add (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 20)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 4))) (.mul (.mul (.int (2)) (.pow (.var 0) 20)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 5)))) (.add (.mul (.mul (.int (1)) (.pow (.var 0) 20)) (.mul (.pow (.var 1) 12) (.pow (.var 2) 3))) (.mul (.mul (.int (-2)) (.pow (.var 0) 20)) (.mul (.pow (.var 1) 12) (.pow (.var 2) 4))))))))) : RExpr) ≠ 0 := by
  have he : eval ![v,N,Z] ((.add (.add (.add (.add (.add (.mul (.int (1)) (.pow (.var 2) 1)) (.add (.mul (.int (-2)) (.pow (.var 2) 2)) (.mul (.int (-1)) (.pow (.var 1) 2)))) (.add (.add (.mul (.int (2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1))) (.mul (.int (-2)) (.mul (.pow (.var 0) 2) (.pow (.var 2) 2)))) (.add (.mul (.int (4)) (.mul (.pow (.var 0) 2) (.pow (.var 2) 3))) (.mul (.mul (.int (2)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1)))))) (.add (.add (.add (.mul (.mul (.int (-4)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2))) (.mul (.int (1)) (.mul (.pow (.var 0) 4) (.pow (.var 2) 3)))) (.add (.mul (.int (-2)) (.mul (.pow (.var 0) 4) (.pow (.var 2) 4))) (.mul (.mul (.int (-2)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2))))) (.add (.add (.mul (.mul (.int (4)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 3))) (.mul (.mul (.int (1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1)))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))) (.mul (.mul (.int (2)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 3))))))) (.add (.add (.add (.add (.mul (.mul (.int (-4)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 4))) (.mul (.mul (.int (-2)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1)))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))) (.mul (.mul (.int (4)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 3))))) (.add (.add (.mul (.int (2)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 6))) (.mul (.mul (.int (-4)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1)))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 4))) (.mul (.mul (.int (2)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 5)))))) (.add (.add (.add (.mul (.mul (.int (4)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))) (.mul (.mul (.int (-7)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 3)))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 4))) (.mul (.mul (.int (-4)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))))) (.add (.add (.mul (.mul (.int (8)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 2))) (.mul (.mul (.int (-2)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 3)))) (.add (.mul (.mul (.int (4)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 4))) (.mul (.mul (.int (4)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 2)))))))) (.add (.add (.add (.add (.mul (.mul (.int (-8)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 3))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 1))) (.mul (.mul (.int (4)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 2))))) (.add (.add (.mul (.mul (.int (-4)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 3))) (.mul (.mul (.int (8)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 4)))) (.add (.mul (.mul (.int (1)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 1))) (.mul (.mul (.int (2)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 2)))))) (.add (.add (.add (.mul (.mul (.int (-8)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 3))) (.mul (.int (-1)) (.mul (.pow (.var 0) 12) (.pow (.var 1) 10)))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 1))) (.mul (.mul (.int (2)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 4))))) (.add (.add (.mul (.mul (.int (-4)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 5))) (.mul (.mul (.int (-2)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 2)))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 3))) (.mul (.mul (.int (4)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 4))))))) (.add (.add (.add (.add (.mul (.mul (.int (2)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 1))) (.mul (.mul (.int (-4)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 2)))) (.add (.mul (.mul (.int (1)) (.pow (.var 0) 16)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 3))) (.mul (.mul (.int (-2)) (.pow (.var 0) 16)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 4))))) (.add (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 16)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 2))) (.mul (.mul (.int (4)) (.pow (.var 0) 16)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 3)))) (.add (.mul (.mul (.int (1)) (.pow (.var 0) 16)) (.mul (.pow (.var 1) 12) (.pow (.var 2) 1))) (.mul (.mul (.int (-2)) (.pow (.var 0) 16)) (.mul (.pow (.var 1) 12) (.pow (.var 2) 2)))))) (.add (.add (.add (.mul (.mul (.int (2)) (.pow (.var 0) 18)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 3))) (.mul (.mul (.int (-4)) (.pow (.var 0) 18)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 4)))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 18)) (.mul (.pow (.var 1) 12) (.pow (.var 2) 2))) (.mul (.mul (.int (4)) (.pow (.var 0) 18)) (.mul (.pow (.var 1) 12) (.pow (.var 2) 3))))) (.add (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 20)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 4))) (.mul (.mul (.int (2)) (.pow (.var 0) 20)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 5)))) (.add (.mul (.mul (.int (1)) (.pow (.var 0) 20)) (.mul (.pow (.var 1) 12) (.pow (.var 2) 3))) (.mul (.mul (.int (-2)) (.pow (.var 0) 20)) (.mul (.pow (.var 1) 12) (.pow (.var 2) 4))))))))) : RExpr)=Recon.PolynomialCircuit.eval ![v,N,Z] ThirdSourceFluxCoefficientGuards811.Den81 := by
    simp [ThirdSourceFluxCoefficientGuards811.Den81,eval,Recon.PolynomialCircuit.eval] <;> ring
  rw [he]
  exact ThirdSourceFluxCoefficientGuards811.Den81_ne v N Z h ho hz
theorem coefficient0_balance (v N Z : K) (h : SourceRegular v N)
    (ho : ThirdSourceGuard811.TransportRegular v N Z) (hz : Z ≠ 0) :
    eval ![v,N,Z] E7.coefficient0=eval ![v,N,Z] E7.balance0 := by
  have hd0 := denominator0_ne v N Z h ho hz
  have hd1 := denominator1_ne v N Z h ho hz
  have hc : eval ![v,N,Z] (.mul (.pow (.var 0) 2) (.pow (.var 1) 2) : RExpr) ≠ 0 := by
    simpa [eval] using mul_ne_zero (pow_ne_zero 2 h.v_ne) (pow_ne_zero 2 h.N_ne)
  apply E7.coefficient0_eq
  · simpa only [E7.coefficient0,Recon.RationalCircuit.Regular,true_and,and_true] using hd1
  · simp only [E7.balance0,Recon.RationalCircuit.Regular,true_and,and_true]
    repeat' first | assumption | constructor
theorem coefficient1_balance (v N Z : K) (h : SourceRegular v N)
    (ho : ThirdSourceGuard811.TransportRegular v N Z) (hz : Z ≠ 0) :
    eval ![v,N,Z] E7.coefficient1=eval ![v,N,Z] E7.balance1 := by
  have hd0 := denominator0_ne v N Z h ho hz
  have hd1 := denominator1_ne v N Z h ho hz
  have hc : eval ![v,N,Z] (.mul (.pow (.var 0) 2) (.pow (.var 1) 2) : RExpr) ≠ 0 := by
    simpa [eval] using mul_ne_zero (pow_ne_zero 2 h.v_ne) (pow_ne_zero 2 h.N_ne)
  apply E7.coefficient1_eq
  · simpa only [E7.coefficient1,Recon.RationalCircuit.Regular,true_and,and_true] using hd1
  · simp only [E7.balance1,Recon.RationalCircuit.Regular,true_and,and_true]
    repeat' first | assumption | constructor
end CheckedE7
def originalFlux7 (v N Y Z : K) : K := (eval ![v,N,Z] E7.coefficient0*Y^0 + eval ![v,N,Z] E7.coefficient1*Y^1)
theorem actual_literal_flux7 (v N Y Z : K) (h : SourceRegular v N)
    (ho : ThirdSourceGuard811.TransportRegular v N Z) (hz : Z ≠ 0) (hy : Y ≠ 0) :
    originalFlux7 v N Y Z=eval ![v,N,Z] E7.linear*(Y-v^2*N^2)+
      eval ![v,N,Z] E7.zero*(1/Y-1/(v^2*N^2)) := by
  have hp0 : eval ![v,N,Z] E7.coefficient0=-(eval ![v,N,Z] E7.linear*(v^2*N^2)+eval ![v,N,Z] E7.zero/(v^2*N^2)) := by
    simpa [E7.balance0,E7.linear,E7.zero,eval,div_eq_mul_inv] using CheckedE7.coefficient0_balance v N Z h ho hz
  have hp1 : eval ![v,N,Z] E7.coefficient1=eval ![v,N,Z] E7.linear := by
    simpa [E7.balance1,E7.linear,E7.zero,eval,div_eq_mul_inv] using CheckedE7.coefficient1_balance v N Z h ho hz
  simp only [originalFlux7,hp0,hp1]
  have hb : eval ![v,N,Z] E7.zero=0 := by simp [E7.zero,eval]
  simp only [hb]
  have hc : v^2*N^2 ≠ 0 := mul_ne_zero (pow_ne_zero _ h.v_ne) (pow_ne_zero _ h.N_ne)
  generalize eval ![v,N,Z] E7.linear = a
  field_simp [h.v_ne,h.N_ne,hc,hy] <;> ring
#print axioms actual_literal_flux0
#print axioms actual_literal_flux7
end
end JonesRec.Holonomic.ThirdSourceFluxLiterals811
