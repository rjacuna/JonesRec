import JonesRec.Holonomic.TargetClosureBornDense811.GuardSupport
namespace JonesRec.Holonomic.TargetClosureBornDense811
open Recon Born3SecondBinding811
noncomputable section
variable {K : Type*} [Field K]
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
def OriginalN0 : RationalCircuit.Expr 3 := (.int (0))
theorem OriginalN0_binding (v N Y : K) : RationalCircuit.eval ![v,N,Y] OriginalN0 =
    PolynomialCircuit.eval ![v,N,Y] originalNumerator0 := by
  simp [OriginalN0,RationalCircuit.eval,originalNumerator0,PolynomialCircuit.eval] <;> ring
def OriginalD0 : RationalCircuit.Expr 3 := (.int (1))
theorem OriginalD0_binding (v N Y : K) : RationalCircuit.eval ![v,N,Y] OriginalD0 =
    PolynomialCircuit.eval ![v,N,Y] originalDenominator0 := by
  simp [OriginalD0,RationalCircuit.eval,originalDenominator0,PolynomialCircuit.eval] <;> ring
def Original0 : RationalCircuit.Expr 3 := .mul OriginalN0 (.inv OriginalD0)
theorem Original0_binding (v N Y : K) : RationalCircuit.eval ![v,N,Y] Original0 = originalValue v N Y 0 := by
  simp only [Original0,RationalCircuit.eval,OriginalN0_binding,OriginalD0_binding]
  simp [originalValue,originalNumerator,originalDenominator,div_eq_mul_inv]
theorem Original0_regular (v N Y : K) (h : BornRegular v N Y) (hi : N^2-Y ≠ 0) :
    RationalCircuit.Regular ![v,N,Y] Original0 := by
  refine ⟨regular_ofPoly ![v,N,Y] (.int (0)),
    regular_ofPoly ![v,N,Y] (.int (1)),?_⟩
  rw [OriginalD0_binding]
  exact original_denominator_ne v N Y h hi 0
def OriginalN1 : RationalCircuit.Expr 3 := (.add (.add (.mul (.int (-1)) (.pow (.var 2) 3)) (.add (.mul (.int (1)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2))))) (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 2) (.pow (.var 1) 4))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))) (.mul (.mul (.int (1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))))))
theorem OriginalN1_binding (v N Y : K) : RationalCircuit.eval ![v,N,Y] OriginalN1 =
    PolynomialCircuit.eval ![v,N,Y] originalNumerator1 := by
  simp [OriginalN1,RationalCircuit.eval,originalNumerator1,PolynomialCircuit.eval] <;> ring
def OriginalD1 : RationalCircuit.Expr 3 := (.add (.add (.mul (.int (1)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1))) (.add (.mul (.int (-1)) (.pow (.var 1) 4)) (.mul (.mul (.int (-2)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2))))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))) (.add (.mul (.mul (.int (1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 3))) (.mul (.mul (.int (-1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))))))
theorem OriginalD1_binding (v N Y : K) : RationalCircuit.eval ![v,N,Y] OriginalD1 =
    PolynomialCircuit.eval ![v,N,Y] originalDenominator1 := by
  simp [OriginalD1,RationalCircuit.eval,originalDenominator1,PolynomialCircuit.eval] <;> ring
def Original1 : RationalCircuit.Expr 3 := .mul OriginalN1 (.inv OriginalD1)
theorem Original1_binding (v N Y : K) : RationalCircuit.eval ![v,N,Y] Original1 = originalValue v N Y 1 := by
  simp only [Original1,RationalCircuit.eval,OriginalN1_binding,OriginalD1_binding]
  simp [originalValue,originalNumerator,originalDenominator,div_eq_mul_inv]
theorem Original1_regular (v N Y : K) (h : BornRegular v N Y) (hi : N^2-Y ≠ 0) :
    RationalCircuit.Regular ![v,N,Y] Original1 := by
  refine ⟨regular_ofPoly ![v,N,Y] (.add (.add (.mul (.int (-1)) (.pow (.var 2) 3)) (.add (.mul (.int (1)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2))))) (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 2) (.pow (.var 1) 4))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))) (.mul (.mul (.int (1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1)))))),
    regular_ofPoly ![v,N,Y] (.add (.add (.mul (.int (1)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1))) (.add (.mul (.int (-1)) (.pow (.var 1) 4)) (.mul (.mul (.int (-2)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2))))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))) (.add (.mul (.mul (.int (1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 3))) (.mul (.mul (.int (-1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2)))))),?_⟩
  rw [OriginalD1_binding]
  exact original_denominator_ne v N Y h hi 1
def OriginalN2 : RationalCircuit.Expr 3 := (.add (.mul (.int (-1)) (.pow (.var 2) 3)) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1)))))
theorem OriginalN2_binding (v N Y : K) : RationalCircuit.eval ![v,N,Y] OriginalN2 =
    PolynomialCircuit.eval ![v,N,Y] originalNumerator2 := by
  simp [OriginalN2,RationalCircuit.eval,originalNumerator2,PolynomialCircuit.eval] <;> ring
def OriginalD2 : RationalCircuit.Expr 3 := (.add (.add (.mul (.mul (.int (1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))) (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 6))) (.mul (.mul (.int (-2)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))) (.add (.mul (.mul (.int (1)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 3))) (.mul (.mul (.int (-1)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 2))))))
theorem OriginalD2_binding (v N Y : K) : RationalCircuit.eval ![v,N,Y] OriginalD2 =
    PolynomialCircuit.eval ![v,N,Y] originalDenominator2 := by
  simp [OriginalD2,RationalCircuit.eval,originalDenominator2,PolynomialCircuit.eval] <;> ring
def Original2 : RationalCircuit.Expr 3 := .mul OriginalN2 (.inv OriginalD2)
theorem Original2_binding (v N Y : K) : RationalCircuit.eval ![v,N,Y] Original2 = originalValue v N Y 2 := by
  simp only [Original2,RationalCircuit.eval,OriginalN2_binding,OriginalD2_binding]
  simp [originalValue,originalNumerator,originalDenominator,div_eq_mul_inv]
theorem Original2_regular (v N Y : K) (h : BornRegular v N Y) (hi : N^2-Y ≠ 0) :
    RationalCircuit.Regular ![v,N,Y] Original2 := by
  refine ⟨regular_ofPoly ![v,N,Y] (.add (.mul (.int (-1)) (.pow (.var 2) 3)) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))))),
    regular_ofPoly ![v,N,Y] (.add (.add (.mul (.mul (.int (1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))) (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 6))) (.mul (.mul (.int (-2)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))) (.add (.mul (.mul (.int (1)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 3))) (.mul (.mul (.int (-1)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 2)))))),?_⟩
  rw [OriginalD2_binding]
  exact original_denominator_ne v N Y h hi 2
def OriginalN3 : RationalCircuit.Expr 3 := (.add (.mul (.int (-1)) (.pow (.var 2) 3)) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1)))))
theorem OriginalN3_binding (v N Y : K) : RationalCircuit.eval ![v,N,Y] OriginalN3 =
    PolynomialCircuit.eval ![v,N,Y] originalNumerator3 := by
  simp [OriginalN3,RationalCircuit.eval,originalNumerator3,PolynomialCircuit.eval] <;> ring
def OriginalD3 : RationalCircuit.Expr 3 := (.add (.add (.add (.mul (.int (1)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1))) (.add (.mul (.int (-1)) (.pow (.var 1) 4)) (.mul (.mul (.int (-2)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2))))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))) (.add (.mul (.mul (.int (1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 3))) (.mul (.mul (.int (-1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2)))))) (.add (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))) (.add (.mul (.int (1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 8))) (.mul (.mul (.int (2)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 2))))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 1))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 3))) (.mul (.mul (.int (1)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 2)))))))
theorem OriginalD3_binding (v N Y : K) : RationalCircuit.eval ![v,N,Y] OriginalD3 =
    PolynomialCircuit.eval ![v,N,Y] originalDenominator3 := by
  simp [OriginalD3,RationalCircuit.eval,originalDenominator3,PolynomialCircuit.eval] <;> ring
def Original3 : RationalCircuit.Expr 3 := .mul OriginalN3 (.inv OriginalD3)
theorem Original3_binding (v N Y : K) : RationalCircuit.eval ![v,N,Y] Original3 = originalValue v N Y 3 := by
  simp only [Original3,RationalCircuit.eval,OriginalN3_binding,OriginalD3_binding]
  simp [originalValue,originalNumerator,originalDenominator,div_eq_mul_inv]
theorem Original3_regular (v N Y : K) (h : BornRegular v N Y) (hi : N^2-Y ≠ 0) :
    RationalCircuit.Regular ![v,N,Y] Original3 := by
  refine ⟨regular_ofPoly ![v,N,Y] (.add (.mul (.int (-1)) (.pow (.var 2) 3)) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))))),
    regular_ofPoly ![v,N,Y] (.add (.add (.add (.mul (.int (1)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1))) (.add (.mul (.int (-1)) (.pow (.var 1) 4)) (.mul (.mul (.int (-2)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2))))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))) (.add (.mul (.mul (.int (1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 3))) (.mul (.mul (.int (-1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2)))))) (.add (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))) (.add (.mul (.int (1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 8))) (.mul (.mul (.int (2)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 2))))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 1))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 3))) (.mul (.mul (.int (1)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 2))))))),?_⟩
  rw [OriginalD3_binding]
  exact original_denominator_ne v N Y h hi 3
def OriginalN4 : RationalCircuit.Expr 3 := (.add (.add (.mul (.int (1)) (.pow (.var 2) 3)) (.mul (.mul (.int (-1)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2)))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 3))) (.mul (.mul (.int (1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2)))))
theorem OriginalN4_binding (v N Y : K) : RationalCircuit.eval ![v,N,Y] OriginalN4 =
    PolynomialCircuit.eval ![v,N,Y] originalNumerator4 := by
  simp [OriginalN4,RationalCircuit.eval,originalNumerator4,PolynomialCircuit.eval] <;> ring
def OriginalD4 : RationalCircuit.Expr 3 := (.add (.add (.add (.mul (.int (-1)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1))) (.add (.mul (.int (1)) (.pow (.var 1) 4)) (.mul (.mul (.int (2)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2))))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 3))) (.mul (.mul (.int (1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2)))))) (.add (.add (.mul (.mul (.int (1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))) (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 8))) (.mul (.mul (.int (-2)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 2))))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 1))) (.add (.mul (.mul (.int (1)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 3))) (.mul (.mul (.int (-1)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 2)))))))
theorem OriginalD4_binding (v N Y : K) : RationalCircuit.eval ![v,N,Y] OriginalD4 =
    PolynomialCircuit.eval ![v,N,Y] originalDenominator4 := by
  simp [OriginalD4,RationalCircuit.eval,originalDenominator4,PolynomialCircuit.eval] <;> ring
def Original4 : RationalCircuit.Expr 3 := .mul OriginalN4 (.inv OriginalD4)
theorem Original4_binding (v N Y : K) : RationalCircuit.eval ![v,N,Y] Original4 = originalValue v N Y 4 := by
  simp only [Original4,RationalCircuit.eval,OriginalN4_binding,OriginalD4_binding]
  simp [originalValue,originalNumerator,originalDenominator,div_eq_mul_inv]
theorem Original4_regular (v N Y : K) (h : BornRegular v N Y) (hi : N^2-Y ≠ 0) :
    RationalCircuit.Regular ![v,N,Y] Original4 := by
  refine ⟨regular_ofPoly ![v,N,Y] (.add (.add (.mul (.int (1)) (.pow (.var 2) 3)) (.mul (.mul (.int (-1)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2)))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 3))) (.mul (.mul (.int (1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))))),
    regular_ofPoly ![v,N,Y] (.add (.add (.add (.mul (.int (-1)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1))) (.add (.mul (.int (1)) (.pow (.var 1) 4)) (.mul (.mul (.int (2)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2))))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 3))) (.mul (.mul (.int (1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2)))))) (.add (.add (.mul (.mul (.int (1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))) (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 8))) (.mul (.mul (.int (-2)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 2))))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 1))) (.add (.mul (.mul (.int (1)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 3))) (.mul (.mul (.int (-1)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 2))))))),?_⟩
  rw [OriginalD4_binding]
  exact original_denominator_ne v N Y h hi 4
def OriginalN5 : RationalCircuit.Expr 3 := (.add (.add (.add (.mul (.int (-1)) (.pow (.var 2) 2)) (.mul (.int (1)) (.pow (.var 2) 3))) (.add (.mul (.mul (.int (1)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2))))) (.add (.add (.mul (.mul (.int (1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 3)))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))))))
theorem OriginalN5_binding (v N Y : K) : RationalCircuit.eval ![v,N,Y] OriginalN5 =
    PolynomialCircuit.eval ![v,N,Y] originalNumerator5 := by
  simp [OriginalN5,RationalCircuit.eval,originalNumerator5,PolynomialCircuit.eval] <;> ring
def OriginalD5 : RationalCircuit.Expr 3 := (.add (.add (.add (.mul (.int (1)) (.pow (.var 2) 1)) (.add (.mul (.int (-1)) (.pow (.var 1) 2)) (.mul (.int (-2)) (.mul (.pow (.var 0) 2) (.pow (.var 2) 2))))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1))) (.add (.mul (.int (1)) (.mul (.pow (.var 0) 4) (.pow (.var 2) 3))) (.mul (.mul (.int (-1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2)))))) (.add (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))) (.add (.mul (.int (1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 6))) (.mul (.mul (.int (2)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 3))) (.mul (.mul (.int (1)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 2)))))))
theorem OriginalD5_binding (v N Y : K) : RationalCircuit.eval ![v,N,Y] OriginalD5 =
    PolynomialCircuit.eval ![v,N,Y] originalDenominator5 := by
  simp [OriginalD5,RationalCircuit.eval,originalDenominator5,PolynomialCircuit.eval] <;> ring
def Original5 : RationalCircuit.Expr 3 := .mul OriginalN5 (.inv OriginalD5)
theorem Original5_binding (v N Y : K) : RationalCircuit.eval ![v,N,Y] Original5 = originalValue v N Y 5 := by
  simp only [Original5,RationalCircuit.eval,OriginalN5_binding,OriginalD5_binding]
  simp [originalValue,originalNumerator,originalDenominator,div_eq_mul_inv]
theorem Original5_regular (v N Y : K) (h : BornRegular v N Y) (hi : N^2-Y ≠ 0) :
    RationalCircuit.Regular ![v,N,Y] Original5 := by
  refine ⟨regular_ofPoly ![v,N,Y] (.add (.add (.add (.mul (.int (-1)) (.pow (.var 2) 2)) (.mul (.int (1)) (.pow (.var 2) 3))) (.add (.mul (.mul (.int (1)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2))))) (.add (.add (.mul (.mul (.int (1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 3)))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2)))))),
    regular_ofPoly ![v,N,Y] (.add (.add (.add (.mul (.int (1)) (.pow (.var 2) 1)) (.add (.mul (.int (-1)) (.pow (.var 1) 2)) (.mul (.int (-2)) (.mul (.pow (.var 0) 2) (.pow (.var 2) 2))))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1))) (.add (.mul (.int (1)) (.mul (.pow (.var 0) 4) (.pow (.var 2) 3))) (.mul (.mul (.int (-1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2)))))) (.add (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))) (.add (.mul (.int (1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 6))) (.mul (.mul (.int (2)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 3))) (.mul (.mul (.int (1)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 2))))))),?_⟩
  rw [OriginalD5_binding]
  exact original_denominator_ne v N Y h hi 5
def OriginalN6 : RationalCircuit.Expr 3 := (.add (.add (.mul (.int (-1)) (.pow (.var 2) 3)) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2))) (.mul (.mul (.int (1)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 3))))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))) (.mul (.mul (.int (1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))))))
theorem OriginalN6_binding (v N Y : K) : RationalCircuit.eval ![v,N,Y] OriginalN6 =
    PolynomialCircuit.eval ![v,N,Y] originalNumerator6 := by
  simp [OriginalN6,RationalCircuit.eval,originalNumerator6,PolynomialCircuit.eval] <;> ring
def OriginalD6 : RationalCircuit.Expr 3 := (.add (.add (.add (.add (.mul (.int (1)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1))) (.mul (.int (-1)) (.pow (.var 1) 4))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2))) (.mul (.mul (.int (2)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))))) (.add (.add (.mul (.mul (.int (1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 3))) (.mul (.mul (.int (-1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2)))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))) (.add (.mul (.int (2)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 8))) (.mul (.mul (.int (4)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 2))))))) (.add (.add (.add (.mul (.mul (.int (-4)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 1))) (.mul (.mul (.int (-2)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 3)))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 2))) (.mul (.mul (.int (1)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 1))))) (.add (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 12) (.pow (.var 1) 12))) (.mul (.mul (.int (-2)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 2)))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 12) (.pow (.var 2) 1))) (.add (.mul (.mul (.int (1)) (.pow (.var 0) 16)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 3))) (.mul (.mul (.int (-1)) (.pow (.var 0) 16)) (.mul (.pow (.var 1) 12) (.pow (.var 2) 2))))))))
theorem OriginalD6_binding (v N Y : K) : RationalCircuit.eval ![v,N,Y] OriginalD6 =
    PolynomialCircuit.eval ![v,N,Y] originalDenominator6 := by
  simp [OriginalD6,RationalCircuit.eval,originalDenominator6,PolynomialCircuit.eval] <;> ring
def Original6 : RationalCircuit.Expr 3 := .mul OriginalN6 (.inv OriginalD6)
theorem Original6_binding (v N Y : K) : RationalCircuit.eval ![v,N,Y] Original6 = originalValue v N Y 6 := by
  simp only [Original6,RationalCircuit.eval,OriginalN6_binding,OriginalD6_binding]
  simp [originalValue,originalNumerator,originalDenominator,div_eq_mul_inv]
theorem Original6_regular (v N Y : K) (h : BornRegular v N Y) (hi : N^2-Y ≠ 0) :
    RationalCircuit.Regular ![v,N,Y] Original6 := by
  refine ⟨regular_ofPoly ![v,N,Y] (.add (.add (.mul (.int (-1)) (.pow (.var 2) 3)) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2))) (.mul (.mul (.int (1)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 3))))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))) (.mul (.mul (.int (1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1)))))),
    regular_ofPoly ![v,N,Y] (.add (.add (.add (.add (.mul (.int (1)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1))) (.mul (.int (-1)) (.pow (.var 1) 4))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2))) (.mul (.mul (.int (2)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))))) (.add (.add (.mul (.mul (.int (1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 3))) (.mul (.mul (.int (-1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2)))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))) (.add (.mul (.int (2)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 8))) (.mul (.mul (.int (4)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 2))))))) (.add (.add (.add (.mul (.mul (.int (-4)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 1))) (.mul (.mul (.int (-2)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 3)))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 2))) (.mul (.mul (.int (1)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 1))))) (.add (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 12) (.pow (.var 1) 12))) (.mul (.mul (.int (-2)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 2)))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 12) (.pow (.var 2) 1))) (.add (.mul (.mul (.int (1)) (.pow (.var 0) 16)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 3))) (.mul (.mul (.int (-1)) (.pow (.var 0) 16)) (.mul (.pow (.var 1) 12) (.pow (.var 2) 2)))))))),?_⟩
  rw [OriginalD6_binding]
  exact original_denominator_ne v N Y h hi 6
def OriginalN7 : RationalCircuit.Expr 3 := (.add (.mul (.int (1)) (.pow (.var 2) 3)) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2))) (.mul (.mul (.int (1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1)))))
theorem OriginalN7_binding (v N Y : K) : RationalCircuit.eval ![v,N,Y] OriginalN7 =
    PolynomialCircuit.eval ![v,N,Y] originalNumerator7 := by
  simp [OriginalN7,RationalCircuit.eval,originalNumerator7,PolynomialCircuit.eval] <;> ring
def OriginalD7 : RationalCircuit.Expr 3 := (.add (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))) (.add (.mul (.int (1)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 6))) (.mul (.mul (.int (2)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 3))) (.mul (.mul (.int (1)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 2))))))
theorem OriginalD7_binding (v N Y : K) : RationalCircuit.eval ![v,N,Y] OriginalD7 =
    PolynomialCircuit.eval ![v,N,Y] originalDenominator7 := by
  simp [OriginalD7,RationalCircuit.eval,originalDenominator7,PolynomialCircuit.eval] <;> ring
def Original7 : RationalCircuit.Expr 3 := .mul OriginalN7 (.inv OriginalD7)
theorem Original7_binding (v N Y : K) : RationalCircuit.eval ![v,N,Y] Original7 = originalValue v N Y 7 := by
  simp only [Original7,RationalCircuit.eval,OriginalN7_binding,OriginalD7_binding]
  simp [originalValue,originalNumerator,originalDenominator,div_eq_mul_inv]
theorem Original7_regular (v N Y : K) (h : BornRegular v N Y) (hi : N^2-Y ≠ 0) :
    RationalCircuit.Regular ![v,N,Y] Original7 := by
  refine ⟨regular_ofPoly ![v,N,Y] (.add (.mul (.int (1)) (.pow (.var 2) 3)) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2))) (.mul (.mul (.int (1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))))),
    regular_ofPoly ![v,N,Y] (.add (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))) (.add (.mul (.int (1)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 6))) (.mul (.mul (.int (2)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 3))) (.mul (.mul (.int (1)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 2)))))),?_⟩
  rw [OriginalD7_binding]
  exact original_denominator_ne v N Y h hi 7
def OriginalN8 : RationalCircuit.Expr 3 := (.add (.add (.add (.mul (.int (-1)) (.pow (.var 2) 3)) (.mul (.mul (.int (2)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2)))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 3))) (.mul (.mul (.int (-1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))))) (.add (.add (.mul (.mul (.int (-4)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 3)))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 1)))))))
theorem OriginalN8_binding (v N Y : K) : RationalCircuit.eval ![v,N,Y] OriginalN8 =
    PolynomialCircuit.eval ![v,N,Y] originalNumerator8 := by
  simp [OriginalN8,RationalCircuit.eval,originalNumerator8,PolynomialCircuit.eval] <;> ring
def OriginalD8 : RationalCircuit.Expr 3 := (.add (.add (.add (.add (.mul (.int (-1)) (.pow (.var 2) 1)) (.mul (.int (1)) (.pow (.var 1) 2))) (.add (.mul (.int (2)) (.mul (.pow (.var 0) 2) (.pow (.var 2) 2))) (.mul (.mul (.int (-2)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1))))) (.add (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 4) (.pow (.var 2) 3))) (.mul (.mul (.int (1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2)))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))) (.add (.mul (.int (-2)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 6))) (.mul (.mul (.int (-4)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))))))) (.add (.add (.add (.mul (.mul (.int (4)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))) (.mul (.mul (.int (2)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 3)))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 1))))) (.add (.add (.mul (.int (1)) (.mul (.pow (.var 0) 12) (.pow (.var 1) 10))) (.mul (.mul (.int (2)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 2)))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 1))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 16)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 3))) (.mul (.mul (.int (1)) (.pow (.var 0) 16)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 2))))))))
theorem OriginalD8_binding (v N Y : K) : RationalCircuit.eval ![v,N,Y] OriginalD8 =
    PolynomialCircuit.eval ![v,N,Y] originalDenominator8 := by
  simp [OriginalD8,RationalCircuit.eval,originalDenominator8,PolynomialCircuit.eval] <;> ring
def Original8 : RationalCircuit.Expr 3 := .mul OriginalN8 (.inv OriginalD8)
theorem Original8_binding (v N Y : K) : RationalCircuit.eval ![v,N,Y] Original8 = originalValue v N Y 8 := by
  simp only [Original8,RationalCircuit.eval,OriginalN8_binding,OriginalD8_binding]
  simp [originalValue,originalNumerator,originalDenominator,div_eq_mul_inv]
theorem Original8_regular (v N Y : K) (h : BornRegular v N Y) (hi : N^2-Y ≠ 0) :
    RationalCircuit.Regular ![v,N,Y] Original8 := by
  refine ⟨regular_ofPoly ![v,N,Y] (.add (.add (.add (.mul (.int (-1)) (.pow (.var 2) 3)) (.mul (.mul (.int (2)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2)))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 3))) (.mul (.mul (.int (-1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))))) (.add (.add (.mul (.mul (.int (-4)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 3)))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 1))))))),
    regular_ofPoly ![v,N,Y] (.add (.add (.add (.add (.mul (.int (-1)) (.pow (.var 2) 1)) (.mul (.int (1)) (.pow (.var 1) 2))) (.add (.mul (.int (2)) (.mul (.pow (.var 0) 2) (.pow (.var 2) 2))) (.mul (.mul (.int (-2)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1))))) (.add (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 4) (.pow (.var 2) 3))) (.mul (.mul (.int (1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2)))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))) (.add (.mul (.int (-2)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 6))) (.mul (.mul (.int (-4)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))))))) (.add (.add (.add (.mul (.mul (.int (4)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))) (.mul (.mul (.int (2)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 3)))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 1))))) (.add (.add (.mul (.int (1)) (.mul (.pow (.var 0) 12) (.pow (.var 1) 10))) (.mul (.mul (.int (2)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 2)))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 1))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 16)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 3))) (.mul (.mul (.int (1)) (.pow (.var 0) 16)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 2)))))))),?_⟩
  rw [OriginalD8_binding]
  exact original_denominator_ne v N Y h hi 8
def OriginalN9 : RationalCircuit.Expr 3 := (.add (.mul (.int (1)) (.mul (.pow (.var 0) 2) (.pow (.var 2) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1))))
theorem OriginalN9_binding (v N Y : K) : RationalCircuit.eval ![v,N,Y] OriginalN9 =
    PolynomialCircuit.eval ![v,N,Y] originalNumerator9 := by
  simp [OriginalN9,RationalCircuit.eval,originalNumerator9,PolynomialCircuit.eval] <;> ring
def OriginalD9 : RationalCircuit.Expr 3 := (.add (.add (.mul (.int (-1)) (.pow (.var 2) 1)) (.mul (.int (1)) (.pow (.var 1) 2))) (.add (.mul (.int (1)) (.mul (.pow (.var 0) 2) (.pow (.var 2) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1)))))
theorem OriginalD9_binding (v N Y : K) : RationalCircuit.eval ![v,N,Y] OriginalD9 =
    PolynomialCircuit.eval ![v,N,Y] originalDenominator9 := by
  simp [OriginalD9,RationalCircuit.eval,originalDenominator9,PolynomialCircuit.eval] <;> ring
def Original9 : RationalCircuit.Expr 3 := .mul OriginalN9 (.inv OriginalD9)
theorem Original9_binding (v N Y : K) : RationalCircuit.eval ![v,N,Y] Original9 = originalValue v N Y 9 := by
  simp only [Original9,RationalCircuit.eval,OriginalN9_binding,OriginalD9_binding]
  simp [originalValue,originalNumerator,originalDenominator,div_eq_mul_inv]
theorem Original9_regular (v N Y : K) (h : BornRegular v N Y) (hi : N^2-Y ≠ 0) :
    RationalCircuit.Regular ![v,N,Y] Original9 := by
  refine ⟨regular_ofPoly ![v,N,Y] (.add (.mul (.int (1)) (.mul (.pow (.var 0) 2) (.pow (.var 2) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1)))),
    regular_ofPoly ![v,N,Y] (.add (.add (.mul (.int (-1)) (.pow (.var 2) 1)) (.mul (.int (1)) (.pow (.var 1) 2))) (.add (.mul (.int (1)) (.mul (.pow (.var 0) 2) (.pow (.var 2) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1))))),?_⟩
  rw [OriginalD9_binding]
  exact original_denominator_ne v N Y h hi 9
def OriginalN10 : RationalCircuit.Expr 3 := (.add (.mul (.int (-1)) (.pow (.var 2) 2)) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1))) (.mul (.int (-1)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 4)))))
theorem OriginalN10_binding (v N Y : K) : RationalCircuit.eval ![v,N,Y] OriginalN10 =
    PolynomialCircuit.eval ![v,N,Y] originalNumerator10 := by
  simp [OriginalN10,RationalCircuit.eval,originalNumerator10,PolynomialCircuit.eval] <;> ring
def OriginalD10 : RationalCircuit.Expr 3 := (.add (.add (.mul (.mul (.int (1)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1))) (.mul (.int (-1)) (.mul (.pow (.var 0) 2) (.pow (.var 1) 4)))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2))) (.mul (.mul (.int (1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1)))))
theorem OriginalD10_binding (v N Y : K) : RationalCircuit.eval ![v,N,Y] OriginalD10 =
    PolynomialCircuit.eval ![v,N,Y] originalDenominator10 := by
  simp [OriginalD10,RationalCircuit.eval,originalDenominator10,PolynomialCircuit.eval] <;> ring
def Original10 : RationalCircuit.Expr 3 := .mul OriginalN10 (.inv OriginalD10)
theorem Original10_binding (v N Y : K) : RationalCircuit.eval ![v,N,Y] Original10 = originalValue v N Y 10 := by
  simp only [Original10,RationalCircuit.eval,OriginalN10_binding,OriginalD10_binding]
  simp [originalValue,originalNumerator,originalDenominator,div_eq_mul_inv]
theorem Original10_regular (v N Y : K) (h : BornRegular v N Y) (hi : N^2-Y ≠ 0) :
    RationalCircuit.Regular ![v,N,Y] Original10 := by
  refine ⟨regular_ofPoly ![v,N,Y] (.add (.mul (.int (-1)) (.pow (.var 2) 2)) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1))) (.mul (.int (-1)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 4))))),
    regular_ofPoly ![v,N,Y] (.add (.add (.mul (.mul (.int (1)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1))) (.mul (.int (-1)) (.mul (.pow (.var 0) 2) (.pow (.var 1) 4)))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2))) (.mul (.mul (.int (1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))))),?_⟩
  rw [OriginalD10_binding]
  exact original_denominator_ne v N Y h hi 10
def OriginalN11 : RationalCircuit.Expr 3 := (.add (.add (.mul (.int (1)) (.mul (.pow (.var 0) 4) (.pow (.var 2) 3))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 3))))) (.add (.mul (.mul (.int (1)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))))))
theorem OriginalN11_binding (v N Y : K) : RationalCircuit.eval ![v,N,Y] OriginalN11 =
    PolynomialCircuit.eval ![v,N,Y] originalNumerator11 := by
  simp [OriginalN11,RationalCircuit.eval,originalNumerator11,PolynomialCircuit.eval] <;> ring
def OriginalD11 : RationalCircuit.Expr 3 := (.add (.add (.add (.mul (.int (1)) (.pow (.var 2) 1)) (.add (.mul (.int (-1)) (.pow (.var 1) 2)) (.mul (.int (-2)) (.mul (.pow (.var 0) 2) (.pow (.var 2) 2))))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1))) (.add (.mul (.int (1)) (.mul (.pow (.var 0) 4) (.pow (.var 2) 3))) (.mul (.mul (.int (-1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2)))))) (.add (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))) (.add (.mul (.int (1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 6))) (.mul (.mul (.int (2)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 3))) (.mul (.mul (.int (1)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 2)))))))
theorem OriginalD11_binding (v N Y : K) : RationalCircuit.eval ![v,N,Y] OriginalD11 =
    PolynomialCircuit.eval ![v,N,Y] originalDenominator11 := by
  simp [OriginalD11,RationalCircuit.eval,originalDenominator11,PolynomialCircuit.eval] <;> ring
def Original11 : RationalCircuit.Expr 3 := .mul OriginalN11 (.inv OriginalD11)
theorem Original11_binding (v N Y : K) : RationalCircuit.eval ![v,N,Y] Original11 = originalValue v N Y 11 := by
  simp only [Original11,RationalCircuit.eval,OriginalN11_binding,OriginalD11_binding]
  simp [originalValue,originalNumerator,originalDenominator,div_eq_mul_inv]
theorem Original11_regular (v N Y : K) (h : BornRegular v N Y) (hi : N^2-Y ≠ 0) :
    RationalCircuit.Regular ![v,N,Y] Original11 := by
  refine ⟨regular_ofPoly ![v,N,Y] (.add (.add (.mul (.int (1)) (.mul (.pow (.var 0) 4) (.pow (.var 2) 3))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 3))))) (.add (.mul (.mul (.int (1)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1)))))),
    regular_ofPoly ![v,N,Y] (.add (.add (.add (.mul (.int (1)) (.pow (.var 2) 1)) (.add (.mul (.int (-1)) (.pow (.var 1) 2)) (.mul (.int (-2)) (.mul (.pow (.var 0) 2) (.pow (.var 2) 2))))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1))) (.add (.mul (.int (1)) (.mul (.pow (.var 0) 4) (.pow (.var 2) 3))) (.mul (.mul (.int (-1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2)))))) (.add (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))) (.add (.mul (.int (1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 6))) (.mul (.mul (.int (2)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 3))) (.mul (.mul (.int (1)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 2))))))),?_⟩
  rw [OriginalD11_binding]
  exact original_denominator_ne v N Y h hi 11
def OriginalN12 : RationalCircuit.Expr 3 := (.add (.add (.mul (.int (-1)) (.pow (.var 2) 3)) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2))) (.mul (.mul (.int (1)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 3))))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))) (.mul (.mul (.int (1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))))))
theorem OriginalN12_binding (v N Y : K) : RationalCircuit.eval ![v,N,Y] OriginalN12 =
    PolynomialCircuit.eval ![v,N,Y] originalNumerator12 := by
  simp [OriginalN12,RationalCircuit.eval,originalNumerator12,PolynomialCircuit.eval] <;> ring
def OriginalD12 : RationalCircuit.Expr 3 := (.add (.add (.mul (.int (-1)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1))) (.add (.mul (.int (1)) (.pow (.var 1) 4)) (.mul (.mul (.int (2)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2))))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 3))) (.mul (.mul (.int (1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))))))
theorem OriginalD12_binding (v N Y : K) : RationalCircuit.eval ![v,N,Y] OriginalD12 =
    PolynomialCircuit.eval ![v,N,Y] originalDenominator12 := by
  simp [OriginalD12,RationalCircuit.eval,originalDenominator12,PolynomialCircuit.eval] <;> ring
def Original12 : RationalCircuit.Expr 3 := .mul OriginalN12 (.inv OriginalD12)
theorem Original12_binding (v N Y : K) : RationalCircuit.eval ![v,N,Y] Original12 = originalValue v N Y 12 := by
  simp only [Original12,RationalCircuit.eval,OriginalN12_binding,OriginalD12_binding]
  simp [originalValue,originalNumerator,originalDenominator,div_eq_mul_inv]
theorem Original12_regular (v N Y : K) (h : BornRegular v N Y) (hi : N^2-Y ≠ 0) :
    RationalCircuit.Regular ![v,N,Y] Original12 := by
  refine ⟨regular_ofPoly ![v,N,Y] (.add (.add (.mul (.int (-1)) (.pow (.var 2) 3)) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2))) (.mul (.mul (.int (1)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 3))))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))) (.mul (.mul (.int (1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1)))))),
    regular_ofPoly ![v,N,Y] (.add (.add (.mul (.int (-1)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1))) (.add (.mul (.int (1)) (.pow (.var 1) 4)) (.mul (.mul (.int (2)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2))))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 3))) (.mul (.mul (.int (1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2)))))),?_⟩
  rw [OriginalD12_binding]
  exact original_denominator_ne v N Y h hi 12
def OriginalN13 : RationalCircuit.Expr 3 := (.add (.add (.mul (.int (1)) (.pow (.var 2) 2)) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 3))))) (.add (.mul (.int (1)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 4))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))))))
theorem OriginalN13_binding (v N Y : K) : RationalCircuit.eval ![v,N,Y] OriginalN13 =
    PolynomialCircuit.eval ![v,N,Y] originalNumerator13 := by
  simp [OriginalN13,RationalCircuit.eval,originalNumerator13,PolynomialCircuit.eval] <;> ring
def OriginalD13 : RationalCircuit.Expr 3 := (.add (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1))) (.add (.mul (.int (1)) (.mul (.pow (.var 0) 2) (.pow (.var 1) 4))) (.mul (.mul (.int (2)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2))))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 3))) (.mul (.mul (.int (1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))))))
theorem OriginalD13_binding (v N Y : K) : RationalCircuit.eval ![v,N,Y] OriginalD13 =
    PolynomialCircuit.eval ![v,N,Y] originalDenominator13 := by
  simp [OriginalD13,RationalCircuit.eval,originalDenominator13,PolynomialCircuit.eval] <;> ring
def Original13 : RationalCircuit.Expr 3 := .mul OriginalN13 (.inv OriginalD13)
theorem Original13_binding (v N Y : K) : RationalCircuit.eval ![v,N,Y] Original13 = originalValue v N Y 13 := by
  simp only [Original13,RationalCircuit.eval,OriginalN13_binding,OriginalD13_binding]
  simp [originalValue,originalNumerator,originalDenominator,div_eq_mul_inv]
theorem Original13_regular (v N Y : K) (h : BornRegular v N Y) (hi : N^2-Y ≠ 0) :
    RationalCircuit.Regular ![v,N,Y] Original13 := by
  refine ⟨regular_ofPoly ![v,N,Y] (.add (.add (.mul (.int (1)) (.pow (.var 2) 2)) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 3))))) (.add (.mul (.int (1)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 4))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1)))))),
    regular_ofPoly ![v,N,Y] (.add (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1))) (.add (.mul (.int (1)) (.mul (.pow (.var 0) 2) (.pow (.var 1) 4))) (.mul (.mul (.int (2)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2))))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 3))) (.mul (.mul (.int (1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2)))))),?_⟩
  rw [OriginalD13_binding]
  exact original_denominator_ne v N Y h hi 13
def OriginalN14 : RationalCircuit.Expr 3 := (.add (.add (.mul (.int (1)) (.pow (.var 2) 1)) (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 2) (.pow (.var 2) 3))) (.mul (.int (-1)) (.mul (.pow (.var 0) 2) (.pow (.var 1) 2))))) (.add (.mul (.mul (.int (1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 3))) (.add (.mul (.mul (.int (1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))))))
theorem OriginalN14_binding (v N Y : K) : RationalCircuit.eval ![v,N,Y] OriginalN14 =
    PolynomialCircuit.eval ![v,N,Y] originalNumerator14 := by
  simp [OriginalN14,RationalCircuit.eval,originalNumerator14,PolynomialCircuit.eval] <;> ring
def OriginalD14 : RationalCircuit.Expr 3 := (.add (.add (.mul (.int (1)) (.pow (.var 2) 1)) (.add (.mul (.int (-1)) (.pow (.var 1) 2)) (.mul (.int (-2)) (.mul (.pow (.var 0) 2) (.pow (.var 2) 2))))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1))) (.add (.mul (.int (1)) (.mul (.pow (.var 0) 4) (.pow (.var 2) 3))) (.mul (.mul (.int (-1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2))))))
theorem OriginalD14_binding (v N Y : K) : RationalCircuit.eval ![v,N,Y] OriginalD14 =
    PolynomialCircuit.eval ![v,N,Y] originalDenominator14 := by
  simp [OriginalD14,RationalCircuit.eval,originalDenominator14,PolynomialCircuit.eval] <;> ring
def Original14 : RationalCircuit.Expr 3 := .mul OriginalN14 (.inv OriginalD14)
theorem Original14_binding (v N Y : K) : RationalCircuit.eval ![v,N,Y] Original14 = originalValue v N Y 14 := by
  simp only [Original14,RationalCircuit.eval,OriginalN14_binding,OriginalD14_binding]
  simp [originalValue,originalNumerator,originalDenominator,div_eq_mul_inv]
theorem Original14_regular (v N Y : K) (h : BornRegular v N Y) (hi : N^2-Y ≠ 0) :
    RationalCircuit.Regular ![v,N,Y] Original14 := by
  refine ⟨regular_ofPoly ![v,N,Y] (.add (.add (.mul (.int (1)) (.pow (.var 2) 1)) (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 2) (.pow (.var 2) 3))) (.mul (.int (-1)) (.mul (.pow (.var 0) 2) (.pow (.var 1) 2))))) (.add (.mul (.mul (.int (1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 3))) (.add (.mul (.mul (.int (1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2)))))),
    regular_ofPoly ![v,N,Y] (.add (.add (.mul (.int (1)) (.pow (.var 2) 1)) (.add (.mul (.int (-1)) (.pow (.var 1) 2)) (.mul (.int (-2)) (.mul (.pow (.var 0) 2) (.pow (.var 2) 2))))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1))) (.add (.mul (.int (1)) (.mul (.pow (.var 0) 4) (.pow (.var 2) 3))) (.mul (.mul (.int (-1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2)))))),?_⟩
  rw [OriginalD14_binding]
  exact original_denominator_ne v N Y h hi 14
def OriginalN15 : RationalCircuit.Expr 3 := (.add (.add (.add (.mul (.int (-1)) (.pow (.var 2) 2)) (.mul (.int (1)) (.pow (.var 2) 3))) (.add (.mul (.mul (.int (1)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2))))) (.add (.add (.mul (.mul (.int (1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 3)))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))))))
theorem OriginalN15_binding (v N Y : K) : RationalCircuit.eval ![v,N,Y] OriginalN15 =
    PolynomialCircuit.eval ![v,N,Y] originalNumerator15 := by
  simp [OriginalN15,RationalCircuit.eval,originalNumerator15,PolynomialCircuit.eval] <;> ring
def OriginalD15 : RationalCircuit.Expr 3 := (.add (.add (.mul (.int (-1)) (.pow (.var 2) 1)) (.add (.mul (.int (1)) (.pow (.var 1) 2)) (.mul (.int (2)) (.mul (.pow (.var 0) 2) (.pow (.var 2) 2))))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1))) (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 4) (.pow (.var 2) 3))) (.mul (.mul (.int (1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2))))))
theorem OriginalD15_binding (v N Y : K) : RationalCircuit.eval ![v,N,Y] OriginalD15 =
    PolynomialCircuit.eval ![v,N,Y] originalDenominator15 := by
  simp [OriginalD15,RationalCircuit.eval,originalDenominator15,PolynomialCircuit.eval] <;> ring
def Original15 : RationalCircuit.Expr 3 := .mul OriginalN15 (.inv OriginalD15)
theorem Original15_binding (v N Y : K) : RationalCircuit.eval ![v,N,Y] Original15 = originalValue v N Y 15 := by
  simp only [Original15,RationalCircuit.eval,OriginalN15_binding,OriginalD15_binding]
  simp [originalValue,originalNumerator,originalDenominator,div_eq_mul_inv]
theorem Original15_regular (v N Y : K) (h : BornRegular v N Y) (hi : N^2-Y ≠ 0) :
    RationalCircuit.Regular ![v,N,Y] Original15 := by
  refine ⟨regular_ofPoly ![v,N,Y] (.add (.add (.add (.mul (.int (-1)) (.pow (.var 2) 2)) (.mul (.int (1)) (.pow (.var 2) 3))) (.add (.mul (.mul (.int (1)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2))))) (.add (.add (.mul (.mul (.int (1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 3)))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2)))))),
    regular_ofPoly ![v,N,Y] (.add (.add (.mul (.int (-1)) (.pow (.var 2) 1)) (.add (.mul (.int (1)) (.pow (.var 1) 2)) (.mul (.int (2)) (.mul (.pow (.var 0) 2) (.pow (.var 2) 2))))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1))) (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 4) (.pow (.var 2) 3))) (.mul (.mul (.int (1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2)))))),?_⟩
  rw [OriginalD15_binding]
  exact original_denominator_ne v N Y h hi 15
def OriginalN16 : RationalCircuit.Expr 3 := (.add (.add (.mul (.int (1)) (.mul (.pow (.var 0) 2) (.pow (.var 2) 3))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 3))))) (.add (.mul (.mul (.int (1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))))))
theorem OriginalN16_binding (v N Y : K) : RationalCircuit.eval ![v,N,Y] OriginalN16 =
    PolynomialCircuit.eval ![v,N,Y] originalNumerator16 := by
  simp [OriginalN16,RationalCircuit.eval,originalNumerator16,PolynomialCircuit.eval] <;> ring
def OriginalD16 : RationalCircuit.Expr 3 := (.add (.add (.add (.mul (.int (-1)) (.pow (.var 2) 1)) (.add (.mul (.int (1)) (.pow (.var 1) 2)) (.mul (.int (2)) (.mul (.pow (.var 0) 2) (.pow (.var 2) 2))))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1))) (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 4) (.pow (.var 2) 3))) (.mul (.mul (.int (1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2)))))) (.add (.add (.mul (.mul (.int (1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))) (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 6))) (.mul (.mul (.int (-2)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))) (.add (.mul (.mul (.int (1)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 3))) (.mul (.mul (.int (-1)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 2)))))))
theorem OriginalD16_binding (v N Y : K) : RationalCircuit.eval ![v,N,Y] OriginalD16 =
    PolynomialCircuit.eval ![v,N,Y] originalDenominator16 := by
  simp [OriginalD16,RationalCircuit.eval,originalDenominator16,PolynomialCircuit.eval] <;> ring
def Original16 : RationalCircuit.Expr 3 := .mul OriginalN16 (.inv OriginalD16)
theorem Original16_binding (v N Y : K) : RationalCircuit.eval ![v,N,Y] Original16 = originalValue v N Y 16 := by
  simp only [Original16,RationalCircuit.eval,OriginalN16_binding,OriginalD16_binding]
  simp [originalValue,originalNumerator,originalDenominator,div_eq_mul_inv]
theorem Original16_regular (v N Y : K) (h : BornRegular v N Y) (hi : N^2-Y ≠ 0) :
    RationalCircuit.Regular ![v,N,Y] Original16 := by
  refine ⟨regular_ofPoly ![v,N,Y] (.add (.add (.mul (.int (1)) (.mul (.pow (.var 0) 2) (.pow (.var 2) 3))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 3))))) (.add (.mul (.mul (.int (1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1)))))),
    regular_ofPoly ![v,N,Y] (.add (.add (.add (.mul (.int (-1)) (.pow (.var 2) 1)) (.add (.mul (.int (1)) (.pow (.var 1) 2)) (.mul (.int (2)) (.mul (.pow (.var 0) 2) (.pow (.var 2) 2))))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1))) (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 4) (.pow (.var 2) 3))) (.mul (.mul (.int (1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2)))))) (.add (.add (.mul (.mul (.int (1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))) (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 6))) (.mul (.mul (.int (-2)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))) (.add (.mul (.mul (.int (1)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 3))) (.mul (.mul (.int (-1)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 2))))))),?_⟩
  rw [OriginalD16_binding]
  exact original_denominator_ne v N Y h hi 16
def OriginalN17 : RationalCircuit.Expr 3 := (.add (.add (.add (.mul (.int (-1)) (.pow (.var 2) 3)) (.mul (.mul (.int (2)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2)))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 3))) (.mul (.mul (.int (-1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))))) (.add (.add (.mul (.mul (.int (-4)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 3)))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 1)))))))
theorem OriginalN17_binding (v N Y : K) : RationalCircuit.eval ![v,N,Y] OriginalN17 =
    PolynomialCircuit.eval ![v,N,Y] originalNumerator17 := by
  simp [OriginalN17,RationalCircuit.eval,originalNumerator17,PolynomialCircuit.eval] <;> ring
def OriginalD17 : RationalCircuit.Expr 3 := (.add (.add (.add (.mul (.int (1)) (.pow (.var 2) 1)) (.add (.mul (.int (-1)) (.pow (.var 1) 2)) (.mul (.int (-2)) (.mul (.pow (.var 0) 2) (.pow (.var 2) 2))))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1))) (.add (.mul (.int (1)) (.mul (.pow (.var 0) 4) (.pow (.var 2) 3))) (.mul (.mul (.int (-1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2)))))) (.add (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))) (.add (.mul (.int (1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 6))) (.mul (.mul (.int (2)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 3))) (.mul (.mul (.int (1)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 2)))))))
theorem OriginalD17_binding (v N Y : K) : RationalCircuit.eval ![v,N,Y] OriginalD17 =
    PolynomialCircuit.eval ![v,N,Y] originalDenominator17 := by
  simp [OriginalD17,RationalCircuit.eval,originalDenominator17,PolynomialCircuit.eval] <;> ring
def Original17 : RationalCircuit.Expr 3 := .mul OriginalN17 (.inv OriginalD17)
theorem Original17_binding (v N Y : K) : RationalCircuit.eval ![v,N,Y] Original17 = originalValue v N Y 17 := by
  simp only [Original17,RationalCircuit.eval,OriginalN17_binding,OriginalD17_binding]
  simp [originalValue,originalNumerator,originalDenominator,div_eq_mul_inv]
theorem Original17_regular (v N Y : K) (h : BornRegular v N Y) (hi : N^2-Y ≠ 0) :
    RationalCircuit.Regular ![v,N,Y] Original17 := by
  refine ⟨regular_ofPoly ![v,N,Y] (.add (.add (.add (.mul (.int (-1)) (.pow (.var 2) 3)) (.mul (.mul (.int (2)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2)))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 3))) (.mul (.mul (.int (-1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))))) (.add (.add (.mul (.mul (.int (-4)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 3)))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 1))))))),
    regular_ofPoly ![v,N,Y] (.add (.add (.add (.mul (.int (1)) (.pow (.var 2) 1)) (.add (.mul (.int (-1)) (.pow (.var 1) 2)) (.mul (.int (-2)) (.mul (.pow (.var 0) 2) (.pow (.var 2) 2))))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1))) (.add (.mul (.int (1)) (.mul (.pow (.var 0) 4) (.pow (.var 2) 3))) (.mul (.mul (.int (-1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2)))))) (.add (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))) (.add (.mul (.int (1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 6))) (.mul (.mul (.int (2)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 3))) (.mul (.mul (.int (1)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 2))))))),?_⟩
  rw [OriginalD17_binding]
  exact original_denominator_ne v N Y h hi 17
def OriginalN18 : RationalCircuit.Expr 3 := (.add (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 7)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 3))) (.add (.mul (.mul (.int (1)) (.pow (.var 0) 9)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 3))) (.mul (.mul (.int (2)) (.pow (.var 0) 9)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 2))))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 11)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 2))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 11)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 13)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 1))))))
theorem OriginalN18_binding (v N Y : K) : RationalCircuit.eval ![v,N,Y] OriginalN18 =
    PolynomialCircuit.eval ![v,N,Y] originalNumerator18 := by
  simp [OriginalN18,RationalCircuit.eval,originalNumerator18,PolynomialCircuit.eval] <;> ring
def OriginalD18 : RationalCircuit.Expr 3 := (.add (.add (.add (.mul (.int (-1)) (.pow (.var 2) 1)) (.add (.mul (.int (1)) (.pow (.var 1) 2)) (.mul (.int (2)) (.mul (.pow (.var 0) 2) (.pow (.var 2) 2))))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1))) (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 4) (.pow (.var 2) 3))) (.mul (.mul (.int (1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2)))))) (.add (.add (.mul (.mul (.int (1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))) (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 6))) (.mul (.mul (.int (-2)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))) (.add (.mul (.mul (.int (1)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 3))) (.mul (.mul (.int (-1)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 2)))))))
theorem OriginalD18_binding (v N Y : K) : RationalCircuit.eval ![v,N,Y] OriginalD18 =
    PolynomialCircuit.eval ![v,N,Y] originalDenominator18 := by
  simp [OriginalD18,RationalCircuit.eval,originalDenominator18,PolynomialCircuit.eval] <;> ring
def Original18 : RationalCircuit.Expr 3 := .mul OriginalN18 (.inv OriginalD18)
theorem Original18_binding (v N Y : K) : RationalCircuit.eval ![v,N,Y] Original18 = originalValue v N Y 18 := by
  simp only [Original18,RationalCircuit.eval,OriginalN18_binding,OriginalD18_binding]
  simp [originalValue,originalNumerator,originalDenominator,div_eq_mul_inv]
theorem Original18_regular (v N Y : K) (h : BornRegular v N Y) (hi : N^2-Y ≠ 0) :
    RationalCircuit.Regular ![v,N,Y] Original18 := by
  refine ⟨regular_ofPoly ![v,N,Y] (.add (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 7)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 3))) (.add (.mul (.mul (.int (1)) (.pow (.var 0) 9)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 3))) (.mul (.mul (.int (2)) (.pow (.var 0) 9)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 2))))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 11)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 2))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 11)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 13)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 1)))))),
    regular_ofPoly ![v,N,Y] (.add (.add (.add (.mul (.int (-1)) (.pow (.var 2) 1)) (.add (.mul (.int (1)) (.pow (.var 1) 2)) (.mul (.int (2)) (.mul (.pow (.var 0) 2) (.pow (.var 2) 2))))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1))) (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 4) (.pow (.var 2) 3))) (.mul (.mul (.int (1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2)))))) (.add (.add (.mul (.mul (.int (1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))) (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 6))) (.mul (.mul (.int (-2)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))) (.add (.mul (.mul (.int (1)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 3))) (.mul (.mul (.int (-1)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 2))))))),?_⟩
  rw [OriginalD18_binding]
  exact original_denominator_ne v N Y h hi 18
def OriginalN19 : RationalCircuit.Expr 3 := (.add (.add (.mul (.int (1)) (.pow (.var 2) 1)) (.mul (.int (-1)) (.pow (.var 2) 2))) (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 2) (.pow (.var 1) 2))) (.mul (.mul (.int (1)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1)))))
theorem OriginalN19_binding (v N Y : K) : RationalCircuit.eval ![v,N,Y] OriginalN19 =
    PolynomialCircuit.eval ![v,N,Y] originalNumerator19 := by
  simp [OriginalN19,RationalCircuit.eval,originalNumerator19,PolynomialCircuit.eval] <;> ring
def OriginalD19 : RationalCircuit.Expr 3 := (.add (.add (.mul (.int (1)) (.pow (.var 2) 1)) (.mul (.int (-1)) (.pow (.var 1) 2))) (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 2) (.pow (.var 2) 2))) (.mul (.mul (.int (1)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1)))))
theorem OriginalD19_binding (v N Y : K) : RationalCircuit.eval ![v,N,Y] OriginalD19 =
    PolynomialCircuit.eval ![v,N,Y] originalDenominator19 := by
  simp [OriginalD19,RationalCircuit.eval,originalDenominator19,PolynomialCircuit.eval] <;> ring
def Original19 : RationalCircuit.Expr 3 := .mul OriginalN19 (.inv OriginalD19)
theorem Original19_binding (v N Y : K) : RationalCircuit.eval ![v,N,Y] Original19 = originalValue v N Y 19 := by
  simp only [Original19,RationalCircuit.eval,OriginalN19_binding,OriginalD19_binding]
  simp [originalValue,originalNumerator,originalDenominator,div_eq_mul_inv]
theorem Original19_regular (v N Y : K) (h : BornRegular v N Y) (hi : N^2-Y ≠ 0) :
    RationalCircuit.Regular ![v,N,Y] Original19 := by
  refine ⟨regular_ofPoly ![v,N,Y] (.add (.add (.mul (.int (1)) (.pow (.var 2) 1)) (.mul (.int (-1)) (.pow (.var 2) 2))) (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 2) (.pow (.var 1) 2))) (.mul (.mul (.int (1)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1))))),
    regular_ofPoly ![v,N,Y] (.add (.add (.mul (.int (1)) (.pow (.var 2) 1)) (.mul (.int (-1)) (.pow (.var 1) 2))) (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 2) (.pow (.var 2) 2))) (.mul (.mul (.int (1)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1))))),?_⟩
  rw [OriginalD19_binding]
  exact original_denominator_ne v N Y h hi 19
def OriginalN20 : RationalCircuit.Expr 3 := (.add (.add (.add (.mul (.int (1)) (.mul (.pow (.var 0) 2) (.pow (.var 2) 3))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 3))))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 3))) (.add (.mul (.mul (.int (1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))) (.mul (.mul (.int (2)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2)))))) (.add (.add (.mul (.mul (.int (2)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))) (.add (.mul (.mul (.int (1)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 3))) (.mul (.mul (.int (-1)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 2))) (.mul (.mul (.int (1)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 1)))))))
theorem OriginalN20_binding (v N Y : K) : RationalCircuit.eval ![v,N,Y] OriginalN20 =
    PolynomialCircuit.eval ![v,N,Y] originalNumerator20 := by
  simp [OriginalN20,RationalCircuit.eval,originalNumerator20,PolynomialCircuit.eval] <;> ring
def OriginalD20 : RationalCircuit.Expr 3 := (.add (.add (.add (.mul (.int (1)) (.pow (.var 2) 1)) (.add (.mul (.int (-1)) (.pow (.var 1) 2)) (.mul (.int (-2)) (.mul (.pow (.var 0) 2) (.pow (.var 2) 2))))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1))) (.add (.mul (.int (1)) (.mul (.pow (.var 0) 4) (.pow (.var 2) 3))) (.mul (.mul (.int (-1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2)))))) (.add (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))) (.add (.mul (.int (1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 6))) (.mul (.mul (.int (2)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 3))) (.mul (.mul (.int (1)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 2)))))))
theorem OriginalD20_binding (v N Y : K) : RationalCircuit.eval ![v,N,Y] OriginalD20 =
    PolynomialCircuit.eval ![v,N,Y] originalDenominator20 := by
  simp [OriginalD20,RationalCircuit.eval,originalDenominator20,PolynomialCircuit.eval] <;> ring
def Original20 : RationalCircuit.Expr 3 := .mul OriginalN20 (.inv OriginalD20)
theorem Original20_binding (v N Y : K) : RationalCircuit.eval ![v,N,Y] Original20 = originalValue v N Y 20 := by
  simp only [Original20,RationalCircuit.eval,OriginalN20_binding,OriginalD20_binding]
  simp [originalValue,originalNumerator,originalDenominator,div_eq_mul_inv]
theorem Original20_regular (v N Y : K) (h : BornRegular v N Y) (hi : N^2-Y ≠ 0) :
    RationalCircuit.Regular ![v,N,Y] Original20 := by
  refine ⟨regular_ofPoly ![v,N,Y] (.add (.add (.add (.mul (.int (1)) (.mul (.pow (.var 0) 2) (.pow (.var 2) 3))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 3))))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 3))) (.add (.mul (.mul (.int (1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))) (.mul (.mul (.int (2)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2)))))) (.add (.add (.mul (.mul (.int (2)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))) (.add (.mul (.mul (.int (1)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 3))) (.mul (.mul (.int (-1)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 2))) (.mul (.mul (.int (1)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 1))))))),
    regular_ofPoly ![v,N,Y] (.add (.add (.add (.mul (.int (1)) (.pow (.var 2) 1)) (.add (.mul (.int (-1)) (.pow (.var 1) 2)) (.mul (.int (-2)) (.mul (.pow (.var 0) 2) (.pow (.var 2) 2))))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1))) (.add (.mul (.int (1)) (.mul (.pow (.var 0) 4) (.pow (.var 2) 3))) (.mul (.mul (.int (-1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2)))))) (.add (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))) (.add (.mul (.int (1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 6))) (.mul (.mul (.int (2)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 3))) (.mul (.mul (.int (1)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 2))))))),?_⟩
  rw [OriginalD20_binding]
  exact original_denominator_ne v N Y h hi 20
end
end JonesRec.Holonomic.TargetClosureBornDense811
