import JonesRec.Holonomic.SelectedThirdRow3Recipes811
import JonesRec.Holonomic.ThirdSourceGuard811

/-! Exact original denominator factors of selected row3. The third-index
transport excludes k3=n, while the second index ranges over all natural
values, including its genuine terminal. No N²−Y guard is introduced. -/
namespace JonesRec.Holonomic.SelectedThirdRow3Guards811
open Recon.PolynomialCircuit SelectedThirdRow3Recipes811
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 2000000
set_option maxRecDepth 30000
structure Regular (v N Y Z : K) : Prop extends ThirdSourceGuard811.TransportRegular v N Z where
  Y_ne : Y ≠ 0

private theorem d126_factor (v N Y Z : K) :
    eval (SelectedThirdRow3Recipes811.point v N Y Z) d126=eval (SelectedThirdRow3Recipes811.point v N Y Z) (.mul (.mul (.int (-1)) f0) (.mul f1 (.pow f2 2))) := by
  simp only [d126,f0,f1,f2,eval,SelectedThirdRow3Recipes811.point,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.cons_val_three,Int.cast_neg,Int.cast_one]
  ring

private theorem d127_factor (v N Y Z : K) :
    eval (SelectedThirdRow3Recipes811.point v N Y Z) d127=eval (SelectedThirdRow3Recipes811.point v N Y Z) (.mul (.mul (.mul (.int (-1)) f0) (.mul (.pow f3 2) (.pow f4 2))) (.mul (.mul f1 (.pow f2 2)) (.mul f5 f6))) := by
  simp only [d127,f0,f3,f4,f1,f2,f5,f6,eval,SelectedThirdRow3Recipes811.point,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.cons_val_three,Int.cast_neg,Int.cast_one]
  ring

private theorem d128_factor (v N Y Z : K) :
    eval (SelectedThirdRow3Recipes811.point v N Y Z) d128=eval (SelectedThirdRow3Recipes811.point v N Y Z) (.mul (.mul (.int (-1)) (.mul f0 (.pow f3 2))) (.mul (.pow f4 2) (.mul f1 (.pow f2 2)))) := by
  simp only [d128,f0,f3,f4,f1,f2,eval,SelectedThirdRow3Recipes811.point,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.cons_val_three,Int.cast_neg,Int.cast_one]
  ring

private theorem d279_factor (v N Y Z : K) :
    eval (SelectedThirdRow3Recipes811.point v N Y Z) d279=eval (SelectedThirdRow3Recipes811.point v N Y Z) (.mul (.mul (.mul (.int (-1)) f0) (.mul (.pow f3 2) (.pow f4 2))) (.mul (.mul f1 (.pow f2 2)) (.mul f5 f6))) := by
  simp only [d279,f0,f3,f4,f1,f2,f5,f6,eval,SelectedThirdRow3Recipes811.point,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.cons_val_three,Int.cast_neg,Int.cast_one]
  ring

private theorem d280_factor (v N Y Z : K) :
    eval (SelectedThirdRow3Recipes811.point v N Y Z) d280=eval (SelectedThirdRow3Recipes811.point v N Y Z) (.mul (.mul (.mul (.int (-1)) f0) (.mul (.pow f3 4) (.pow f4 6))) (.mul (.mul f1 (.pow f2 2)) (.mul f5 f6))) := by
  simp only [d280,f0,f3,f4,f1,f2,f5,f6,eval,SelectedThirdRow3Recipes811.point,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.cons_val_three,Int.cast_neg,Int.cast_one]
  ring

private theorem d281_factor (v N Y Z : K) :
    eval (SelectedThirdRow3Recipes811.point v N Y Z) d281=eval (SelectedThirdRow3Recipes811.point v N Y Z) (.mul (.mul (.int (-1)) (.mul f7 (.pow f3 2))) (.mul (.mul f1 (.pow f2 2)) (.mul f5 f6))) := by
  simp only [d281,f7,f3,f1,f2,f5,f6,eval,SelectedThirdRow3Recipes811.point,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.cons_val_three,Int.cast_neg,Int.cast_one]
  ring

private theorem d282_factor (v N Y Z : K) :
    eval (SelectedThirdRow3Recipes811.point v N Y Z) d282=eval (SelectedThirdRow3Recipes811.point v N Y Z) (.mul (.mul (.mul (.int (1)) (.mul f7 f0)) (.mul (.pow f3 2) (.mul f1 (.pow f8 3)))) (.mul (.mul (.pow f9 3) (.mul f10 f11)) (.mul (.pow f2 2) (.mul (.pow f5 2) (.pow f6 2))))) := by
  simp only [d282,f7,f0,f3,f1,f8,f9,f10,f11,f2,f5,f6,eval,SelectedThirdRow3Recipes811.point,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.cons_val_three,Int.cast_neg,Int.cast_one]
  ring

private theorem d283_factor (v N Y Z : K) :
    eval (SelectedThirdRow3Recipes811.point v N Y Z) d283=eval (SelectedThirdRow3Recipes811.point v N Y Z) (.mul (.mul (.int (-1)) (.mul f7 (.pow f3 4))) (.mul (.pow f4 4) (.mul f1 (.pow f2 2)))) := by
  simp only [d283,f7,f3,f4,f1,f2,eval,SelectedThirdRow3Recipes811.point,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.cons_val_three,Int.cast_neg,Int.cast_one]
  ring

private theorem d284_factor (v N Y Z : K) :
    eval (SelectedThirdRow3Recipes811.point v N Y Z) d284=eval (SelectedThirdRow3Recipes811.point v N Y Z) (.mul (.mul (.mul (.int (1)) (.mul f7 f0)) (.mul (.pow f3 4) (.mul (.pow f4 4) f1))) (.mul (.mul (.pow f8 3) (.mul (.pow f9 3) f10)) (.mul (.mul f11 (.pow f2 2)) (.mul f5 f6)))) := by
  simp only [d284,f7,f0,f3,f4,f1,f8,f9,f10,f11,f2,f5,f6,eval,SelectedThirdRow3Recipes811.point,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.cons_val_three,Int.cast_neg,Int.cast_one]
  ring

private theorem d285_factor (v N Y Z : K) :
    eval (SelectedThirdRow3Recipes811.point v N Y Z) d285=eval (SelectedThirdRow3Recipes811.point v N Y Z) (.mul (.mul (.mul (.int (-1)) f0) (.mul (.pow f3 2) (.mul (.pow f4 2) f1))) (.mul (.mul f10 f11) (.mul (.pow f2 2) (.mul (.pow f5 2) (.pow f6 2))))) := by
  simp only [d285,f0,f3,f4,f1,f10,f11,f2,f5,f6,eval,SelectedThirdRow3Recipes811.point,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.cons_val_three,Int.cast_neg,Int.cast_one]
  ring

private theorem d286_factor (v N Y Z : K) :
    eval (SelectedThirdRow3Recipes811.point v N Y Z) d286=eval (SelectedThirdRow3Recipes811.point v N Y Z) (.mul (.mul (.mul (.int (-1)) f0) (.mul (.pow f3 4) (.mul (.pow f4 6) f1))) (.mul (.mul f10 f11) (.mul (.pow f2 2) (.mul f5 f6)))) := by
  simp only [d286,f0,f3,f4,f1,f10,f11,f2,f5,f6,eval,SelectedThirdRow3Recipes811.point,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.cons_val_three,Int.cast_neg,Int.cast_one]
  ring

private theorem d287_factor (v N Y Z : K) :
    eval (SelectedThirdRow3Recipes811.point v N Y Z) d287=eval (SelectedThirdRow3Recipes811.point v N Y Z) (.mul (.mul (.int (-1)) (.mul f0 (.pow f4 2))) (.mul (.mul f1 (.pow f2 2)) (.mul (.pow f5 2) (.pow f6 2)))) := by
  simp only [d287,f0,f4,f1,f2,f5,f6,eval,SelectedThirdRow3Recipes811.point,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.cons_val_three,Int.cast_neg,Int.cast_one]
  ring

private theorem d288_factor (v N Y Z : K) :
    eval (SelectedThirdRow3Recipes811.point v N Y Z) d288=eval (SelectedThirdRow3Recipes811.point v N Y Z) (.mul (.mul (.mul (.int (-1)) f0) (.mul f1 (.mul f8 f9))) (.mul (.mul f10 f11) (.mul (.pow f2 2) (.mul (.pow f5 3) (.pow f6 3))))) := by
  simp only [d288,f0,f1,f8,f9,f10,f11,f2,f5,f6,eval,SelectedThirdRow3Recipes811.point,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.cons_val_three,Int.cast_neg,Int.cast_one]
  ring

private theorem d289_factor (v N Y Z : K) :
    eval (SelectedThirdRow3Recipes811.point v N Y Z) d289=eval (SelectedThirdRow3Recipes811.point v N Y Z) (.mul (.mul (.mul (.int (-1)) (.mul f0 (.pow f3 2))) (.mul (.pow f4 4) (.mul f1 (.pow f8 2)))) (.mul (.mul (.pow f9 2) (.mul f10 f11)) (.mul (.pow f2 2) (.mul f5 f6)))) := by
  simp only [d289,f0,f3,f4,f1,f8,f9,f10,f11,f2,f5,f6,eval,SelectedThirdRow3Recipes811.point,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.cons_val_three,Int.cast_neg,Int.cast_one]
  ring

private theorem d290_factor (v N Y Z : K) :
    eval (SelectedThirdRow3Recipes811.point v N Y Z) d290=eval (SelectedThirdRow3Recipes811.point v N Y Z) (.mul (.mul (.mul (.int (-1)) f0) (.mul f1 (.pow f8 2))) (.mul (.mul (.pow f9 2) (.pow f2 2)) (.mul (.pow f5 3) (.pow f6 3)))) := by
  simp only [d290,f0,f1,f8,f9,f2,f5,f6,eval,SelectedThirdRow3Recipes811.point,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.cons_val_three,Int.cast_neg,Int.cast_one]
  ring

private theorem d291_factor (v N Y Z : K) :
    eval (SelectedThirdRow3Recipes811.point v N Y Z) d291=eval (SelectedThirdRow3Recipes811.point v N Y Z) (.mul (.mul (.mul (.int (-1)) f0) (.mul f1 (.mul f8 f9))) (.mul (.mul f10 f11) (.mul (.pow f2 2) (.mul (.pow f5 3) (.pow f6 3))))) := by
  simp only [d291,f0,f1,f8,f9,f10,f11,f2,f5,f6,eval,SelectedThirdRow3Recipes811.point,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.cons_val_three,Int.cast_neg,Int.cast_one]
  ring

private theorem d292_factor (v N Y Z : K) :
    eval (SelectedThirdRow3Recipes811.point v N Y Z) d292=eval (SelectedThirdRow3Recipes811.point v N Y Z) (.mul (.mul (.int (1)) (.pow f3 2)) (.mul (.pow f4 2) (.mul f1 (.pow f2 2)))) := by
  simp only [d292,f3,f4,f1,f2,eval,SelectedThirdRow3Recipes811.point,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.cons_val_three,Int.cast_neg,Int.cast_one]
  ring

private theorem d293_factor (v N Y Z : K) :
    eval (SelectedThirdRow3Recipes811.point v N Y Z) d293=eval (SelectedThirdRow3Recipes811.point v N Y Z) (.mul (.mul (.int (1)) (.pow f3 4)) (.mul (.pow f4 6) (.mul f1 (.pow f2 2)))) := by
  simp only [d293,f3,f4,f1,f2,eval,SelectedThirdRow3Recipes811.point,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.cons_val_three,Int.cast_neg,Int.cast_one]
  ring

private theorem d294_factor (v N Y Z : K) :
    eval (SelectedThirdRow3Recipes811.point v N Y Z) d294=eval (SelectedThirdRow3Recipes811.point v N Y Z) (.mul (.mul (.int (-1)) (.mul (.pow f3 4) (.pow f4 6))) (.mul (.mul f1 f8) (.mul f9 (.pow f2 2)))) := by
  simp only [d294,f3,f4,f1,f8,f9,f2,eval,SelectedThirdRow3Recipes811.point,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.cons_val_three,Int.cast_neg,Int.cast_one]
  ring

private theorem d295_factor (v N Y Z : K) :
    eval (SelectedThirdRow3Recipes811.point v N Y Z) d295=eval (SelectedThirdRow3Recipes811.point v N Y Z) (.mul (.mul (.int (-1)) (.mul (.pow f3 6) (.pow f4 10))) (.mul (.mul f1 f8) (.mul f9 (.pow f2 2)))) := by
  simp only [d295,f3,f4,f1,f8,f9,f2,eval,SelectedThirdRow3Recipes811.point,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.cons_val_three,Int.cast_neg,Int.cast_one]
  ring

private theorem d296_factor (v N Y Z : K) :
    eval (SelectedThirdRow3Recipes811.point v N Y Z) d296=eval (SelectedThirdRow3Recipes811.point v N Y Z) (.mul (.mul (.int (-1)) (.mul (.pow f4 2) f1)) (.mul f8 (.mul f9 (.pow f2 2)))) := by
  simp only [d296,f4,f1,f8,f9,f2,eval,SelectedThirdRow3Recipes811.point,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.cons_val_three,Int.cast_neg,Int.cast_one]
  ring

private theorem d297_factor (v N Y Z : K) :
    eval (SelectedThirdRow3Recipes811.point v N Y Z) d297=eval (SelectedThirdRow3Recipes811.point v N Y Z) (.mul (.mul (.mul (.int (1)) (.pow f3 4)) (.mul (.pow f4 8) f1)) (.mul (.mul f8 f9) (.mul (.pow f2 2) (.mul f5 f6)))) := by
  simp only [d297,f3,f4,f1,f8,f9,f2,f5,f6,eval,SelectedThirdRow3Recipes811.point,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.cons_val_three,Int.cast_neg,Int.cast_one]
  ring

private theorem d298_factor (v N Y Z : K) :
    eval (SelectedThirdRow3Recipes811.point v N Y Z) d298=eval (SelectedThirdRow3Recipes811.point v N Y Z) (.mul (.mul (.int (1)) (.mul (.pow f3 2) (.pow f4 6))) (.mul (.mul f1 f8) (.mul f9 (.pow f2 2)))) := by
  simp only [d298,f3,f4,f1,f8,f9,f2,eval,SelectedThirdRow3Recipes811.point,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.cons_val_three,Int.cast_neg,Int.cast_one]
  ring

private theorem d299_factor (v N Y Z : K) :
    eval (SelectedThirdRow3Recipes811.point v N Y Z) d299=eval (SelectedThirdRow3Recipes811.point v N Y Z) (.mul (.mul (.mul (.int (1)) (.pow f3 6)) (.mul (.pow f4 12) f1)) (.mul (.mul f8 f9) (.mul (.pow f2 2) (.mul f5 f6)))) := by
  simp only [d299,f3,f4,f1,f8,f9,f2,f5,f6,eval,SelectedThirdRow3Recipes811.point,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.cons_val_three,Int.cast_neg,Int.cast_one]
  ring

private theorem d300_factor (v N Y Z : K) :
    eval (SelectedThirdRow3Recipes811.point v N Y Z) d300=eval (SelectedThirdRow3Recipes811.point v N Y Z) (.mul (.mul (.mul (.int (-1)) f7) (.mul (.pow f3 2) (.mul (.pow f4 4) f1))) (.mul (.mul f8 f9) (.mul (.pow f2 2) (.mul f5 f6)))) := by
  simp only [d300,f7,f3,f4,f1,f8,f9,f2,f5,f6,eval,SelectedThirdRow3Recipes811.point,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.cons_val_three,Int.cast_neg,Int.cast_one]
  ring

private theorem d301_factor (v N Y Z : K) :
    eval (SelectedThirdRow3Recipes811.point v N Y Z) d301=eval (SelectedThirdRow3Recipes811.point v N Y Z) (.mul (.mul (.mul (.int (-1)) f7) (.mul (.pow f3 4) (.pow f4 8))) (.mul (.mul f1 f8) (.mul f9 (.pow f2 2)))) := by
  simp only [d301,f7,f3,f4,f1,f8,f9,f2,eval,SelectedThirdRow3Recipes811.point,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.cons_val_three,Int.cast_neg,Int.cast_one]
  ring

private theorem d302_factor (v N Y Z : K) :
    eval (SelectedThirdRow3Recipes811.point v N Y Z) d302=eval (SelectedThirdRow3Recipes811.point v N Y Z) (.mul (.mul (.mul (.int (1)) (.pow f3 4)) (.mul (.pow f4 8) f1)) (.mul (.mul f10 f11) (.mul (.pow f2 2) (.mul (.pow f5 2) (.pow f6 2))))) := by
  simp only [d302,f3,f4,f1,f10,f11,f2,f5,f6,eval,SelectedThirdRow3Recipes811.point,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.cons_val_three,Int.cast_neg,Int.cast_one]
  ring

private theorem d303_factor (v N Y Z : K) :
    eval (SelectedThirdRow3Recipes811.point v N Y Z) d303=eval (SelectedThirdRow3Recipes811.point v N Y Z) (.mul (.mul (.int (1)) (.mul (.pow f3 6) (.pow f4 12))) (.mul (.mul f1 (.pow f2 2)) (.mul f5 f6))) := by
  simp only [d303,f3,f4,f1,f2,f5,f6,eval,SelectedThirdRow3Recipes811.point,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.cons_val_three,Int.cast_neg,Int.cast_one]
  ring

private theorem d304_factor (v N Y Z : K) :
    eval (SelectedThirdRow3Recipes811.point v N Y Z) d304=eval (SelectedThirdRow3Recipes811.point v N Y Z) (.mul (.mul (.int (-1)) (.mul (.pow f4 6) f1)) (.mul (.pow f2 2) (.mul (.pow f5 2) (.pow f6 2)))) := by
  simp only [d304,f4,f1,f2,f5,f6,eval,SelectedThirdRow3Recipes811.point,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.cons_val_three,Int.cast_neg,Int.cast_one]
  ring

private theorem d305_factor (v N Y Z : K) :
    eval (SelectedThirdRow3Recipes811.point v N Y Z) d305=eval (SelectedThirdRow3Recipes811.point v N Y Z) (.mul (.mul (.int (-1)) (.mul (.pow f3 4) (.pow f4 10))) (.mul (.mul f1 (.pow f2 2)) (.mul f5 f6))) := by
  simp only [d305,f3,f4,f1,f2,f5,f6,eval,SelectedThirdRow3Recipes811.point,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.cons_val_three,Int.cast_neg,Int.cast_one]
  ring

private theorem d306_factor (v N Y Z : K) :
    eval (SelectedThirdRow3Recipes811.point v N Y Z) d306=eval (SelectedThirdRow3Recipes811.point v N Y Z) (.mul (.mul (.int (-1)) (.mul (.pow f3 6) (.pow f4 14))) (.mul (.mul f1 (.pow f2 2)) (.mul f5 f6))) := by
  simp only [d306,f3,f4,f1,f2,f5,f6,eval,SelectedThirdRow3Recipes811.point,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.cons_val_three,Int.cast_neg,Int.cast_one]
  ring

private theorem d307_factor (v N Y Z : K) :
    eval (SelectedThirdRow3Recipes811.point v N Y Z) d307=eval (SelectedThirdRow3Recipes811.point v N Y Z) (.mul (.mul (.mul (.int (-1)) f7) (.mul (.pow f3 2) (.pow f4 6))) (.mul (.mul f1 (.pow f2 2)) (.mul f5 f6))) := by
  simp only [d307,f7,f3,f4,f1,f2,f5,f6,eval,SelectedThirdRow3Recipes811.point,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.cons_val_three,Int.cast_neg,Int.cast_one]
  ring

private theorem d308_factor (v N Y Z : K) :
    eval (SelectedThirdRow3Recipes811.point v N Y Z) d308=eval (SelectedThirdRow3Recipes811.point v N Y Z) (.mul (.mul (.mul (.int (-1)) (.pow f3 2)) (.mul (.pow f4 6) f1)) (.mul (.mul f8 f9) (.mul (.pow f2 2) (.mul f5 f6)))) := by
  simp only [d308,f3,f4,f1,f8,f9,f2,f5,f6,eval,SelectedThirdRow3Recipes811.point,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.cons_val_three,Int.cast_neg,Int.cast_one]
  ring

private theorem d309_factor (v N Y Z : K) :
    eval (SelectedThirdRow3Recipes811.point v N Y Z) d309=eval (SelectedThirdRow3Recipes811.point v N Y Z) (.mul (.mul (.int (-1)) (.mul f7 (.pow f3 4))) (.mul (.pow f4 10) (.mul f1 (.pow f2 2)))) := by
  simp only [d309,f7,f3,f4,f1,f2,eval,SelectedThirdRow3Recipes811.point,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.cons_val_three,Int.cast_neg,Int.cast_one]
  ring

private theorem d310_factor (v N Y Z : K) :
    eval (SelectedThirdRow3Recipes811.point v N Y Z) d310=eval (SelectedThirdRow3Recipes811.point v N Y Z) (.mul (.mul (.int (-1)) (.mul (.pow f3 4) (.pow f4 10))) (.mul (.mul f1 f8) (.mul f9 (.pow f2 2)))) := by
  simp only [d310,f3,f4,f1,f8,f9,f2,eval,SelectedThirdRow3Recipes811.point,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.cons_val_three,Int.cast_neg,Int.cast_one]
  ring

private theorem d311_factor (v N Y Z : K) :
    eval (SelectedThirdRow3Recipes811.point v N Y Z) d311=eval (SelectedThirdRow3Recipes811.point v N Y Z) (.mul (.mul (.int (1)) (.mul (.pow f3 4) (.pow f4 10))) (.mul (.mul f1 (.pow f2 2)) (.mul (.pow f5 2) (.pow f6 2)))) := by
  simp only [d311,f3,f4,f1,f2,f5,f6,eval,SelectedThirdRow3Recipes811.point,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.cons_val_three,Int.cast_neg,Int.cast_one]
  ring

private theorem d312_factor (v N Y Z : K) :
    eval (SelectedThirdRow3Recipes811.point v N Y Z) d312=eval (SelectedThirdRow3Recipes811.point v N Y Z) (.mul (.mul (.int (1)) (.mul (.pow f4 8) f1)) (.mul (.pow f2 2) (.mul (.pow f5 2) (.pow f6 2)))) := by
  simp only [d312,f4,f1,f2,f5,f6,eval,SelectedThirdRow3Recipes811.point,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.cons_val_three,Int.cast_neg,Int.cast_one]
  ring

private theorem d313_factor (v N Y Z : K) :
    eval (SelectedThirdRow3Recipes811.point v N Y Z) d313=eval (SelectedThirdRow3Recipes811.point v N Y Z) (.mul (.mul (.int (-1)) (.mul (.pow f3 2) (.pow f4 2))) (.mul (.mul f1 (.pow f2 2)) (.mul f5 f6))) := by
  simp only [d313,f3,f4,f1,f2,f5,f6,eval,SelectedThirdRow3Recipes811.point,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.cons_val_three,Int.cast_neg,Int.cast_one]
  ring

private theorem d314_factor (v N Y Z : K) :
    eval (SelectedThirdRow3Recipes811.point v N Y Z) d314=eval (SelectedThirdRow3Recipes811.point v N Y Z) (.mul (.mul (.int (-1)) (.mul f7 (.pow f3 4))) (.mul (.pow f4 4) (.mul f1 (.pow f2 2)))) := by
  simp only [d314,f7,f3,f4,f1,f2,eval,SelectedThirdRow3Recipes811.point,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.cons_val_three,Int.cast_neg,Int.cast_one]
  ring

private theorem d315_factor (v N Y Z : K) :
    eval (SelectedThirdRow3Recipes811.point v N Y Z) d315=eval (SelectedThirdRow3Recipes811.point v N Y Z) (.mul (.mul (.mul (.int (1)) f7) (.mul (.pow f3 4) (.mul (.pow f4 6) f1))) (.mul (.mul f8 f9) (.mul (.pow f2 2) (.mul f5 f6)))) := by
  simp only [d315,f7,f3,f4,f1,f8,f9,f2,f5,f6,eval,SelectedThirdRow3Recipes811.point,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.cons_val_three,Int.cast_neg,Int.cast_one]
  ring

private theorem d316_factor (v N Y Z : K) :
    eval (SelectedThirdRow3Recipes811.point v N Y Z) d316=eval (SelectedThirdRow3Recipes811.point v N Y Z) (.mul (.mul (.mul (.int (-1)) (.pow f3 2)) (.mul (.pow f4 2) f1)) (.mul (.mul f10 f11) (.mul (.pow f2 2) (.mul (.pow f5 2) (.pow f6 2))))) := by
  simp only [d316,f3,f4,f1,f10,f11,f2,f5,f6,eval,SelectedThirdRow3Recipes811.point,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.cons_val_three,Int.cast_neg,Int.cast_one]
  ring

private theorem d317_factor (v N Y Z : K) :
    eval (SelectedThirdRow3Recipes811.point v N Y Z) d317=eval (SelectedThirdRow3Recipes811.point v N Y Z) (.mul (.mul (.int (-1)) (.mul (.pow f3 4) (.pow f4 6))) (.mul (.mul f1 (.pow f2 2)) (.mul f5 f6))) := by
  simp only [d317,f3,f4,f1,f2,f5,f6,eval,SelectedThirdRow3Recipes811.point,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.cons_val_three,Int.cast_neg,Int.cast_one]
  ring

private theorem d318_factor (v N Y Z : K) :
    eval (SelectedThirdRow3Recipes811.point v N Y Z) d318=eval (SelectedThirdRow3Recipes811.point v N Y Z) (.mul (.mul (.int (1)) (.mul (.pow f4 2) f1)) (.mul (.pow f2 2) (.mul (.pow f5 2) (.pow f6 2)))) := by
  simp only [d318,f4,f1,f2,f5,f6,eval,SelectedThirdRow3Recipes811.point,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.cons_val_three,Int.cast_neg,Int.cast_one]
  ring

private theorem d319_factor (v N Y Z : K) :
    eval (SelectedThirdRow3Recipes811.point v N Y Z) d319=eval (SelectedThirdRow3Recipes811.point v N Y Z) (.mul (.mul (.int (-1)) (.mul f1 f10)) (.mul (.mul f11 (.pow f2 2)) (.mul (.pow f5 3) (.pow f6 3)))) := by
  simp only [d319,f1,f10,f11,f2,f5,f6,eval,SelectedThirdRow3Recipes811.point,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.cons_val_three,Int.cast_neg,Int.cast_one]
  ring

private theorem d320_factor (v N Y Z : K) :
    eval (SelectedThirdRow3Recipes811.point v N Y Z) d320=eval (SelectedThirdRow3Recipes811.point v N Y Z) (.mul (.mul (.mul (.int (-1)) (.pow f3 2)) (.mul (.pow f4 2) (.mul f1 f8))) (.mul (.mul f9 f10) (.mul f11 (.mul (.pow f2 2) f12)))) := by
  simp only [d320,f3,f4,f1,f8,f9,f10,f11,f2,f12,eval,SelectedThirdRow3Recipes811.point,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.cons_val_three,Int.cast_neg,Int.cast_one]
  ring

private theorem d321_factor (v N Y Z : K) :
    eval (SelectedThirdRow3Recipes811.point v N Y Z) d321=eval (SelectedThirdRow3Recipes811.point v N Y Z) (.mul (.mul (.mul (.int (-1)) (.pow f3 2)) (.mul (.pow f4 4) (.mul f1 (.pow f8 2)))) (.mul (.mul (.pow f9 2) f10) (.mul f11 (.mul (.pow f2 2) f12)))) := by
  simp only [d321,f3,f4,f1,f8,f9,f10,f11,f2,f12,eval,SelectedThirdRow3Recipes811.point,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.cons_val_three,Int.cast_neg,Int.cast_one]
  ring

private theorem d322_factor (v N Y Z : K) :
    eval (SelectedThirdRow3Recipes811.point v N Y Z) d322=eval (SelectedThirdRow3Recipes811.point v N Y Z) (.mul (.mul (.mul (.int (1)) (.pow f4 2)) (.mul f1 (.mul (.pow f8 2) (.pow f9 2)))) (.mul (.mul (.pow f2 2) f5) (.mul f6 (.mul f12 f13)))) := by
  simp only [d322,f4,f1,f8,f9,f2,f5,f6,f12,f13,eval,SelectedThirdRow3Recipes811.point,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.cons_val_three,Int.cast_neg,Int.cast_one]
  ring

private theorem d323_factor (v N Y Z : K) :
    eval (SelectedThirdRow3Recipes811.point v N Y Z) d323=eval (SelectedThirdRow3Recipes811.point v N Y Z) (.mul (.mul (.mul (.int (1)) f1) (.mul f8 (.mul f9 f10))) (.mul (.mul f11 (.mul (.pow f2 2) (.pow f5 2))) (.mul (.pow f6 2) (.mul f12 f13)))) := by
  simp only [d323,f1,f8,f9,f10,f11,f2,f5,f6,f12,f13,eval,SelectedThirdRow3Recipes811.point,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.cons_val_three,Int.cast_neg,Int.cast_one]
  ring

theorem denominator_factor_binding (v N Y Z : K) (f : Fin 48) :
    eval (SelectedThirdRow3Recipes811.point v N Y Z) (denominatorCircuit f)=
      eval (SelectedThirdRow3Recipes811.point v N Y Z) (factorProductCircuit f) := by
  fin_cases f
  · exact d126_factor v N Y Z
  · exact d127_factor v N Y Z
  · exact d128_factor v N Y Z
  · exact d279_factor v N Y Z
  · exact d280_factor v N Y Z
  · exact d281_factor v N Y Z
  · exact d282_factor v N Y Z
  · exact d283_factor v N Y Z
  · exact d284_factor v N Y Z
  · exact d285_factor v N Y Z
  · exact d286_factor v N Y Z
  · exact d287_factor v N Y Z
  · exact d288_factor v N Y Z
  · exact d289_factor v N Y Z
  · exact d290_factor v N Y Z
  · exact d291_factor v N Y Z
  · exact d292_factor v N Y Z
  · exact d293_factor v N Y Z
  · exact d294_factor v N Y Z
  · exact d295_factor v N Y Z
  · exact d296_factor v N Y Z
  · exact d297_factor v N Y Z
  · exact d298_factor v N Y Z
  · exact d299_factor v N Y Z
  · exact d300_factor v N Y Z
  · exact d301_factor v N Y Z
  · exact d302_factor v N Y Z
  · exact d303_factor v N Y Z
  · exact d304_factor v N Y Z
  · exact d305_factor v N Y Z
  · exact d306_factor v N Y Z
  · exact d307_factor v N Y Z
  · exact d308_factor v N Y Z
  · exact d309_factor v N Y Z
  · exact d310_factor v N Y Z
  · exact d311_factor v N Y Z
  · exact d312_factor v N Y Z
  · exact d313_factor v N Y Z
  · exact d314_factor v N Y Z
  · exact d315_factor v N Y Z
  · exact d316_factor v N Y Z
  · exact d317_factor v N Y Z
  · exact d318_factor v N Y Z
  · exact d319_factor v N Y Z
  · exact d320_factor v N Y Z
  · exact d321_factor v N Y Z
  · exact d322_factor v N Y Z
  · exact d323_factor v N Y Z

theorem factor_ne (v N Y Z : K) (h : Regular v N Y Z) (f : Fin 14) :
    eval (SelectedThirdRow3Recipes811.point v N Y Z) (factorCircuit f) ≠ 0 := by
  fin_cases f
  · have hh := h.Y_ne
    simpa [factorCircuit,f0,SelectedThirdRow3Recipes811.point,eval,sub_eq_add_neg,add_comm,add_left_comm,add_assoc] using hh
  · have hh := h.endpoint
    simpa [factorCircuit,f1,SelectedThirdRow3Recipes811.point,eval,sub_eq_add_neg,add_comm,add_left_comm,add_assoc] using hh
  · have hh := h.self
    simpa [factorCircuit,f2,SelectedThirdRow3Recipes811.point,eval,sub_eq_add_neg,add_comm,add_left_comm,add_assoc] using hh
  · have hh := h.N_ne
    simpa [factorCircuit,f3,SelectedThirdRow3Recipes811.point,eval,sub_eq_add_neg,add_comm,add_left_comm,add_assoc] using hh
  · have hh := h.v_ne
    simpa [factorCircuit,f4,SelectedThirdRow3Recipes811.point,eval,sub_eq_add_neg,add_comm,add_left_comm,add_assoc] using hh
  · have hh := h.oddMinus
    simpa [factorCircuit,f5,SelectedThirdRow3Recipes811.point,eval,sub_eq_add_neg,add_comm,add_left_comm,add_assoc] using hh
  · have hh := h.oddPlus
    simpa [factorCircuit,f6,SelectedThirdRow3Recipes811.point,eval,sub_eq_add_neg,add_comm,add_left_comm,add_assoc] using hh
  · have hh := h.frame
    simpa [factorCircuit,f7,SelectedThirdRow3Recipes811.point,eval,sub_eq_add_neg,add_comm,add_left_comm,add_assoc] using hh
  · have hh := h.colorMinus
    simpa [factorCircuit,f8,SelectedThirdRow3Recipes811.point,eval,sub_eq_add_neg,add_comm,add_left_comm,add_assoc] using hh
  · have hh := h.colorPlus
    simpa [factorCircuit,f9,SelectedThirdRow3Recipes811.point,eval,sub_eq_add_neg,add_comm,add_left_comm,add_assoc] using hh
  · have hh := h.color2Minus
    simpa [factorCircuit,f10,SelectedThirdRow3Recipes811.point,eval,sub_eq_add_neg,add_comm,add_left_comm,add_assoc] using hh
  · have hh := h.color2Plus
    simpa [factorCircuit,f11,SelectedThirdRow3Recipes811.point,eval,sub_eq_add_neg,add_comm,add_left_comm,add_assoc] using hh
  · have hh := h.extra
    simpa [factorCircuit,f12,SelectedThirdRow3Recipes811.point,eval,sub_eq_add_neg,add_comm,add_left_comm,add_assoc] using hh
  · have hh := h.extra2
    simpa [factorCircuit,f13,SelectedThirdRow3Recipes811.point,eval,sub_eq_add_neg,add_comm,add_left_comm,add_assoc] using hh

theorem factor_product_ne (v N Y Z : K) (h : Regular v N Y Z) (f : Fin 48) :
    eval (SelectedThirdRow3Recipes811.point v N Y Z) (factorProductCircuit f) ≠ 0 := by
  fin_cases f
  · change eval (SelectedThirdRow3Recipes811.point v N Y Z) (.mul (.mul (.int (-1)) f0) (.mul f1 (.pow f2 2))) ≠ 0
    exact (mul_ne_zero (mul_ne_zero (by norm_num [eval] : eval (SelectedThirdRow3Recipes811.point v N Y Z) (.int (-1) : Expr4) ≠ 0) (factor_ne v N Y Z h 0)) (mul_ne_zero (factor_ne v N Y Z h 1) (pow_ne_zero 2 (factor_ne v N Y Z h 2))))
  · change eval (SelectedThirdRow3Recipes811.point v N Y Z) (.mul (.mul (.mul (.int (-1)) f0) (.mul (.pow f3 2) (.pow f4 2))) (.mul (.mul f1 (.pow f2 2)) (.mul f5 f6))) ≠ 0
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num [eval] : eval (SelectedThirdRow3Recipes811.point v N Y Z) (.int (-1) : Expr4) ≠ 0) (factor_ne v N Y Z h 0)) (mul_ne_zero (pow_ne_zero 2 (factor_ne v N Y Z h 3)) (pow_ne_zero 2 (factor_ne v N Y Z h 4)))) (mul_ne_zero (mul_ne_zero (factor_ne v N Y Z h 1) (pow_ne_zero 2 (factor_ne v N Y Z h 2))) (mul_ne_zero (factor_ne v N Y Z h 5) (factor_ne v N Y Z h 6))))
  · change eval (SelectedThirdRow3Recipes811.point v N Y Z) (.mul (.mul (.int (-1)) (.mul f0 (.pow f3 2))) (.mul (.pow f4 2) (.mul f1 (.pow f2 2)))) ≠ 0
    exact (mul_ne_zero (mul_ne_zero (by norm_num [eval] : eval (SelectedThirdRow3Recipes811.point v N Y Z) (.int (-1) : Expr4) ≠ 0) (mul_ne_zero (factor_ne v N Y Z h 0) (pow_ne_zero 2 (factor_ne v N Y Z h 3)))) (mul_ne_zero (pow_ne_zero 2 (factor_ne v N Y Z h 4)) (mul_ne_zero (factor_ne v N Y Z h 1) (pow_ne_zero 2 (factor_ne v N Y Z h 2)))))
  · change eval (SelectedThirdRow3Recipes811.point v N Y Z) (.mul (.mul (.mul (.int (-1)) f0) (.mul (.pow f3 2) (.pow f4 2))) (.mul (.mul f1 (.pow f2 2)) (.mul f5 f6))) ≠ 0
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num [eval] : eval (SelectedThirdRow3Recipes811.point v N Y Z) (.int (-1) : Expr4) ≠ 0) (factor_ne v N Y Z h 0)) (mul_ne_zero (pow_ne_zero 2 (factor_ne v N Y Z h 3)) (pow_ne_zero 2 (factor_ne v N Y Z h 4)))) (mul_ne_zero (mul_ne_zero (factor_ne v N Y Z h 1) (pow_ne_zero 2 (factor_ne v N Y Z h 2))) (mul_ne_zero (factor_ne v N Y Z h 5) (factor_ne v N Y Z h 6))))
  · change eval (SelectedThirdRow3Recipes811.point v N Y Z) (.mul (.mul (.mul (.int (-1)) f0) (.mul (.pow f3 4) (.pow f4 6))) (.mul (.mul f1 (.pow f2 2)) (.mul f5 f6))) ≠ 0
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num [eval] : eval (SelectedThirdRow3Recipes811.point v N Y Z) (.int (-1) : Expr4) ≠ 0) (factor_ne v N Y Z h 0)) (mul_ne_zero (pow_ne_zero 4 (factor_ne v N Y Z h 3)) (pow_ne_zero 6 (factor_ne v N Y Z h 4)))) (mul_ne_zero (mul_ne_zero (factor_ne v N Y Z h 1) (pow_ne_zero 2 (factor_ne v N Y Z h 2))) (mul_ne_zero (factor_ne v N Y Z h 5) (factor_ne v N Y Z h 6))))
  · change eval (SelectedThirdRow3Recipes811.point v N Y Z) (.mul (.mul (.int (-1)) (.mul f7 (.pow f3 2))) (.mul (.mul f1 (.pow f2 2)) (.mul f5 f6))) ≠ 0
    exact (mul_ne_zero (mul_ne_zero (by norm_num [eval] : eval (SelectedThirdRow3Recipes811.point v N Y Z) (.int (-1) : Expr4) ≠ 0) (mul_ne_zero (factor_ne v N Y Z h 7) (pow_ne_zero 2 (factor_ne v N Y Z h 3)))) (mul_ne_zero (mul_ne_zero (factor_ne v N Y Z h 1) (pow_ne_zero 2 (factor_ne v N Y Z h 2))) (mul_ne_zero (factor_ne v N Y Z h 5) (factor_ne v N Y Z h 6))))
  · change eval (SelectedThirdRow3Recipes811.point v N Y Z) (.mul (.mul (.mul (.int (1)) (.mul f7 f0)) (.mul (.pow f3 2) (.mul f1 (.pow f8 3)))) (.mul (.mul (.pow f9 3) (.mul f10 f11)) (.mul (.pow f2 2) (.mul (.pow f5 2) (.pow f6 2))))) ≠ 0
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num [eval] : eval (SelectedThirdRow3Recipes811.point v N Y Z) (.int (1) : Expr4) ≠ 0) (mul_ne_zero (factor_ne v N Y Z h 7) (factor_ne v N Y Z h 0))) (mul_ne_zero (pow_ne_zero 2 (factor_ne v N Y Z h 3)) (mul_ne_zero (factor_ne v N Y Z h 1) (pow_ne_zero 3 (factor_ne v N Y Z h 8))))) (mul_ne_zero (mul_ne_zero (pow_ne_zero 3 (factor_ne v N Y Z h 9)) (mul_ne_zero (factor_ne v N Y Z h 10) (factor_ne v N Y Z h 11))) (mul_ne_zero (pow_ne_zero 2 (factor_ne v N Y Z h 2)) (mul_ne_zero (pow_ne_zero 2 (factor_ne v N Y Z h 5)) (pow_ne_zero 2 (factor_ne v N Y Z h 6))))))
  · change eval (SelectedThirdRow3Recipes811.point v N Y Z) (.mul (.mul (.int (-1)) (.mul f7 (.pow f3 4))) (.mul (.pow f4 4) (.mul f1 (.pow f2 2)))) ≠ 0
    exact (mul_ne_zero (mul_ne_zero (by norm_num [eval] : eval (SelectedThirdRow3Recipes811.point v N Y Z) (.int (-1) : Expr4) ≠ 0) (mul_ne_zero (factor_ne v N Y Z h 7) (pow_ne_zero 4 (factor_ne v N Y Z h 3)))) (mul_ne_zero (pow_ne_zero 4 (factor_ne v N Y Z h 4)) (mul_ne_zero (factor_ne v N Y Z h 1) (pow_ne_zero 2 (factor_ne v N Y Z h 2)))))
  · change eval (SelectedThirdRow3Recipes811.point v N Y Z) (.mul (.mul (.mul (.int (1)) (.mul f7 f0)) (.mul (.pow f3 4) (.mul (.pow f4 4) f1))) (.mul (.mul (.pow f8 3) (.mul (.pow f9 3) f10)) (.mul (.mul f11 (.pow f2 2)) (.mul f5 f6)))) ≠ 0
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num [eval] : eval (SelectedThirdRow3Recipes811.point v N Y Z) (.int (1) : Expr4) ≠ 0) (mul_ne_zero (factor_ne v N Y Z h 7) (factor_ne v N Y Z h 0))) (mul_ne_zero (pow_ne_zero 4 (factor_ne v N Y Z h 3)) (mul_ne_zero (pow_ne_zero 4 (factor_ne v N Y Z h 4)) (factor_ne v N Y Z h 1)))) (mul_ne_zero (mul_ne_zero (pow_ne_zero 3 (factor_ne v N Y Z h 8)) (mul_ne_zero (pow_ne_zero 3 (factor_ne v N Y Z h 9)) (factor_ne v N Y Z h 10))) (mul_ne_zero (mul_ne_zero (factor_ne v N Y Z h 11) (pow_ne_zero 2 (factor_ne v N Y Z h 2))) (mul_ne_zero (factor_ne v N Y Z h 5) (factor_ne v N Y Z h 6)))))
  · change eval (SelectedThirdRow3Recipes811.point v N Y Z) (.mul (.mul (.mul (.int (-1)) f0) (.mul (.pow f3 2) (.mul (.pow f4 2) f1))) (.mul (.mul f10 f11) (.mul (.pow f2 2) (.mul (.pow f5 2) (.pow f6 2))))) ≠ 0
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num [eval] : eval (SelectedThirdRow3Recipes811.point v N Y Z) (.int (-1) : Expr4) ≠ 0) (factor_ne v N Y Z h 0)) (mul_ne_zero (pow_ne_zero 2 (factor_ne v N Y Z h 3)) (mul_ne_zero (pow_ne_zero 2 (factor_ne v N Y Z h 4)) (factor_ne v N Y Z h 1)))) (mul_ne_zero (mul_ne_zero (factor_ne v N Y Z h 10) (factor_ne v N Y Z h 11)) (mul_ne_zero (pow_ne_zero 2 (factor_ne v N Y Z h 2)) (mul_ne_zero (pow_ne_zero 2 (factor_ne v N Y Z h 5)) (pow_ne_zero 2 (factor_ne v N Y Z h 6))))))
  · change eval (SelectedThirdRow3Recipes811.point v N Y Z) (.mul (.mul (.mul (.int (-1)) f0) (.mul (.pow f3 4) (.mul (.pow f4 6) f1))) (.mul (.mul f10 f11) (.mul (.pow f2 2) (.mul f5 f6)))) ≠ 0
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num [eval] : eval (SelectedThirdRow3Recipes811.point v N Y Z) (.int (-1) : Expr4) ≠ 0) (factor_ne v N Y Z h 0)) (mul_ne_zero (pow_ne_zero 4 (factor_ne v N Y Z h 3)) (mul_ne_zero (pow_ne_zero 6 (factor_ne v N Y Z h 4)) (factor_ne v N Y Z h 1)))) (mul_ne_zero (mul_ne_zero (factor_ne v N Y Z h 10) (factor_ne v N Y Z h 11)) (mul_ne_zero (pow_ne_zero 2 (factor_ne v N Y Z h 2)) (mul_ne_zero (factor_ne v N Y Z h 5) (factor_ne v N Y Z h 6)))))
  · change eval (SelectedThirdRow3Recipes811.point v N Y Z) (.mul (.mul (.int (-1)) (.mul f0 (.pow f4 2))) (.mul (.mul f1 (.pow f2 2)) (.mul (.pow f5 2) (.pow f6 2)))) ≠ 0
    exact (mul_ne_zero (mul_ne_zero (by norm_num [eval] : eval (SelectedThirdRow3Recipes811.point v N Y Z) (.int (-1) : Expr4) ≠ 0) (mul_ne_zero (factor_ne v N Y Z h 0) (pow_ne_zero 2 (factor_ne v N Y Z h 4)))) (mul_ne_zero (mul_ne_zero (factor_ne v N Y Z h 1) (pow_ne_zero 2 (factor_ne v N Y Z h 2))) (mul_ne_zero (pow_ne_zero 2 (factor_ne v N Y Z h 5)) (pow_ne_zero 2 (factor_ne v N Y Z h 6)))))
  · change eval (SelectedThirdRow3Recipes811.point v N Y Z) (.mul (.mul (.mul (.int (-1)) f0) (.mul f1 (.mul f8 f9))) (.mul (.mul f10 f11) (.mul (.pow f2 2) (.mul (.pow f5 3) (.pow f6 3))))) ≠ 0
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num [eval] : eval (SelectedThirdRow3Recipes811.point v N Y Z) (.int (-1) : Expr4) ≠ 0) (factor_ne v N Y Z h 0)) (mul_ne_zero (factor_ne v N Y Z h 1) (mul_ne_zero (factor_ne v N Y Z h 8) (factor_ne v N Y Z h 9)))) (mul_ne_zero (mul_ne_zero (factor_ne v N Y Z h 10) (factor_ne v N Y Z h 11)) (mul_ne_zero (pow_ne_zero 2 (factor_ne v N Y Z h 2)) (mul_ne_zero (pow_ne_zero 3 (factor_ne v N Y Z h 5)) (pow_ne_zero 3 (factor_ne v N Y Z h 6))))))
  · change eval (SelectedThirdRow3Recipes811.point v N Y Z) (.mul (.mul (.mul (.int (-1)) (.mul f0 (.pow f3 2))) (.mul (.pow f4 4) (.mul f1 (.pow f8 2)))) (.mul (.mul (.pow f9 2) (.mul f10 f11)) (.mul (.pow f2 2) (.mul f5 f6)))) ≠ 0
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num [eval] : eval (SelectedThirdRow3Recipes811.point v N Y Z) (.int (-1) : Expr4) ≠ 0) (mul_ne_zero (factor_ne v N Y Z h 0) (pow_ne_zero 2 (factor_ne v N Y Z h 3)))) (mul_ne_zero (pow_ne_zero 4 (factor_ne v N Y Z h 4)) (mul_ne_zero (factor_ne v N Y Z h 1) (pow_ne_zero 2 (factor_ne v N Y Z h 8))))) (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (factor_ne v N Y Z h 9)) (mul_ne_zero (factor_ne v N Y Z h 10) (factor_ne v N Y Z h 11))) (mul_ne_zero (pow_ne_zero 2 (factor_ne v N Y Z h 2)) (mul_ne_zero (factor_ne v N Y Z h 5) (factor_ne v N Y Z h 6)))))
  · change eval (SelectedThirdRow3Recipes811.point v N Y Z) (.mul (.mul (.mul (.int (-1)) f0) (.mul f1 (.pow f8 2))) (.mul (.mul (.pow f9 2) (.pow f2 2)) (.mul (.pow f5 3) (.pow f6 3)))) ≠ 0
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num [eval] : eval (SelectedThirdRow3Recipes811.point v N Y Z) (.int (-1) : Expr4) ≠ 0) (factor_ne v N Y Z h 0)) (mul_ne_zero (factor_ne v N Y Z h 1) (pow_ne_zero 2 (factor_ne v N Y Z h 8)))) (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (factor_ne v N Y Z h 9)) (pow_ne_zero 2 (factor_ne v N Y Z h 2))) (mul_ne_zero (pow_ne_zero 3 (factor_ne v N Y Z h 5)) (pow_ne_zero 3 (factor_ne v N Y Z h 6)))))
  · change eval (SelectedThirdRow3Recipes811.point v N Y Z) (.mul (.mul (.mul (.int (-1)) f0) (.mul f1 (.mul f8 f9))) (.mul (.mul f10 f11) (.mul (.pow f2 2) (.mul (.pow f5 3) (.pow f6 3))))) ≠ 0
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num [eval] : eval (SelectedThirdRow3Recipes811.point v N Y Z) (.int (-1) : Expr4) ≠ 0) (factor_ne v N Y Z h 0)) (mul_ne_zero (factor_ne v N Y Z h 1) (mul_ne_zero (factor_ne v N Y Z h 8) (factor_ne v N Y Z h 9)))) (mul_ne_zero (mul_ne_zero (factor_ne v N Y Z h 10) (factor_ne v N Y Z h 11)) (mul_ne_zero (pow_ne_zero 2 (factor_ne v N Y Z h 2)) (mul_ne_zero (pow_ne_zero 3 (factor_ne v N Y Z h 5)) (pow_ne_zero 3 (factor_ne v N Y Z h 6))))))
  · change eval (SelectedThirdRow3Recipes811.point v N Y Z) (.mul (.mul (.int (1)) (.pow f3 2)) (.mul (.pow f4 2) (.mul f1 (.pow f2 2)))) ≠ 0
    exact (mul_ne_zero (mul_ne_zero (by norm_num [eval] : eval (SelectedThirdRow3Recipes811.point v N Y Z) (.int (1) : Expr4) ≠ 0) (pow_ne_zero 2 (factor_ne v N Y Z h 3))) (mul_ne_zero (pow_ne_zero 2 (factor_ne v N Y Z h 4)) (mul_ne_zero (factor_ne v N Y Z h 1) (pow_ne_zero 2 (factor_ne v N Y Z h 2)))))
  · change eval (SelectedThirdRow3Recipes811.point v N Y Z) (.mul (.mul (.int (1)) (.pow f3 4)) (.mul (.pow f4 6) (.mul f1 (.pow f2 2)))) ≠ 0
    exact (mul_ne_zero (mul_ne_zero (by norm_num [eval] : eval (SelectedThirdRow3Recipes811.point v N Y Z) (.int (1) : Expr4) ≠ 0) (pow_ne_zero 4 (factor_ne v N Y Z h 3))) (mul_ne_zero (pow_ne_zero 6 (factor_ne v N Y Z h 4)) (mul_ne_zero (factor_ne v N Y Z h 1) (pow_ne_zero 2 (factor_ne v N Y Z h 2)))))
  · change eval (SelectedThirdRow3Recipes811.point v N Y Z) (.mul (.mul (.int (-1)) (.mul (.pow f3 4) (.pow f4 6))) (.mul (.mul f1 f8) (.mul f9 (.pow f2 2)))) ≠ 0
    exact (mul_ne_zero (mul_ne_zero (by norm_num [eval] : eval (SelectedThirdRow3Recipes811.point v N Y Z) (.int (-1) : Expr4) ≠ 0) (mul_ne_zero (pow_ne_zero 4 (factor_ne v N Y Z h 3)) (pow_ne_zero 6 (factor_ne v N Y Z h 4)))) (mul_ne_zero (mul_ne_zero (factor_ne v N Y Z h 1) (factor_ne v N Y Z h 8)) (mul_ne_zero (factor_ne v N Y Z h 9) (pow_ne_zero 2 (factor_ne v N Y Z h 2)))))
  · change eval (SelectedThirdRow3Recipes811.point v N Y Z) (.mul (.mul (.int (-1)) (.mul (.pow f3 6) (.pow f4 10))) (.mul (.mul f1 f8) (.mul f9 (.pow f2 2)))) ≠ 0
    exact (mul_ne_zero (mul_ne_zero (by norm_num [eval] : eval (SelectedThirdRow3Recipes811.point v N Y Z) (.int (-1) : Expr4) ≠ 0) (mul_ne_zero (pow_ne_zero 6 (factor_ne v N Y Z h 3)) (pow_ne_zero 10 (factor_ne v N Y Z h 4)))) (mul_ne_zero (mul_ne_zero (factor_ne v N Y Z h 1) (factor_ne v N Y Z h 8)) (mul_ne_zero (factor_ne v N Y Z h 9) (pow_ne_zero 2 (factor_ne v N Y Z h 2)))))
  · change eval (SelectedThirdRow3Recipes811.point v N Y Z) (.mul (.mul (.int (-1)) (.mul (.pow f4 2) f1)) (.mul f8 (.mul f9 (.pow f2 2)))) ≠ 0
    exact (mul_ne_zero (mul_ne_zero (by norm_num [eval] : eval (SelectedThirdRow3Recipes811.point v N Y Z) (.int (-1) : Expr4) ≠ 0) (mul_ne_zero (pow_ne_zero 2 (factor_ne v N Y Z h 4)) (factor_ne v N Y Z h 1))) (mul_ne_zero (factor_ne v N Y Z h 8) (mul_ne_zero (factor_ne v N Y Z h 9) (pow_ne_zero 2 (factor_ne v N Y Z h 2)))))
  · change eval (SelectedThirdRow3Recipes811.point v N Y Z) (.mul (.mul (.mul (.int (1)) (.pow f3 4)) (.mul (.pow f4 8) f1)) (.mul (.mul f8 f9) (.mul (.pow f2 2) (.mul f5 f6)))) ≠ 0
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num [eval] : eval (SelectedThirdRow3Recipes811.point v N Y Z) (.int (1) : Expr4) ≠ 0) (pow_ne_zero 4 (factor_ne v N Y Z h 3))) (mul_ne_zero (pow_ne_zero 8 (factor_ne v N Y Z h 4)) (factor_ne v N Y Z h 1))) (mul_ne_zero (mul_ne_zero (factor_ne v N Y Z h 8) (factor_ne v N Y Z h 9)) (mul_ne_zero (pow_ne_zero 2 (factor_ne v N Y Z h 2)) (mul_ne_zero (factor_ne v N Y Z h 5) (factor_ne v N Y Z h 6)))))
  · change eval (SelectedThirdRow3Recipes811.point v N Y Z) (.mul (.mul (.int (1)) (.mul (.pow f3 2) (.pow f4 6))) (.mul (.mul f1 f8) (.mul f9 (.pow f2 2)))) ≠ 0
    exact (mul_ne_zero (mul_ne_zero (by norm_num [eval] : eval (SelectedThirdRow3Recipes811.point v N Y Z) (.int (1) : Expr4) ≠ 0) (mul_ne_zero (pow_ne_zero 2 (factor_ne v N Y Z h 3)) (pow_ne_zero 6 (factor_ne v N Y Z h 4)))) (mul_ne_zero (mul_ne_zero (factor_ne v N Y Z h 1) (factor_ne v N Y Z h 8)) (mul_ne_zero (factor_ne v N Y Z h 9) (pow_ne_zero 2 (factor_ne v N Y Z h 2)))))
  · change eval (SelectedThirdRow3Recipes811.point v N Y Z) (.mul (.mul (.mul (.int (1)) (.pow f3 6)) (.mul (.pow f4 12) f1)) (.mul (.mul f8 f9) (.mul (.pow f2 2) (.mul f5 f6)))) ≠ 0
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num [eval] : eval (SelectedThirdRow3Recipes811.point v N Y Z) (.int (1) : Expr4) ≠ 0) (pow_ne_zero 6 (factor_ne v N Y Z h 3))) (mul_ne_zero (pow_ne_zero 12 (factor_ne v N Y Z h 4)) (factor_ne v N Y Z h 1))) (mul_ne_zero (mul_ne_zero (factor_ne v N Y Z h 8) (factor_ne v N Y Z h 9)) (mul_ne_zero (pow_ne_zero 2 (factor_ne v N Y Z h 2)) (mul_ne_zero (factor_ne v N Y Z h 5) (factor_ne v N Y Z h 6)))))
  · change eval (SelectedThirdRow3Recipes811.point v N Y Z) (.mul (.mul (.mul (.int (-1)) f7) (.mul (.pow f3 2) (.mul (.pow f4 4) f1))) (.mul (.mul f8 f9) (.mul (.pow f2 2) (.mul f5 f6)))) ≠ 0
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num [eval] : eval (SelectedThirdRow3Recipes811.point v N Y Z) (.int (-1) : Expr4) ≠ 0) (factor_ne v N Y Z h 7)) (mul_ne_zero (pow_ne_zero 2 (factor_ne v N Y Z h 3)) (mul_ne_zero (pow_ne_zero 4 (factor_ne v N Y Z h 4)) (factor_ne v N Y Z h 1)))) (mul_ne_zero (mul_ne_zero (factor_ne v N Y Z h 8) (factor_ne v N Y Z h 9)) (mul_ne_zero (pow_ne_zero 2 (factor_ne v N Y Z h 2)) (mul_ne_zero (factor_ne v N Y Z h 5) (factor_ne v N Y Z h 6)))))
  · change eval (SelectedThirdRow3Recipes811.point v N Y Z) (.mul (.mul (.mul (.int (-1)) f7) (.mul (.pow f3 4) (.pow f4 8))) (.mul (.mul f1 f8) (.mul f9 (.pow f2 2)))) ≠ 0
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num [eval] : eval (SelectedThirdRow3Recipes811.point v N Y Z) (.int (-1) : Expr4) ≠ 0) (factor_ne v N Y Z h 7)) (mul_ne_zero (pow_ne_zero 4 (factor_ne v N Y Z h 3)) (pow_ne_zero 8 (factor_ne v N Y Z h 4)))) (mul_ne_zero (mul_ne_zero (factor_ne v N Y Z h 1) (factor_ne v N Y Z h 8)) (mul_ne_zero (factor_ne v N Y Z h 9) (pow_ne_zero 2 (factor_ne v N Y Z h 2)))))
  · change eval (SelectedThirdRow3Recipes811.point v N Y Z) (.mul (.mul (.mul (.int (1)) (.pow f3 4)) (.mul (.pow f4 8) f1)) (.mul (.mul f10 f11) (.mul (.pow f2 2) (.mul (.pow f5 2) (.pow f6 2))))) ≠ 0
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num [eval] : eval (SelectedThirdRow3Recipes811.point v N Y Z) (.int (1) : Expr4) ≠ 0) (pow_ne_zero 4 (factor_ne v N Y Z h 3))) (mul_ne_zero (pow_ne_zero 8 (factor_ne v N Y Z h 4)) (factor_ne v N Y Z h 1))) (mul_ne_zero (mul_ne_zero (factor_ne v N Y Z h 10) (factor_ne v N Y Z h 11)) (mul_ne_zero (pow_ne_zero 2 (factor_ne v N Y Z h 2)) (mul_ne_zero (pow_ne_zero 2 (factor_ne v N Y Z h 5)) (pow_ne_zero 2 (factor_ne v N Y Z h 6))))))
  · change eval (SelectedThirdRow3Recipes811.point v N Y Z) (.mul (.mul (.int (1)) (.mul (.pow f3 6) (.pow f4 12))) (.mul (.mul f1 (.pow f2 2)) (.mul f5 f6))) ≠ 0
    exact (mul_ne_zero (mul_ne_zero (by norm_num [eval] : eval (SelectedThirdRow3Recipes811.point v N Y Z) (.int (1) : Expr4) ≠ 0) (mul_ne_zero (pow_ne_zero 6 (factor_ne v N Y Z h 3)) (pow_ne_zero 12 (factor_ne v N Y Z h 4)))) (mul_ne_zero (mul_ne_zero (factor_ne v N Y Z h 1) (pow_ne_zero 2 (factor_ne v N Y Z h 2))) (mul_ne_zero (factor_ne v N Y Z h 5) (factor_ne v N Y Z h 6))))
  · change eval (SelectedThirdRow3Recipes811.point v N Y Z) (.mul (.mul (.int (-1)) (.mul (.pow f4 6) f1)) (.mul (.pow f2 2) (.mul (.pow f5 2) (.pow f6 2)))) ≠ 0
    exact (mul_ne_zero (mul_ne_zero (by norm_num [eval] : eval (SelectedThirdRow3Recipes811.point v N Y Z) (.int (-1) : Expr4) ≠ 0) (mul_ne_zero (pow_ne_zero 6 (factor_ne v N Y Z h 4)) (factor_ne v N Y Z h 1))) (mul_ne_zero (pow_ne_zero 2 (factor_ne v N Y Z h 2)) (mul_ne_zero (pow_ne_zero 2 (factor_ne v N Y Z h 5)) (pow_ne_zero 2 (factor_ne v N Y Z h 6)))))
  · change eval (SelectedThirdRow3Recipes811.point v N Y Z) (.mul (.mul (.int (-1)) (.mul (.pow f3 4) (.pow f4 10))) (.mul (.mul f1 (.pow f2 2)) (.mul f5 f6))) ≠ 0
    exact (mul_ne_zero (mul_ne_zero (by norm_num [eval] : eval (SelectedThirdRow3Recipes811.point v N Y Z) (.int (-1) : Expr4) ≠ 0) (mul_ne_zero (pow_ne_zero 4 (factor_ne v N Y Z h 3)) (pow_ne_zero 10 (factor_ne v N Y Z h 4)))) (mul_ne_zero (mul_ne_zero (factor_ne v N Y Z h 1) (pow_ne_zero 2 (factor_ne v N Y Z h 2))) (mul_ne_zero (factor_ne v N Y Z h 5) (factor_ne v N Y Z h 6))))
  · change eval (SelectedThirdRow3Recipes811.point v N Y Z) (.mul (.mul (.int (-1)) (.mul (.pow f3 6) (.pow f4 14))) (.mul (.mul f1 (.pow f2 2)) (.mul f5 f6))) ≠ 0
    exact (mul_ne_zero (mul_ne_zero (by norm_num [eval] : eval (SelectedThirdRow3Recipes811.point v N Y Z) (.int (-1) : Expr4) ≠ 0) (mul_ne_zero (pow_ne_zero 6 (factor_ne v N Y Z h 3)) (pow_ne_zero 14 (factor_ne v N Y Z h 4)))) (mul_ne_zero (mul_ne_zero (factor_ne v N Y Z h 1) (pow_ne_zero 2 (factor_ne v N Y Z h 2))) (mul_ne_zero (factor_ne v N Y Z h 5) (factor_ne v N Y Z h 6))))
  · change eval (SelectedThirdRow3Recipes811.point v N Y Z) (.mul (.mul (.mul (.int (-1)) f7) (.mul (.pow f3 2) (.pow f4 6))) (.mul (.mul f1 (.pow f2 2)) (.mul f5 f6))) ≠ 0
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num [eval] : eval (SelectedThirdRow3Recipes811.point v N Y Z) (.int (-1) : Expr4) ≠ 0) (factor_ne v N Y Z h 7)) (mul_ne_zero (pow_ne_zero 2 (factor_ne v N Y Z h 3)) (pow_ne_zero 6 (factor_ne v N Y Z h 4)))) (mul_ne_zero (mul_ne_zero (factor_ne v N Y Z h 1) (pow_ne_zero 2 (factor_ne v N Y Z h 2))) (mul_ne_zero (factor_ne v N Y Z h 5) (factor_ne v N Y Z h 6))))
  · change eval (SelectedThirdRow3Recipes811.point v N Y Z) (.mul (.mul (.mul (.int (-1)) (.pow f3 2)) (.mul (.pow f4 6) f1)) (.mul (.mul f8 f9) (.mul (.pow f2 2) (.mul f5 f6)))) ≠ 0
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num [eval] : eval (SelectedThirdRow3Recipes811.point v N Y Z) (.int (-1) : Expr4) ≠ 0) (pow_ne_zero 2 (factor_ne v N Y Z h 3))) (mul_ne_zero (pow_ne_zero 6 (factor_ne v N Y Z h 4)) (factor_ne v N Y Z h 1))) (mul_ne_zero (mul_ne_zero (factor_ne v N Y Z h 8) (factor_ne v N Y Z h 9)) (mul_ne_zero (pow_ne_zero 2 (factor_ne v N Y Z h 2)) (mul_ne_zero (factor_ne v N Y Z h 5) (factor_ne v N Y Z h 6)))))
  · change eval (SelectedThirdRow3Recipes811.point v N Y Z) (.mul (.mul (.int (-1)) (.mul f7 (.pow f3 4))) (.mul (.pow f4 10) (.mul f1 (.pow f2 2)))) ≠ 0
    exact (mul_ne_zero (mul_ne_zero (by norm_num [eval] : eval (SelectedThirdRow3Recipes811.point v N Y Z) (.int (-1) : Expr4) ≠ 0) (mul_ne_zero (factor_ne v N Y Z h 7) (pow_ne_zero 4 (factor_ne v N Y Z h 3)))) (mul_ne_zero (pow_ne_zero 10 (factor_ne v N Y Z h 4)) (mul_ne_zero (factor_ne v N Y Z h 1) (pow_ne_zero 2 (factor_ne v N Y Z h 2)))))
  · change eval (SelectedThirdRow3Recipes811.point v N Y Z) (.mul (.mul (.int (-1)) (.mul (.pow f3 4) (.pow f4 10))) (.mul (.mul f1 f8) (.mul f9 (.pow f2 2)))) ≠ 0
    exact (mul_ne_zero (mul_ne_zero (by norm_num [eval] : eval (SelectedThirdRow3Recipes811.point v N Y Z) (.int (-1) : Expr4) ≠ 0) (mul_ne_zero (pow_ne_zero 4 (factor_ne v N Y Z h 3)) (pow_ne_zero 10 (factor_ne v N Y Z h 4)))) (mul_ne_zero (mul_ne_zero (factor_ne v N Y Z h 1) (factor_ne v N Y Z h 8)) (mul_ne_zero (factor_ne v N Y Z h 9) (pow_ne_zero 2 (factor_ne v N Y Z h 2)))))
  · change eval (SelectedThirdRow3Recipes811.point v N Y Z) (.mul (.mul (.int (1)) (.mul (.pow f3 4) (.pow f4 10))) (.mul (.mul f1 (.pow f2 2)) (.mul (.pow f5 2) (.pow f6 2)))) ≠ 0
    exact (mul_ne_zero (mul_ne_zero (by norm_num [eval] : eval (SelectedThirdRow3Recipes811.point v N Y Z) (.int (1) : Expr4) ≠ 0) (mul_ne_zero (pow_ne_zero 4 (factor_ne v N Y Z h 3)) (pow_ne_zero 10 (factor_ne v N Y Z h 4)))) (mul_ne_zero (mul_ne_zero (factor_ne v N Y Z h 1) (pow_ne_zero 2 (factor_ne v N Y Z h 2))) (mul_ne_zero (pow_ne_zero 2 (factor_ne v N Y Z h 5)) (pow_ne_zero 2 (factor_ne v N Y Z h 6)))))
  · change eval (SelectedThirdRow3Recipes811.point v N Y Z) (.mul (.mul (.int (1)) (.mul (.pow f4 8) f1)) (.mul (.pow f2 2) (.mul (.pow f5 2) (.pow f6 2)))) ≠ 0
    exact (mul_ne_zero (mul_ne_zero (by norm_num [eval] : eval (SelectedThirdRow3Recipes811.point v N Y Z) (.int (1) : Expr4) ≠ 0) (mul_ne_zero (pow_ne_zero 8 (factor_ne v N Y Z h 4)) (factor_ne v N Y Z h 1))) (mul_ne_zero (pow_ne_zero 2 (factor_ne v N Y Z h 2)) (mul_ne_zero (pow_ne_zero 2 (factor_ne v N Y Z h 5)) (pow_ne_zero 2 (factor_ne v N Y Z h 6)))))
  · change eval (SelectedThirdRow3Recipes811.point v N Y Z) (.mul (.mul (.int (-1)) (.mul (.pow f3 2) (.pow f4 2))) (.mul (.mul f1 (.pow f2 2)) (.mul f5 f6))) ≠ 0
    exact (mul_ne_zero (mul_ne_zero (by norm_num [eval] : eval (SelectedThirdRow3Recipes811.point v N Y Z) (.int (-1) : Expr4) ≠ 0) (mul_ne_zero (pow_ne_zero 2 (factor_ne v N Y Z h 3)) (pow_ne_zero 2 (factor_ne v N Y Z h 4)))) (mul_ne_zero (mul_ne_zero (factor_ne v N Y Z h 1) (pow_ne_zero 2 (factor_ne v N Y Z h 2))) (mul_ne_zero (factor_ne v N Y Z h 5) (factor_ne v N Y Z h 6))))
  · change eval (SelectedThirdRow3Recipes811.point v N Y Z) (.mul (.mul (.int (-1)) (.mul f7 (.pow f3 4))) (.mul (.pow f4 4) (.mul f1 (.pow f2 2)))) ≠ 0
    exact (mul_ne_zero (mul_ne_zero (by norm_num [eval] : eval (SelectedThirdRow3Recipes811.point v N Y Z) (.int (-1) : Expr4) ≠ 0) (mul_ne_zero (factor_ne v N Y Z h 7) (pow_ne_zero 4 (factor_ne v N Y Z h 3)))) (mul_ne_zero (pow_ne_zero 4 (factor_ne v N Y Z h 4)) (mul_ne_zero (factor_ne v N Y Z h 1) (pow_ne_zero 2 (factor_ne v N Y Z h 2)))))
  · change eval (SelectedThirdRow3Recipes811.point v N Y Z) (.mul (.mul (.mul (.int (1)) f7) (.mul (.pow f3 4) (.mul (.pow f4 6) f1))) (.mul (.mul f8 f9) (.mul (.pow f2 2) (.mul f5 f6)))) ≠ 0
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num [eval] : eval (SelectedThirdRow3Recipes811.point v N Y Z) (.int (1) : Expr4) ≠ 0) (factor_ne v N Y Z h 7)) (mul_ne_zero (pow_ne_zero 4 (factor_ne v N Y Z h 3)) (mul_ne_zero (pow_ne_zero 6 (factor_ne v N Y Z h 4)) (factor_ne v N Y Z h 1)))) (mul_ne_zero (mul_ne_zero (factor_ne v N Y Z h 8) (factor_ne v N Y Z h 9)) (mul_ne_zero (pow_ne_zero 2 (factor_ne v N Y Z h 2)) (mul_ne_zero (factor_ne v N Y Z h 5) (factor_ne v N Y Z h 6)))))
  · change eval (SelectedThirdRow3Recipes811.point v N Y Z) (.mul (.mul (.mul (.int (-1)) (.pow f3 2)) (.mul (.pow f4 2) f1)) (.mul (.mul f10 f11) (.mul (.pow f2 2) (.mul (.pow f5 2) (.pow f6 2))))) ≠ 0
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num [eval] : eval (SelectedThirdRow3Recipes811.point v N Y Z) (.int (-1) : Expr4) ≠ 0) (pow_ne_zero 2 (factor_ne v N Y Z h 3))) (mul_ne_zero (pow_ne_zero 2 (factor_ne v N Y Z h 4)) (factor_ne v N Y Z h 1))) (mul_ne_zero (mul_ne_zero (factor_ne v N Y Z h 10) (factor_ne v N Y Z h 11)) (mul_ne_zero (pow_ne_zero 2 (factor_ne v N Y Z h 2)) (mul_ne_zero (pow_ne_zero 2 (factor_ne v N Y Z h 5)) (pow_ne_zero 2 (factor_ne v N Y Z h 6))))))
  · change eval (SelectedThirdRow3Recipes811.point v N Y Z) (.mul (.mul (.int (-1)) (.mul (.pow f3 4) (.pow f4 6))) (.mul (.mul f1 (.pow f2 2)) (.mul f5 f6))) ≠ 0
    exact (mul_ne_zero (mul_ne_zero (by norm_num [eval] : eval (SelectedThirdRow3Recipes811.point v N Y Z) (.int (-1) : Expr4) ≠ 0) (mul_ne_zero (pow_ne_zero 4 (factor_ne v N Y Z h 3)) (pow_ne_zero 6 (factor_ne v N Y Z h 4)))) (mul_ne_zero (mul_ne_zero (factor_ne v N Y Z h 1) (pow_ne_zero 2 (factor_ne v N Y Z h 2))) (mul_ne_zero (factor_ne v N Y Z h 5) (factor_ne v N Y Z h 6))))
  · change eval (SelectedThirdRow3Recipes811.point v N Y Z) (.mul (.mul (.int (1)) (.mul (.pow f4 2) f1)) (.mul (.pow f2 2) (.mul (.pow f5 2) (.pow f6 2)))) ≠ 0
    exact (mul_ne_zero (mul_ne_zero (by norm_num [eval] : eval (SelectedThirdRow3Recipes811.point v N Y Z) (.int (1) : Expr4) ≠ 0) (mul_ne_zero (pow_ne_zero 2 (factor_ne v N Y Z h 4)) (factor_ne v N Y Z h 1))) (mul_ne_zero (pow_ne_zero 2 (factor_ne v N Y Z h 2)) (mul_ne_zero (pow_ne_zero 2 (factor_ne v N Y Z h 5)) (pow_ne_zero 2 (factor_ne v N Y Z h 6)))))
  · change eval (SelectedThirdRow3Recipes811.point v N Y Z) (.mul (.mul (.int (-1)) (.mul f1 f10)) (.mul (.mul f11 (.pow f2 2)) (.mul (.pow f5 3) (.pow f6 3)))) ≠ 0
    exact (mul_ne_zero (mul_ne_zero (by norm_num [eval] : eval (SelectedThirdRow3Recipes811.point v N Y Z) (.int (-1) : Expr4) ≠ 0) (mul_ne_zero (factor_ne v N Y Z h 1) (factor_ne v N Y Z h 10))) (mul_ne_zero (mul_ne_zero (factor_ne v N Y Z h 11) (pow_ne_zero 2 (factor_ne v N Y Z h 2))) (mul_ne_zero (pow_ne_zero 3 (factor_ne v N Y Z h 5)) (pow_ne_zero 3 (factor_ne v N Y Z h 6)))))
  · change eval (SelectedThirdRow3Recipes811.point v N Y Z) (.mul (.mul (.mul (.int (-1)) (.pow f3 2)) (.mul (.pow f4 2) (.mul f1 f8))) (.mul (.mul f9 f10) (.mul f11 (.mul (.pow f2 2) f12)))) ≠ 0
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num [eval] : eval (SelectedThirdRow3Recipes811.point v N Y Z) (.int (-1) : Expr4) ≠ 0) (pow_ne_zero 2 (factor_ne v N Y Z h 3))) (mul_ne_zero (pow_ne_zero 2 (factor_ne v N Y Z h 4)) (mul_ne_zero (factor_ne v N Y Z h 1) (factor_ne v N Y Z h 8)))) (mul_ne_zero (mul_ne_zero (factor_ne v N Y Z h 9) (factor_ne v N Y Z h 10)) (mul_ne_zero (factor_ne v N Y Z h 11) (mul_ne_zero (pow_ne_zero 2 (factor_ne v N Y Z h 2)) (factor_ne v N Y Z h 12)))))
  · change eval (SelectedThirdRow3Recipes811.point v N Y Z) (.mul (.mul (.mul (.int (-1)) (.pow f3 2)) (.mul (.pow f4 4) (.mul f1 (.pow f8 2)))) (.mul (.mul (.pow f9 2) f10) (.mul f11 (.mul (.pow f2 2) f12)))) ≠ 0
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num [eval] : eval (SelectedThirdRow3Recipes811.point v N Y Z) (.int (-1) : Expr4) ≠ 0) (pow_ne_zero 2 (factor_ne v N Y Z h 3))) (mul_ne_zero (pow_ne_zero 4 (factor_ne v N Y Z h 4)) (mul_ne_zero (factor_ne v N Y Z h 1) (pow_ne_zero 2 (factor_ne v N Y Z h 8))))) (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (factor_ne v N Y Z h 9)) (factor_ne v N Y Z h 10)) (mul_ne_zero (factor_ne v N Y Z h 11) (mul_ne_zero (pow_ne_zero 2 (factor_ne v N Y Z h 2)) (factor_ne v N Y Z h 12)))))
  · change eval (SelectedThirdRow3Recipes811.point v N Y Z) (.mul (.mul (.mul (.int (1)) (.pow f4 2)) (.mul f1 (.mul (.pow f8 2) (.pow f9 2)))) (.mul (.mul (.pow f2 2) f5) (.mul f6 (.mul f12 f13)))) ≠ 0
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num [eval] : eval (SelectedThirdRow3Recipes811.point v N Y Z) (.int (1) : Expr4) ≠ 0) (pow_ne_zero 2 (factor_ne v N Y Z h 4))) (mul_ne_zero (factor_ne v N Y Z h 1) (mul_ne_zero (pow_ne_zero 2 (factor_ne v N Y Z h 8)) (pow_ne_zero 2 (factor_ne v N Y Z h 9))))) (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (factor_ne v N Y Z h 2)) (factor_ne v N Y Z h 5)) (mul_ne_zero (factor_ne v N Y Z h 6) (mul_ne_zero (factor_ne v N Y Z h 12) (factor_ne v N Y Z h 13)))))
  · change eval (SelectedThirdRow3Recipes811.point v N Y Z) (.mul (.mul (.mul (.int (1)) f1) (.mul f8 (.mul f9 f10))) (.mul (.mul f11 (.mul (.pow f2 2) (.pow f5 2))) (.mul (.pow f6 2) (.mul f12 f13)))) ≠ 0
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num [eval] : eval (SelectedThirdRow3Recipes811.point v N Y Z) (.int (1) : Expr4) ≠ 0) (factor_ne v N Y Z h 1)) (mul_ne_zero (factor_ne v N Y Z h 8) (mul_ne_zero (factor_ne v N Y Z h 9) (factor_ne v N Y Z h 10)))) (mul_ne_zero (mul_ne_zero (factor_ne v N Y Z h 11) (mul_ne_zero (pow_ne_zero 2 (factor_ne v N Y Z h 2)) (pow_ne_zero 2 (factor_ne v N Y Z h 5)))) (mul_ne_zero (pow_ne_zero 2 (factor_ne v N Y Z h 6)) (mul_ne_zero (factor_ne v N Y Z h 12) (factor_ne v N Y Z h 13)))))

theorem denominator_ne (v N Y Z : K) (h : Regular v N Y Z) (f : Fin 48) :
    eval (SelectedThirdRow3Recipes811.point v N Y Z) (denominatorCircuit f) ≠ 0 := by
  rw [denominator_factor_binding]
  exact factor_product_ne v N Y Z h f

theorem regular_qY (v N Y Z : K) (h : Regular v N Y Z) : Regular v N (v^2*Y) Z :=
  ⟨h.toTransportRegular,mul_ne_zero (pow_ne_zero _ h.v_ne) h.Y_ne⟩

theorem qY_denominator_ne (v N Y Z : K) (h : Regular v N Y Z) (f : Fin 48) :
    eval (SelectedThirdRow3Recipes811.point v N Y Z) (qYDenominator f) ≠ 0 := by
  rw [qYDenominator,eval_qY]
  exact denominator_ne v N (v^2*Y) Z (regular_qY v N Y Z h) f

variable [Algebra ℚ K]
theorem regular_at (v : K) (hv : Transcendental ℚ v) (n k2 k3 : ℕ) (h3 : k3 < n) :
    Regular v (v^n) ((v^k2)^2) ((v^k3)^2) := by
  have h := ThirdSourceGuard811.transport_regular_at v hv n k3 h3
  have he : v^(2*k3)=(v^k3)^2 := by rw [Nat.mul_comm 2 k3,pow_mul]
  rw [he] at h
  exact ⟨h,pow_ne_zero _ (pow_ne_zero _ h.v_ne)⟩

theorem denominators_at (v : K) (hv : Transcendental ℚ v) (n k2 k3 : ℕ)
    (h3 : k3 < n) (f : Fin 48) :
    eval (SelectedThirdRow3Recipes811.point v (v^n) ((v^k2)^2) ((v^k3)^2)) (denominatorCircuit f) ≠ 0 :=
  denominator_ne _ _ _ _ (regular_at v hv n k2 k3 h3) f

#print axioms denominator_factor_binding
#print axioms factor_ne
#print axioms factor_product_ne
#print axioms denominator_ne
#print axioms regular_qY
#print axioms qY_denominator_ne
#print axioms regular_at
#print axioms denominators_at
end
end JonesRec.Holonomic.SelectedThirdRow3Guards811
