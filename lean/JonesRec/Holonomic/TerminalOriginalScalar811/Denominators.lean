import JonesRec.Holonomic.TerminalOriginalScalar811.Data

namespace JonesRec.Holonomic.TerminalOriginalScalar811.Denominators
open Recon.PolynomialCircuit TerminalFirstRecipes811
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
open Data
theorem target_binding0 (v N : K) :
    eval ![v,N,1] targetDenominator0=targetDenominatorProduct0 v N := by
  simp [targetDenominator0,targetDenominatorProduct0,TerminalFirstGuards811.factor_binding,eval] <;> ring
theorem target_regular0 (v N : K) (h : Regular v N 1) :
    eval ![v,N,1] targetDenominator0 ≠ 0 := by
  rw [target_binding0]
  unfold targetDenominatorProduct0
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1 : K) ≠ 0)) (pow_ne_zero 2 (h.nonzero 15 (by decide)))) (pow_ne_zero 4 (h.nonzero 16 (by decide)))) (pow_ne_zero 1 (h.nonzero 3 (by decide)))
#print axioms target_binding0
#print axioms target_regular0
theorem target_binding1 (v N : K) :
    eval ![v,N,1] targetDenominator1=targetDenominatorProduct1 v N := by
  simp [targetDenominator1,targetDenominatorProduct1,TerminalFirstGuards811.factor_binding,eval] <;> ring
theorem target_regular1 (v N : K) (h : Regular v N 1) :
    eval ![v,N,1] targetDenominator1 ≠ 0 := by
  rw [target_binding1]
  unfold targetDenominatorProduct1
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) (pow_ne_zero 2 (h.nonzero 16 (by decide)))) (pow_ne_zero 1 (h.nonzero 5 (by decide)))) (pow_ne_zero 1 (h.nonzero 6 (by decide)))) (pow_ne_zero 1 (h.nonzero 3 (by decide)))) (pow_ne_zero 1 (h.nonzero 7 (by decide)))
#print axioms target_binding1
#print axioms target_regular1
theorem target_binding2 (v N : K) :
    eval ![v,N,1] targetDenominator2=targetDenominatorProduct2 v N := by
  simp [targetDenominator2,targetDenominatorProduct2,TerminalFirstGuards811.factor_binding,eval] <;> ring
theorem target_regular2 (v N : K) (h : Regular v N 1) :
    eval ![v,N,1] targetDenominator2 ≠ 0 := by
  rw [target_binding2]
  unfold targetDenominatorProduct2
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1 : K) ≠ 0)) (pow_ne_zero 1 (h.nonzero 2 (by decide)))) (pow_ne_zero 2 (h.nonzero 5 (by decide)))) (pow_ne_zero 2 (h.nonzero 6 (by decide)))) (pow_ne_zero 1 (h.nonzero 3 (by decide)))) (pow_ne_zero 1 (h.nonzero 7 (by decide)))
#print axioms target_binding2
#print axioms target_regular2
theorem target_binding3 (v N : K) :
    eval ![v,N,1] targetDenominator3=targetDenominatorProduct3 v N := by
  simp [targetDenominator3,targetDenominatorProduct3,TerminalFirstGuards811.factor_binding,eval] <;> ring
theorem target_regular3 (v N : K) (h : Regular v N 1) :
    eval ![v,N,1] targetDenominator3 ≠ 0 := by
  rw [target_binding3]
  unfold targetDenominatorProduct3
  exact (by norm_num : (1 : K) ≠ 0)
#print axioms target_binding3
#print axioms target_regular3
theorem target_binding4 (v N : K) :
    eval ![v,N,1] targetDenominator4=targetDenominatorProduct4 v N := by
  simp [targetDenominator4,targetDenominatorProduct4,TerminalFirstGuards811.factor_binding,eval] <;> ring
theorem target_regular4 (v N : K) (h : Regular v N 1) :
    eval ![v,N,1] targetDenominator4 ≠ 0 := by
  rw [target_binding4]
  unfold targetDenominatorProduct4
  exact mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) (pow_ne_zero 2 (h.nonzero 15 (by decide)))) (pow_ne_zero 1 (h.nonzero 3 (by decide)))
#print axioms target_binding4
#print axioms target_regular4
theorem target_binding5 (v N : K) :
    eval ![v,N,1] targetDenominator5=targetDenominatorProduct5 v N := by
  simp [targetDenominator5,targetDenominatorProduct5,TerminalFirstGuards811.factor_binding,eval] <;> ring
theorem target_regular5 (v N : K) (h : Regular v N 1) :
    eval ![v,N,1] targetDenominator5 ≠ 0 := by
  rw [target_binding5]
  unfold targetDenominatorProduct5
  exact mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) (pow_ne_zero 1 (h.nonzero 5 (by decide)))) (pow_ne_zero 1 (h.nonzero 6 (by decide)))
#print axioms target_binding5
#print axioms target_regular5
theorem target_binding6 (v N : K) :
    eval ![v,N,1] targetDenominator6=targetDenominatorProduct6 v N := by
  simp [targetDenominator6,targetDenominatorProduct6,TerminalFirstGuards811.factor_binding,eval] <;> ring
theorem target_regular6 (v N : K) (h : Regular v N 1) :
    eval ![v,N,1] targetDenominator6 ≠ 0 := by
  rw [target_binding6]
  unfold targetDenominatorProduct6
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1 : K) ≠ 0)) (pow_ne_zero 2 (h.nonzero 15 (by decide)))) (pow_ne_zero 2 (h.nonzero 16 (by decide)))) (pow_ne_zero 1 (h.nonzero 3 (by decide)))
#print axioms target_binding6
#print axioms target_regular6
theorem target_binding7 (v N : K) :
    eval ![v,N,1] targetDenominator7=targetDenominatorProduct7 v N := by
  simp [targetDenominator7,targetDenominatorProduct7,TerminalFirstGuards811.factor_binding,eval] <;> ring
theorem target_regular7 (v N : K) (h : Regular v N 1) :
    eval ![v,N,1] targetDenominator7 ≠ 0 := by
  rw [target_binding7]
  unfold targetDenominatorProduct7
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) (pow_ne_zero 1 (h.nonzero 17 (by decide)))) (pow_ne_zero 1 (h.nonzero 18 (by decide)))) (pow_ne_zero 1 (h.nonzero 5 (by decide)))) (pow_ne_zero 1 (h.nonzero 6 (by decide)))) (pow_ne_zero 1 (h.nonzero 3 (by decide)))) (pow_ne_zero 1 (h.nonzero 7 (by decide)))
#print axioms target_binding7
#print axioms target_regular7
theorem target_binding8 (v N : K) :
    eval ![v,N,1] targetDenominator8=targetDenominatorProduct8 v N := by
  simp [targetDenominator8,targetDenominatorProduct8,TerminalFirstGuards811.factor_binding,eval] <;> ring
theorem target_regular8 (v N : K) (h : Regular v N 1) :
    eval ![v,N,1] targetDenominator8 ≠ 0 := by
  rw [target_binding8]
  unfold targetDenominatorProduct8
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1 : K) ≠ 0)) (pow_ne_zero 1 (h.nonzero 2 (by decide)))) (pow_ne_zero 2 (h.nonzero 5 (by decide)))) (pow_ne_zero 2 (h.nonzero 6 (by decide)))) (pow_ne_zero 1 (h.nonzero 3 (by decide)))) (pow_ne_zero 1 (h.nonzero 7 (by decide)))
#print axioms target_binding8
#print axioms target_regular8
theorem target_binding9 (v N : K) :
    eval ![v,N,1] targetDenominator9=targetDenominatorProduct9 v N := by
  simp [targetDenominator9,targetDenominatorProduct9,TerminalFirstGuards811.factor_binding,eval] <;> ring
theorem target_regular9 (v N : K) (h : Regular v N 1) :
    eval ![v,N,1] targetDenominator9 ≠ 0 := by
  rw [target_binding9]
  unfold targetDenominatorProduct9
  exact mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) (pow_ne_zero 2 (h.nonzero 16 (by decide)))) (pow_ne_zero 1 (h.nonzero 7 (by decide)))
#print axioms target_binding9
#print axioms target_regular9
theorem target_binding10 (v N : K) :
    eval ![v,N,1] targetDenominator10=targetDenominatorProduct10 v N := by
  simp [targetDenominator10,targetDenominatorProduct10,TerminalFirstGuards811.factor_binding,eval] <;> ring
theorem target_regular10 (v N : K) (h : Regular v N 1) :
    eval ![v,N,1] targetDenominator10 ≠ 0 := by
  rw [target_binding10]
  unfold targetDenominatorProduct10
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1 : K) ≠ 0)) (pow_ne_zero 1 (h.nonzero 2 (by decide)))) (pow_ne_zero 1 (h.nonzero 5 (by decide)))) (pow_ne_zero 1 (h.nonzero 6 (by decide)))) (pow_ne_zero 1 (h.nonzero 7 (by decide)))
#print axioms target_binding10
#print axioms target_regular10
theorem target_binding11 (v N : K) :
    eval ![v,N,1] targetDenominator11=targetDenominatorProduct11 v N := by
  simp [targetDenominator11,targetDenominatorProduct11,TerminalFirstGuards811.factor_binding,eval] <;> ring
theorem target_regular11 (v N : K) (h : Regular v N 1) :
    eval ![v,N,1] targetDenominator11 ≠ 0 := by
  rw [target_binding11]
  unfold targetDenominatorProduct11
  exact mul_ne_zero (mul_ne_zero ((by norm_num : (1 : K) ≠ 0)) (pow_ne_zero 2 (h.nonzero 15 (by decide)))) (pow_ne_zero 2 (h.nonzero 16 (by decide)))
#print axioms target_binding11
#print axioms target_regular11
theorem target_binding12 (v N : K) :
    eval ![v,N,1] targetDenominator12=targetDenominatorProduct12 v N := by
  simp [targetDenominator12,targetDenominatorProduct12,TerminalFirstGuards811.factor_binding,eval] <;> ring
theorem target_regular12 (v N : K) (h : Regular v N 1) :
    eval ![v,N,1] targetDenominator12 ≠ 0 := by
  rw [target_binding12]
  unfold targetDenominatorProduct12
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1 : K) ≠ 0)) (pow_ne_zero 1 (h.nonzero 17 (by decide)))) (pow_ne_zero 1 (h.nonzero 18 (by decide)))) (pow_ne_zero 1 (h.nonzero 7 (by decide)))
#print axioms target_binding12
#print axioms target_regular12
theorem target_binding13 (v N : K) :
    eval ![v,N,1] targetDenominator13=targetDenominatorProduct13 v N := by
  simp [targetDenominator13,targetDenominatorProduct13,TerminalFirstGuards811.factor_binding,eval] <;> ring
theorem target_regular13 (v N : K) (h : Regular v N 1) :
    eval ![v,N,1] targetDenominator13 ≠ 0 := by
  rw [target_binding13]
  unfold targetDenominatorProduct13
  exact mul_ne_zero (mul_ne_zero ((by norm_num : (1 : K) ≠ 0)) (pow_ne_zero 1 (h.nonzero 5 (by decide)))) (pow_ne_zero 1 (h.nonzero 6 (by decide)))
#print axioms target_binding13
#print axioms target_regular13
theorem target_binding14 (v N : K) :
    eval ![v,N,1] targetDenominator14=targetDenominatorProduct14 v N := by
  simp [targetDenominator14,targetDenominatorProduct14,TerminalFirstGuards811.factor_binding,eval] <;> ring
theorem target_regular14 (v N : K) (h : Regular v N 1) :
    eval ![v,N,1] targetDenominator14 ≠ 0 := by
  rw [target_binding14]
  unfold targetDenominatorProduct14
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) (pow_ne_zero 1 (h.nonzero 2 (by decide)))) (pow_ne_zero 1 (h.nonzero 5 (by decide)))) (pow_ne_zero 1 (h.nonzero 6 (by decide)))) (pow_ne_zero 1 (h.nonzero 7 (by decide)))
#print axioms target_binding14
#print axioms target_regular14
theorem target_binding15 (v N : K) :
    eval ![v,N,1] targetDenominator15=targetDenominatorProduct15 v N := by
  simp [targetDenominator15,targetDenominatorProduct15,TerminalFirstGuards811.factor_binding,eval] <;> ring
theorem target_regular15 (v N : K) (h : Regular v N 1) :
    eval ![v,N,1] targetDenominator15 ≠ 0 := by
  rw [target_binding15]
  unfold targetDenominatorProduct15
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1 : K) ≠ 0)) (pow_ne_zero 1 (h.nonzero 17 (by decide)))) (pow_ne_zero 1 (h.nonzero 18 (by decide)))) (pow_ne_zero 2 (h.nonzero 16 (by decide)))) (pow_ne_zero 4 (h.nonzero 15 (by decide)))) (pow_ne_zero 1 (h.nonzero 12 (by decide)))) (pow_ne_zero 1 (h.nonzero 13 (by decide)))) (pow_ne_zero 1 (h.nonzero 7 (by decide)))
#print axioms target_binding15
#print axioms target_regular15
theorem target_binding16 (v N : K) :
    eval ![v,N,1] targetDenominator16=targetDenominatorProduct16 v N := by
  simp [targetDenominator16,targetDenominatorProduct16,TerminalFirstGuards811.factor_binding,eval] <;> ring
theorem target_regular16 (v N : K) (h : Regular v N 1) :
    eval ![v,N,1] targetDenominator16 ≠ 0 := by
  rw [target_binding16]
  unfold targetDenominatorProduct16
  exact mul_ne_zero (mul_ne_zero ((by norm_num : (1 : K) ≠ 0)) (pow_ne_zero 1 (h.nonzero 12 (by decide)))) (pow_ne_zero 1 (h.nonzero 13 (by decide)))
#print axioms target_binding16
#print axioms target_regular16
theorem target_binding17 (v N : K) :
    eval ![v,N,1] targetDenominator17=targetDenominatorProduct17 v N := by
  simp [targetDenominator17,targetDenominatorProduct17,TerminalFirstGuards811.factor_binding,eval] <;> ring
theorem target_regular17 (v N : K) (h : Regular v N 1) :
    eval ![v,N,1] targetDenominator17 ≠ 0 := by
  rw [target_binding17]
  unfold targetDenominatorProduct17
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) (pow_ne_zero 1 (h.nonzero 12 (by decide)))) (pow_ne_zero 1 (h.nonzero 13 (by decide)))) (pow_ne_zero 1 (h.nonzero 2 (by decide)))) (pow_ne_zero 1 (h.nonzero 7 (by decide)))
#print axioms target_binding17
#print axioms target_regular17
theorem point_binding0 (v N : K) :
    eval ![v,N,1] pointDenominator0=pointDenominatorProduct0 v N := by
  simp [pointDenominator0,pointDenominatorProduct0,TerminalFirstGuards811.factor_binding,eval] <;> ring
theorem point_regular0 (v N : K) (h : Regular v N 1) :
    eval ![v,N,1] pointDenominator0 ≠ 0 := by
  rw [point_binding0]
  unfold pointDenominatorProduct0
  exact (by norm_num : (1 : K) ≠ 0)
#print axioms point_binding0
#print axioms point_regular0
theorem point_binding1 (v N : K) :
    eval ![v,N,1] pointDenominator1=pointDenominatorProduct1 v N := by
  simp [pointDenominator1,pointDenominatorProduct1,TerminalFirstGuards811.factor_binding,eval] <;> ring
theorem point_regular1 (v N : K) (h : Regular v N 1) :
    eval ![v,N,1] pointDenominator1 ≠ 0 := by
  rw [point_binding1]
  unfold pointDenominatorProduct1
  exact mul_ne_zero (mul_ne_zero ((by norm_num : (1 : K) ≠ 0)) (pow_ne_zero 1 (h.nonzero 17 (by decide)))) (pow_ne_zero 1 (h.nonzero 18 (by decide)))
#print axioms point_binding1
#print axioms point_regular1
theorem point_binding2 (v N : K) :
    eval ![v,N,1] pointDenominator2=pointDenominatorProduct2 v N := by
  simp [pointDenominator2,pointDenominatorProduct2,TerminalFirstGuards811.factor_binding,eval] <;> ring
theorem point_regular2 (v N : K) (h : Regular v N 1) :
    eval ![v,N,1] pointDenominator2 ≠ 0 := by
  rw [point_binding2]
  unfold pointDenominatorProduct2
  exact mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) (pow_ne_zero 2 (h.nonzero 15 (by decide)))) (pow_ne_zero 2 (h.nonzero 16 (by decide)))
#print axioms point_binding2
#print axioms point_regular2
theorem point_binding3 (v N : K) :
    eval ![v,N,1] pointDenominator3=pointDenominatorProduct3 v N := by
  simp [pointDenominator3,pointDenominatorProduct3,TerminalFirstGuards811.factor_binding,eval] <;> ring
theorem point_regular3 (v N : K) (h : Regular v N 1) :
    eval ![v,N,1] pointDenominator3 ≠ 0 := by
  rw [point_binding3]
  unfold pointDenominatorProduct3
  exact mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) (pow_ne_zero 1 (h.nonzero 5 (by decide)))) (pow_ne_zero 1 (h.nonzero 6 (by decide)))
#print axioms point_binding3
#print axioms point_regular3
theorem point_binding4 (v N : K) :
    eval ![v,N,1] pointDenominator4=pointDenominatorProduct4 v N := by
  simp [pointDenominator4,pointDenominatorProduct4,TerminalFirstGuards811.factor_binding,eval] <;> ring
theorem point_regular4 (v N : K) (h : Regular v N 1) :
    eval ![v,N,1] pointDenominator4 ≠ 0 := by
  rw [point_binding4]
  unfold pointDenominatorProduct4
  exact mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) (pow_ne_zero 1 (h.nonzero 17 (by decide)))) (pow_ne_zero 1 (h.nonzero 18 (by decide)))
#print axioms point_binding4
#print axioms point_regular4
theorem point_binding5 (v N : K) :
    eval ![v,N,1] pointDenominator5=pointDenominatorProduct5 v N := by
  simp [pointDenominator5,pointDenominatorProduct5,TerminalFirstGuards811.factor_binding,eval] <;> ring
theorem point_regular5 (v N : K) (h : Regular v N 1) :
    eval ![v,N,1] pointDenominator5 ≠ 0 := by
  rw [point_binding5]
  unfold pointDenominatorProduct5
  exact mul_ne_zero (mul_ne_zero ((by norm_num : (1 : K) ≠ 0)) (pow_ne_zero 2 (h.nonzero 15 (by decide)))) (pow_ne_zero 2 (h.nonzero 16 (by decide)))
#print axioms point_binding5
#print axioms point_regular5
theorem point_binding6 (v N : K) :
    eval ![v,N,1] pointDenominator6=pointDenominatorProduct6 v N := by
  simp [pointDenominator6,pointDenominatorProduct6,TerminalFirstGuards811.factor_binding,eval] <;> ring
theorem point_regular6 (v N : K) (h : Regular v N 1) :
    eval ![v,N,1] pointDenominator6 ≠ 0 := by
  rw [point_binding6]
  unfold pointDenominatorProduct6
  exact mul_ne_zero (mul_ne_zero ((by norm_num : (1 : K) ≠ 0)) (pow_ne_zero 1 (h.nonzero 5 (by decide)))) (pow_ne_zero 1 (h.nonzero 6 (by decide)))
#print axioms point_binding6
#print axioms point_regular6
theorem point_binding7 (v N : K) :
    eval ![v,N,1] pointDenominator7=pointDenominatorProduct7 v N := by
  simp [pointDenominator7,pointDenominatorProduct7,TerminalFirstGuards811.factor_binding,eval] <;> ring
theorem point_regular7 (v N : K) (h : Regular v N 1) :
    eval ![v,N,1] pointDenominator7 ≠ 0 := by
  rw [point_binding7]
  unfold pointDenominatorProduct7
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) (pow_ne_zero 1 (h.nonzero 17 (by decide)))) (pow_ne_zero 1 (h.nonzero 18 (by decide)))) (pow_ne_zero 2 (h.nonzero 15 (by decide)))) (pow_ne_zero 1 (h.nonzero 12 (by decide)))) (pow_ne_zero 1 (h.nonzero 13 (by decide)))
#print axioms point_binding7
#print axioms point_regular7
theorem point_binding8 (v N : K) :
    eval ![v,N,1] pointDenominator8=pointDenominatorProduct8 v N := by
  simp [pointDenominator8,pointDenominatorProduct8,TerminalFirstGuards811.factor_binding,eval] <;> ring
theorem point_regular8 (v N : K) (h : Regular v N 1) :
    eval ![v,N,1] pointDenominator8 ≠ 0 := by
  rw [point_binding8]
  unfold pointDenominatorProduct8
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1 : K) ≠ 0)) (pow_ne_zero 1 (h.nonzero 17 (by decide)))) (pow_ne_zero 1 (h.nonzero 18 (by decide)))) (pow_ne_zero 2 (h.nonzero 16 (by decide)))) (pow_ne_zero 4 (h.nonzero 15 (by decide)))) (pow_ne_zero 1 (h.nonzero 12 (by decide)))) (pow_ne_zero 1 (h.nonzero 13 (by decide)))
#print axioms point_binding8
#print axioms point_regular8
theorem point_binding9 (v N : K) :
    eval ![v,N,1] pointDenominator9=pointDenominatorProduct9 v N := by
  simp [pointDenominator9,pointDenominatorProduct9,TerminalFirstGuards811.factor_binding,eval] <;> ring
theorem point_regular9 (v N : K) (h : Regular v N 1) :
    eval ![v,N,1] pointDenominator9 ≠ 0 := by
  rw [point_binding9]
  unfold pointDenominatorProduct9
  exact mul_ne_zero (mul_ne_zero ((by norm_num : (1 : K) ≠ 0)) (pow_ne_zero 1 (h.nonzero 12 (by decide)))) (pow_ne_zero 1 (h.nonzero 13 (by decide)))
#print axioms point_binding9
#print axioms point_regular9
end
end JonesRec.Holonomic.TerminalOriginalScalar811.Denominators
