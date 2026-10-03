import JonesRec.Holonomic.Born23CoefficientRecipes811
import JonesRec.Holonomic.Born23ScalarGuards811

namespace JonesRec.Holonomic.Born23CoefficientMoments811
open Recon.PolynomialCircuit Born23CoefficientRecipes811 Born23FluxFactors811
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000000
def sigmaX : Fin 4 → Expr 3 := ![.var 0,.var 1,.var 2,.int 1]
def sigmaOne : Fin 4 → Expr 3 := ![.var 0,.var 1,.int 1,.int 1]
theorem eval_at_x (v N X : K) (e : Expr 4) :
    eval ![v,N,X] (substitute sigmaX e)=eval ![v,N,X,1] e := by
  rw [eval_substitute]
  congr 1
  funext i
  fin_cases i <;> simp [sigmaX,eval]
theorem eval_at_one (v N X : K) (e : Expr 4) :
    eval ![v,N,X] (substitute sigmaOne e)=eval ![v,N,1,1] e := by
  rw [eval_substitute]
  congr 1
  funext i
  fin_cases i <;> simp [sigmaOne,eval]
theorem weighted_fraction {a b c d t u : K} (hb : b ≠ 0) (hd : d ≠ 0)
    (he : a*d*t=c*b*u) : (a/b)*t=(c/d)*u := by
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div]
  apply (div_eq_div_iff hb hd).2
  linear_combination he
def pole : Expr 3 := .add (.mul (.pow (.var 0) 2) (.var 2)) (.int (-1))
def poleOne : Expr 3 := .add (.pow (.var 0) 2) (.int (-1))

namespace R0C0T8
def nx : Expr 3 := substitute sigmaX (originalNumerator 0 0 8)
def dx : Expr 3 := substitute sigmaX (originalDenominator 0 0 8)
def n1 : Expr 3 := substitute sigmaOne (originalNumerator 0 0 8)
def d1 : Expr 3 := substitute sigmaOne (originalDenominator 0 0 8)
def crossCircuit : Expr 3 := .add (.mul nx d1) (.mul (.int (-1)) (.mul n1 dx))
theorem cross_zero (v N X : K) : eval ![v,N,X] crossCircuit=0 := by
  exact check_sound _ 33 128 [128] 0 (by decide) ![v,N,X]
theorem cross_binding (v N X : K) :
    eval ![v,N,X,1] (originalNumerator 0 0 8) *
      eval ![v,N,1,1] (originalDenominator 0 0 8) =
    eval ![v,N,1,1] (originalNumerator 0 0 8) *
      eval ![v,N,X,1] (originalDenominator 0 0 8) := by
  apply sub_eq_zero.mp
  have hc := cross_zero v N X
  simpa only [crossCircuit,eval,nx,dx,n1,d1,pole,poleOne,eval_at_x,eval_at_one,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,
    Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
#print axioms cross_binding
theorem fraction_binding (v N X : K) (h : Regular v N X)
    (h1 : Regular v N 1) :
    originalTerm v N X 0 0 8=originalTerm v N 1 0 0 8 := by
  have hd := Born23ScalarGuards811.N61.original_denominators_ne v N X h 8
  have hd1 := Born23ScalarGuards811.N61.original_denominators_ne v N 1 h1 8
  change eval ![v,N,X,1] (originalDenominator 0 0 8) ≠ 0 at hd
  change eval ![v,N,1,1] (originalDenominator 0 0 8) ≠ 0 at hd1
  unfold originalTerm
  exact (div_eq_div_iff hd hd1).2 (cross_binding v N X)
#print axioms fraction_binding
end R0C0T8

namespace R0C1T14
def nx : Expr 3 := substitute sigmaX (originalNumerator 0 1 14)
def dx : Expr 3 := substitute sigmaX (originalDenominator 0 1 14)
def n1 : Expr 3 := substitute sigmaOne (originalNumerator 0 1 14)
def d1 : Expr 3 := substitute sigmaOne (originalDenominator 0 1 14)
def crossCircuit : Expr 3 := .add (.mul nx d1) (.mul (.int (-1)) (.mul n1 dx))
theorem cross_zero (v N X : K) : eval ![v,N,X] crossCircuit=0 := by
  exact check_sound _ 63 4096 [4096] 0 (by decide) ![v,N,X]
theorem cross_binding (v N X : K) :
    eval ![v,N,X,1] (originalNumerator 0 1 14) *
      eval ![v,N,1,1] (originalDenominator 0 1 14) =
    eval ![v,N,1,1] (originalNumerator 0 1 14) *
      eval ![v,N,X,1] (originalDenominator 0 1 14) := by
  apply sub_eq_zero.mp
  have hc := cross_zero v N X
  simpa only [crossCircuit,eval,nx,dx,n1,d1,pole,poleOne,eval_at_x,eval_at_one,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,
    Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
#print axioms cross_binding
theorem fraction_binding (v N X : K) (h : Regular v N X)
    (h1 : Regular v N 1) :
    originalTerm v N X 0 1 14=originalTerm v N 1 0 1 14 := by
  have hd := Born23ScalarGuards811.N63.original_denominators_ne v N X h 14
  have hd1 := Born23ScalarGuards811.N63.original_denominators_ne v N 1 h1 14
  change eval ![v,N,X,1] (originalDenominator 0 1 14) ≠ 0 at hd
  change eval ![v,N,1,1] (originalDenominator 0 1 14) ≠ 0 at hd1
  unfold originalTerm
  exact (div_eq_div_iff hd hd1).2 (cross_binding v N X)
#print axioms fraction_binding
end R0C1T14

namespace R1C1T14
def nx : Expr 3 := substitute sigmaX (originalNumerator 1 1 14)
def dx : Expr 3 := substitute sigmaX (originalDenominator 1 1 14)
def n1 : Expr 3 := substitute sigmaOne (originalNumerator 1 1 14)
def d1 : Expr 3 := substitute sigmaOne (originalDenominator 1 1 14)
def crossCircuit : Expr 3 := .add (.mul nx d1) (.mul (.int (-1)) (.mul n1 dx))
theorem cross_zero (v N X : K) : eval ![v,N,X] crossCircuit=0 := by
  exact check_sound _ 67 8192 [8192] 0 (by decide) ![v,N,X]
theorem cross_binding (v N X : K) :
    eval ![v,N,X,1] (originalNumerator 1 1 14) *
      eval ![v,N,1,1] (originalDenominator 1 1 14) =
    eval ![v,N,1,1] (originalNumerator 1 1 14) *
      eval ![v,N,X,1] (originalDenominator 1 1 14) := by
  apply sub_eq_zero.mp
  have hc := cross_zero v N X
  simpa only [crossCircuit,eval,nx,dx,n1,d1,pole,poleOne,eval_at_x,eval_at_one,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,
    Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
#print axioms cross_binding
theorem fraction_binding (v N X : K) (h : Regular v N X)
    (h1 : Regular v N 1) :
    originalTerm v N X 1 1 14=originalTerm v N 1 1 1 14 := by
  have hd := Born23ScalarGuards811.N87.original_denominators_ne v N X h 14
  have hd1 := Born23ScalarGuards811.N87.original_denominators_ne v N 1 h1 14
  change eval ![v,N,X,1] (originalDenominator 1 1 14) ≠ 0 at hd
  change eval ![v,N,1,1] (originalDenominator 1 1 14) ≠ 0 at hd1
  unfold originalTerm
  exact (div_eq_div_iff hd hd1).2 (cross_binding v N X)
#print axioms fraction_binding
end R1C1T14

namespace R2C1T14
def nx : Expr 3 := substitute sigmaX (originalNumerator 2 1 14)
def dx : Expr 3 := substitute sigmaX (originalDenominator 2 1 14)
def n1 : Expr 3 := substitute sigmaOne (originalNumerator 2 1 14)
def d1 : Expr 3 := substitute sigmaOne (originalDenominator 2 1 14)
def crossCircuit : Expr 3 := .add (.mul nx d1) (.mul (.int (-1)) (.mul n1 dx))
theorem cross_zero (v N X : K) : eval ![v,N,X] crossCircuit=0 := by
  exact check_sound _ 83 65536 [65536] 0 (by decide) ![v,N,X]
theorem cross_binding (v N X : K) :
    eval ![v,N,X,1] (originalNumerator 2 1 14) *
      eval ![v,N,1,1] (originalDenominator 2 1 14) =
    eval ![v,N,1,1] (originalNumerator 2 1 14) *
      eval ![v,N,X,1] (originalDenominator 2 1 14) := by
  apply sub_eq_zero.mp
  have hc := cross_zero v N X
  simpa only [crossCircuit,eval,nx,dx,n1,d1,pole,poleOne,eval_at_x,eval_at_one,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,
    Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
#print axioms cross_binding
theorem fraction_binding (v N X : K) (h : Regular v N X)
    (h1 : Regular v N 1) :
    originalTerm v N X 2 1 14=originalTerm v N 1 2 1 14 := by
  have hd := Born23ScalarGuards811.N99.original_denominators_ne v N X h 14
  have hd1 := Born23ScalarGuards811.N99.original_denominators_ne v N 1 h1 14
  change eval ![v,N,X,1] (originalDenominator 2 1 14) ≠ 0 at hd
  change eval ![v,N,1,1] (originalDenominator 2 1 14) ≠ 0 at hd1
  unfold originalTerm
  exact (div_eq_div_iff hd hd1).2 (cross_binding v N X)
#print axioms fraction_binding
end R2C1T14

namespace R0C1T17
def nx : Expr 3 := substitute sigmaX (originalNumerator 0 1 17)
def dx : Expr 3 := substitute sigmaX (originalDenominator 0 1 17)
def n1 : Expr 3 := substitute sigmaOne (originalNumerator 0 1 17)
def d1 : Expr 3 := substitute sigmaOne (originalDenominator 0 1 17)
def crossCircuit : Expr 3 := .add (.mul (.mul nx d1) pole) (.mul (.int (-1)) (.mul (.mul n1 dx) poleOne))
theorem cross_zero (v N X : K) : eval ![v,N,X] crossCircuit=0 := by
  exact check_sound _ 63 16384 [16384] 0 (by decide) ![v,N,X]
theorem cross_binding (v N X : K) :
    eval ![v,N,X,1] (originalNumerator 0 1 17) *
      eval ![v,N,1,1] (originalDenominator 0 1 17) * (v^2*X-1) =
    eval ![v,N,1,1] (originalNumerator 0 1 17) *
      eval ![v,N,X,1] (originalDenominator 0 1 17) * (v^2-1) := by
  apply sub_eq_zero.mp
  have hc := cross_zero v N X
  simpa only [crossCircuit,eval,nx,dx,n1,d1,pole,poleOne,eval_at_x,eval_at_one,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,
    Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
#print axioms cross_binding
theorem fraction_binding (v N X : K) (h : Regular v N X)
    (h1 : Regular v N 1) :
    originalTerm v N X 0 1 17 * (v^2*X-1)=originalTerm v N 1 0 1 17 * (v^2-1) := by
  have hd := Born23ScalarGuards811.N63.original_denominators_ne v N X h 17
  have hd1 := Born23ScalarGuards811.N63.original_denominators_ne v N 1 h1 17
  change eval ![v,N,X,1] (originalDenominator 0 1 17) ≠ 0 at hd
  change eval ![v,N,1,1] (originalDenominator 0 1 17) ≠ 0 at hd1
  unfold originalTerm
  exact weighted_fraction hd hd1 (cross_binding v N X)
#print axioms fraction_binding
end R0C1T17

namespace R1C1T17
def nx : Expr 3 := substitute sigmaX (originalNumerator 1 1 17)
def dx : Expr 3 := substitute sigmaX (originalDenominator 1 1 17)
def n1 : Expr 3 := substitute sigmaOne (originalNumerator 1 1 17)
def d1 : Expr 3 := substitute sigmaOne (originalDenominator 1 1 17)
def crossCircuit : Expr 3 := .add (.mul (.mul nx d1) pole) (.mul (.int (-1)) (.mul (.mul n1 dx) poleOne))
theorem cross_zero (v N X : K) : eval ![v,N,X] crossCircuit=0 := by
  exact check_sound _ 73 65536 [65536] 0 (by decide) ![v,N,X]
theorem cross_binding (v N X : K) :
    eval ![v,N,X,1] (originalNumerator 1 1 17) *
      eval ![v,N,1,1] (originalDenominator 1 1 17) * (v^2*X-1) =
    eval ![v,N,1,1] (originalNumerator 1 1 17) *
      eval ![v,N,X,1] (originalDenominator 1 1 17) * (v^2-1) := by
  apply sub_eq_zero.mp
  have hc := cross_zero v N X
  simpa only [crossCircuit,eval,nx,dx,n1,d1,pole,poleOne,eval_at_x,eval_at_one,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,
    Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
#print axioms cross_binding
theorem fraction_binding (v N X : K) (h : Regular v N X)
    (h1 : Regular v N 1) :
    originalTerm v N X 1 1 17 * (v^2*X-1)=originalTerm v N 1 1 1 17 * (v^2-1) := by
  have hd := Born23ScalarGuards811.N87.original_denominators_ne v N X h 17
  have hd1 := Born23ScalarGuards811.N87.original_denominators_ne v N 1 h1 17
  change eval ![v,N,X,1] (originalDenominator 1 1 17) ≠ 0 at hd
  change eval ![v,N,1,1] (originalDenominator 1 1 17) ≠ 0 at hd1
  unfold originalTerm
  exact weighted_fraction hd hd1 (cross_binding v N X)
#print axioms fraction_binding
end R1C1T17

namespace R2C1T17
def nx : Expr 3 := substitute sigmaX (originalNumerator 2 1 17)
def dx : Expr 3 := substitute sigmaX (originalDenominator 2 1 17)
def n1 : Expr 3 := substitute sigmaOne (originalNumerator 2 1 17)
def d1 : Expr 3 := substitute sigmaOne (originalDenominator 2 1 17)
def crossCircuit : Expr 3 := .add (.mul (.mul nx d1) pole) (.mul (.int (-1)) (.mul (.mul n1 dx) poleOne))
theorem cross_zero (v N X : K) : eval ![v,N,X] crossCircuit=0 := by
  exact check_sound _ 89 524288 [524288] 0 (by decide) ![v,N,X]
theorem cross_binding (v N X : K) :
    eval ![v,N,X,1] (originalNumerator 2 1 17) *
      eval ![v,N,1,1] (originalDenominator 2 1 17) * (v^2*X-1) =
    eval ![v,N,1,1] (originalNumerator 2 1 17) *
      eval ![v,N,X,1] (originalDenominator 2 1 17) * (v^2-1) := by
  apply sub_eq_zero.mp
  have hc := cross_zero v N X
  simpa only [crossCircuit,eval,nx,dx,n1,d1,pole,poleOne,eval_at_x,eval_at_one,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,
    Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
#print axioms cross_binding
theorem fraction_binding (v N X : K) (h : Regular v N X)
    (h1 : Regular v N 1) :
    originalTerm v N X 2 1 17 * (v^2*X-1)=originalTerm v N 1 2 1 17 * (v^2-1) := by
  have hd := Born23ScalarGuards811.N99.original_denominators_ne v N X h 17
  have hd1 := Born23ScalarGuards811.N99.original_denominators_ne v N 1 h1 17
  change eval ![v,N,X,1] (originalDenominator 2 1 17) ≠ 0 at hd
  change eval ![v,N,1,1] (originalDenominator 2 1 17) ≠ 0 at hd1
  unfold originalTerm
  exact weighted_fraction hd hd1 (cross_binding v N X)
#print axioms fraction_binding
end R2C1T17

end
end JonesRec.Holonomic.Born23CoefficientMoments811
