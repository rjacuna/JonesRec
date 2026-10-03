import JonesRec.Holonomic.Born23CoefficientMoments811
import JonesRec.Holonomic.Born23LowerCancellation811
namespace JonesRec.Holonomic.Born23CoefficientSquare811
open Recon.PolynomialCircuit Born23CoefficientRecipes811 Born23FluxFactors811
open Born23CoefficientMoments811
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000000

namespace R0
def nx : Expr 3 := substitute sigmaX (originalNumerator 0 1 18)
def dx : Expr 3 := substitute sigmaX (originalDenominator 0 1 18)
def ln : Expr 3 := substitute sigmaOne (Born23LowerCancellation811.originalNumeratorCircuits 0)
def ld : Expr 3 := substitute sigmaOne (Born23LowerCancellation811.originalDenominatorCircuits 0)
def crossCircuit : Expr 3 := .add (.mul (.mul nx ld) (.pow pole 2))
    (.mul (.mul ln dx) (.pow (.var 0) 4))
theorem cross_zero (v N X : K) : eval ![v,N,X] crossCircuit=0 := by
  exact check_sound _ 55 4096 [4096] 0 (by decide) ![v,N,X]
theorem cross_binding (v N X : K) :
    eval ![v,N,X,1] (originalNumerator 0 1 18) *
      Born23LowerCancellation811.literalDenominator v N 0 * (v^2*X-1)^2 =
    (-Born23LowerCancellation811.literalNumerator v N 0) *
      eval ![v,N,X,1] (originalDenominator 0 1 18) * v^4 := by
  apply sub_eq_zero.mp
  have hc := cross_zero v N X
  simpa only [crossCircuit,eval,nx,dx,ln,ld,pole,eval_at_x,eval_at_one,
    Born23LowerCancellation811.literalNumerator,Born23LowerCancellation811.literalDenominator,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,
    Int.cast_neg,Int.cast_one,neg_mul,sub_eq_add_neg,neg_neg] using hc
theorem fraction_binding (v N X : K) (h : Regular v N X) (h1 : Regular v N 1) :
    originalTerm v N X 0 1 18 * (v^2*X-1)^2 =
      -Born23LowerCancellation811.squareCoefficient v N 0 * v^4 := by
  have hd := Born23ScalarGuards811.N63.original_denominators_ne v N X h 18
  change eval ![v,N,X,1] (originalDenominator 0 1 18) ≠ 0 at hd
  have hld := Born23LowerCancellation811.literal_denominators_ne v N h1 0
  have hc := weighted_fraction hd hld (cross_binding v N X)
  simpa only [originalTerm,neg_div,Born23LowerCancellation811.literal_square_coefficient v N h1] using hc
#print axioms cross_binding
#print axioms fraction_binding
end R0

namespace R1
def nx : Expr 3 := substitute sigmaX (originalNumerator 1 1 18)
def dx : Expr 3 := substitute sigmaX (originalDenominator 1 1 18)
def ln : Expr 3 := substitute sigmaOne (Born23LowerCancellation811.originalNumeratorCircuits 1)
def ld : Expr 3 := substitute sigmaOne (Born23LowerCancellation811.originalDenominatorCircuits 1)
def crossCircuit : Expr 3 := .add (.mul (.mul nx ld) (.pow pole 2))
    (.mul (.mul ln dx) (.pow (.var 0) 4))
theorem cross_zero (v N X : K) : eval ![v,N,X] crossCircuit=0 := by
  exact check_sound _ 77 32768 [32768] 0 (by decide) ![v,N,X]
theorem cross_binding (v N X : K) :
    eval ![v,N,X,1] (originalNumerator 1 1 18) *
      Born23LowerCancellation811.literalDenominator v N 1 * (v^2*X-1)^2 =
    (-Born23LowerCancellation811.literalNumerator v N 1) *
      eval ![v,N,X,1] (originalDenominator 1 1 18) * v^4 := by
  apply sub_eq_zero.mp
  have hc := cross_zero v N X
  simpa only [crossCircuit,eval,nx,dx,ln,ld,pole,eval_at_x,eval_at_one,
    Born23LowerCancellation811.literalNumerator,Born23LowerCancellation811.literalDenominator,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,
    Int.cast_neg,Int.cast_one,neg_mul,sub_eq_add_neg,neg_neg] using hc
theorem fraction_binding (v N X : K) (h : Regular v N X) (h1 : Regular v N 1) :
    originalTerm v N X 1 1 18 * (v^2*X-1)^2 =
      -Born23LowerCancellation811.squareCoefficient v N 1 * v^4 := by
  have hd := Born23ScalarGuards811.N87.original_denominators_ne v N X h 18
  change eval ![v,N,X,1] (originalDenominator 1 1 18) ≠ 0 at hd
  have hld := Born23LowerCancellation811.literal_denominators_ne v N h1 1
  have hc := weighted_fraction hd hld (cross_binding v N X)
  simpa only [originalTerm,neg_div,Born23LowerCancellation811.literal_square_coefficient v N h1] using hc
#print axioms cross_binding
#print axioms fraction_binding
end R1

namespace R2
def nx : Expr 3 := substitute sigmaX (originalNumerator 2 1 18)
def dx : Expr 3 := substitute sigmaX (originalDenominator 2 1 18)
def ln : Expr 3 := substitute sigmaOne (Born23LowerCancellation811.originalNumeratorCircuits 2)
def ld : Expr 3 := substitute sigmaOne (Born23LowerCancellation811.originalDenominatorCircuits 2)
def crossCircuit : Expr 3 := .add (.mul (.mul nx ld) (.pow pole 2))
    (.mul (.mul ln dx) (.pow (.var 0) 4))
theorem cross_zero (v N X : K) : eval ![v,N,X] crossCircuit=0 := by
  exact check_sound _ 93 262144 [262144] 0 (by decide) ![v,N,X]
theorem cross_binding (v N X : K) :
    eval ![v,N,X,1] (originalNumerator 2 1 18) *
      Born23LowerCancellation811.literalDenominator v N 2 * (v^2*X-1)^2 =
    (-Born23LowerCancellation811.literalNumerator v N 2) *
      eval ![v,N,X,1] (originalDenominator 2 1 18) * v^4 := by
  apply sub_eq_zero.mp
  have hc := cross_zero v N X
  simpa only [crossCircuit,eval,nx,dx,ln,ld,pole,eval_at_x,eval_at_one,
    Born23LowerCancellation811.literalNumerator,Born23LowerCancellation811.literalDenominator,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,
    Int.cast_neg,Int.cast_one,neg_mul,sub_eq_add_neg,neg_neg] using hc
theorem fraction_binding (v N X : K) (h : Regular v N X) (h1 : Regular v N 1) :
    originalTerm v N X 2 1 18 * (v^2*X-1)^2 =
      -Born23LowerCancellation811.squareCoefficient v N 2 * v^4 := by
  have hd := Born23ScalarGuards811.N99.original_denominators_ne v N X h 18
  change eval ![v,N,X,1] (originalDenominator 2 1 18) ≠ 0 at hd
  have hld := Born23LowerCancellation811.literal_denominators_ne v N h1 2
  have hc := weighted_fraction hd hld (cross_binding v N X)
  simpa only [originalTerm,neg_div,Born23LowerCancellation811.literal_square_coefficient v N h1] using hc
#print axioms cross_binding
#print axioms fraction_binding
end R2

end
end JonesRec.Holonomic.Born23CoefficientSquare811
