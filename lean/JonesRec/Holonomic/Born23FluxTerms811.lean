import JonesRec.Holonomic.Born23CoefficientMoments811
namespace JonesRec.Holonomic.Born23FluxTerms811
open Recon.PolynomialCircuit Born23CoefficientRecipes811 Born23FluxFactors811
open Born23CoefficientMoments811
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000000
def S : Expr 3 := (.add (.pow (.var 0) 2) (.mul (.int (-1)) (.int (1))))
def T : Expr 3 := (.add (.mul (.pow (.var 0) 4) (.pow (.var 1) 2)) (.mul (.int (-1)) (.int (1))))
def C : Expr 3 := (.add (.mul (.pow (.var 0) 6) (.pow (.var 1) 4)) (.mul (.int (-1)) (.int (1))))
def J : Expr 3 := (.add (.mul (.pow (.var 0) 6) (.pow (.var 1) 2)) (.mul (.int (-1)) (.int (1))))
def R : Expr 3 := (.add (.mul (.pow (.var 0) 2) (.var 2)) (.mul (.int (-1)) (.int (1))))
def Y : Expr 3 := (.add (.var 2) (.mul (.int (-1)) (.mul (.pow (.var 0) 2) (.pow (.var 1) 2))))
def H : Expr 3 := (.add (.mul (.pow (.var 0) 4) (.mul (.pow (.var 1) 2) (.var 2))) (.mul (.int (-1)) (.int (1))))
def A : Expr 3 := (.add (.mul (.pow (.var 0) 10) (.pow (.var 1) 4)) (.mul (.int (-1)) (.int (1))))
def Z : Expr 3 := (.add (.var 2) (.mul (.int (-1)) (.pow (.var 1) 2)))
def V : Expr 3 := (.add (.mul (.pow (.var 0) 2) (.pow (.var 1) 2)) (.mul (.int (-1)) (.int (1))))
def Ps : Expr 3 := (.add (.add (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 0))) (.mul (.mul (.int (1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1)))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 0))) (.mul (.mul (.int (-1)) (.pow (.var 0) 0)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 0))))) (.mul (.mul (.int (-1)) (.pow (.var 0) 0)) (.mul (.pow (.var 1) 0) (.pow (.var 2) 1))))
def Qs : Expr 3 := (.add (.add (.add (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 16)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 0))) (.mul (.mul (.int (1)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 0)))) (.add (.mul (.mul (.int (1)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 0))))) (.add (.add (.mul (.mul (.int (3)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 0))) (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1)))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 0))) (.mul (.mul (.int (-2)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1)))))) (.add (.add (.mul (.mul (.int (1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1))) (.mul (.mul (.int (-2)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 0)))) (.add (.mul (.mul (.int (1)) (.pow (.var 0) 0)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 0))) (.mul (.mul (.int (1)) (.pow (.var 0) 0)) (.mul (.pow (.var 1) 0) (.pow (.var 2) 1))))))

namespace R0C0T2
def numerator : Expr 3 := (.mul (.int (-1)) (.mul (.var 2) A))
def denominator : Expr 3 := (.mul (.mul (.pow (.var 0) 6) T) (.mul C (.pow (.var 1) 2)))
def nx : Expr 3 := substitute sigmaX (originalNumerator 0 0 2)
def dx : Expr 3 := substitute sigmaX (originalDenominator 0 0 2)
def crossCircuit : Expr 3 := .add (.mul nx denominator) (.mul (.int (-1)) (.mul numerator dx))
theorem cross_binding (v N X : K) :
    eval ![v,N,X,1] (originalNumerator 0 0 2) * eval ![v,N,X] denominator =
    eval ![v,N,X] numerator * eval ![v,N,X,1] (originalDenominator 0 0 2) := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 31 64 [64] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,nx,dx,eval_at_x,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : Regular v N X) : eval ![v,N,X] denominator ≠ 0 := by
  simp only [denominator,S,T,C,J,R,eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.head_cons,Matrix.tail_cons,Int.cast_neg,Int.cast_one,mul_one,← sub_eq_add_neg]
  apply_rules [h.v_ne,h.N_ne,h.quantum,h.color2,h.odd,h.color3,h.self,mul_ne_zero,pow_ne_zero]
theorem fraction_binding (v N X : K) (h : Regular v N X) :
    originalTerm v N X 0 0 2 = eval ![v,N,X] numerator / eval ![v,N,X] denominator := by
  have hd := Born23ScalarGuards811.N61.original_denominators_ne v N X h 2
  change eval ![v,N,X,1] (originalDenominator 0 0 2) ≠ 0 at hd
  exact (div_eq_div_iff hd (denominator_ne v N X h)).2 (cross_binding v N X)
#print axioms cross_binding
#print axioms denominator_ne
#print axioms fraction_binding
end R0C0T2

namespace R0C1T2
def numerator : Expr 3 := (.mul (.mul (.int (-1)) A) (.mul Y V))
def denominator : Expr 3 := (.mul (.mul (.pow (.var 0) 8) R) (.mul T (.mul (.pow C 2) (.pow (.var 1) 4))))
def nx : Expr 3 := substitute sigmaX (originalNumerator 0 1 2)
def dx : Expr 3 := substitute sigmaX (originalDenominator 0 1 2)
def crossCircuit : Expr 3 := .add (.mul nx denominator) (.mul (.int (-1)) (.mul numerator dx))
theorem cross_binding (v N X : K) :
    eval ![v,N,X,1] (originalNumerator 0 1 2) * eval ![v,N,X] denominator =
    eval ![v,N,X] numerator * eval ![v,N,X,1] (originalDenominator 0 1 2) := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 45 1024 [1024] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,nx,dx,eval_at_x,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : Regular v N X) : eval ![v,N,X] denominator ≠ 0 := by
  simp only [denominator,S,T,C,J,R,eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.head_cons,Matrix.tail_cons,Int.cast_neg,Int.cast_one,mul_one,← sub_eq_add_neg]
  apply_rules [h.v_ne,h.N_ne,h.quantum,h.color2,h.odd,h.color3,h.self,mul_ne_zero,pow_ne_zero]
theorem fraction_binding (v N X : K) (h : Regular v N X) :
    originalTerm v N X 0 1 2 = eval ![v,N,X] numerator / eval ![v,N,X] denominator := by
  have hd := Born23ScalarGuards811.N63.original_denominators_ne v N X h 2
  change eval ![v,N,X,1] (originalDenominator 0 1 2) ≠ 0 at hd
  exact (div_eq_div_iff hd (denominator_ne v N X h)).2 (cross_binding v N X)
#print axioms cross_binding
#print axioms denominator_ne
#print axioms fraction_binding
end R0C1T2

namespace R0C1T4
def numerator : Expr 3 := (.mul (.mul (.int (-1)) Z) (.mul A (.mul Y H)))
def denominator : Expr 3 := (.mul (.mul (.pow (.var 1) 6) (.pow (.var 0) 8)) (.mul (.pow R 2) (.mul C S)))
def nx : Expr 3 := substitute sigmaX (originalNumerator 0 1 4)
def dx : Expr 3 := substitute sigmaX (originalDenominator 0 1 4)
def crossCircuit : Expr 3 := .add (.mul nx denominator) (.mul (.int (-1)) (.mul numerator dx))
theorem cross_binding (v N X : K) :
    eval ![v,N,X,1] (originalNumerator 0 1 4) * eval ![v,N,X] denominator =
    eval ![v,N,X] numerator * eval ![v,N,X,1] (originalDenominator 0 1 4) := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 41 2048 [2048] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,nx,dx,eval_at_x,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : Regular v N X) : eval ![v,N,X] denominator ≠ 0 := by
  simp only [denominator,S,T,C,J,R,eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.head_cons,Matrix.tail_cons,Int.cast_neg,Int.cast_one,mul_one,← sub_eq_add_neg]
  apply_rules [h.v_ne,h.N_ne,h.quantum,h.color2,h.odd,h.color3,h.self,mul_ne_zero,pow_ne_zero]
theorem fraction_binding (v N X : K) (h : Regular v N X) :
    originalTerm v N X 0 1 4 = eval ![v,N,X] numerator / eval ![v,N,X] denominator := by
  have hd := Born23ScalarGuards811.N63.original_denominators_ne v N X h 4
  change eval ![v,N,X,1] (originalDenominator 0 1 4) ≠ 0 at hd
  exact (div_eq_div_iff hd (denominator_ne v N X h)).2 (cross_binding v N X)
#print axioms cross_binding
#print axioms denominator_ne
#print axioms fraction_binding
end R0C1T4

namespace R1C1T4
def numerator : Expr 3 := (.mul (.mul (.int (-1)) Z) (.mul (.pow A 2) (.mul Ps H)))
def denominator : Expr 3 := (.mul (.mul (.pow (.var 1) 4) (.pow (.var 0) 4)) (.mul (.pow R 2) (.mul (.pow C 2) (.pow S 2))))
def nx : Expr 3 := substitute sigmaX (originalNumerator 1 1 4)
def dx : Expr 3 := substitute sigmaX (originalDenominator 1 1 4)
def crossCircuit : Expr 3 := .add (.mul nx denominator) (.mul (.int (-1)) (.mul numerator dx))
theorem cross_binding (v N X : K) :
    eval ![v,N,X,1] (originalNumerator 1 1 4) * eval ![v,N,X] denominator =
    eval ![v,N,X] numerator * eval ![v,N,X,1] (originalDenominator 1 1 4) := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 63 32768 [32768] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,nx,dx,eval_at_x,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : Regular v N X) : eval ![v,N,X] denominator ≠ 0 := by
  simp only [denominator,S,T,C,J,R,eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.head_cons,Matrix.tail_cons,Int.cast_neg,Int.cast_one,mul_one,← sub_eq_add_neg]
  apply_rules [h.v_ne,h.N_ne,h.quantum,h.color2,h.odd,h.color3,h.self,mul_ne_zero,pow_ne_zero]
theorem fraction_binding (v N X : K) (h : Regular v N X) :
    originalTerm v N X 1 1 4 = eval ![v,N,X] numerator / eval ![v,N,X] denominator := by
  have hd := Born23ScalarGuards811.N87.original_denominators_ne v N X h 4
  change eval ![v,N,X,1] (originalDenominator 1 1 4) ≠ 0 at hd
  exact (div_eq_div_iff hd (denominator_ne v N X h)).2 (cross_binding v N X)
#print axioms cross_binding
#print axioms denominator_ne
#print axioms fraction_binding
end R1C1T4

namespace R2C1T4
def numerator : Expr 3 := (.mul (.mul (.int (-1)) Z) (.mul (.pow A 2) (.mul Qs H)))
def denominator : Expr 3 := (.mul (.mul (.pow (.var 1) 4) (.mul (.pow (.var 0) 2) (.pow R 2))) (.mul (.pow J 2) (.mul (.pow C 2) (.pow S 2))))
def nx : Expr 3 := substitute sigmaX (originalNumerator 2 1 4)
def dx : Expr 3 := substitute sigmaX (originalDenominator 2 1 4)
def crossCircuit : Expr 3 := .add (.mul nx denominator) (.mul (.int (-1)) (.mul numerator dx))
theorem cross_binding (v N X : K) :
    eval ![v,N,X,1] (originalNumerator 2 1 4) * eval ![v,N,X] denominator =
    eval ![v,N,X] numerator * eval ![v,N,X,1] (originalDenominator 2 1 4) := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 79 262144 [262144] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,nx,dx,eval_at_x,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : Regular v N X) : eval ![v,N,X] denominator ≠ 0 := by
  simp only [denominator,S,T,C,J,R,eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.head_cons,Matrix.tail_cons,Int.cast_neg,Int.cast_one,mul_one,← sub_eq_add_neg]
  apply_rules [h.v_ne,h.N_ne,h.quantum,h.color2,h.odd,h.color3,h.self,mul_ne_zero,pow_ne_zero]
theorem fraction_binding (v N X : K) (h : Regular v N X) :
    originalTerm v N X 2 1 4 = eval ![v,N,X] numerator / eval ![v,N,X] denominator := by
  have hd := Born23ScalarGuards811.N99.original_denominators_ne v N X h 4
  change eval ![v,N,X,1] (originalDenominator 2 1 4) ≠ 0 at hd
  exact (div_eq_div_iff hd (denominator_ne v N X h)).2 (cross_binding v N X)
#print axioms cross_binding
#print axioms denominator_ne
#print axioms fraction_binding
end R2C1T4
end
end JonesRec.Holonomic.Born23FluxTerms811
