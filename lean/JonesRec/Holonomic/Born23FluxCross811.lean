import JonesRec.Holonomic.Born23FluxTerms811
namespace JonesRec.Holonomic.Born23FluxCross811
open Recon.PolynomialCircuit Born23FluxFactors811 Born23FluxTerms811 Born23CoefficientRecipes811
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000000
namespace R0C0T2
def numerator : Expr 3 := (.mul (.mul (.mul (.int (-1)) (.pow (.var 2) 2)) (.mul (.pow S 4) A)) (.mul (.mul (.mul (.int (-1)) (.mul Y H)) (.int (-1))) (.mul (.var 0) R)))
def denominator : Expr 3 := (.mul (.mul (.mul (.pow (.var 0) 6) (.mul R T)) (.mul Y (.mul C H))) (.mul (.mul (.mul (.pow (.var 1) 2) (.var 2)) (.mul (.var 0) (.pow S 2))) (.pow S 2)))
def crossCircuit : Expr 3 := .add (.mul Born23FluxTerms811.R0C0T2.numerator denominator)
    (.mul (.int (-1)) (.mul numerator Born23FluxTerms811.R0C0T2.denominator))
theorem cross_binding (v N X : K) :
    eval ![v,N,X] Born23FluxTerms811.R0C0T2.numerator * eval ![v,N,X] denominator =
    eval ![v,N,X] numerator * eval ![v,N,X] Born23FluxTerms811.R0C0T2.denominator := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 44 4096 [4096] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : Regular v N X)
    (hlower : v^2*N^2-X ≠ 0) : eval ![v,N,X] denominator ≠ 0 := by
  have hy : X-v^2*N^2 ≠ 0 := by
    intro he
    apply hlower
    linear_combination -he
  have hm : v^4*(N^2*X)-1 ≠ 0 := by
    convert h.mixed using 1 <;> ring
  simp only [denominator,S,T,C,J,R,Y,H,eval,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,
    Int.cast_neg,Int.cast_one,mul_one,neg_one_mul,← sub_eq_add_neg]
  apply_rules [h.v_ne,h.N_ne,h.X_ne,h.quantum,h.color2,h.odd,h.color3,h.self,hy,hm,mul_ne_zero,pow_ne_zero]
theorem fraction_binding (v N X : K) (h : Regular v N X)
    (hlower : v^2*N^2-X ≠ 0) :
    originalTerm v N X 0 0 2=eval ![v,N,X] numerator / eval ![v,N,X] denominator := by
  rw [Born23FluxTerms811.R0C0T2.fraction_binding v N X h]
  exact (div_eq_div_iff (Born23FluxTerms811.R0C0T2.denominator_ne v N X h)
    (denominator_ne v N X h hlower)).2 (cross_binding v N X)
#print axioms cross_binding
#print axioms denominator_ne
#print axioms fraction_binding
end R0C0T2
namespace R0C1T2
def numerator : Expr 3 := (.mul (.mul (.mul (.int (-1)) (.pow (.var 2) 2)) (.mul (.pow S 4) A)) (.mul (.mul (.mul (.int (-1)) (.mul Y H)) (.int (-1))) (.mul Y V)))
def denominator : Expr 3 := (.mul (.mul (.mul (.pow (.var 0) 6) (.mul R T)) (.mul Y (.mul C H))) (.mul (.mul (.mul (.mul (.pow (.var 1) 2) (.var 2)) (.mul (.var 0) (.pow S 2))) (.mul (.var 0) (.pow (.var 1) 2))) (.mul (.var 2) (.mul C (.pow S 2)))))
def crossCircuit : Expr 3 := .add (.mul Born23FluxTerms811.R0C1T2.numerator denominator)
    (.mul (.int (-1)) (.mul numerator Born23FluxTerms811.R0C1T2.denominator))
theorem cross_binding (v N X : K) :
    eval ![v,N,X] Born23FluxTerms811.R0C1T2.numerator * eval ![v,N,X] denominator =
    eval ![v,N,X] numerator * eval ![v,N,X] Born23FluxTerms811.R0C1T2.denominator := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 55 32768 [32768] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : Regular v N X)
    (hlower : v^2*N^2-X ≠ 0) : eval ![v,N,X] denominator ≠ 0 := by
  have hy : X-v^2*N^2 ≠ 0 := by
    intro he
    apply hlower
    linear_combination -he
  have hm : v^4*(N^2*X)-1 ≠ 0 := by
    convert h.mixed using 1 <;> ring
  simp only [denominator,S,T,C,J,R,Y,H,eval,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,
    Int.cast_neg,Int.cast_one,mul_one,neg_one_mul,← sub_eq_add_neg]
  apply_rules [h.v_ne,h.N_ne,h.X_ne,h.quantum,h.color2,h.odd,h.color3,h.self,hy,hm,mul_ne_zero,pow_ne_zero]
theorem fraction_binding (v N X : K) (h : Regular v N X)
    (hlower : v^2*N^2-X ≠ 0) :
    originalTerm v N X 0 1 2=eval ![v,N,X] numerator / eval ![v,N,X] denominator := by
  rw [Born23FluxTerms811.R0C1T2.fraction_binding v N X h]
  exact (div_eq_div_iff (Born23FluxTerms811.R0C1T2.denominator_ne v N X h)
    (denominator_ne v N X h hlower)).2 (cross_binding v N X)
#print axioms cross_binding
#print axioms denominator_ne
#print axioms fraction_binding
end R0C1T2
namespace R0C1T4
def numerator : Expr 3 := (.mul (.mul (.mul (.int (-1)) (.pow (.var 2) 2)) (.mul (.pow S 3) (.mul Z A))) (.pow (.mul (.int (-1)) (.mul Y H)) 2))
def denominator : Expr 3 := (.mul (.mul (.mul (.pow (.var 1) 2) (.mul (.pow (.var 0) 6) (.pow R 2))) (.mul Y (.mul C H))) (.pow (.mul (.mul (.pow (.var 1) 2) (.var 2)) (.mul (.var 0) (.pow S 2))) 2))
def crossCircuit : Expr 3 := .add (.mul Born23FluxTerms811.R0C1T4.numerator denominator)
    (.mul (.int (-1)) (.mul numerator Born23FluxTerms811.R0C1T4.denominator))
theorem cross_binding (v N X : K) :
    eval ![v,N,X] Born23FluxTerms811.R0C1T4.numerator * eval ![v,N,X] denominator =
    eval ![v,N,X] numerator * eval ![v,N,X] Born23FluxTerms811.R0C1T4.denominator := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 49 32768 [32768] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : Regular v N X)
    (hlower : v^2*N^2-X ≠ 0) : eval ![v,N,X] denominator ≠ 0 := by
  have hy : X-v^2*N^2 ≠ 0 := by
    intro he
    apply hlower
    linear_combination -he
  have hm : v^4*(N^2*X)-1 ≠ 0 := by
    convert h.mixed using 1 <;> ring
  simp only [denominator,S,T,C,J,R,Y,H,eval,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,
    Int.cast_neg,Int.cast_one,mul_one,neg_one_mul,← sub_eq_add_neg]
  apply_rules [h.v_ne,h.N_ne,h.X_ne,h.quantum,h.color2,h.odd,h.color3,h.self,hy,hm,mul_ne_zero,pow_ne_zero]
theorem fraction_binding (v N X : K) (h : Regular v N X)
    (hlower : v^2*N^2-X ≠ 0) :
    originalTerm v N X 0 1 4=eval ![v,N,X] numerator / eval ![v,N,X] denominator := by
  rw [Born23FluxTerms811.R0C1T4.fraction_binding v N X h]
  exact (div_eq_div_iff (Born23FluxTerms811.R0C1T4.denominator_ne v N X h)
    (denominator_ne v N X h hlower)).2 (cross_binding v N X)
#print axioms cross_binding
#print axioms denominator_ne
#print axioms fraction_binding
end R0C1T4
namespace R1C1T4
def numerator : Expr 3 := (.mul (.mul (.mul (.int (-1)) (.mul (.pow (.var 2) 2) (.pow S 2))) (.mul Z (.mul (.pow A 2) Ps))) (.pow (.mul (.int (-1)) (.mul Y H)) 2))
def denominator : Expr 3 := (.mul (.mul (.mul (.pow (.var 0) 2) (.pow R 2)) (.mul (.pow Y 2) (.mul (.pow C 2) H))) (.pow (.mul (.mul (.pow (.var 1) 2) (.var 2)) (.mul (.var 0) (.pow S 2))) 2))
def crossCircuit : Expr 3 := .add (.mul Born23FluxTerms811.R1C1T4.numerator denominator)
    (.mul (.int (-1)) (.mul numerator Born23FluxTerms811.R1C1T4.denominator))
theorem cross_binding (v N X : K) :
    eval ![v,N,X] Born23FluxTerms811.R1C1T4.numerator * eval ![v,N,X] denominator =
    eval ![v,N,X] numerator * eval ![v,N,X] Born23FluxTerms811.R1C1T4.denominator := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 71 524288 [524288] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : Regular v N X)
    (hlower : v^2*N^2-X ≠ 0) : eval ![v,N,X] denominator ≠ 0 := by
  have hy : X-v^2*N^2 ≠ 0 := by
    intro he
    apply hlower
    linear_combination -he
  have hm : v^4*(N^2*X)-1 ≠ 0 := by
    convert h.mixed using 1 <;> ring
  simp only [denominator,S,T,C,J,R,Y,H,eval,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,
    Int.cast_neg,Int.cast_one,mul_one,neg_one_mul,← sub_eq_add_neg]
  apply_rules [h.v_ne,h.N_ne,h.X_ne,h.quantum,h.color2,h.odd,h.color3,h.self,hy,hm,mul_ne_zero,pow_ne_zero]
theorem fraction_binding (v N X : K) (h : Regular v N X)
    (hlower : v^2*N^2-X ≠ 0) :
    originalTerm v N X 1 1 4=eval ![v,N,X] numerator / eval ![v,N,X] denominator := by
  rw [Born23FluxTerms811.R1C1T4.fraction_binding v N X h]
  exact (div_eq_div_iff (Born23FluxTerms811.R1C1T4.denominator_ne v N X h)
    (denominator_ne v N X h hlower)).2 (cross_binding v N X)
#print axioms cross_binding
#print axioms denominator_ne
#print axioms fraction_binding
end R1C1T4
namespace R2C1T4
def numerator : Expr 3 := (.mul (.mul (.mul (.int (-1)) (.mul (.pow (.var 2) 2) (.pow S 2))) (.mul Z (.mul (.pow A 2) Qs))) (.pow (.mul (.int (-1)) (.mul Y H)) 2))
def denominator : Expr 3 := (.mul (.mul (.mul (.pow R 2) (.pow Y 2)) (.mul (.pow J 2) (.mul (.pow C 2) H))) (.pow (.mul (.mul (.pow (.var 1) 2) (.var 2)) (.mul (.var 0) (.pow S 2))) 2))
def crossCircuit : Expr 3 := .add (.mul Born23FluxTerms811.R2C1T4.numerator denominator)
    (.mul (.int (-1)) (.mul numerator Born23FluxTerms811.R2C1T4.denominator))
theorem cross_binding (v N X : K) :
    eval ![v,N,X] Born23FluxTerms811.R2C1T4.numerator * eval ![v,N,X] denominator =
    eval ![v,N,X] numerator * eval ![v,N,X] Born23FluxTerms811.R2C1T4.denominator := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 87 8388608 [8388608] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : Regular v N X)
    (hlower : v^2*N^2-X ≠ 0) : eval ![v,N,X] denominator ≠ 0 := by
  have hy : X-v^2*N^2 ≠ 0 := by
    intro he
    apply hlower
    linear_combination -he
  have hm : v^4*(N^2*X)-1 ≠ 0 := by
    convert h.mixed using 1 <;> ring
  simp only [denominator,S,T,C,J,R,Y,H,eval,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,
    Int.cast_neg,Int.cast_one,mul_one,neg_one_mul,← sub_eq_add_neg]
  apply_rules [h.v_ne,h.N_ne,h.X_ne,h.quantum,h.color2,h.odd,h.color3,h.self,hy,hm,mul_ne_zero,pow_ne_zero]
theorem fraction_binding (v N X : K) (h : Regular v N X)
    (hlower : v^2*N^2-X ≠ 0) :
    originalTerm v N X 2 1 4=eval ![v,N,X] numerator / eval ![v,N,X] denominator := by
  rw [Born23FluxTerms811.R2C1T4.fraction_binding v N X h]
  exact (div_eq_div_iff (Born23FluxTerms811.R2C1T4.denominator_ne v N X h)
    (denominator_ne v N X h hlower)).2 (cross_binding v N X)
#print axioms cross_binding
#print axioms denominator_ne
#print axioms fraction_binding
end R2C1T4
end
end JonesRec.Holonomic.Born23FluxCross811
