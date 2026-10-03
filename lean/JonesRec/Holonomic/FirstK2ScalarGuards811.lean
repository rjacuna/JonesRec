import JonesRec.QSeries.RacahNewtonGeneric
import JonesRec.Ore.Check.Ann.A811FirstK2Scalar.FULLINCIDENT_K2_0_C0
import JonesRec.Ore.Check.Ann.A811FirstK2Scalar.FULLINCIDENT_K2_0_C1
import JonesRec.Ore.Check.Ann.A811FirstK2Scalar.FULLINCIDENT_K2_0_C2
import JonesRec.Ore.Check.Ann.A811FirstK2Scalar.FULLINCIDENT_K2_0_C3
import JonesRec.Ore.Check.Ann.A811FirstK2Scalar.FULLINCIDENT_K2_5_C2
import JonesRec.Ore.Check.Ann.A811FirstK2Scalar.FULLINCIDENT_K2_5_C3

/-! Original unspecialized scalar term/common guards at the actual first endpoint.
No I1=N²-X1 premise is used. Raw preproduct guards stay separate.
Original source SHA256: 3bc68c589ce36c9d1e9e26a17894436ef7a84833a0ceba903b4a82ea6a5c4d22 -/
namespace JonesRec.Holonomic.FirstK2ScalarGuards811
open QSeries QSeries.RacahNewton Recon.PolynomialCircuit
open JonesRec.Ore.Check.A811FirstK2Scalar
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 2000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000000
structure Regular (v N Y X : K) : Prop where
  v_ne : v ≠ 0
  N_ne : N ≠ 0
  Y_ne : Y ≠ 0
  X_ne : X ≠ 0
  S_ne : v^2-1 ≠ 0
  C_ne : v^6*N^4-1 ≠ 0
  R1_ne : v^2*X-1 ≠ 0
  H1_ne : v^4*N^2*X-1 ≠ 0
  R2_ne : v^2*Y-1 ≠ 0
  H2_ne : v^4*N^2*Y-1 ≠ 0
  I2_ne : N^2-Y ≠ 0

theorem regular_at (v : K) [Ore.QGeneric v] (n k1 k2 : ℕ) (h2 : k2<n) :
    Regular v (v^n) (v^(2*k2)) (v^(2*k1)) := by
  have hv : v ≠ 0 := Ore.QGeneric.ne_zero
  refine ⟨hv,pow_ne_zero _ hv,pow_ne_zero _ hv,pow_ne_zero _ hv,
    power_minus_ne v 2 (by omega),?_,?_,?_,?_,?_,?_⟩
  · rw [← pow_mul,← pow_add]; exact power_minus_ne v _ (by omega)
  · rw [← pow_add]; exact power_minus_ne v _ (by omega)
  · rw [← pow_mul,← pow_add,← pow_add]; exact power_minus_ne v _ (by omega)
  · rw [← pow_add]; exact power_minus_ne v _ (by omega)
  · rw [← pow_mul,← pow_add,← pow_add]; exact power_minus_ne v _ (by omega)
  · rw [← pow_mul]; exact power_difference_ne v _ _ (by omega)
#print axioms regular_at

def guardv : Expr 4 := (.var 0)
theorem guardv_ne (v N Y X : K) (h : Regular v N Y X) :
    eval ![v,N,Y,X] guardv ≠ 0 := by
  simpa [guardv,eval,sub_eq_add_neg] using h.v_ne

def guardN : Expr 4 := (.var 1)
theorem guardN_ne (v N Y X : K) (h : Regular v N Y X) :
    eval ![v,N,Y,X] guardN ≠ 0 := by
  simpa [guardN,eval,sub_eq_add_neg] using h.N_ne

def guardY : Expr 4 := (.var 2)
theorem guardY_ne (v N Y X : K) (h : Regular v N Y X) :
    eval ![v,N,Y,X] guardY ≠ 0 := by
  simpa [guardY,eval,sub_eq_add_neg] using h.Y_ne

def guardX : Expr 4 := (.var 3)
theorem guardX_ne (v N Y X : K) (h : Regular v N Y X) :
    eval ![v,N,Y,X] guardX ≠ 0 := by
  simpa [guardX,eval,sub_eq_add_neg] using h.X_ne

def guardS : Expr 4 := (.add (.pow (.var 0) 2) (.int (-1)))
theorem guardS_ne (v N Y X : K) (h : Regular v N Y X) :
    eval ![v,N,Y,X] guardS ≠ 0 := by
  simpa [guardS,eval,sub_eq_add_neg] using h.S_ne

def guardC : Expr 4 := (.add (.mul (.pow (.var 0) 6) (.pow (.var 1) 4)) (.int (-1)))
theorem guardC_ne (v N Y X : K) (h : Regular v N Y X) :
    eval ![v,N,Y,X] guardC ≠ 0 := by
  simpa [guardC,eval,sub_eq_add_neg] using h.C_ne

def guardR1 : Expr 4 := (.add (.mul (.pow (.var 0) 2) (.var 3)) (.int (-1)))
theorem guardR1_ne (v N Y X : K) (h : Regular v N Y X) :
    eval ![v,N,Y,X] guardR1 ≠ 0 := by
  simpa [guardR1,eval,sub_eq_add_neg] using h.R1_ne

def guardH1 : Expr 4 := (.add (.mul (.mul (.pow (.var 0) 4) (.pow (.var 1) 2)) (.var 3)) (.int (-1)))
theorem guardH1_ne (v N Y X : K) (h : Regular v N Y X) :
    eval ![v,N,Y,X] guardH1 ≠ 0 := by
  simpa [guardH1,eval,sub_eq_add_neg] using h.H1_ne

def guardR2 : Expr 4 := (.add (.mul (.pow (.var 0) 2) (.var 2)) (.int (-1)))
theorem guardR2_ne (v N Y X : K) (h : Regular v N Y X) :
    eval ![v,N,Y,X] guardR2 ≠ 0 := by
  simpa [guardR2,eval,sub_eq_add_neg] using h.R2_ne

def guardH2 : Expr 4 := (.add (.mul (.mul (.pow (.var 0) 4) (.pow (.var 1) 2)) (.var 2)) (.int (-1)))
theorem guardH2_ne (v N Y X : K) (h : Regular v N Y X) :
    eval ![v,N,Y,X] guardH2 ≠ 0 := by
  simpa [guardH2,eval,sub_eq_add_neg] using h.H2_ne

def guardI2 : Expr 4 := (.add (.pow (.var 1) 2) (.mul (.int (-1)) (.var 2)))
theorem guardI2_ne (v N Y X : K) (h : Regular v N Y X) :
    eval ![v,N,Y,X] guardI2 ≠ 0 := by
  simpa [guardI2,eval,sub_eq_add_neg] using h.I2_ne

namespace N0
open FULLINCIDENT_K2_0_C0
def g0 : Expr 4 := (.mul (.mul (.int (-1)) (.pow guardH1 1)) (.mul (.pow guardR2 2) (.mul (.pow guardH2 1) (.pow guardI2 1))))
theorem g0_ne (v N Y X : K) (h : Regular v N Y X) : eval ![v,N,Y,X] g0 ≠ 0 := by
  have hn : ((((-1 : K)*(eval ![v,N,Y,X] guardH1)^1)*((eval ![v,N,Y,X] guardR2)^2*((eval ![v,N,Y,X] guardH2)^1*(eval ![v,N,Y,X] guardI2)^1)))) ≠ 0 := (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr one_ne_zero) (pow_ne_zero 1 (guardH1_ne v N Y X h))) (mul_ne_zero (pow_ne_zero 2 (guardR2_ne v N Y X h)) (mul_ne_zero (pow_ne_zero 1 (guardH2_ne v N Y X h)) (pow_ne_zero 1 (guardI2_ne v N Y X h)))))
  simpa only [g0,eval,Int.cast_neg,Int.cast_one] using hn
def g1 : Expr 4 := (.mul (.mul (.int (1)) (.pow guardR2 1)) (.mul (.pow guardH2 1) (.pow guardI2 1)))
theorem g1_ne (v N Y X : K) (h : Regular v N Y X) : eval ![v,N,Y,X] g1 ≠ 0 := by
  have hn : ((((1 : K)*(eval ![v,N,Y,X] guardR2)^1)*((eval ![v,N,Y,X] guardH2)^1*(eval ![v,N,Y,X] guardI2)^1))) ≠ 0 := (mul_ne_zero (mul_ne_zero one_ne_zero (pow_ne_zero 1 (guardR2_ne v N Y X h))) (mul_ne_zero (pow_ne_zero 1 (guardH2_ne v N Y X h)) (pow_ne_zero 1 (guardI2_ne v N Y X h))))
  simpa only [g1,eval,Int.cast_neg,Int.cast_one] using hn
def g2 : Expr 4 := (.int (1))
theorem g2_ne (v N Y X : K) (h : Regular v N Y X) : eval ![v,N,Y,X] g2 ≠ 0 := by
  have hn : ((1 : K)) ≠ 0 := one_ne_zero
  simpa only [g2,eval,Int.cast_neg,Int.cast_one] using hn
def g3 : Expr 4 := (.mul (.mul (.int (1)) (.pow guardR2 2)) (.mul (.pow guardH2 1) (.pow guardI2 1)))
theorem g3_ne (v N Y X : K) (h : Regular v N Y X) : eval ![v,N,Y,X] g3 ≠ 0 := by
  have hn : ((((1 : K)*(eval ![v,N,Y,X] guardR2)^2)*((eval ![v,N,Y,X] guardH2)^1*(eval ![v,N,Y,X] guardI2)^1))) ≠ 0 := (mul_ne_zero (mul_ne_zero one_ne_zero (pow_ne_zero 2 (guardR2_ne v N Y X h))) (mul_ne_zero (pow_ne_zero 1 (guardH2_ne v N Y X h)) (pow_ne_zero 1 (guardI2_ne v N Y X h))))
  simpa only [g3,eval,Int.cast_neg,Int.cast_one] using hn
def g4 : Expr 4 := (.mul (.mul (.int (-1)) (.pow guardR2 2)) (.mul (.pow guardH2 1) (.pow guardI2 1)))
theorem g4_ne (v N Y X : K) (h : Regular v N Y X) : eval ![v,N,Y,X] g4 ≠ 0 := by
  have hn : ((((-1 : K)*(eval ![v,N,Y,X] guardR2)^2)*((eval ![v,N,Y,X] guardH2)^1*(eval ![v,N,Y,X] guardI2)^1))) ≠ 0 := (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr one_ne_zero) (pow_ne_zero 2 (guardR2_ne v N Y X h))) (mul_ne_zero (pow_ne_zero 1 (guardH2_ne v N Y X h)) (pow_ne_zero 1 (guardI2_ne v N Y X h))))
  simpa only [g4,eval,Int.cast_neg,Int.cast_one] using hn
def originalGuards : Fin 20 → Expr 4 := Fin.cases originalCommon originalDenominatorCircuits
def factoredGuards : Fin 20 → Expr 4 := ![g0, g1, g0, g2, g2, g2, g3, g4, g0, g2, g2, g2, g2, g2, g2, g2, g2, g2, g2, g2]
theorem factor_binding (v N Y X : K) : ∀ i,
    eval ![v,N,Y,X] (originalGuards i)=eval ![v,N,Y,X] (factoredGuards i) := by
  intro i
  apply sub_eq_zero.mp
  fin_cases i
  · have hc := check_sound (.add (originalGuards ⟨0,by decide⟩)
      (.mul (.int (-1)) (factoredGuards ⟨0,by decide⟩))) 13 128 [128] 0 (by decide) ![v,N,Y,X]
    simpa only [eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
  · have hc := check_sound (.add (originalGuards ⟨1,by decide⟩)
      (.mul (.int (-1)) (factoredGuards ⟨1,by decide⟩))) 7 32 [32] 0 (by decide) ![v,N,Y,X]
    simpa only [eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
  · have hc := check_sound (.add (originalGuards ⟨2,by decide⟩)
      (.mul (.int (-1)) (factoredGuards ⟨2,by decide⟩))) 13 128 [128] 0 (by decide) ![v,N,Y,X]
    simpa only [eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
  · have hc := check_sound (.add (originalGuards ⟨3,by decide⟩)
      (.mul (.int (-1)) (factoredGuards ⟨3,by decide⟩))) 1 4 [4] 0 (by decide) ![v,N,Y,X]
    simpa only [eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
  · have hc := check_sound (.add (originalGuards ⟨4,by decide⟩)
      (.mul (.int (-1)) (factoredGuards ⟨4,by decide⟩))) 1 4 [4] 0 (by decide) ![v,N,Y,X]
    simpa only [eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
  · have hc := check_sound (.add (originalGuards ⟨5,by decide⟩)
      (.mul (.int (-1)) (factoredGuards ⟨5,by decide⟩))) 1 4 [4] 0 (by decide) ![v,N,Y,X]
    simpa only [eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
  · have hc := check_sound (.add (originalGuards ⟨6,by decide⟩)
      (.mul (.int (-1)) (factoredGuards ⟨6,by decide⟩))) 9 64 [64] 0 (by decide) ![v,N,Y,X]
    simpa only [eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
  · have hc := check_sound (.add (originalGuards ⟨7,by decide⟩)
      (.mul (.int (-1)) (factoredGuards ⟨7,by decide⟩))) 9 64 [64] 0 (by decide) ![v,N,Y,X]
    simpa only [eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
  · have hc := check_sound (.add (originalGuards ⟨8,by decide⟩)
      (.mul (.int (-1)) (factoredGuards ⟨8,by decide⟩))) 13 128 [128] 0 (by decide) ![v,N,Y,X]
    simpa only [eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
  · have hc := check_sound (.add (originalGuards ⟨9,by decide⟩)
      (.mul (.int (-1)) (factoredGuards ⟨9,by decide⟩))) 1 4 [4] 0 (by decide) ![v,N,Y,X]
    simpa only [eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
  · have hc := check_sound (.add (originalGuards ⟨10,by decide⟩)
      (.mul (.int (-1)) (factoredGuards ⟨10,by decide⟩))) 1 4 [4] 0 (by decide) ![v,N,Y,X]
    simpa only [eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
  · have hc := check_sound (.add (originalGuards ⟨11,by decide⟩)
      (.mul (.int (-1)) (factoredGuards ⟨11,by decide⟩))) 1 4 [4] 0 (by decide) ![v,N,Y,X]
    simpa only [eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
  · have hc := check_sound (.add (originalGuards ⟨12,by decide⟩)
      (.mul (.int (-1)) (factoredGuards ⟨12,by decide⟩))) 1 4 [4] 0 (by decide) ![v,N,Y,X]
    simpa only [eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
  · have hc := check_sound (.add (originalGuards ⟨13,by decide⟩)
      (.mul (.int (-1)) (factoredGuards ⟨13,by decide⟩))) 1 4 [4] 0 (by decide) ![v,N,Y,X]
    simpa only [eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
  · have hc := check_sound (.add (originalGuards ⟨14,by decide⟩)
      (.mul (.int (-1)) (factoredGuards ⟨14,by decide⟩))) 1 4 [4] 0 (by decide) ![v,N,Y,X]
    simpa only [eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
  · have hc := check_sound (.add (originalGuards ⟨15,by decide⟩)
      (.mul (.int (-1)) (factoredGuards ⟨15,by decide⟩))) 1 4 [4] 0 (by decide) ![v,N,Y,X]
    simpa only [eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
  · have hc := check_sound (.add (originalGuards ⟨16,by decide⟩)
      (.mul (.int (-1)) (factoredGuards ⟨16,by decide⟩))) 1 4 [4] 0 (by decide) ![v,N,Y,X]
    simpa only [eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
  · have hc := check_sound (.add (originalGuards ⟨17,by decide⟩)
      (.mul (.int (-1)) (factoredGuards ⟨17,by decide⟩))) 1 4 [4] 0 (by decide) ![v,N,Y,X]
    simpa only [eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
  · have hc := check_sound (.add (originalGuards ⟨18,by decide⟩)
      (.mul (.int (-1)) (factoredGuards ⟨18,by decide⟩))) 1 4 [4] 0 (by decide) ![v,N,Y,X]
    simpa only [eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
  · have hc := check_sound (.add (originalGuards ⟨19,by decide⟩)
      (.mul (.int (-1)) (factoredGuards ⟨19,by decide⟩))) 1 4 [4] 0 (by decide) ![v,N,Y,X]
    simpa only [eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem factored_ne (v N Y X : K) (h : Regular v N Y X) :
    ∀ i, eval ![v,N,Y,X] (factoredGuards i) ≠ 0 := by
  intro i
  fin_cases i
  · exact g0_ne v N Y X h
  · exact g1_ne v N Y X h
  · exact g0_ne v N Y X h
  · exact g2_ne v N Y X h
  · exact g2_ne v N Y X h
  · exact g2_ne v N Y X h
  · exact g3_ne v N Y X h
  · exact g4_ne v N Y X h
  · exact g0_ne v N Y X h
  · exact g2_ne v N Y X h
  · exact g2_ne v N Y X h
  · exact g2_ne v N Y X h
  · exact g2_ne v N Y X h
  · exact g2_ne v N Y X h
  · exact g2_ne v N Y X h
  · exact g2_ne v N Y X h
  · exact g2_ne v N Y X h
  · exact g2_ne v N Y X h
  · exact g2_ne v N Y X h
  · exact g2_ne v N Y X h
theorem original_common_ne (v N Y X : K) (h : Regular v N Y X) :
    eval ![v,N,Y,X] originalCommon ≠ 0 := by
  have hn := factored_ne v N Y X h 0
  rw [← factor_binding v N Y X 0] at hn
  simpa only [originalGuards,Fin.cases_zero] using hn
theorem original_denominators_ne (v N Y X : K) (h : Regular v N Y X) :
    ∀ i, eval ![v,N,Y,X] (originalDenominatorCircuits i) ≠ 0 := by
  intro i
  have hn := factored_ne v N Y X h i.succ
  rw [← factor_binding v N Y X i.succ] at hn
  simpa only [originalGuards,Fin.cases_succ] using hn
theorem original_scalar_at (v : K) [Ore.QGeneric v] (n k1 k2 : ℕ) (h2 : k2<n) :
    ∑ i, eval ![v,v^n,v^(2*k2),v^(2*k1)] (originalNumeratorCircuits i) /
      eval ![v,v^n,v^(2*k2),v^(2*k1)] (originalDenominatorCircuits i) = 0 := by
  have h := regular_at v n k1 k2 h2
  exact original_rational_algebra _ (original_denominators_ne _ _ _ _ h)
    (original_common_ne _ _ _ _ h)
#print axioms factor_binding
#print axioms original_common_ne
#print axioms original_denominators_ne
#print axioms original_scalar_at
end N0

namespace N1
open FULLINCIDENT_K2_0_C1
def g0 : Expr 4 := (.mul (.mul (.int (-1)) (.mul (.pow guardC 1) (.pow guardR1 1))) (.mul (.mul (.pow guardH1 1) (.pow guardR2 2)) (.mul (.pow guardH2 1) (.pow guardI2 1))))
theorem g0_ne (v N Y X : K) (h : Regular v N Y X) : eval ![v,N,Y,X] g0 ≠ 0 := by
  have hn : ((((-1 : K)*((eval ![v,N,Y,X] guardC)^1*(eval ![v,N,Y,X] guardR1)^1))*(((eval ![v,N,Y,X] guardH1)^1*(eval ![v,N,Y,X] guardR2)^2)*((eval ![v,N,Y,X] guardH2)^1*(eval ![v,N,Y,X] guardI2)^1)))) ≠ 0 := (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr one_ne_zero) (mul_ne_zero (pow_ne_zero 1 (guardC_ne v N Y X h)) (pow_ne_zero 1 (guardR1_ne v N Y X h)))) (mul_ne_zero (mul_ne_zero (pow_ne_zero 1 (guardH1_ne v N Y X h)) (pow_ne_zero 2 (guardR2_ne v N Y X h))) (mul_ne_zero (pow_ne_zero 1 (guardH2_ne v N Y X h)) (pow_ne_zero 1 (guardI2_ne v N Y X h)))))
  simpa only [g0,eval,Int.cast_neg,Int.cast_one] using hn
def g1 : Expr 4 := (.mul (.mul (.int (1)) (.pow guardC 1)) (.mul (.pow guardR2 2) (.mul (.pow guardH2 1) (.pow guardI2 1))))
theorem g1_ne (v N Y X : K) (h : Regular v N Y X) : eval ![v,N,Y,X] g1 ≠ 0 := by
  have hn : ((((1 : K)*(eval ![v,N,Y,X] guardC)^1)*((eval ![v,N,Y,X] guardR2)^2*((eval ![v,N,Y,X] guardH2)^1*(eval ![v,N,Y,X] guardI2)^1)))) ≠ 0 := (mul_ne_zero (mul_ne_zero one_ne_zero (pow_ne_zero 1 (guardC_ne v N Y X h))) (mul_ne_zero (pow_ne_zero 2 (guardR2_ne v N Y X h)) (mul_ne_zero (pow_ne_zero 1 (guardH2_ne v N Y X h)) (pow_ne_zero 1 (guardI2_ne v N Y X h)))))
  simpa only [g1,eval,Int.cast_neg,Int.cast_one] using hn
def g2 : Expr 4 := (.mul (.mul (.int (1)) (.mul (.pow guardC 1) (.pow guardR1 1))) (.mul (.mul (.pow guardH1 1) (.pow guardR2 2)) (.mul (.pow guardH2 1) (.pow guardI2 1))))
theorem g2_ne (v N Y X : K) (h : Regular v N Y X) : eval ![v,N,Y,X] g2 ≠ 0 := by
  have hn : ((((1 : K)*((eval ![v,N,Y,X] guardC)^1*(eval ![v,N,Y,X] guardR1)^1))*(((eval ![v,N,Y,X] guardH1)^1*(eval ![v,N,Y,X] guardR2)^2)*((eval ![v,N,Y,X] guardH2)^1*(eval ![v,N,Y,X] guardI2)^1)))) ≠ 0 := (mul_ne_zero (mul_ne_zero one_ne_zero (mul_ne_zero (pow_ne_zero 1 (guardC_ne v N Y X h)) (pow_ne_zero 1 (guardR1_ne v N Y X h)))) (mul_ne_zero (mul_ne_zero (pow_ne_zero 1 (guardH1_ne v N Y X h)) (pow_ne_zero 2 (guardR2_ne v N Y X h))) (mul_ne_zero (pow_ne_zero 1 (guardH2_ne v N Y X h)) (pow_ne_zero 1 (guardI2_ne v N Y X h)))))
  simpa only [g2,eval,Int.cast_neg,Int.cast_one] using hn
def g3 : Expr 4 := (.mul (.mul (.int (1)) (.mul (.pow guardC 1) (.pow guardR1 1))) (.mul (.pow guardR2 2) (.mul (.pow guardH2 1) (.pow guardI2 1))))
theorem g3_ne (v N Y X : K) (h : Regular v N Y X) : eval ![v,N,Y,X] g3 ≠ 0 := by
  have hn : ((((1 : K)*((eval ![v,N,Y,X] guardC)^1*(eval ![v,N,Y,X] guardR1)^1))*((eval ![v,N,Y,X] guardR2)^2*((eval ![v,N,Y,X] guardH2)^1*(eval ![v,N,Y,X] guardI2)^1)))) ≠ 0 := (mul_ne_zero (mul_ne_zero one_ne_zero (mul_ne_zero (pow_ne_zero 1 (guardC_ne v N Y X h)) (pow_ne_zero 1 (guardR1_ne v N Y X h)))) (mul_ne_zero (pow_ne_zero 2 (guardR2_ne v N Y X h)) (mul_ne_zero (pow_ne_zero 1 (guardH2_ne v N Y X h)) (pow_ne_zero 1 (guardI2_ne v N Y X h)))))
  simpa only [g3,eval,Int.cast_neg,Int.cast_one] using hn
def g4 : Expr 4 := (.int (1))
theorem g4_ne (v N Y X : K) (h : Regular v N Y X) : eval ![v,N,Y,X] g4 ≠ 0 := by
  have hn : ((1 : K)) ≠ 0 := one_ne_zero
  simpa only [g4,eval,Int.cast_neg,Int.cast_one] using hn
def g5 : Expr 4 := (.mul (.mul (.int (-1)) (.pow guardH1 1)) (.mul (.pow guardR2 2) (.mul (.pow guardH2 1) (.pow guardI2 1))))
theorem g5_ne (v N Y X : K) (h : Regular v N Y X) : eval ![v,N,Y,X] g5 ≠ 0 := by
  have hn : ((((-1 : K)*(eval ![v,N,Y,X] guardH1)^1)*((eval ![v,N,Y,X] guardR2)^2*((eval ![v,N,Y,X] guardH2)^1*(eval ![v,N,Y,X] guardI2)^1)))) ≠ 0 := (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr one_ne_zero) (pow_ne_zero 1 (guardH1_ne v N Y X h))) (mul_ne_zero (pow_ne_zero 2 (guardR2_ne v N Y X h)) (mul_ne_zero (pow_ne_zero 1 (guardH2_ne v N Y X h)) (pow_ne_zero 1 (guardI2_ne v N Y X h)))))
  simpa only [g5,eval,Int.cast_neg,Int.cast_one] using hn
def originalGuards : Fin 20 → Expr 4 := Fin.cases originalCommon originalDenominatorCircuits
def factoredGuards : Fin 20 → Expr 4 := ![g0, g1, g2, g3, g4, g4, g1, g4, g4, g1, g4, g5, g4, g4, g4, g4, g4, g4, g4, g4]
theorem factor_binding (v N Y X : K) : ∀ i,
    eval ![v,N,Y,X] (originalGuards i)=eval ![v,N,Y,X] (factoredGuards i) := by
  intro i
  apply sub_eq_zero.mp
  fin_cases i
  · have hc := check_sound (.add (originalGuards ⟨0,by decide⟩)
      (.mul (.int (-1)) (factoredGuards ⟨0,by decide⟩))) 21 512 [512] 0 (by decide) ![v,N,Y,X]
    simpa only [eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
  · have hc := check_sound (.add (originalGuards ⟨1,by decide⟩)
      (.mul (.int (-1)) (factoredGuards ⟨1,by decide⟩))) 15 128 [128] 0 (by decide) ![v,N,Y,X]
    simpa only [eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
  · have hc := check_sound (.add (originalGuards ⟨2,by decide⟩)
      (.mul (.int (-1)) (factoredGuards ⟨2,by decide⟩))) 21 512 [512] 0 (by decide) ![v,N,Y,X]
    simpa only [eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
  · have hc := check_sound (.add (originalGuards ⟨3,by decide⟩)
      (.mul (.int (-1)) (factoredGuards ⟨3,by decide⟩))) 17 256 [256] 0 (by decide) ![v,N,Y,X]
    simpa only [eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
  · have hc := check_sound (.add (originalGuards ⟨4,by decide⟩)
      (.mul (.int (-1)) (factoredGuards ⟨4,by decide⟩))) 1 4 [4] 0 (by decide) ![v,N,Y,X]
    simpa only [eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
  · have hc := check_sound (.add (originalGuards ⟨5,by decide⟩)
      (.mul (.int (-1)) (factoredGuards ⟨5,by decide⟩))) 1 4 [4] 0 (by decide) ![v,N,Y,X]
    simpa only [eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
  · have hc := check_sound (.add (originalGuards ⟨6,by decide⟩)
      (.mul (.int (-1)) (factoredGuards ⟨6,by decide⟩))) 15 128 [128] 0 (by decide) ![v,N,Y,X]
    simpa only [eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
  · have hc := check_sound (.add (originalGuards ⟨7,by decide⟩)
      (.mul (.int (-1)) (factoredGuards ⟨7,by decide⟩))) 1 4 [4] 0 (by decide) ![v,N,Y,X]
    simpa only [eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
  · have hc := check_sound (.add (originalGuards ⟨8,by decide⟩)
      (.mul (.int (-1)) (factoredGuards ⟨8,by decide⟩))) 1 4 [4] 0 (by decide) ![v,N,Y,X]
    simpa only [eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
  · have hc := check_sound (.add (originalGuards ⟨9,by decide⟩)
      (.mul (.int (-1)) (factoredGuards ⟨9,by decide⟩))) 15 128 [128] 0 (by decide) ![v,N,Y,X]
    simpa only [eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
  · have hc := check_sound (.add (originalGuards ⟨10,by decide⟩)
      (.mul (.int (-1)) (factoredGuards ⟨10,by decide⟩))) 1 4 [4] 0 (by decide) ![v,N,Y,X]
    simpa only [eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
  · have hc := check_sound (.add (originalGuards ⟨11,by decide⟩)
      (.mul (.int (-1)) (factoredGuards ⟨11,by decide⟩))) 13 128 [128] 0 (by decide) ![v,N,Y,X]
    simpa only [eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
  · have hc := check_sound (.add (originalGuards ⟨12,by decide⟩)
      (.mul (.int (-1)) (factoredGuards ⟨12,by decide⟩))) 1 4 [4] 0 (by decide) ![v,N,Y,X]
    simpa only [eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
  · have hc := check_sound (.add (originalGuards ⟨13,by decide⟩)
      (.mul (.int (-1)) (factoredGuards ⟨13,by decide⟩))) 1 4 [4] 0 (by decide) ![v,N,Y,X]
    simpa only [eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
  · have hc := check_sound (.add (originalGuards ⟨14,by decide⟩)
      (.mul (.int (-1)) (factoredGuards ⟨14,by decide⟩))) 1 4 [4] 0 (by decide) ![v,N,Y,X]
    simpa only [eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
  · have hc := check_sound (.add (originalGuards ⟨15,by decide⟩)
      (.mul (.int (-1)) (factoredGuards ⟨15,by decide⟩))) 1 4 [4] 0 (by decide) ![v,N,Y,X]
    simpa only [eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
  · have hc := check_sound (.add (originalGuards ⟨16,by decide⟩)
      (.mul (.int (-1)) (factoredGuards ⟨16,by decide⟩))) 1 4 [4] 0 (by decide) ![v,N,Y,X]
    simpa only [eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
  · have hc := check_sound (.add (originalGuards ⟨17,by decide⟩)
      (.mul (.int (-1)) (factoredGuards ⟨17,by decide⟩))) 1 4 [4] 0 (by decide) ![v,N,Y,X]
    simpa only [eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
  · have hc := check_sound (.add (originalGuards ⟨18,by decide⟩)
      (.mul (.int (-1)) (factoredGuards ⟨18,by decide⟩))) 1 4 [4] 0 (by decide) ![v,N,Y,X]
    simpa only [eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
  · have hc := check_sound (.add (originalGuards ⟨19,by decide⟩)
      (.mul (.int (-1)) (factoredGuards ⟨19,by decide⟩))) 1 4 [4] 0 (by decide) ![v,N,Y,X]
    simpa only [eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem factored_ne (v N Y X : K) (h : Regular v N Y X) :
    ∀ i, eval ![v,N,Y,X] (factoredGuards i) ≠ 0 := by
  intro i
  fin_cases i
  · exact g0_ne v N Y X h
  · exact g1_ne v N Y X h
  · exact g2_ne v N Y X h
  · exact g3_ne v N Y X h
  · exact g4_ne v N Y X h
  · exact g4_ne v N Y X h
  · exact g1_ne v N Y X h
  · exact g4_ne v N Y X h
  · exact g4_ne v N Y X h
  · exact g1_ne v N Y X h
  · exact g4_ne v N Y X h
  · exact g5_ne v N Y X h
  · exact g4_ne v N Y X h
  · exact g4_ne v N Y X h
  · exact g4_ne v N Y X h
  · exact g4_ne v N Y X h
  · exact g4_ne v N Y X h
  · exact g4_ne v N Y X h
  · exact g4_ne v N Y X h
  · exact g4_ne v N Y X h
theorem original_common_ne (v N Y X : K) (h : Regular v N Y X) :
    eval ![v,N,Y,X] originalCommon ≠ 0 := by
  have hn := factored_ne v N Y X h 0
  rw [← factor_binding v N Y X 0] at hn
  simpa only [originalGuards,Fin.cases_zero] using hn
theorem original_denominators_ne (v N Y X : K) (h : Regular v N Y X) :
    ∀ i, eval ![v,N,Y,X] (originalDenominatorCircuits i) ≠ 0 := by
  intro i
  have hn := factored_ne v N Y X h i.succ
  rw [← factor_binding v N Y X i.succ] at hn
  simpa only [originalGuards,Fin.cases_succ] using hn
theorem original_scalar_at (v : K) [Ore.QGeneric v] (n k1 k2 : ℕ) (h2 : k2<n) :
    ∑ i, eval ![v,v^n,v^(2*k2),v^(2*k1)] (originalNumeratorCircuits i) /
      eval ![v,v^n,v^(2*k2),v^(2*k1)] (originalDenominatorCircuits i) = 0 := by
  have h := regular_at v n k1 k2 h2
  exact original_rational_algebra _ (original_denominators_ne _ _ _ _ h)
    (original_common_ne _ _ _ _ h)
#print axioms factor_binding
#print axioms original_common_ne
#print axioms original_denominators_ne
#print axioms original_scalar_at
end N1

namespace N2
open FULLINCIDENT_K2_0_C2
def g0 : Expr 4 := (.mul (.mul (.int (-1)) (.mul (.pow guardC 1) (.pow guardR1 1))) (.mul (.mul (.pow guardH1 1) (.pow guardR2 2)) (.mul (.pow guardH2 1) (.pow guardI2 1))))
theorem g0_ne (v N Y X : K) (h : Regular v N Y X) : eval ![v,N,Y,X] g0 ≠ 0 := by
  have hn : ((((-1 : K)*((eval ![v,N,Y,X] guardC)^1*(eval ![v,N,Y,X] guardR1)^1))*(((eval ![v,N,Y,X] guardH1)^1*(eval ![v,N,Y,X] guardR2)^2)*((eval ![v,N,Y,X] guardH2)^1*(eval ![v,N,Y,X] guardI2)^1)))) ≠ 0 := (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr one_ne_zero) (mul_ne_zero (pow_ne_zero 1 (guardC_ne v N Y X h)) (pow_ne_zero 1 (guardR1_ne v N Y X h)))) (mul_ne_zero (mul_ne_zero (pow_ne_zero 1 (guardH1_ne v N Y X h)) (pow_ne_zero 2 (guardR2_ne v N Y X h))) (mul_ne_zero (pow_ne_zero 1 (guardH2_ne v N Y X h)) (pow_ne_zero 1 (guardI2_ne v N Y X h)))))
  simpa only [g0,eval,Int.cast_neg,Int.cast_one] using hn
def g1 : Expr 4 := (.int (1))
theorem g1_ne (v N Y X : K) (h : Regular v N Y X) : eval ![v,N,Y,X] g1 ≠ 0 := by
  have hn : ((1 : K)) ≠ 0 := one_ne_zero
  simpa only [g1,eval,Int.cast_neg,Int.cast_one] using hn
def g2 : Expr 4 := (.mul (.mul (.int (-1)) (.pow guardC 1)) (.mul (.pow guardR2 2) (.mul (.pow guardH2 1) (.pow guardI2 1))))
theorem g2_ne (v N Y X : K) (h : Regular v N Y X) : eval ![v,N,Y,X] g2 ≠ 0 := by
  have hn : ((((-1 : K)*(eval ![v,N,Y,X] guardC)^1)*((eval ![v,N,Y,X] guardR2)^2*((eval ![v,N,Y,X] guardH2)^1*(eval ![v,N,Y,X] guardI2)^1)))) ≠ 0 := (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr one_ne_zero) (pow_ne_zero 1 (guardC_ne v N Y X h))) (mul_ne_zero (pow_ne_zero 2 (guardR2_ne v N Y X h)) (mul_ne_zero (pow_ne_zero 1 (guardH2_ne v N Y X h)) (pow_ne_zero 1 (guardI2_ne v N Y X h)))))
  simpa only [g2,eval,Int.cast_neg,Int.cast_one] using hn
def g3 : Expr 4 := (.mul (.mul (.int (-1)) (.pow guardH1 1)) (.mul (.pow guardR2 2) (.mul (.pow guardH2 1) (.pow guardI2 1))))
theorem g3_ne (v N Y X : K) (h : Regular v N Y X) : eval ![v,N,Y,X] g3 ≠ 0 := by
  have hn : ((((-1 : K)*(eval ![v,N,Y,X] guardH1)^1)*((eval ![v,N,Y,X] guardR2)^2*((eval ![v,N,Y,X] guardH2)^1*(eval ![v,N,Y,X] guardI2)^1)))) ≠ 0 := (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr one_ne_zero) (pow_ne_zero 1 (guardH1_ne v N Y X h))) (mul_ne_zero (pow_ne_zero 2 (guardR2_ne v N Y X h)) (mul_ne_zero (pow_ne_zero 1 (guardH2_ne v N Y X h)) (pow_ne_zero 1 (guardI2_ne v N Y X h)))))
  simpa only [g3,eval,Int.cast_neg,Int.cast_one] using hn
def g4 : Expr 4 := (.mul (.mul (.int (1)) (.mul (.pow guardC 1) (.pow guardR1 1))) (.mul (.pow guardR2 2) (.mul (.pow guardH2 1) (.pow guardI2 1))))
theorem g4_ne (v N Y X : K) (h : Regular v N Y X) : eval ![v,N,Y,X] g4 ≠ 0 := by
  have hn : ((((1 : K)*((eval ![v,N,Y,X] guardC)^1*(eval ![v,N,Y,X] guardR1)^1))*((eval ![v,N,Y,X] guardR2)^2*((eval ![v,N,Y,X] guardH2)^1*(eval ![v,N,Y,X] guardI2)^1)))) ≠ 0 := (mul_ne_zero (mul_ne_zero one_ne_zero (mul_ne_zero (pow_ne_zero 1 (guardC_ne v N Y X h)) (pow_ne_zero 1 (guardR1_ne v N Y X h)))) (mul_ne_zero (pow_ne_zero 2 (guardR2_ne v N Y X h)) (mul_ne_zero (pow_ne_zero 1 (guardH2_ne v N Y X h)) (pow_ne_zero 1 (guardI2_ne v N Y X h)))))
  simpa only [g4,eval,Int.cast_neg,Int.cast_one] using hn
def originalGuards : Fin 20 → Expr 4 := Fin.cases originalCommon originalDenominatorCircuits
def factoredGuards : Fin 20 → Expr 4 := ![g0, g1, g0, g1, g1, g1, g1, g1, g1, g1, g1, g1, g2, g3, g4, g1, g1, g1, g1, g1]
theorem factor_binding (v N Y X : K) : ∀ i,
    eval ![v,N,Y,X] (originalGuards i)=eval ![v,N,Y,X] (factoredGuards i) := by
  intro i
  apply sub_eq_zero.mp
  fin_cases i
  · have hc := check_sound (.add (originalGuards ⟨0,by decide⟩)
      (.mul (.int (-1)) (factoredGuards ⟨0,by decide⟩))) 21 512 [512] 0 (by decide) ![v,N,Y,X]
    simpa only [eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
  · have hc := check_sound (.add (originalGuards ⟨1,by decide⟩)
      (.mul (.int (-1)) (factoredGuards ⟨1,by decide⟩))) 1 4 [4] 0 (by decide) ![v,N,Y,X]
    simpa only [eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
  · have hc := check_sound (.add (originalGuards ⟨2,by decide⟩)
      (.mul (.int (-1)) (factoredGuards ⟨2,by decide⟩))) 21 512 [512] 0 (by decide) ![v,N,Y,X]
    simpa only [eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
  · have hc := check_sound (.add (originalGuards ⟨3,by decide⟩)
      (.mul (.int (-1)) (factoredGuards ⟨3,by decide⟩))) 1 4 [4] 0 (by decide) ![v,N,Y,X]
    simpa only [eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
  · have hc := check_sound (.add (originalGuards ⟨4,by decide⟩)
      (.mul (.int (-1)) (factoredGuards ⟨4,by decide⟩))) 1 4 [4] 0 (by decide) ![v,N,Y,X]
    simpa only [eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
  · have hc := check_sound (.add (originalGuards ⟨5,by decide⟩)
      (.mul (.int (-1)) (factoredGuards ⟨5,by decide⟩))) 1 4 [4] 0 (by decide) ![v,N,Y,X]
    simpa only [eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
  · have hc := check_sound (.add (originalGuards ⟨6,by decide⟩)
      (.mul (.int (-1)) (factoredGuards ⟨6,by decide⟩))) 1 4 [4] 0 (by decide) ![v,N,Y,X]
    simpa only [eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
  · have hc := check_sound (.add (originalGuards ⟨7,by decide⟩)
      (.mul (.int (-1)) (factoredGuards ⟨7,by decide⟩))) 1 4 [4] 0 (by decide) ![v,N,Y,X]
    simpa only [eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
  · have hc := check_sound (.add (originalGuards ⟨8,by decide⟩)
      (.mul (.int (-1)) (factoredGuards ⟨8,by decide⟩))) 1 4 [4] 0 (by decide) ![v,N,Y,X]
    simpa only [eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
  · have hc := check_sound (.add (originalGuards ⟨9,by decide⟩)
      (.mul (.int (-1)) (factoredGuards ⟨9,by decide⟩))) 1 4 [4] 0 (by decide) ![v,N,Y,X]
    simpa only [eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
  · have hc := check_sound (.add (originalGuards ⟨10,by decide⟩)
      (.mul (.int (-1)) (factoredGuards ⟨10,by decide⟩))) 1 4 [4] 0 (by decide) ![v,N,Y,X]
    simpa only [eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
  · have hc := check_sound (.add (originalGuards ⟨11,by decide⟩)
      (.mul (.int (-1)) (factoredGuards ⟨11,by decide⟩))) 1 4 [4] 0 (by decide) ![v,N,Y,X]
    simpa only [eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
  · have hc := check_sound (.add (originalGuards ⟨12,by decide⟩)
      (.mul (.int (-1)) (factoredGuards ⟨12,by decide⟩))) 15 128 [128] 0 (by decide) ![v,N,Y,X]
    simpa only [eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
  · have hc := check_sound (.add (originalGuards ⟨13,by decide⟩)
      (.mul (.int (-1)) (factoredGuards ⟨13,by decide⟩))) 13 128 [128] 0 (by decide) ![v,N,Y,X]
    simpa only [eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
  · have hc := check_sound (.add (originalGuards ⟨14,by decide⟩)
      (.mul (.int (-1)) (factoredGuards ⟨14,by decide⟩))) 17 256 [256] 0 (by decide) ![v,N,Y,X]
    simpa only [eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
  · have hc := check_sound (.add (originalGuards ⟨15,by decide⟩)
      (.mul (.int (-1)) (factoredGuards ⟨15,by decide⟩))) 1 4 [4] 0 (by decide) ![v,N,Y,X]
    simpa only [eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
  · have hc := check_sound (.add (originalGuards ⟨16,by decide⟩)
      (.mul (.int (-1)) (factoredGuards ⟨16,by decide⟩))) 1 4 [4] 0 (by decide) ![v,N,Y,X]
    simpa only [eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
  · have hc := check_sound (.add (originalGuards ⟨17,by decide⟩)
      (.mul (.int (-1)) (factoredGuards ⟨17,by decide⟩))) 1 4 [4] 0 (by decide) ![v,N,Y,X]
    simpa only [eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
  · have hc := check_sound (.add (originalGuards ⟨18,by decide⟩)
      (.mul (.int (-1)) (factoredGuards ⟨18,by decide⟩))) 1 4 [4] 0 (by decide) ![v,N,Y,X]
    simpa only [eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
  · have hc := check_sound (.add (originalGuards ⟨19,by decide⟩)
      (.mul (.int (-1)) (factoredGuards ⟨19,by decide⟩))) 1 4 [4] 0 (by decide) ![v,N,Y,X]
    simpa only [eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem factored_ne (v N Y X : K) (h : Regular v N Y X) :
    ∀ i, eval ![v,N,Y,X] (factoredGuards i) ≠ 0 := by
  intro i
  fin_cases i
  · exact g0_ne v N Y X h
  · exact g1_ne v N Y X h
  · exact g0_ne v N Y X h
  · exact g1_ne v N Y X h
  · exact g1_ne v N Y X h
  · exact g1_ne v N Y X h
  · exact g1_ne v N Y X h
  · exact g1_ne v N Y X h
  · exact g1_ne v N Y X h
  · exact g1_ne v N Y X h
  · exact g1_ne v N Y X h
  · exact g1_ne v N Y X h
  · exact g2_ne v N Y X h
  · exact g3_ne v N Y X h
  · exact g4_ne v N Y X h
  · exact g1_ne v N Y X h
  · exact g1_ne v N Y X h
  · exact g1_ne v N Y X h
  · exact g1_ne v N Y X h
  · exact g1_ne v N Y X h
theorem original_common_ne (v N Y X : K) (h : Regular v N Y X) :
    eval ![v,N,Y,X] originalCommon ≠ 0 := by
  have hn := factored_ne v N Y X h 0
  rw [← factor_binding v N Y X 0] at hn
  simpa only [originalGuards,Fin.cases_zero] using hn
theorem original_denominators_ne (v N Y X : K) (h : Regular v N Y X) :
    ∀ i, eval ![v,N,Y,X] (originalDenominatorCircuits i) ≠ 0 := by
  intro i
  have hn := factored_ne v N Y X h i.succ
  rw [← factor_binding v N Y X i.succ] at hn
  simpa only [originalGuards,Fin.cases_succ] using hn
theorem original_scalar_at (v : K) [Ore.QGeneric v] (n k1 k2 : ℕ) (h2 : k2<n) :
    ∑ i, eval ![v,v^n,v^(2*k2),v^(2*k1)] (originalNumeratorCircuits i) /
      eval ![v,v^n,v^(2*k2),v^(2*k1)] (originalDenominatorCircuits i) = 0 := by
  have h := regular_at v n k1 k2 h2
  exact original_rational_algebra _ (original_denominators_ne _ _ _ _ h)
    (original_common_ne _ _ _ _ h)
#print axioms factor_binding
#print axioms original_common_ne
#print axioms original_denominators_ne
#print axioms original_scalar_at
end N2

namespace N3
open FULLINCIDENT_K2_0_C3
def g0 : Expr 4 := (.mul (.mul (.int (1)) (.mul (.pow guardC 2) (.pow guardR1 2))) (.mul (.mul (.pow guardH1 1) (.pow guardR2 2)) (.mul (.pow guardH2 1) (.pow guardI2 1))))
theorem g0_ne (v N Y X : K) (h : Regular v N Y X) : eval ![v,N,Y,X] g0 ≠ 0 := by
  have hn : ((((1 : K)*((eval ![v,N,Y,X] guardC)^2*(eval ![v,N,Y,X] guardR1)^2))*(((eval ![v,N,Y,X] guardH1)^1*(eval ![v,N,Y,X] guardR2)^2)*((eval ![v,N,Y,X] guardH2)^1*(eval ![v,N,Y,X] guardI2)^1)))) ≠ 0 := (mul_ne_zero (mul_ne_zero one_ne_zero (mul_ne_zero (pow_ne_zero 2 (guardC_ne v N Y X h)) (pow_ne_zero 2 (guardR1_ne v N Y X h)))) (mul_ne_zero (mul_ne_zero (pow_ne_zero 1 (guardH1_ne v N Y X h)) (pow_ne_zero 2 (guardR2_ne v N Y X h))) (mul_ne_zero (pow_ne_zero 1 (guardH2_ne v N Y X h)) (pow_ne_zero 1 (guardI2_ne v N Y X h)))))
  simpa only [g0,eval,Int.cast_neg,Int.cast_one] using hn
def g1 : Expr 4 := (.int (1))
theorem g1_ne (v N Y X : K) (h : Regular v N Y X) : eval ![v,N,Y,X] g1 ≠ 0 := by
  have hn : ((1 : K)) ≠ 0 := one_ne_zero
  simpa only [g1,eval,Int.cast_neg,Int.cast_one] using hn
def g2 : Expr 4 := (.mul (.mul (.int (-1)) (.mul (.pow guardC 2) (.pow guardR1 2))) (.mul (.pow guardR2 2) (.mul (.pow guardH2 1) (.pow guardI2 1))))
theorem g2_ne (v N Y X : K) (h : Regular v N Y X) : eval ![v,N,Y,X] g2 ≠ 0 := by
  have hn : ((((-1 : K)*((eval ![v,N,Y,X] guardC)^2*(eval ![v,N,Y,X] guardR1)^2))*((eval ![v,N,Y,X] guardR2)^2*((eval ![v,N,Y,X] guardH2)^1*(eval ![v,N,Y,X] guardI2)^1)))) ≠ 0 := (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr one_ne_zero) (mul_ne_zero (pow_ne_zero 2 (guardC_ne v N Y X h)) (pow_ne_zero 2 (guardR1_ne v N Y X h)))) (mul_ne_zero (pow_ne_zero 2 (guardR2_ne v N Y X h)) (mul_ne_zero (pow_ne_zero 1 (guardH2_ne v N Y X h)) (pow_ne_zero 1 (guardI2_ne v N Y X h)))))
  simpa only [g2,eval,Int.cast_neg,Int.cast_one] using hn
def g3 : Expr 4 := (.mul (.mul (.int (-1)) (.pow guardC 2)) (.mul (.pow guardR2 2) (.mul (.pow guardH2 1) (.pow guardI2 1))))
theorem g3_ne (v N Y X : K) (h : Regular v N Y X) : eval ![v,N,Y,X] g3 ≠ 0 := by
  have hn : ((((-1 : K)*(eval ![v,N,Y,X] guardC)^2)*((eval ![v,N,Y,X] guardR2)^2*((eval ![v,N,Y,X] guardH2)^1*(eval ![v,N,Y,X] guardI2)^1)))) ≠ 0 := (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr one_ne_zero) (pow_ne_zero 2 (guardC_ne v N Y X h))) (mul_ne_zero (pow_ne_zero 2 (guardR2_ne v N Y X h)) (mul_ne_zero (pow_ne_zero 1 (guardH2_ne v N Y X h)) (pow_ne_zero 1 (guardI2_ne v N Y X h)))))
  simpa only [g3,eval,Int.cast_neg,Int.cast_one] using hn
def g4 : Expr 4 := (.mul (.mul (.int (1)) (.pow guardH1 1)) (.mul (.pow guardR2 2) (.mul (.pow guardH2 1) (.pow guardI2 1))))
theorem g4_ne (v N Y X : K) (h : Regular v N Y X) : eval ![v,N,Y,X] g4 ≠ 0 := by
  have hn : ((((1 : K)*(eval ![v,N,Y,X] guardH1)^1)*((eval ![v,N,Y,X] guardR2)^2*((eval ![v,N,Y,X] guardH2)^1*(eval ![v,N,Y,X] guardI2)^1)))) ≠ 0 := (mul_ne_zero (mul_ne_zero one_ne_zero (pow_ne_zero 1 (guardH1_ne v N Y X h))) (mul_ne_zero (pow_ne_zero 2 (guardR2_ne v N Y X h)) (mul_ne_zero (pow_ne_zero 1 (guardH2_ne v N Y X h)) (pow_ne_zero 1 (guardI2_ne v N Y X h)))))
  simpa only [g4,eval,Int.cast_neg,Int.cast_one] using hn
def g5 : Expr 4 := (.mul (.mul (.int (1)) (.mul (.pow guardC 2) (.pow guardR1 1))) (.mul (.pow guardR2 2) (.mul (.pow guardH2 1) (.pow guardI2 1))))
theorem g5_ne (v N Y X : K) (h : Regular v N Y X) : eval ![v,N,Y,X] g5 ≠ 0 := by
  have hn : ((((1 : K)*((eval ![v,N,Y,X] guardC)^2*(eval ![v,N,Y,X] guardR1)^1))*((eval ![v,N,Y,X] guardR2)^2*((eval ![v,N,Y,X] guardH2)^1*(eval ![v,N,Y,X] guardI2)^1)))) ≠ 0 := (mul_ne_zero (mul_ne_zero one_ne_zero (mul_ne_zero (pow_ne_zero 2 (guardC_ne v N Y X h)) (pow_ne_zero 1 (guardR1_ne v N Y X h)))) (mul_ne_zero (pow_ne_zero 2 (guardR2_ne v N Y X h)) (mul_ne_zero (pow_ne_zero 1 (guardH2_ne v N Y X h)) (pow_ne_zero 1 (guardI2_ne v N Y X h)))))
  simpa only [g5,eval,Int.cast_neg,Int.cast_one] using hn
def originalGuards : Fin 20 → Expr 4 := Fin.cases originalCommon originalDenominatorCircuits
def factoredGuards : Fin 20 → Expr 4 := ![g0, g1, g0, g2, g1, g1, g1, g1, g1, g1, g1, g1, g1, g1, g1, g3, g1, g4, g5, g1]
theorem factor_binding (v N Y X : K) : ∀ i,
    eval ![v,N,Y,X] (originalGuards i)=eval ![v,N,Y,X] (factoredGuards i) := by
  intro i
  apply sub_eq_zero.mp
  fin_cases i
  · have hc := check_sound (.add (originalGuards ⟨0,by decide⟩)
      (.mul (.int (-1)) (factoredGuards ⟨0,by decide⟩))) 29 2048 [2048] 0 (by decide) ![v,N,Y,X]
    simpa only [eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
  · have hc := check_sound (.add (originalGuards ⟨1,by decide⟩)
      (.mul (.int (-1)) (factoredGuards ⟨1,by decide⟩))) 1 4 [4] 0 (by decide) ![v,N,Y,X]
    simpa only [eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
  · have hc := check_sound (.add (originalGuards ⟨2,by decide⟩)
      (.mul (.int (-1)) (factoredGuards ⟨2,by decide⟩))) 29 2048 [2048] 0 (by decide) ![v,N,Y,X]
    simpa only [eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
  · have hc := check_sound (.add (originalGuards ⟨3,by decide⟩)
      (.mul (.int (-1)) (factoredGuards ⟨3,by decide⟩))) 25 1024 [1024] 0 (by decide) ![v,N,Y,X]
    simpa only [eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
  · have hc := check_sound (.add (originalGuards ⟨4,by decide⟩)
      (.mul (.int (-1)) (factoredGuards ⟨4,by decide⟩))) 1 4 [4] 0 (by decide) ![v,N,Y,X]
    simpa only [eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
  · have hc := check_sound (.add (originalGuards ⟨5,by decide⟩)
      (.mul (.int (-1)) (factoredGuards ⟨5,by decide⟩))) 1 4 [4] 0 (by decide) ![v,N,Y,X]
    simpa only [eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
  · have hc := check_sound (.add (originalGuards ⟨6,by decide⟩)
      (.mul (.int (-1)) (factoredGuards ⟨6,by decide⟩))) 1 4 [4] 0 (by decide) ![v,N,Y,X]
    simpa only [eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
  · have hc := check_sound (.add (originalGuards ⟨7,by decide⟩)
      (.mul (.int (-1)) (factoredGuards ⟨7,by decide⟩))) 1 4 [4] 0 (by decide) ![v,N,Y,X]
    simpa only [eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
  · have hc := check_sound (.add (originalGuards ⟨8,by decide⟩)
      (.mul (.int (-1)) (factoredGuards ⟨8,by decide⟩))) 1 4 [4] 0 (by decide) ![v,N,Y,X]
    simpa only [eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
  · have hc := check_sound (.add (originalGuards ⟨9,by decide⟩)
      (.mul (.int (-1)) (factoredGuards ⟨9,by decide⟩))) 1 4 [4] 0 (by decide) ![v,N,Y,X]
    simpa only [eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
  · have hc := check_sound (.add (originalGuards ⟨10,by decide⟩)
      (.mul (.int (-1)) (factoredGuards ⟨10,by decide⟩))) 1 4 [4] 0 (by decide) ![v,N,Y,X]
    simpa only [eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
  · have hc := check_sound (.add (originalGuards ⟨11,by decide⟩)
      (.mul (.int (-1)) (factoredGuards ⟨11,by decide⟩))) 1 4 [4] 0 (by decide) ![v,N,Y,X]
    simpa only [eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
  · have hc := check_sound (.add (originalGuards ⟨12,by decide⟩)
      (.mul (.int (-1)) (factoredGuards ⟨12,by decide⟩))) 1 4 [4] 0 (by decide) ![v,N,Y,X]
    simpa only [eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
  · have hc := check_sound (.add (originalGuards ⟨13,by decide⟩)
      (.mul (.int (-1)) (factoredGuards ⟨13,by decide⟩))) 1 4 [4] 0 (by decide) ![v,N,Y,X]
    simpa only [eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
  · have hc := check_sound (.add (originalGuards ⟨14,by decide⟩)
      (.mul (.int (-1)) (factoredGuards ⟨14,by decide⟩))) 1 4 [4] 0 (by decide) ![v,N,Y,X]
    simpa only [eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
  · have hc := check_sound (.add (originalGuards ⟨15,by decide⟩)
      (.mul (.int (-1)) (factoredGuards ⟨15,by decide⟩))) 21 256 [256] 0 (by decide) ![v,N,Y,X]
    simpa only [eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
  · have hc := check_sound (.add (originalGuards ⟨16,by decide⟩)
      (.mul (.int (-1)) (factoredGuards ⟨16,by decide⟩))) 1 4 [4] 0 (by decide) ![v,N,Y,X]
    simpa only [eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
  · have hc := check_sound (.add (originalGuards ⟨17,by decide⟩)
      (.mul (.int (-1)) (factoredGuards ⟨17,by decide⟩))) 13 128 [128] 0 (by decide) ![v,N,Y,X]
    simpa only [eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
  · have hc := check_sound (.add (originalGuards ⟨18,by decide⟩)
      (.mul (.int (-1)) (factoredGuards ⟨18,by decide⟩))) 23 512 [512] 0 (by decide) ![v,N,Y,X]
    simpa only [eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
  · have hc := check_sound (.add (originalGuards ⟨19,by decide⟩)
      (.mul (.int (-1)) (factoredGuards ⟨19,by decide⟩))) 1 4 [4] 0 (by decide) ![v,N,Y,X]
    simpa only [eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem factored_ne (v N Y X : K) (h : Regular v N Y X) :
    ∀ i, eval ![v,N,Y,X] (factoredGuards i) ≠ 0 := by
  intro i
  fin_cases i
  · exact g0_ne v N Y X h
  · exact g1_ne v N Y X h
  · exact g0_ne v N Y X h
  · exact g2_ne v N Y X h
  · exact g1_ne v N Y X h
  · exact g1_ne v N Y X h
  · exact g1_ne v N Y X h
  · exact g1_ne v N Y X h
  · exact g1_ne v N Y X h
  · exact g1_ne v N Y X h
  · exact g1_ne v N Y X h
  · exact g1_ne v N Y X h
  · exact g1_ne v N Y X h
  · exact g1_ne v N Y X h
  · exact g1_ne v N Y X h
  · exact g3_ne v N Y X h
  · exact g1_ne v N Y X h
  · exact g4_ne v N Y X h
  · exact g5_ne v N Y X h
  · exact g1_ne v N Y X h
theorem original_common_ne (v N Y X : K) (h : Regular v N Y X) :
    eval ![v,N,Y,X] originalCommon ≠ 0 := by
  have hn := factored_ne v N Y X h 0
  rw [← factor_binding v N Y X 0] at hn
  simpa only [originalGuards,Fin.cases_zero] using hn
theorem original_denominators_ne (v N Y X : K) (h : Regular v N Y X) :
    ∀ i, eval ![v,N,Y,X] (originalDenominatorCircuits i) ≠ 0 := by
  intro i
  have hn := factored_ne v N Y X h i.succ
  rw [← factor_binding v N Y X i.succ] at hn
  simpa only [originalGuards,Fin.cases_succ] using hn
theorem original_scalar_at (v : K) [Ore.QGeneric v] (n k1 k2 : ℕ) (h2 : k2<n) :
    ∑ i, eval ![v,v^n,v^(2*k2),v^(2*k1)] (originalNumeratorCircuits i) /
      eval ![v,v^n,v^(2*k2),v^(2*k1)] (originalDenominatorCircuits i) = 0 := by
  have h := regular_at v n k1 k2 h2
  exact original_rational_algebra _ (original_denominators_ne _ _ _ _ h)
    (original_common_ne _ _ _ _ h)
#print axioms factor_binding
#print axioms original_common_ne
#print axioms original_denominators_ne
#print axioms original_scalar_at
end N3

namespace N22
open FULLINCIDENT_K2_5_C2
def g0 : Expr 4 := (.mul (.mul (.int (1)) (.pow guardR1 1)) (.mul (.pow guardR2 2) (.mul (.pow guardH2 1) (.pow guardI2 1))))
theorem g0_ne (v N Y X : K) (h : Regular v N Y X) : eval ![v,N,Y,X] g0 ≠ 0 := by
  have hn : ((((1 : K)*(eval ![v,N,Y,X] guardR1)^1)*((eval ![v,N,Y,X] guardR2)^2*((eval ![v,N,Y,X] guardH2)^1*(eval ![v,N,Y,X] guardI2)^1)))) ≠ 0 := (mul_ne_zero (mul_ne_zero one_ne_zero (pow_ne_zero 1 (guardR1_ne v N Y X h))) (mul_ne_zero (pow_ne_zero 2 (guardR2_ne v N Y X h)) (mul_ne_zero (pow_ne_zero 1 (guardH2_ne v N Y X h)) (pow_ne_zero 1 (guardI2_ne v N Y X h)))))
  simpa only [g0,eval,Int.cast_neg,Int.cast_one] using hn
def g1 : Expr 4 := (.mul (.mul (.int (1)) (.pow guardR2 1)) (.mul (.pow guardH2 1) (.pow guardI2 1)))
theorem g1_ne (v N Y X : K) (h : Regular v N Y X) : eval ![v,N,Y,X] g1 ≠ 0 := by
  have hn : ((((1 : K)*(eval ![v,N,Y,X] guardR2)^1)*((eval ![v,N,Y,X] guardH2)^1*(eval ![v,N,Y,X] guardI2)^1))) ≠ 0 := (mul_ne_zero (mul_ne_zero one_ne_zero (pow_ne_zero 1 (guardR2_ne v N Y X h))) (mul_ne_zero (pow_ne_zero 1 (guardH2_ne v N Y X h)) (pow_ne_zero 1 (guardI2_ne v N Y X h))))
  simpa only [g1,eval,Int.cast_neg,Int.cast_one] using hn
def g2 : Expr 4 := (.int (1))
theorem g2_ne (v N Y X : K) (h : Regular v N Y X) : eval ![v,N,Y,X] g2 ≠ 0 := by
  have hn : ((1 : K)) ≠ 0 := one_ne_zero
  simpa only [g2,eval,Int.cast_neg,Int.cast_one] using hn
def g3 : Expr 4 := (.mul (.mul (.int (-1)) (.pow guardR1 1)) (.mul (.pow guardR2 2) (.mul (.pow guardH2 1) (.pow guardI2 1))))
theorem g3_ne (v N Y X : K) (h : Regular v N Y X) : eval ![v,N,Y,X] g3 ≠ 0 := by
  have hn : ((((-1 : K)*(eval ![v,N,Y,X] guardR1)^1)*((eval ![v,N,Y,X] guardR2)^2*((eval ![v,N,Y,X] guardH2)^1*(eval ![v,N,Y,X] guardI2)^1)))) ≠ 0 := (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr one_ne_zero) (pow_ne_zero 1 (guardR1_ne v N Y X h))) (mul_ne_zero (pow_ne_zero 2 (guardR2_ne v N Y X h)) (mul_ne_zero (pow_ne_zero 1 (guardH2_ne v N Y X h)) (pow_ne_zero 1 (guardI2_ne v N Y X h)))))
  simpa only [g3,eval,Int.cast_neg,Int.cast_one] using hn
def g4 : Expr 4 := (.mul (.mul (.int (1)) (.pow guardR2 2)) (.mul (.pow guardH2 1) (.pow guardI2 1)))
theorem g4_ne (v N Y X : K) (h : Regular v N Y X) : eval ![v,N,Y,X] g4 ≠ 0 := by
  have hn : ((((1 : K)*(eval ![v,N,Y,X] guardR2)^2)*((eval ![v,N,Y,X] guardH2)^1*(eval ![v,N,Y,X] guardI2)^1))) ≠ 0 := (mul_ne_zero (mul_ne_zero one_ne_zero (pow_ne_zero 2 (guardR2_ne v N Y X h))) (mul_ne_zero (pow_ne_zero 1 (guardH2_ne v N Y X h)) (pow_ne_zero 1 (guardI2_ne v N Y X h))))
  simpa only [g4,eval,Int.cast_neg,Int.cast_one] using hn
def g5 : Expr 4 := (.mul (.mul (.int (-1)) (.pow guardR2 2)) (.mul (.pow guardH2 1) (.pow guardI2 1)))
theorem g5_ne (v N Y X : K) (h : Regular v N Y X) : eval ![v,N,Y,X] g5 ≠ 0 := by
  have hn : ((((-1 : K)*(eval ![v,N,Y,X] guardR2)^2)*((eval ![v,N,Y,X] guardH2)^1*(eval ![v,N,Y,X] guardI2)^1))) ≠ 0 := (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr one_ne_zero) (pow_ne_zero 2 (guardR2_ne v N Y X h))) (mul_ne_zero (pow_ne_zero 1 (guardH2_ne v N Y X h)) (pow_ne_zero 1 (guardI2_ne v N Y X h))))
  simpa only [g5,eval,Int.cast_neg,Int.cast_one] using hn
def originalGuards : Fin 20 → Expr 4 := Fin.cases originalCommon originalDenominatorCircuits
def factoredGuards : Fin 20 → Expr 4 := ![g0, g1, g2, g2, g3, g2, g4, g2, g2, g2, g2, g2, g5, g2, g0, g2, g2, g2, g2, g2]
theorem factor_binding (v N Y X : K) : ∀ i,
    eval ![v,N,Y,X] (originalGuards i)=eval ![v,N,Y,X] (factoredGuards i) := by
  intro i
  apply sub_eq_zero.mp
  fin_cases i
  · have hc := check_sound (.add (originalGuards ⟨0,by decide⟩)
      (.mul (.int (-1)) (factoredGuards ⟨0,by decide⟩))) 11 128 [128] 0 (by decide) ![v,N,Y,X]
    simpa only [eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
  · have hc := check_sound (.add (originalGuards ⟨1,by decide⟩)
      (.mul (.int (-1)) (factoredGuards ⟨1,by decide⟩))) 7 32 [32] 0 (by decide) ![v,N,Y,X]
    simpa only [eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
  · have hc := check_sound (.add (originalGuards ⟨2,by decide⟩)
      (.mul (.int (-1)) (factoredGuards ⟨2,by decide⟩))) 1 4 [4] 0 (by decide) ![v,N,Y,X]
    simpa only [eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
  · have hc := check_sound (.add (originalGuards ⟨3,by decide⟩)
      (.mul (.int (-1)) (factoredGuards ⟨3,by decide⟩))) 1 4 [4] 0 (by decide) ![v,N,Y,X]
    simpa only [eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
  · have hc := check_sound (.add (originalGuards ⟨4,by decide⟩)
      (.mul (.int (-1)) (factoredGuards ⟨4,by decide⟩))) 11 128 [128] 0 (by decide) ![v,N,Y,X]
    simpa only [eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
  · have hc := check_sound (.add (originalGuards ⟨5,by decide⟩)
      (.mul (.int (-1)) (factoredGuards ⟨5,by decide⟩))) 1 4 [4] 0 (by decide) ![v,N,Y,X]
    simpa only [eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
  · have hc := check_sound (.add (originalGuards ⟨6,by decide⟩)
      (.mul (.int (-1)) (factoredGuards ⟨6,by decide⟩))) 9 64 [64] 0 (by decide) ![v,N,Y,X]
    simpa only [eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
  · have hc := check_sound (.add (originalGuards ⟨7,by decide⟩)
      (.mul (.int (-1)) (factoredGuards ⟨7,by decide⟩))) 1 4 [4] 0 (by decide) ![v,N,Y,X]
    simpa only [eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
  · have hc := check_sound (.add (originalGuards ⟨8,by decide⟩)
      (.mul (.int (-1)) (factoredGuards ⟨8,by decide⟩))) 1 4 [4] 0 (by decide) ![v,N,Y,X]
    simpa only [eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
  · have hc := check_sound (.add (originalGuards ⟨9,by decide⟩)
      (.mul (.int (-1)) (factoredGuards ⟨9,by decide⟩))) 1 4 [4] 0 (by decide) ![v,N,Y,X]
    simpa only [eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
  · have hc := check_sound (.add (originalGuards ⟨10,by decide⟩)
      (.mul (.int (-1)) (factoredGuards ⟨10,by decide⟩))) 1 4 [4] 0 (by decide) ![v,N,Y,X]
    simpa only [eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
  · have hc := check_sound (.add (originalGuards ⟨11,by decide⟩)
      (.mul (.int (-1)) (factoredGuards ⟨11,by decide⟩))) 1 4 [4] 0 (by decide) ![v,N,Y,X]
    simpa only [eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
  · have hc := check_sound (.add (originalGuards ⟨12,by decide⟩)
      (.mul (.int (-1)) (factoredGuards ⟨12,by decide⟩))) 9 64 [64] 0 (by decide) ![v,N,Y,X]
    simpa only [eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
  · have hc := check_sound (.add (originalGuards ⟨13,by decide⟩)
      (.mul (.int (-1)) (factoredGuards ⟨13,by decide⟩))) 1 4 [4] 0 (by decide) ![v,N,Y,X]
    simpa only [eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
  · have hc := check_sound (.add (originalGuards ⟨14,by decide⟩)
      (.mul (.int (-1)) (factoredGuards ⟨14,by decide⟩))) 11 128 [128] 0 (by decide) ![v,N,Y,X]
    simpa only [eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
  · have hc := check_sound (.add (originalGuards ⟨15,by decide⟩)
      (.mul (.int (-1)) (factoredGuards ⟨15,by decide⟩))) 1 4 [4] 0 (by decide) ![v,N,Y,X]
    simpa only [eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
  · have hc := check_sound (.add (originalGuards ⟨16,by decide⟩)
      (.mul (.int (-1)) (factoredGuards ⟨16,by decide⟩))) 1 4 [4] 0 (by decide) ![v,N,Y,X]
    simpa only [eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
  · have hc := check_sound (.add (originalGuards ⟨17,by decide⟩)
      (.mul (.int (-1)) (factoredGuards ⟨17,by decide⟩))) 1 4 [4] 0 (by decide) ![v,N,Y,X]
    simpa only [eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
  · have hc := check_sound (.add (originalGuards ⟨18,by decide⟩)
      (.mul (.int (-1)) (factoredGuards ⟨18,by decide⟩))) 1 4 [4] 0 (by decide) ![v,N,Y,X]
    simpa only [eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
  · have hc := check_sound (.add (originalGuards ⟨19,by decide⟩)
      (.mul (.int (-1)) (factoredGuards ⟨19,by decide⟩))) 1 4 [4] 0 (by decide) ![v,N,Y,X]
    simpa only [eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem factored_ne (v N Y X : K) (h : Regular v N Y X) :
    ∀ i, eval ![v,N,Y,X] (factoredGuards i) ≠ 0 := by
  intro i
  fin_cases i
  · exact g0_ne v N Y X h
  · exact g1_ne v N Y X h
  · exact g2_ne v N Y X h
  · exact g2_ne v N Y X h
  · exact g3_ne v N Y X h
  · exact g2_ne v N Y X h
  · exact g4_ne v N Y X h
  · exact g2_ne v N Y X h
  · exact g2_ne v N Y X h
  · exact g2_ne v N Y X h
  · exact g2_ne v N Y X h
  · exact g2_ne v N Y X h
  · exact g5_ne v N Y X h
  · exact g2_ne v N Y X h
  · exact g0_ne v N Y X h
  · exact g2_ne v N Y X h
  · exact g2_ne v N Y X h
  · exact g2_ne v N Y X h
  · exact g2_ne v N Y X h
  · exact g2_ne v N Y X h
theorem original_common_ne (v N Y X : K) (h : Regular v N Y X) :
    eval ![v,N,Y,X] originalCommon ≠ 0 := by
  have hn := factored_ne v N Y X h 0
  rw [← factor_binding v N Y X 0] at hn
  simpa only [originalGuards,Fin.cases_zero] using hn
theorem original_denominators_ne (v N Y X : K) (h : Regular v N Y X) :
    ∀ i, eval ![v,N,Y,X] (originalDenominatorCircuits i) ≠ 0 := by
  intro i
  have hn := factored_ne v N Y X h i.succ
  rw [← factor_binding v N Y X i.succ] at hn
  simpa only [originalGuards,Fin.cases_succ] using hn
theorem original_scalar_at (v : K) [Ore.QGeneric v] (n k1 k2 : ℕ) (h2 : k2<n) :
    ∑ i, eval ![v,v^n,v^(2*k2),v^(2*k1)] (originalNumeratorCircuits i) /
      eval ![v,v^n,v^(2*k2),v^(2*k1)] (originalDenominatorCircuits i) = 0 := by
  have h := regular_at v n k1 k2 h2
  exact original_rational_algebra _ (original_denominators_ne _ _ _ _ h)
    (original_common_ne _ _ _ _ h)
#print axioms factor_binding
#print axioms original_common_ne
#print axioms original_denominators_ne
#print axioms original_scalar_at
end N22

namespace N23
open FULLINCIDENT_K2_5_C3
def g0 : Expr 4 := (.mul (.mul (.int (-1)) (.mul (.pow guardC 1) (.pow guardR1 2))) (.mul (.pow guardR2 2) (.mul (.pow guardH2 1) (.pow guardI2 1))))
theorem g0_ne (v N Y X : K) (h : Regular v N Y X) : eval ![v,N,Y,X] g0 ≠ 0 := by
  have hn : ((((-1 : K)*((eval ![v,N,Y,X] guardC)^1*(eval ![v,N,Y,X] guardR1)^2))*((eval ![v,N,Y,X] guardR2)^2*((eval ![v,N,Y,X] guardH2)^1*(eval ![v,N,Y,X] guardI2)^1)))) ≠ 0 := (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr one_ne_zero) (mul_ne_zero (pow_ne_zero 1 (guardC_ne v N Y X h)) (pow_ne_zero 2 (guardR1_ne v N Y X h)))) (mul_ne_zero (pow_ne_zero 2 (guardR2_ne v N Y X h)) (mul_ne_zero (pow_ne_zero 1 (guardH2_ne v N Y X h)) (pow_ne_zero 1 (guardI2_ne v N Y X h)))))
  simpa only [g0,eval,Int.cast_neg,Int.cast_one] using hn
def g1 : Expr 4 := (.mul (.mul (.int (1)) (.pow guardC 1)) (.mul (.pow guardR2 2) (.mul (.pow guardH2 1) (.pow guardI2 1))))
theorem g1_ne (v N Y X : K) (h : Regular v N Y X) : eval ![v,N,Y,X] g1 ≠ 0 := by
  have hn : ((((1 : K)*(eval ![v,N,Y,X] guardC)^1)*((eval ![v,N,Y,X] guardR2)^2*((eval ![v,N,Y,X] guardH2)^1*(eval ![v,N,Y,X] guardI2)^1)))) ≠ 0 := (mul_ne_zero (mul_ne_zero one_ne_zero (pow_ne_zero 1 (guardC_ne v N Y X h))) (mul_ne_zero (pow_ne_zero 2 (guardR2_ne v N Y X h)) (mul_ne_zero (pow_ne_zero 1 (guardH2_ne v N Y X h)) (pow_ne_zero 1 (guardI2_ne v N Y X h)))))
  simpa only [g1,eval,Int.cast_neg,Int.cast_one] using hn
def g2 : Expr 4 := (.int (1))
theorem g2_ne (v N Y X : K) (h : Regular v N Y X) : eval ![v,N,Y,X] g2 ≠ 0 := by
  have hn : ((1 : K)) ≠ 0 := one_ne_zero
  simpa only [g2,eval,Int.cast_neg,Int.cast_one] using hn
def g3 : Expr 4 := (.mul (.mul (.int (-1)) (.pow guardC 1)) (.mul (.pow guardR2 2) (.mul (.pow guardH2 1) (.pow guardI2 1))))
theorem g3_ne (v N Y X : K) (h : Regular v N Y X) : eval ![v,N,Y,X] g3 ≠ 0 := by
  have hn : ((((-1 : K)*(eval ![v,N,Y,X] guardC)^1)*((eval ![v,N,Y,X] guardR2)^2*((eval ![v,N,Y,X] guardH2)^1*(eval ![v,N,Y,X] guardI2)^1)))) ≠ 0 := (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr one_ne_zero) (pow_ne_zero 1 (guardC_ne v N Y X h))) (mul_ne_zero (pow_ne_zero 2 (guardR2_ne v N Y X h)) (mul_ne_zero (pow_ne_zero 1 (guardH2_ne v N Y X h)) (pow_ne_zero 1 (guardI2_ne v N Y X h)))))
  simpa only [g3,eval,Int.cast_neg,Int.cast_one] using hn
def g4 : Expr 4 := (.mul (.mul (.int (-1)) (.mul (.pow guardC 1) (.pow guardR1 1))) (.mul (.pow guardR2 2) (.mul (.pow guardH2 1) (.pow guardI2 1))))
theorem g4_ne (v N Y X : K) (h : Regular v N Y X) : eval ![v,N,Y,X] g4 ≠ 0 := by
  have hn : ((((-1 : K)*((eval ![v,N,Y,X] guardC)^1*(eval ![v,N,Y,X] guardR1)^1))*((eval ![v,N,Y,X] guardR2)^2*((eval ![v,N,Y,X] guardH2)^1*(eval ![v,N,Y,X] guardI2)^1)))) ≠ 0 := (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr one_ne_zero) (mul_ne_zero (pow_ne_zero 1 (guardC_ne v N Y X h)) (pow_ne_zero 1 (guardR1_ne v N Y X h)))) (mul_ne_zero (pow_ne_zero 2 (guardR2_ne v N Y X h)) (mul_ne_zero (pow_ne_zero 1 (guardH2_ne v N Y X h)) (pow_ne_zero 1 (guardI2_ne v N Y X h)))))
  simpa only [g4,eval,Int.cast_neg,Int.cast_one] using hn
def g5 : Expr 4 := (.mul (.mul (.int (1)) (.mul (.pow guardC 1) (.pow guardR1 2))) (.mul (.pow guardR2 2) (.mul (.pow guardH2 1) (.pow guardI2 1))))
theorem g5_ne (v N Y X : K) (h : Regular v N Y X) : eval ![v,N,Y,X] g5 ≠ 0 := by
  have hn : ((((1 : K)*((eval ![v,N,Y,X] guardC)^1*(eval ![v,N,Y,X] guardR1)^2))*((eval ![v,N,Y,X] guardR2)^2*((eval ![v,N,Y,X] guardH2)^1*(eval ![v,N,Y,X] guardI2)^1)))) ≠ 0 := (mul_ne_zero (mul_ne_zero one_ne_zero (mul_ne_zero (pow_ne_zero 1 (guardC_ne v N Y X h)) (pow_ne_zero 2 (guardR1_ne v N Y X h)))) (mul_ne_zero (pow_ne_zero 2 (guardR2_ne v N Y X h)) (mul_ne_zero (pow_ne_zero 1 (guardH2_ne v N Y X h)) (pow_ne_zero 1 (guardI2_ne v N Y X h)))))
  simpa only [g5,eval,Int.cast_neg,Int.cast_one] using hn
def originalGuards : Fin 20 → Expr 4 := Fin.cases originalCommon originalDenominatorCircuits
def factoredGuards : Fin 20 → Expr 4 := ![g0, g1, g2, g2, g0, g2, g2, g2, g2, g2, g2, g2, g2, g2, g2, g3, g2, g2, g4, g5]
theorem factor_binding (v N Y X : K) : ∀ i,
    eval ![v,N,Y,X] (originalGuards i)=eval ![v,N,Y,X] (factoredGuards i) := by
  intro i
  apply sub_eq_zero.mp
  fin_cases i
  · have hc := check_sound (.add (originalGuards ⟨0,by decide⟩)
      (.mul (.int (-1)) (factoredGuards ⟨0,by decide⟩))) 19 512 [512] 0 (by decide) ![v,N,Y,X]
    simpa only [eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
  · have hc := check_sound (.add (originalGuards ⟨1,by decide⟩)
      (.mul (.int (-1)) (factoredGuards ⟨1,by decide⟩))) 15 128 [128] 0 (by decide) ![v,N,Y,X]
    simpa only [eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
  · have hc := check_sound (.add (originalGuards ⟨2,by decide⟩)
      (.mul (.int (-1)) (factoredGuards ⟨2,by decide⟩))) 1 4 [4] 0 (by decide) ![v,N,Y,X]
    simpa only [eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
  · have hc := check_sound (.add (originalGuards ⟨3,by decide⟩)
      (.mul (.int (-1)) (factoredGuards ⟨3,by decide⟩))) 1 4 [4] 0 (by decide) ![v,N,Y,X]
    simpa only [eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
  · have hc := check_sound (.add (originalGuards ⟨4,by decide⟩)
      (.mul (.int (-1)) (factoredGuards ⟨4,by decide⟩))) 19 512 [512] 0 (by decide) ![v,N,Y,X]
    simpa only [eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
  · have hc := check_sound (.add (originalGuards ⟨5,by decide⟩)
      (.mul (.int (-1)) (factoredGuards ⟨5,by decide⟩))) 1 4 [4] 0 (by decide) ![v,N,Y,X]
    simpa only [eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
  · have hc := check_sound (.add (originalGuards ⟨6,by decide⟩)
      (.mul (.int (-1)) (factoredGuards ⟨6,by decide⟩))) 1 4 [4] 0 (by decide) ![v,N,Y,X]
    simpa only [eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
  · have hc := check_sound (.add (originalGuards ⟨7,by decide⟩)
      (.mul (.int (-1)) (factoredGuards ⟨7,by decide⟩))) 1 4 [4] 0 (by decide) ![v,N,Y,X]
    simpa only [eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
  · have hc := check_sound (.add (originalGuards ⟨8,by decide⟩)
      (.mul (.int (-1)) (factoredGuards ⟨8,by decide⟩))) 1 4 [4] 0 (by decide) ![v,N,Y,X]
    simpa only [eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
  · have hc := check_sound (.add (originalGuards ⟨9,by decide⟩)
      (.mul (.int (-1)) (factoredGuards ⟨9,by decide⟩))) 1 4 [4] 0 (by decide) ![v,N,Y,X]
    simpa only [eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
  · have hc := check_sound (.add (originalGuards ⟨10,by decide⟩)
      (.mul (.int (-1)) (factoredGuards ⟨10,by decide⟩))) 1 4 [4] 0 (by decide) ![v,N,Y,X]
    simpa only [eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
  · have hc := check_sound (.add (originalGuards ⟨11,by decide⟩)
      (.mul (.int (-1)) (factoredGuards ⟨11,by decide⟩))) 1 4 [4] 0 (by decide) ![v,N,Y,X]
    simpa only [eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
  · have hc := check_sound (.add (originalGuards ⟨12,by decide⟩)
      (.mul (.int (-1)) (factoredGuards ⟨12,by decide⟩))) 1 4 [4] 0 (by decide) ![v,N,Y,X]
    simpa only [eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
  · have hc := check_sound (.add (originalGuards ⟨13,by decide⟩)
      (.mul (.int (-1)) (factoredGuards ⟨13,by decide⟩))) 1 4 [4] 0 (by decide) ![v,N,Y,X]
    simpa only [eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
  · have hc := check_sound (.add (originalGuards ⟨14,by decide⟩)
      (.mul (.int (-1)) (factoredGuards ⟨14,by decide⟩))) 1 4 [4] 0 (by decide) ![v,N,Y,X]
    simpa only [eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
  · have hc := check_sound (.add (originalGuards ⟨15,by decide⟩)
      (.mul (.int (-1)) (factoredGuards ⟨15,by decide⟩))) 15 128 [128] 0 (by decide) ![v,N,Y,X]
    simpa only [eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
  · have hc := check_sound (.add (originalGuards ⟨16,by decide⟩)
      (.mul (.int (-1)) (factoredGuards ⟨16,by decide⟩))) 1 4 [4] 0 (by decide) ![v,N,Y,X]
    simpa only [eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
  · have hc := check_sound (.add (originalGuards ⟨17,by decide⟩)
      (.mul (.int (-1)) (factoredGuards ⟨17,by decide⟩))) 1 4 [4] 0 (by decide) ![v,N,Y,X]
    simpa only [eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
  · have hc := check_sound (.add (originalGuards ⟨18,by decide⟩)
      (.mul (.int (-1)) (factoredGuards ⟨18,by decide⟩))) 17 256 [256] 0 (by decide) ![v,N,Y,X]
    simpa only [eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
  · have hc := check_sound (.add (originalGuards ⟨19,by decide⟩)
      (.mul (.int (-1)) (factoredGuards ⟨19,by decide⟩))) 19 512 [512] 0 (by decide) ![v,N,Y,X]
    simpa only [eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem factored_ne (v N Y X : K) (h : Regular v N Y X) :
    ∀ i, eval ![v,N,Y,X] (factoredGuards i) ≠ 0 := by
  intro i
  fin_cases i
  · exact g0_ne v N Y X h
  · exact g1_ne v N Y X h
  · exact g2_ne v N Y X h
  · exact g2_ne v N Y X h
  · exact g0_ne v N Y X h
  · exact g2_ne v N Y X h
  · exact g2_ne v N Y X h
  · exact g2_ne v N Y X h
  · exact g2_ne v N Y X h
  · exact g2_ne v N Y X h
  · exact g2_ne v N Y X h
  · exact g2_ne v N Y X h
  · exact g2_ne v N Y X h
  · exact g2_ne v N Y X h
  · exact g2_ne v N Y X h
  · exact g3_ne v N Y X h
  · exact g2_ne v N Y X h
  · exact g2_ne v N Y X h
  · exact g4_ne v N Y X h
  · exact g5_ne v N Y X h
theorem original_common_ne (v N Y X : K) (h : Regular v N Y X) :
    eval ![v,N,Y,X] originalCommon ≠ 0 := by
  have hn := factored_ne v N Y X h 0
  rw [← factor_binding v N Y X 0] at hn
  simpa only [originalGuards,Fin.cases_zero] using hn
theorem original_denominators_ne (v N Y X : K) (h : Regular v N Y X) :
    ∀ i, eval ![v,N,Y,X] (originalDenominatorCircuits i) ≠ 0 := by
  intro i
  have hn := factored_ne v N Y X h i.succ
  rw [← factor_binding v N Y X i.succ] at hn
  simpa only [originalGuards,Fin.cases_succ] using hn
theorem original_scalar_at (v : K) [Ore.QGeneric v] (n k1 k2 : ℕ) (h2 : k2<n) :
    ∑ i, eval ![v,v^n,v^(2*k2),v^(2*k1)] (originalNumeratorCircuits i) /
      eval ![v,v^n,v^(2*k2),v^(2*k1)] (originalDenominatorCircuits i) = 0 := by
  have h := regular_at v n k1 k2 h2
  exact original_rational_algebra _ (original_denominators_ne _ _ _ _ h)
    (original_common_ne _ _ _ _ h)
#print axioms factor_binding
#print axioms original_common_ne
#print axioms original_denominators_ne
#print axioms original_scalar_at
end N23

end
end JonesRec.Holonomic.FirstK2ScalarGuards811
