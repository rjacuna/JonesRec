import JonesRec.Holonomic.Born23FluxFactors811
import JonesRec.Ore.Check.Ann.A811Born23Scalar.FULLINCIDENT_N_2_C1
import JonesRec.Ore.Check.Ann.A811Born23Scalar.FULLINCIDENT_N_2_C3
import JonesRec.Ore.Check.Ann.A811Born23Scalar.FULLINCIDENT_N_8_C3
import JonesRec.Ore.Check.Ann.A811Born23Scalar.FULLINCIDENT_N_11_C3

/-! Original scalar rational guards, including the actual terminal face.
No nonvanishing assertion is made for the preproduct index guards.
Immutable original source SHA256: 3bc68c589ce36c9d1e9e26a17894436ef7a84833a0ceba903b4a82ea6a5c4d22
Factor producer input SHA256: 8765cfeb0563231ec487526247a71f6afcb742eb1ebd19db9a05c26f7b89a6d0 -/
namespace JonesRec.Holonomic.Born23ScalarGuards811
open Recon.PolynomialCircuit Born23FluxFactors811
open JonesRec.Ore.Check.A811Born23Scalar
noncomputable section
variable {K : Type*} [Field K]
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000000

def guardS : Expr 3 := (.add (.pow (.var 0) 2) (.int (-1)))
theorem guardS_ne (v N X : K) (h : Regular v N X) :
    eval ![v,N,X] guardS ≠ 0 := by
  simpa [guardS, eval, sub_eq_add_neg] using h.quantum

def guardT : Expr 3 := (.add (.mul (.pow (.var 0) 4) (.pow (.var 1) 2)) (.int (-1)))
theorem guardT_ne (v N X : K) (h : Regular v N X) :
    eval ![v,N,X] guardT ≠ 0 := by
  simpa [guardT, eval, sub_eq_add_neg] using h.color2

def guardC : Expr 3 := (.add (.mul (.pow (.var 0) 6) (.pow (.var 1) 4)) (.int (-1)))
theorem guardC_ne (v N X : K) (h : Regular v N X) :
    eval ![v,N,X] guardC ≠ 0 := by
  simpa [guardC, eval, sub_eq_add_neg] using h.odd

def guardJ : Expr 3 := (.add (.mul (.pow (.var 0) 6) (.pow (.var 1) 2)) (.int (-1)))
theorem guardJ_ne (v N X : K) (h : Regular v N X) :
    eval ![v,N,X] guardJ ≠ 0 := by
  simpa [guardJ, eval, sub_eq_add_neg] using h.color3

def guardR : Expr 3 := (.add (.mul (.pow (.var 0) 2) (.var 2)) (.int (-1)))
theorem guardR_ne (v N X : K) (h : Regular v N X) :
    eval ![v,N,X] guardR ≠ 0 := by
  simpa [guardR, eval, sub_eq_add_neg] using h.self

def guardB : Expr 3 := (.add (.mul (.pow (.var 0) 4) (.pow (.var 1) 2)) (.mul (.int (-1)) (.var 2)))
theorem guardB_ne (v N X : K) (h : Regular v N X) :
    eval ![v,N,X] guardB ≠ 0 := by
  simpa [guardB, eval, sub_eq_add_neg] using h.forward

def guardv : Expr 3 := (.var 0)
theorem guardv_ne (v N X : K) (h : Regular v N X) :
    eval ![v,N,X] guardv ≠ 0 := by
  simpa [guardv, eval, sub_eq_add_neg] using h.v_ne

def guardN : Expr 3 := (.var 1)
theorem guardN_ne (v N X : K) (h : Regular v N X) :
    eval ![v,N,X] guardN ≠ 0 := by
  simpa [guardN, eval, sub_eq_add_neg] using h.N_ne

namespace N61
open FULLINCIDENT_N_2_C1
def g0 : Expr 3 := (.mul (.mul (.int (-1)) (.mul (.pow guardT 1) (.pow guardC 1))) (.mul (.pow guardB 1) (.mul (.pow guardv 6) (.pow guardN 2))))
theorem g0_ne (v N X : K) (h : Regular v N X) :
    eval ![v,N,X] g0 ≠ 0 := by
  have hv : ((((-1 : K) * ((eval ![v,N,X] guardT)^1 * (eval ![v,N,X] guardC)^1)) * ((eval ![v,N,X] guardB)^1 * ((eval ![v,N,X] guardv)^6 * (eval ![v,N,X] guardN)^2)))) ≠ 0 := by
    apply_rules [guardS_ne v N X h,guardT_ne v N X h,guardC_ne v N X h,
      guardJ_ne v N X h,guardR_ne v N X h,guardB_ne v N X h,
      guardv_ne v N X h,guardN_ne v N X h,mul_ne_zero,pow_ne_zero,
      neg_ne_zero.mpr,one_ne_zero]
  simpa only [g0, eval, Int.cast_neg, Int.cast_one] using hv

def g1 : Expr 3 := (.int (1))
theorem g1_ne (v N X : K) (h : Regular v N X) :
    eval ![v,N,X] g1 ≠ 0 := by
  have hv : ((1 : K)) ≠ 0 := by
    apply_rules [guardS_ne v N X h,guardT_ne v N X h,guardC_ne v N X h,
      guardJ_ne v N X h,guardR_ne v N X h,guardB_ne v N X h,
      guardv_ne v N X h,guardN_ne v N X h,mul_ne_zero,pow_ne_zero,
      neg_ne_zero.mpr,one_ne_zero]
  simpa only [g1, eval, Int.cast_neg, Int.cast_one] using hv

def g2 : Expr 3 := (.mul (.mul (.int (-1)) (.pow guardT 2)) (.mul (.pow guardC 1) (.mul (.pow guardv 6) (.pow guardN 2))))
theorem g2_ne (v N X : K) (h : Regular v N X) :
    eval ![v,N,X] g2 ≠ 0 := by
  have hv : ((((-1 : K) * (eval ![v,N,X] guardT)^2) * ((eval ![v,N,X] guardC)^1 * ((eval ![v,N,X] guardv)^6 * (eval ![v,N,X] guardN)^2)))) ≠ 0 := by
    apply_rules [guardS_ne v N X h,guardT_ne v N X h,guardC_ne v N X h,
      guardJ_ne v N X h,guardR_ne v N X h,guardB_ne v N X h,
      guardv_ne v N X h,guardN_ne v N X h,mul_ne_zero,pow_ne_zero,
      neg_ne_zero.mpr,one_ne_zero]
  simpa only [g2, eval, Int.cast_neg, Int.cast_one] using hv

def g3 : Expr 3 := (.mul (.mul (.int (-1)) (.mul (.pow guardT 2) (.pow guardC 1))) (.mul (.pow guardB 1) (.mul (.pow guardv 6) (.pow guardN 2))))
theorem g3_ne (v N X : K) (h : Regular v N X) :
    eval ![v,N,X] g3 ≠ 0 := by
  have hv : ((((-1 : K) * ((eval ![v,N,X] guardT)^2 * (eval ![v,N,X] guardC)^1)) * ((eval ![v,N,X] guardB)^1 * ((eval ![v,N,X] guardv)^6 * (eval ![v,N,X] guardN)^2)))) ≠ 0 := by
    apply_rules [guardS_ne v N X h,guardT_ne v N X h,guardC_ne v N X h,
      guardJ_ne v N X h,guardR_ne v N X h,guardB_ne v N X h,
      guardv_ne v N X h,guardN_ne v N X h,mul_ne_zero,pow_ne_zero,
      neg_ne_zero.mpr,one_ne_zero]
  simpa only [g3, eval, Int.cast_neg, Int.cast_one] using hv

def g4 : Expr 3 := (.mul (.mul (.int (1)) (.pow guardT 2)) (.mul (.pow guardC 1) (.pow guardv 4)))
theorem g4_ne (v N X : K) (h : Regular v N X) :
    eval ![v,N,X] g4 ≠ 0 := by
  have hv : ((((1 : K) * (eval ![v,N,X] guardT)^2) * ((eval ![v,N,X] guardC)^1 * (eval ![v,N,X] guardv)^4))) ≠ 0 := by
    apply_rules [guardS_ne v N X h,guardT_ne v N X h,guardC_ne v N X h,
      guardJ_ne v N X h,guardR_ne v N X h,guardB_ne v N X h,
      guardv_ne v N X h,guardN_ne v N X h,mul_ne_zero,pow_ne_zero,
      neg_ne_zero.mpr,one_ne_zero]
  simpa only [g4, eval, Int.cast_neg, Int.cast_one] using hv

def originalGuards : Fin 20 → Expr 4 := Fin.cases originalCommon originalDenominatorCircuits
def factoredGuards : Fin 20 → Expr 3 := ![g3, g0, g1, g2, g1, g1, g3, g1, g1, g4, g1, g1, g1, g1, g1, g1, g1, g1, g1, g1]
theorem factor_binding (v N X : K) : ∀ i,
    eval (atOne ![v,N,X]) (originalGuards i)=eval ![v,N,X] (factoredGuards i) := by
  intro i
  have hsub := substitution_binding ![v,N,X] (originalGuards i)
  rw [← hsub]
  apply sub_eq_zero.mp
  fin_cases i
  · have hc := check_sound (.add (substitute sigma (originalGuards ⟨0, by decide⟩))
      (.mul (.int (-1)) (factoredGuards ⟨0, by decide⟩))) 25 64 [64] 0 (by decide) ![v,N,X]
    simpa only [eval, Int.cast_neg, Int.cast_one, neg_one_mul, sub_eq_add_neg] using hc
  · have hc := check_sound (.add (substitute sigma (originalGuards ⟨1, by decide⟩))
      (.mul (.int (-1)) (factoredGuards ⟨1, by decide⟩))) 21 32 [32] 0 (by decide) ![v,N,X]
    simpa only [eval, Int.cast_neg, Int.cast_one, neg_one_mul, sub_eq_add_neg] using hc
  · have hc := check_sound (.add (substitute sigma (originalGuards ⟨2, by decide⟩))
      (.mul (.int (-1)) (factoredGuards ⟨2, by decide⟩))) 1 4 [4] 0 (by decide) ![v,N,X]
    simpa only [eval, Int.cast_neg, Int.cast_one, neg_one_mul, sub_eq_add_neg] using hc
  · have hc := check_sound (.add (substitute sigma (originalGuards ⟨3, by decide⟩))
      (.mul (.int (-1)) (factoredGuards ⟨3, by decide⟩))) 21 32 [32] 0 (by decide) ![v,N,X]
    simpa only [eval, Int.cast_neg, Int.cast_one, neg_one_mul, sub_eq_add_neg] using hc
  · have hc := check_sound (.add (substitute sigma (originalGuards ⟨4, by decide⟩))
      (.mul (.int (-1)) (factoredGuards ⟨4, by decide⟩))) 1 4 [4] 0 (by decide) ![v,N,X]
    simpa only [eval, Int.cast_neg, Int.cast_one, neg_one_mul, sub_eq_add_neg] using hc
  · have hc := check_sound (.add (substitute sigma (originalGuards ⟨5, by decide⟩))
      (.mul (.int (-1)) (factoredGuards ⟨5, by decide⟩))) 1 4 [4] 0 (by decide) ![v,N,X]
    simpa only [eval, Int.cast_neg, Int.cast_one, neg_one_mul, sub_eq_add_neg] using hc
  · have hc := check_sound (.add (substitute sigma (originalGuards ⟨6, by decide⟩))
      (.mul (.int (-1)) (factoredGuards ⟨6, by decide⟩))) 25 64 [64] 0 (by decide) ![v,N,X]
    simpa only [eval, Int.cast_neg, Int.cast_one, neg_one_mul, sub_eq_add_neg] using hc
  · have hc := check_sound (.add (substitute sigma (originalGuards ⟨7, by decide⟩))
      (.mul (.int (-1)) (factoredGuards ⟨7, by decide⟩))) 1 4 [4] 0 (by decide) ![v,N,X]
    simpa only [eval, Int.cast_neg, Int.cast_one, neg_one_mul, sub_eq_add_neg] using hc
  · have hc := check_sound (.add (substitute sigma (originalGuards ⟨8, by decide⟩))
      (.mul (.int (-1)) (factoredGuards ⟨8, by decide⟩))) 1 4 [4] 0 (by decide) ![v,N,X]
    simpa only [eval, Int.cast_neg, Int.cast_one, neg_one_mul, sub_eq_add_neg] using hc
  · have hc := check_sound (.add (substitute sigma (originalGuards ⟨9, by decide⟩))
      (.mul (.int (-1)) (factoredGuards ⟨9, by decide⟩))) 19 32 [32] 0 (by decide) ![v,N,X]
    simpa only [eval, Int.cast_neg, Int.cast_one, neg_one_mul, sub_eq_add_neg] using hc
  · have hc := check_sound (.add (substitute sigma (originalGuards ⟨10, by decide⟩))
      (.mul (.int (-1)) (factoredGuards ⟨10, by decide⟩))) 1 4 [4] 0 (by decide) ![v,N,X]
    simpa only [eval, Int.cast_neg, Int.cast_one, neg_one_mul, sub_eq_add_neg] using hc
  · have hc := check_sound (.add (substitute sigma (originalGuards ⟨11, by decide⟩))
      (.mul (.int (-1)) (factoredGuards ⟨11, by decide⟩))) 1 4 [4] 0 (by decide) ![v,N,X]
    simpa only [eval, Int.cast_neg, Int.cast_one, neg_one_mul, sub_eq_add_neg] using hc
  · have hc := check_sound (.add (substitute sigma (originalGuards ⟨12, by decide⟩))
      (.mul (.int (-1)) (factoredGuards ⟨12, by decide⟩))) 1 4 [4] 0 (by decide) ![v,N,X]
    simpa only [eval, Int.cast_neg, Int.cast_one, neg_one_mul, sub_eq_add_neg] using hc
  · have hc := check_sound (.add (substitute sigma (originalGuards ⟨13, by decide⟩))
      (.mul (.int (-1)) (factoredGuards ⟨13, by decide⟩))) 1 4 [4] 0 (by decide) ![v,N,X]
    simpa only [eval, Int.cast_neg, Int.cast_one, neg_one_mul, sub_eq_add_neg] using hc
  · have hc := check_sound (.add (substitute sigma (originalGuards ⟨14, by decide⟩))
      (.mul (.int (-1)) (factoredGuards ⟨14, by decide⟩))) 1 4 [4] 0 (by decide) ![v,N,X]
    simpa only [eval, Int.cast_neg, Int.cast_one, neg_one_mul, sub_eq_add_neg] using hc
  · have hc := check_sound (.add (substitute sigma (originalGuards ⟨15, by decide⟩))
      (.mul (.int (-1)) (factoredGuards ⟨15, by decide⟩))) 1 4 [4] 0 (by decide) ![v,N,X]
    simpa only [eval, Int.cast_neg, Int.cast_one, neg_one_mul, sub_eq_add_neg] using hc
  · have hc := check_sound (.add (substitute sigma (originalGuards ⟨16, by decide⟩))
      (.mul (.int (-1)) (factoredGuards ⟨16, by decide⟩))) 1 4 [4] 0 (by decide) ![v,N,X]
    simpa only [eval, Int.cast_neg, Int.cast_one, neg_one_mul, sub_eq_add_neg] using hc
  · have hc := check_sound (.add (substitute sigma (originalGuards ⟨17, by decide⟩))
      (.mul (.int (-1)) (factoredGuards ⟨17, by decide⟩))) 1 4 [4] 0 (by decide) ![v,N,X]
    simpa only [eval, Int.cast_neg, Int.cast_one, neg_one_mul, sub_eq_add_neg] using hc
  · have hc := check_sound (.add (substitute sigma (originalGuards ⟨18, by decide⟩))
      (.mul (.int (-1)) (factoredGuards ⟨18, by decide⟩))) 1 4 [4] 0 (by decide) ![v,N,X]
    simpa only [eval, Int.cast_neg, Int.cast_one, neg_one_mul, sub_eq_add_neg] using hc
  · have hc := check_sound (.add (substitute sigma (originalGuards ⟨19, by decide⟩))
      (.mul (.int (-1)) (factoredGuards ⟨19, by decide⟩))) 1 4 [4] 0 (by decide) ![v,N,X]
    simpa only [eval, Int.cast_neg, Int.cast_one, neg_one_mul, sub_eq_add_neg] using hc
theorem factored_ne (v N X : K) (h : Regular v N X) :
    ∀ i, eval ![v,N,X] (factoredGuards i) ≠ 0 := by
  intro i
  fin_cases i
  · exact g3_ne v N X h
  · exact g0_ne v N X h
  · exact g1_ne v N X h
  · exact g2_ne v N X h
  · exact g1_ne v N X h
  · exact g1_ne v N X h
  · exact g3_ne v N X h
  · exact g1_ne v N X h
  · exact g1_ne v N X h
  · exact g4_ne v N X h
  · exact g1_ne v N X h
  · exact g1_ne v N X h
  · exact g1_ne v N X h
  · exact g1_ne v N X h
  · exact g1_ne v N X h
  · exact g1_ne v N X h
  · exact g1_ne v N X h
  · exact g1_ne v N X h
  · exact g1_ne v N X h
  · exact g1_ne v N X h
theorem original_denominators_ne (v N X : K) (h : Regular v N X) :
    ∀ i, eval (atOne ![v,N,X]) (originalDenominatorCircuits i) ≠ 0 := by
  intro i
  have hb := factor_binding v N X i.succ
  have hn := factored_ne v N X h i.succ
  rw [← hb] at hn
  simpa [originalGuards] using hn
theorem original_common_ne (v N X : K) (h : Regular v N X) :
    eval (atOne ![v,N,X]) originalCommon ≠ 0 := by
  have hb := factor_binding v N X 0
  have hn := factored_ne v N X h 0
  rw [← hb] at hn
  simpa [originalGuards] using hn
#print axioms factor_binding
#print axioms original_denominators_ne
#print axioms original_common_ne
end N61

namespace N63
open FULLINCIDENT_N_2_C3
def g0 : Expr 3 := (.mul (.mul (.int (-1)) (.mul (.pow guardT 1) (.pow guardC 1))) (.mul (.pow guardB 1) (.mul (.pow guardv 6) (.pow guardN 2))))
theorem g0_ne (v N X : K) (h : Regular v N X) :
    eval ![v,N,X] g0 ≠ 0 := by
  have hv : ((((-1 : K) * ((eval ![v,N,X] guardT)^1 * (eval ![v,N,X] guardC)^1)) * ((eval ![v,N,X] guardB)^1 * ((eval ![v,N,X] guardv)^6 * (eval ![v,N,X] guardN)^2)))) ≠ 0 := by
    apply_rules [guardS_ne v N X h,guardT_ne v N X h,guardC_ne v N X h,
      guardJ_ne v N X h,guardR_ne v N X h,guardB_ne v N X h,
      guardv_ne v N X h,guardN_ne v N X h,mul_ne_zero,pow_ne_zero,
      neg_ne_zero.mpr,one_ne_zero]
  simpa only [g0, eval, Int.cast_neg, Int.cast_one] using hv

def g1 : Expr 3 := (.int (1))
theorem g1_ne (v N X : K) (h : Regular v N X) :
    eval ![v,N,X] g1 ≠ 0 := by
  have hv : ((1 : K)) ≠ 0 := by
    apply_rules [guardS_ne v N X h,guardT_ne v N X h,guardC_ne v N X h,
      guardJ_ne v N X h,guardR_ne v N X h,guardB_ne v N X h,
      guardv_ne v N X h,guardN_ne v N X h,mul_ne_zero,pow_ne_zero,
      neg_ne_zero.mpr,one_ne_zero]
  simpa only [g1, eval, Int.cast_neg, Int.cast_one] using hv

def g2 : Expr 3 := (.mul (.mul (.int (1)) (.mul (.pow guardT 2) (.pow guardC 2))) (.mul (.pow guardR 1) (.mul (.pow guardv 8) (.pow guardN 4))))
theorem g2_ne (v N X : K) (h : Regular v N X) :
    eval ![v,N,X] g2 ≠ 0 := by
  have hv : ((((1 : K) * ((eval ![v,N,X] guardT)^2 * (eval ![v,N,X] guardC)^2)) * ((eval ![v,N,X] guardR)^1 * ((eval ![v,N,X] guardv)^8 * (eval ![v,N,X] guardN)^4)))) ≠ 0 := by
    apply_rules [guardS_ne v N X h,guardT_ne v N X h,guardC_ne v N X h,
      guardJ_ne v N X h,guardR_ne v N X h,guardB_ne v N X h,
      guardv_ne v N X h,guardN_ne v N X h,mul_ne_zero,pow_ne_zero,
      neg_ne_zero.mpr,one_ne_zero]
  simpa only [g2, eval, Int.cast_neg, Int.cast_one] using hv

def g3 : Expr 3 := (.mul (.mul (.int (-1)) (.mul (.pow guardS 1) (.pow guardT 1))) (.mul (.mul (.pow guardC 1) (.pow guardR 2)) (.mul (.pow guardv 8) (.pow guardN 6))))
theorem g3_ne (v N X : K) (h : Regular v N X) :
    eval ![v,N,X] g3 ≠ 0 := by
  have hv : ((((-1 : K) * ((eval ![v,N,X] guardS)^1 * (eval ![v,N,X] guardT)^1)) * (((eval ![v,N,X] guardC)^1 * (eval ![v,N,X] guardR)^2) * ((eval ![v,N,X] guardv)^8 * (eval ![v,N,X] guardN)^6)))) ≠ 0 := by
    apply_rules [guardS_ne v N X h,guardT_ne v N X h,guardC_ne v N X h,
      guardJ_ne v N X h,guardR_ne v N X h,guardB_ne v N X h,
      guardv_ne v N X h,guardN_ne v N X h,mul_ne_zero,pow_ne_zero,
      neg_ne_zero.mpr,one_ne_zero]
  simpa only [g3, eval, Int.cast_neg, Int.cast_one] using hv

def g4 : Expr 3 := (.mul (.mul (.int (-1)) (.mul (.pow guardS 1) (.pow guardT 1))) (.mul (.mul (.pow guardC 1) (.pow guardB 1)) (.mul (.pow guardv 8) (.pow guardN 4))))
theorem g4_ne (v N X : K) (h : Regular v N X) :
    eval ![v,N,X] g4 ≠ 0 := by
  have hv : ((((-1 : K) * ((eval ![v,N,X] guardS)^1 * (eval ![v,N,X] guardT)^1)) * (((eval ![v,N,X] guardC)^1 * (eval ![v,N,X] guardB)^1) * ((eval ![v,N,X] guardv)^8 * (eval ![v,N,X] guardN)^4)))) ≠ 0 := by
    apply_rules [guardS_ne v N X h,guardT_ne v N X h,guardC_ne v N X h,
      guardJ_ne v N X h,guardR_ne v N X h,guardB_ne v N X h,
      guardv_ne v N X h,guardN_ne v N X h,mul_ne_zero,pow_ne_zero,
      neg_ne_zero.mpr,one_ne_zero]
  simpa only [g4, eval, Int.cast_neg, Int.cast_one] using hv

def g5 : Expr 3 := (.mul (.mul (.int (-1)) (.mul (.pow guardS 1) (.pow guardT 2))) (.mul (.pow guardC 2) (.mul (.pow guardv 12) (.pow guardN 6))))
theorem g5_ne (v N X : K) (h : Regular v N X) :
    eval ![v,N,X] g5 ≠ 0 := by
  have hv : ((((-1 : K) * ((eval ![v,N,X] guardS)^1 * (eval ![v,N,X] guardT)^2)) * ((eval ![v,N,X] guardC)^2 * ((eval ![v,N,X] guardv)^12 * (eval ![v,N,X] guardN)^6)))) ≠ 0 := by
    apply_rules [guardS_ne v N X h,guardT_ne v N X h,guardC_ne v N X h,
      guardJ_ne v N X h,guardR_ne v N X h,guardB_ne v N X h,
      guardv_ne v N X h,guardN_ne v N X h,mul_ne_zero,pow_ne_zero,
      neg_ne_zero.mpr,one_ne_zero]
  simpa only [g5, eval, Int.cast_neg, Int.cast_one] using hv

def g6 : Expr 3 := (.mul (.mul (.int (1)) (.mul (.pow guardS 1) (.pow guardT 1))) (.mul (.mul (.pow guardC 2) (.pow guardR 1)) (.mul (.pow guardv 12) (.pow guardN 6))))
theorem g6_ne (v N X : K) (h : Regular v N X) :
    eval ![v,N,X] g6 ≠ 0 := by
  have hv : ((((1 : K) * ((eval ![v,N,X] guardS)^1 * (eval ![v,N,X] guardT)^1)) * (((eval ![v,N,X] guardC)^2 * (eval ![v,N,X] guardR)^1) * ((eval ![v,N,X] guardv)^12 * (eval ![v,N,X] guardN)^6)))) ≠ 0 := by
    apply_rules [guardS_ne v N X h,guardT_ne v N X h,guardC_ne v N X h,
      guardJ_ne v N X h,guardR_ne v N X h,guardB_ne v N X h,
      guardv_ne v N X h,guardN_ne v N X h,mul_ne_zero,pow_ne_zero,
      neg_ne_zero.mpr,one_ne_zero]
  simpa only [g6, eval, Int.cast_neg, Int.cast_one] using hv

def g7 : Expr 3 := (.mul (.mul (.int (-1)) (.mul (.pow guardS 1) (.pow guardT 1))) (.mul (.mul (.pow guardC 1) (.pow guardR 2)) (.mul (.pow guardv 12) (.pow guardN 6))))
theorem g7_ne (v N X : K) (h : Regular v N X) :
    eval ![v,N,X] g7 ≠ 0 := by
  have hv : ((((-1 : K) * ((eval ![v,N,X] guardS)^1 * (eval ![v,N,X] guardT)^1)) * (((eval ![v,N,X] guardC)^1 * (eval ![v,N,X] guardR)^2) * ((eval ![v,N,X] guardv)^12 * (eval ![v,N,X] guardN)^6)))) ≠ 0 := by
    apply_rules [guardS_ne v N X h,guardT_ne v N X h,guardC_ne v N X h,
      guardJ_ne v N X h,guardR_ne v N X h,guardB_ne v N X h,
      guardv_ne v N X h,guardN_ne v N X h,mul_ne_zero,pow_ne_zero,
      neg_ne_zero.mpr,one_ne_zero]
  simpa only [g7, eval, Int.cast_neg, Int.cast_one] using hv

def g8 : Expr 3 := (.mul (.mul (.mul (.int (-1)) (.pow guardS 1)) (.mul (.pow guardT 2) (.pow guardC 2))) (.mul (.mul (.pow guardR 2) (.pow guardB 1)) (.mul (.pow guardv 12) (.pow guardN 6))))
theorem g8_ne (v N X : K) (h : Regular v N X) :
    eval ![v,N,X] g8 ≠ 0 := by
  have hv : (((((-1 : K) * (eval ![v,N,X] guardS)^1) * ((eval ![v,N,X] guardT)^2 * (eval ![v,N,X] guardC)^2)) * (((eval ![v,N,X] guardR)^2 * (eval ![v,N,X] guardB)^1) * ((eval ![v,N,X] guardv)^12 * (eval ![v,N,X] guardN)^6)))) ≠ 0 := by
    apply_rules [guardS_ne v N X h,guardT_ne v N X h,guardC_ne v N X h,
      guardJ_ne v N X h,guardR_ne v N X h,guardB_ne v N X h,
      guardv_ne v N X h,guardN_ne v N X h,mul_ne_zero,pow_ne_zero,
      neg_ne_zero.mpr,one_ne_zero]
  simpa only [g8, eval, Int.cast_neg, Int.cast_one] using hv

def originalGuards : Fin 20 → Expr 4 := Fin.cases originalCommon originalDenominatorCircuits
def factoredGuards : Fin 20 → Expr 3 := ![g8, g0, g1, g2, g1, g3, g4, g1, g1, g1, g1, g1, g1, g1, g1, g5, g1, g1, g6, g7]
theorem factor_binding (v N X : K) : ∀ i,
    eval (atOne ![v,N,X]) (originalGuards i)=eval ![v,N,X] (factoredGuards i) := by
  intro i
  have hsub := substitution_binding ![v,N,X] (originalGuards i)
  rw [← hsub]
  apply sub_eq_zero.mp
  fin_cases i
  · have hc := check_sound (.add (substitute sigma (originalGuards ⟨0, by decide⟩))
      (.mul (.int (-1)) (factoredGuards ⟨0, by decide⟩))) 43 1024 [1024] 0 (by decide) ![v,N,X]
    simpa only [eval, Int.cast_neg, Int.cast_one, neg_one_mul, sub_eq_add_neg] using hc
  · have hc := check_sound (.add (substitute sigma (originalGuards ⟨1, by decide⟩))
      (.mul (.int (-1)) (factoredGuards ⟨1, by decide⟩))) 21 32 [32] 0 (by decide) ![v,N,X]
    simpa only [eval, Int.cast_neg, Int.cast_one, neg_one_mul, sub_eq_add_neg] using hc
  · have hc := check_sound (.add (substitute sigma (originalGuards ⟨2, by decide⟩))
      (.mul (.int (-1)) (factoredGuards ⟨2, by decide⟩))) 1 4 [4] 0 (by decide) ![v,N,X]
    simpa only [eval, Int.cast_neg, Int.cast_one, neg_one_mul, sub_eq_add_neg] using hc
  · have hc := check_sound (.add (substitute sigma (originalGuards ⟨3, by decide⟩))
      (.mul (.int (-1)) (factoredGuards ⟨3, by decide⟩))) 31 128 [128] 0 (by decide) ![v,N,X]
    simpa only [eval, Int.cast_neg, Int.cast_one, neg_one_mul, sub_eq_add_neg] using hc
  · have hc := check_sound (.add (substitute sigma (originalGuards ⟨4, by decide⟩))
      (.mul (.int (-1)) (factoredGuards ⟨4, by decide⟩))) 1 4 [4] 0 (by decide) ![v,N,X]
    simpa only [eval, Int.cast_neg, Int.cast_one, neg_one_mul, sub_eq_add_neg] using hc
  · have hc := check_sound (.add (substitute sigma (originalGuards ⟨5, by decide⟩))
      (.mul (.int (-1)) (factoredGuards ⟨5, by decide⟩))) 25 128 [128] 0 (by decide) ![v,N,X]
    simpa only [eval, Int.cast_neg, Int.cast_one, neg_one_mul, sub_eq_add_neg] using hc
  · have hc := check_sound (.add (substitute sigma (originalGuards ⟨6, by decide⟩))
      (.mul (.int (-1)) (factoredGuards ⟨6, by decide⟩))) 25 64 [64] 0 (by decide) ![v,N,X]
    simpa only [eval, Int.cast_neg, Int.cast_one, neg_one_mul, sub_eq_add_neg] using hc
  · have hc := check_sound (.add (substitute sigma (originalGuards ⟨7, by decide⟩))
      (.mul (.int (-1)) (factoredGuards ⟨7, by decide⟩))) 1 4 [4] 0 (by decide) ![v,N,X]
    simpa only [eval, Int.cast_neg, Int.cast_one, neg_one_mul, sub_eq_add_neg] using hc
  · have hc := check_sound (.add (substitute sigma (originalGuards ⟨8, by decide⟩))
      (.mul (.int (-1)) (factoredGuards ⟨8, by decide⟩))) 1 4 [4] 0 (by decide) ![v,N,X]
    simpa only [eval, Int.cast_neg, Int.cast_one, neg_one_mul, sub_eq_add_neg] using hc
  · have hc := check_sound (.add (substitute sigma (originalGuards ⟨9, by decide⟩))
      (.mul (.int (-1)) (factoredGuards ⟨9, by decide⟩))) 1 4 [4] 0 (by decide) ![v,N,X]
    simpa only [eval, Int.cast_neg, Int.cast_one, neg_one_mul, sub_eq_add_neg] using hc
  · have hc := check_sound (.add (substitute sigma (originalGuards ⟨10, by decide⟩))
      (.mul (.int (-1)) (factoredGuards ⟨10, by decide⟩))) 1 4 [4] 0 (by decide) ![v,N,X]
    simpa only [eval, Int.cast_neg, Int.cast_one, neg_one_mul, sub_eq_add_neg] using hc
  · have hc := check_sound (.add (substitute sigma (originalGuards ⟨11, by decide⟩))
      (.mul (.int (-1)) (factoredGuards ⟨11, by decide⟩))) 1 4 [4] 0 (by decide) ![v,N,X]
    simpa only [eval, Int.cast_neg, Int.cast_one, neg_one_mul, sub_eq_add_neg] using hc
  · have hc := check_sound (.add (substitute sigma (originalGuards ⟨12, by decide⟩))
      (.mul (.int (-1)) (factoredGuards ⟨12, by decide⟩))) 1 4 [4] 0 (by decide) ![v,N,X]
    simpa only [eval, Int.cast_neg, Int.cast_one, neg_one_mul, sub_eq_add_neg] using hc
  · have hc := check_sound (.add (substitute sigma (originalGuards ⟨13, by decide⟩))
      (.mul (.int (-1)) (factoredGuards ⟨13, by decide⟩))) 1 4 [4] 0 (by decide) ![v,N,X]
    simpa only [eval, Int.cast_neg, Int.cast_one, neg_one_mul, sub_eq_add_neg] using hc
  · have hc := check_sound (.add (substitute sigma (originalGuards ⟨14, by decide⟩))
      (.mul (.int (-1)) (factoredGuards ⟨14, by decide⟩))) 1 4 [4] 0 (by decide) ![v,N,X]
    simpa only [eval, Int.cast_neg, Int.cast_one, neg_one_mul, sub_eq_add_neg] using hc
  · have hc := check_sound (.add (substitute sigma (originalGuards ⟨15, by decide⟩))
      (.mul (.int (-1)) (factoredGuards ⟨15, by decide⟩))) 35 128 [128] 0 (by decide) ![v,N,X]
    simpa only [eval, Int.cast_neg, Int.cast_one, neg_one_mul, sub_eq_add_neg] using hc
  · have hc := check_sound (.add (substitute sigma (originalGuards ⟨16, by decide⟩))
      (.mul (.int (-1)) (factoredGuards ⟨16, by decide⟩))) 1 4 [4] 0 (by decide) ![v,N,X]
    simpa only [eval, Int.cast_neg, Int.cast_one, neg_one_mul, sub_eq_add_neg] using hc
  · have hc := check_sound (.add (substitute sigma (originalGuards ⟨17, by decide⟩))
      (.mul (.int (-1)) (factoredGuards ⟨17, by decide⟩))) 1 4 [4] 0 (by decide) ![v,N,X]
    simpa only [eval, Int.cast_neg, Int.cast_one, neg_one_mul, sub_eq_add_neg] using hc
  · have hc := check_sound (.add (substitute sigma (originalGuards ⟨18, by decide⟩))
      (.mul (.int (-1)) (factoredGuards ⟨18, by decide⟩))) 33 128 [128] 0 (by decide) ![v,N,X]
    simpa only [eval, Int.cast_neg, Int.cast_one, neg_one_mul, sub_eq_add_neg] using hc
  · have hc := check_sound (.add (substitute sigma (originalGuards ⟨19, by decide⟩))
      (.mul (.int (-1)) (factoredGuards ⟨19, by decide⟩))) 29 128 [128] 0 (by decide) ![v,N,X]
    simpa only [eval, Int.cast_neg, Int.cast_one, neg_one_mul, sub_eq_add_neg] using hc
theorem factored_ne (v N X : K) (h : Regular v N X) :
    ∀ i, eval ![v,N,X] (factoredGuards i) ≠ 0 := by
  intro i
  fin_cases i
  · exact g8_ne v N X h
  · exact g0_ne v N X h
  · exact g1_ne v N X h
  · exact g2_ne v N X h
  · exact g1_ne v N X h
  · exact g3_ne v N X h
  · exact g4_ne v N X h
  · exact g1_ne v N X h
  · exact g1_ne v N X h
  · exact g1_ne v N X h
  · exact g1_ne v N X h
  · exact g1_ne v N X h
  · exact g1_ne v N X h
  · exact g1_ne v N X h
  · exact g1_ne v N X h
  · exact g5_ne v N X h
  · exact g1_ne v N X h
  · exact g1_ne v N X h
  · exact g6_ne v N X h
  · exact g7_ne v N X h
theorem original_denominators_ne (v N X : K) (h : Regular v N X) :
    ∀ i, eval (atOne ![v,N,X]) (originalDenominatorCircuits i) ≠ 0 := by
  intro i
  have hb := factor_binding v N X i.succ
  have hn := factored_ne v N X h i.succ
  rw [← hb] at hn
  simpa [originalGuards] using hn
theorem original_common_ne (v N X : K) (h : Regular v N X) :
    eval (atOne ![v,N,X]) originalCommon ≠ 0 := by
  have hb := factor_binding v N X 0
  have hn := factored_ne v N X h 0
  rw [← hb] at hn
  simpa [originalGuards] using hn
#print axioms factor_binding
#print axioms original_denominators_ne
#print axioms original_common_ne
end N63

namespace N87
open FULLINCIDENT_N_8_C3
def g0 : Expr 3 := (.mul (.mul (.int (1)) (.pow guardT 1)) (.mul (.pow guardC 2) (.pow guardB 2)))
theorem g0_ne (v N X : K) (h : Regular v N X) :
    eval ![v,N,X] g0 ≠ 0 := by
  have hv : ((((1 : K) * (eval ![v,N,X] guardT)^1) * ((eval ![v,N,X] guardC)^2 * (eval ![v,N,X] guardB)^2))) ≠ 0 := by
    apply_rules [guardS_ne v N X h,guardT_ne v N X h,guardC_ne v N X h,
      guardJ_ne v N X h,guardR_ne v N X h,guardB_ne v N X h,
      guardv_ne v N X h,guardN_ne v N X h,mul_ne_zero,pow_ne_zero,
      neg_ne_zero.mpr,one_ne_zero]
  simpa only [g0, eval, Int.cast_neg, Int.cast_one] using hv

def g1 : Expr 3 := (.int (1))
theorem g1_ne (v N X : K) (h : Regular v N X) :
    eval ![v,N,X] g1 ≠ 0 := by
  have hv : ((1 : K)) ≠ 0 := by
    apply_rules [guardS_ne v N X h,guardT_ne v N X h,guardC_ne v N X h,
      guardJ_ne v N X h,guardR_ne v N X h,guardB_ne v N X h,
      guardv_ne v N X h,guardN_ne v N X h,mul_ne_zero,pow_ne_zero,
      neg_ne_zero.mpr,one_ne_zero]
  simpa only [g1, eval, Int.cast_neg, Int.cast_one] using hv

def g2 : Expr 3 := (.mul (.mul (.int (1)) (.mul (.pow guardS 2) (.pow guardT 1))) (.mul (.mul (.pow guardC 2) (.pow guardR 2)) (.mul (.pow guardv 4) (.pow guardN 4))))
theorem g2_ne (v N X : K) (h : Regular v N X) :
    eval ![v,N,X] g2 ≠ 0 := by
  have hv : ((((1 : K) * ((eval ![v,N,X] guardS)^2 * (eval ![v,N,X] guardT)^1)) * (((eval ![v,N,X] guardC)^2 * (eval ![v,N,X] guardR)^2) * ((eval ![v,N,X] guardv)^4 * (eval ![v,N,X] guardN)^4)))) ≠ 0 := by
    apply_rules [guardS_ne v N X h,guardT_ne v N X h,guardC_ne v N X h,
      guardJ_ne v N X h,guardR_ne v N X h,guardB_ne v N X h,
      guardv_ne v N X h,guardN_ne v N X h,mul_ne_zero,pow_ne_zero,
      neg_ne_zero.mpr,one_ne_zero]
  simpa only [g2, eval, Int.cast_neg, Int.cast_one] using hv

def g3 : Expr 3 := (.mul (.mul (.int (1)) (.mul (.pow guardS 2) (.pow guardT 1))) (.mul (.mul (.pow guardC 2) (.pow guardB 2)) (.mul (.pow guardv 4) (.pow guardN 2))))
theorem g3_ne (v N X : K) (h : Regular v N X) :
    eval ![v,N,X] g3 ≠ 0 := by
  have hv : ((((1 : K) * ((eval ![v,N,X] guardS)^2 * (eval ![v,N,X] guardT)^1)) * (((eval ![v,N,X] guardC)^2 * (eval ![v,N,X] guardB)^2) * ((eval ![v,N,X] guardv)^4 * (eval ![v,N,X] guardN)^2)))) ≠ 0 := by
    apply_rules [guardS_ne v N X h,guardT_ne v N X h,guardC_ne v N X h,
      guardJ_ne v N X h,guardR_ne v N X h,guardB_ne v N X h,
      guardv_ne v N X h,guardN_ne v N X h,mul_ne_zero,pow_ne_zero,
      neg_ne_zero.mpr,one_ne_zero]
  simpa only [g3, eval, Int.cast_neg, Int.cast_one] using hv

def g4 : Expr 3 := (.mul (.mul (.int (1)) (.mul (.pow guardS 2) (.pow guardT 1))) (.mul (.pow guardC 2) (.mul (.pow guardv 8) (.pow guardN 4))))
theorem g4_ne (v N X : K) (h : Regular v N X) :
    eval ![v,N,X] g4 ≠ 0 := by
  have hv : ((((1 : K) * ((eval ![v,N,X] guardS)^2 * (eval ![v,N,X] guardT)^1)) * ((eval ![v,N,X] guardC)^2 * ((eval ![v,N,X] guardv)^8 * (eval ![v,N,X] guardN)^4)))) ≠ 0 := by
    apply_rules [guardS_ne v N X h,guardT_ne v N X h,guardC_ne v N X h,
      guardJ_ne v N X h,guardR_ne v N X h,guardB_ne v N X h,
      guardv_ne v N X h,guardN_ne v N X h,mul_ne_zero,pow_ne_zero,
      neg_ne_zero.mpr,one_ne_zero]
  simpa only [g4, eval, Int.cast_neg, Int.cast_one] using hv

def g5 : Expr 3 := (.mul (.mul (.int (1)) (.mul (.pow guardS 2) (.pow guardT 1))) (.mul (.mul (.pow guardC 2) (.pow guardR 1)) (.mul (.pow guardv 8) (.pow guardN 4))))
theorem g5_ne (v N X : K) (h : Regular v N X) :
    eval ![v,N,X] g5 ≠ 0 := by
  have hv : ((((1 : K) * ((eval ![v,N,X] guardS)^2 * (eval ![v,N,X] guardT)^1)) * (((eval ![v,N,X] guardC)^2 * (eval ![v,N,X] guardR)^1) * ((eval ![v,N,X] guardv)^8 * (eval ![v,N,X] guardN)^4)))) ≠ 0 := by
    apply_rules [guardS_ne v N X h,guardT_ne v N X h,guardC_ne v N X h,
      guardJ_ne v N X h,guardR_ne v N X h,guardB_ne v N X h,
      guardv_ne v N X h,guardN_ne v N X h,mul_ne_zero,pow_ne_zero,
      neg_ne_zero.mpr,one_ne_zero]
  simpa only [g5, eval, Int.cast_neg, Int.cast_one] using hv

def g6 : Expr 3 := (.mul (.mul (.int (-1)) (.mul (.pow guardS 2) (.pow guardT 1))) (.mul (.mul (.pow guardC 2) (.pow guardR 2)) (.mul (.pow guardv 8) (.pow guardN 4))))
theorem g6_ne (v N X : K) (h : Regular v N X) :
    eval ![v,N,X] g6 ≠ 0 := by
  have hv : ((((-1 : K) * ((eval ![v,N,X] guardS)^2 * (eval ![v,N,X] guardT)^1)) * (((eval ![v,N,X] guardC)^2 * (eval ![v,N,X] guardR)^2) * ((eval ![v,N,X] guardv)^8 * (eval ![v,N,X] guardN)^4)))) ≠ 0 := by
    apply_rules [guardS_ne v N X h,guardT_ne v N X h,guardC_ne v N X h,
      guardJ_ne v N X h,guardR_ne v N X h,guardB_ne v N X h,
      guardv_ne v N X h,guardN_ne v N X h,mul_ne_zero,pow_ne_zero,
      neg_ne_zero.mpr,one_ne_zero]
  simpa only [g6, eval, Int.cast_neg, Int.cast_one] using hv

def g7 : Expr 3 := (.mul (.mul (.mul (.int (-1)) (.pow guardS 2)) (.mul (.pow guardT 1) (.pow guardC 2))) (.mul (.mul (.pow guardR 2) (.pow guardB 2)) (.mul (.pow guardv 8) (.pow guardN 4))))
theorem g7_ne (v N X : K) (h : Regular v N X) :
    eval ![v,N,X] g7 ≠ 0 := by
  have hv : (((((-1 : K) * (eval ![v,N,X] guardS)^2) * ((eval ![v,N,X] guardT)^1 * (eval ![v,N,X] guardC)^2)) * (((eval ![v,N,X] guardR)^2 * (eval ![v,N,X] guardB)^2) * ((eval ![v,N,X] guardv)^8 * (eval ![v,N,X] guardN)^4)))) ≠ 0 := by
    apply_rules [guardS_ne v N X h,guardT_ne v N X h,guardC_ne v N X h,
      guardJ_ne v N X h,guardR_ne v N X h,guardB_ne v N X h,
      guardv_ne v N X h,guardN_ne v N X h,mul_ne_zero,pow_ne_zero,
      neg_ne_zero.mpr,one_ne_zero]
  simpa only [g7, eval, Int.cast_neg, Int.cast_one] using hv

def originalGuards : Fin 20 → Expr 4 := Fin.cases originalCommon originalDenominatorCircuits
def factoredGuards : Fin 20 → Expr 3 := ![g7, g0, g1, g1, g1, g2, g3, g1, g1, g1, g1, g1, g1, g1, g1, g4, g1, g1, g5, g6]
theorem factor_binding (v N X : K) : ∀ i,
    eval (atOne ![v,N,X]) (originalGuards i)=eval ![v,N,X] (factoredGuards i) := by
  intro i
  have hsub := substitution_binding ![v,N,X] (originalGuards i)
  rw [← hsub]
  apply sub_eq_zero.mp
  fin_cases i
  · have hc := check_sound (.add (substitute sigma (originalGuards ⟨0, by decide⟩))
      (.mul (.int (-1)) (factoredGuards ⟨0, by decide⟩))) 41 2048 [2048] 0 (by decide) ![v,N,X]
    simpa only [eval, Int.cast_neg, Int.cast_one, neg_one_mul, sub_eq_add_neg] using hc
  · have hc := check_sound (.add (substitute sigma (originalGuards ⟨1, by decide⟩))
      (.mul (.int (-1)) (factoredGuards ⟨1, by decide⟩))) 25 128 [128] 0 (by decide) ![v,N,X]
    simpa only [eval, Int.cast_neg, Int.cast_one, neg_one_mul, sub_eq_add_neg] using hc
  · have hc := check_sound (.add (substitute sigma (originalGuards ⟨2, by decide⟩))
      (.mul (.int (-1)) (factoredGuards ⟨2, by decide⟩))) 1 4 [4] 0 (by decide) ![v,N,X]
    simpa only [eval, Int.cast_neg, Int.cast_one, neg_one_mul, sub_eq_add_neg] using hc
  · have hc := check_sound (.add (substitute sigma (originalGuards ⟨3, by decide⟩))
      (.mul (.int (-1)) (factoredGuards ⟨3, by decide⟩))) 1 4 [4] 0 (by decide) ![v,N,X]
    simpa only [eval, Int.cast_neg, Int.cast_one, neg_one_mul, sub_eq_add_neg] using hc
  · have hc := check_sound (.add (substitute sigma (originalGuards ⟨4, by decide⟩))
      (.mul (.int (-1)) (factoredGuards ⟨4, by decide⟩))) 1 4 [4] 0 (by decide) ![v,N,X]
    simpa only [eval, Int.cast_neg, Int.cast_one, neg_one_mul, sub_eq_add_neg] using hc
  · have hc := check_sound (.add (substitute sigma (originalGuards ⟨5, by decide⟩))
      (.mul (.int (-1)) (factoredGuards ⟨5, by decide⟩))) 29 512 [512] 0 (by decide) ![v,N,X]
    simpa only [eval, Int.cast_neg, Int.cast_one, neg_one_mul, sub_eq_add_neg] using hc
  · have hc := check_sound (.add (substitute sigma (originalGuards ⟨6, by decide⟩))
      (.mul (.int (-1)) (factoredGuards ⟨6, by decide⟩))) 33 512 [512] 0 (by decide) ![v,N,X]
    simpa only [eval, Int.cast_neg, Int.cast_one, neg_one_mul, sub_eq_add_neg] using hc
  · have hc := check_sound (.add (substitute sigma (originalGuards ⟨7, by decide⟩))
      (.mul (.int (-1)) (factoredGuards ⟨7, by decide⟩))) 1 4 [4] 0 (by decide) ![v,N,X]
    simpa only [eval, Int.cast_neg, Int.cast_one, neg_one_mul, sub_eq_add_neg] using hc
  · have hc := check_sound (.add (substitute sigma (originalGuards ⟨8, by decide⟩))
      (.mul (.int (-1)) (factoredGuards ⟨8, by decide⟩))) 1 4 [4] 0 (by decide) ![v,N,X]
    simpa only [eval, Int.cast_neg, Int.cast_one, neg_one_mul, sub_eq_add_neg] using hc
  · have hc := check_sound (.add (substitute sigma (originalGuards ⟨9, by decide⟩))
      (.mul (.int (-1)) (factoredGuards ⟨9, by decide⟩))) 1 4 [4] 0 (by decide) ![v,N,X]
    simpa only [eval, Int.cast_neg, Int.cast_one, neg_one_mul, sub_eq_add_neg] using hc
  · have hc := check_sound (.add (substitute sigma (originalGuards ⟨10, by decide⟩))
      (.mul (.int (-1)) (factoredGuards ⟨10, by decide⟩))) 1 4 [4] 0 (by decide) ![v,N,X]
    simpa only [eval, Int.cast_neg, Int.cast_one, neg_one_mul, sub_eq_add_neg] using hc
  · have hc := check_sound (.add (substitute sigma (originalGuards ⟨11, by decide⟩))
      (.mul (.int (-1)) (factoredGuards ⟨11, by decide⟩))) 1 4 [4] 0 (by decide) ![v,N,X]
    simpa only [eval, Int.cast_neg, Int.cast_one, neg_one_mul, sub_eq_add_neg] using hc
  · have hc := check_sound (.add (substitute sigma (originalGuards ⟨12, by decide⟩))
      (.mul (.int (-1)) (factoredGuards ⟨12, by decide⟩))) 1 4 [4] 0 (by decide) ![v,N,X]
    simpa only [eval, Int.cast_neg, Int.cast_one, neg_one_mul, sub_eq_add_neg] using hc
  · have hc := check_sound (.add (substitute sigma (originalGuards ⟨13, by decide⟩))
      (.mul (.int (-1)) (factoredGuards ⟨13, by decide⟩))) 1 4 [4] 0 (by decide) ![v,N,X]
    simpa only [eval, Int.cast_neg, Int.cast_one, neg_one_mul, sub_eq_add_neg] using hc
  · have hc := check_sound (.add (substitute sigma (originalGuards ⟨14, by decide⟩))
      (.mul (.int (-1)) (factoredGuards ⟨14, by decide⟩))) 1 4 [4] 0 (by decide) ![v,N,X]
    simpa only [eval, Int.cast_neg, Int.cast_one, neg_one_mul, sub_eq_add_neg] using hc
  · have hc := check_sound (.add (substitute sigma (originalGuards ⟨15, by decide⟩))
      (.mul (.int (-1)) (factoredGuards ⟨15, by decide⟩))) 29 128 [128] 0 (by decide) ![v,N,X]
    simpa only [eval, Int.cast_neg, Int.cast_one, neg_one_mul, sub_eq_add_neg] using hc
  · have hc := check_sound (.add (substitute sigma (originalGuards ⟨16, by decide⟩))
      (.mul (.int (-1)) (factoredGuards ⟨16, by decide⟩))) 1 4 [4] 0 (by decide) ![v,N,X]
    simpa only [eval, Int.cast_neg, Int.cast_one, neg_one_mul, sub_eq_add_neg] using hc
  · have hc := check_sound (.add (substitute sigma (originalGuards ⟨17, by decide⟩))
      (.mul (.int (-1)) (factoredGuards ⟨17, by decide⟩))) 1 4 [4] 0 (by decide) ![v,N,X]
    simpa only [eval, Int.cast_neg, Int.cast_one, neg_one_mul, sub_eq_add_neg] using hc
  · have hc := check_sound (.add (substitute sigma (originalGuards ⟨18, by decide⟩))
      (.mul (.int (-1)) (factoredGuards ⟨18, by decide⟩))) 31 256 [256] 0 (by decide) ![v,N,X]
    simpa only [eval, Int.cast_neg, Int.cast_one, neg_one_mul, sub_eq_add_neg] using hc
  · have hc := check_sound (.add (substitute sigma (originalGuards ⟨19, by decide⟩))
      (.mul (.int (-1)) (factoredGuards ⟨19, by decide⟩))) 33 512 [512] 0 (by decide) ![v,N,X]
    simpa only [eval, Int.cast_neg, Int.cast_one, neg_one_mul, sub_eq_add_neg] using hc
theorem factored_ne (v N X : K) (h : Regular v N X) :
    ∀ i, eval ![v,N,X] (factoredGuards i) ≠ 0 := by
  intro i
  fin_cases i
  · exact g7_ne v N X h
  · exact g0_ne v N X h
  · exact g1_ne v N X h
  · exact g1_ne v N X h
  · exact g1_ne v N X h
  · exact g2_ne v N X h
  · exact g3_ne v N X h
  · exact g1_ne v N X h
  · exact g1_ne v N X h
  · exact g1_ne v N X h
  · exact g1_ne v N X h
  · exact g1_ne v N X h
  · exact g1_ne v N X h
  · exact g1_ne v N X h
  · exact g1_ne v N X h
  · exact g4_ne v N X h
  · exact g1_ne v N X h
  · exact g1_ne v N X h
  · exact g5_ne v N X h
  · exact g6_ne v N X h
theorem original_denominators_ne (v N X : K) (h : Regular v N X) :
    ∀ i, eval (atOne ![v,N,X]) (originalDenominatorCircuits i) ≠ 0 := by
  intro i
  have hb := factor_binding v N X i.succ
  have hn := factored_ne v N X h i.succ
  rw [← hb] at hn
  simpa [originalGuards] using hn
theorem original_common_ne (v N X : K) (h : Regular v N X) :
    eval (atOne ![v,N,X]) originalCommon ≠ 0 := by
  have hb := factor_binding v N X 0
  have hn := factored_ne v N X h 0
  rw [← hb] at hn
  simpa [originalGuards] using hn
#print axioms factor_binding
#print axioms original_denominators_ne
#print axioms original_common_ne
end N87

namespace N99
open FULLINCIDENT_N_11_C3
def g0 : Expr 3 := (.mul (.mul (.int (1)) (.pow guardT 1)) (.mul (.pow guardC 2) (.mul (.pow guardR 1) (.pow guardB 2))))
theorem g0_ne (v N X : K) (h : Regular v N X) :
    eval ![v,N,X] g0 ≠ 0 := by
  have hv : ((((1 : K) * (eval ![v,N,X] guardT)^1) * ((eval ![v,N,X] guardC)^2 * ((eval ![v,N,X] guardR)^1 * (eval ![v,N,X] guardB)^2)))) ≠ 0 := by
    apply_rules [guardS_ne v N X h,guardT_ne v N X h,guardC_ne v N X h,
      guardJ_ne v N X h,guardR_ne v N X h,guardB_ne v N X h,
      guardv_ne v N X h,guardN_ne v N X h,mul_ne_zero,pow_ne_zero,
      neg_ne_zero.mpr,one_ne_zero]
  simpa only [g0, eval, Int.cast_neg, Int.cast_one] using hv

def g1 : Expr 3 := (.int (1))
theorem g1_ne (v N X : K) (h : Regular v N X) :
    eval ![v,N,X] g1 ≠ 0 := by
  have hv : ((1 : K)) ≠ 0 := by
    apply_rules [guardS_ne v N X h,guardT_ne v N X h,guardC_ne v N X h,
      guardJ_ne v N X h,guardR_ne v N X h,guardB_ne v N X h,
      guardv_ne v N X h,guardN_ne v N X h,mul_ne_zero,pow_ne_zero,
      neg_ne_zero.mpr,one_ne_zero]
  simpa only [g1, eval, Int.cast_neg, Int.cast_one] using hv

def g2 : Expr 3 := (.mul (.mul (.mul (.int (1)) (.pow guardS 2)) (.mul (.pow guardT 1) (.pow guardC 2))) (.mul (.mul (.pow guardJ 2) (.pow guardR 2)) (.mul (.pow guardv 2) (.pow guardN 4))))
theorem g2_ne (v N X : K) (h : Regular v N X) :
    eval ![v,N,X] g2 ≠ 0 := by
  have hv : (((((1 : K) * (eval ![v,N,X] guardS)^2) * ((eval ![v,N,X] guardT)^1 * (eval ![v,N,X] guardC)^2)) * (((eval ![v,N,X] guardJ)^2 * (eval ![v,N,X] guardR)^2) * ((eval ![v,N,X] guardv)^2 * (eval ![v,N,X] guardN)^4)))) ≠ 0 := by
    apply_rules [guardS_ne v N X h,guardT_ne v N X h,guardC_ne v N X h,
      guardJ_ne v N X h,guardR_ne v N X h,guardB_ne v N X h,
      guardv_ne v N X h,guardN_ne v N X h,mul_ne_zero,pow_ne_zero,
      neg_ne_zero.mpr,one_ne_zero]
  simpa only [g2, eval, Int.cast_neg, Int.cast_one] using hv

def g3 : Expr 3 := (.mul (.mul (.mul (.int (1)) (.pow guardS 2)) (.mul (.pow guardT 1) (.pow guardC 2))) (.mul (.mul (.pow guardJ 2) (.pow guardB 2)) (.mul (.pow guardv 2) (.pow guardN 2))))
theorem g3_ne (v N X : K) (h : Regular v N X) :
    eval ![v,N,X] g3 ≠ 0 := by
  have hv : (((((1 : K) * (eval ![v,N,X] guardS)^2) * ((eval ![v,N,X] guardT)^1 * (eval ![v,N,X] guardC)^2)) * (((eval ![v,N,X] guardJ)^2 * (eval ![v,N,X] guardB)^2) * ((eval ![v,N,X] guardv)^2 * (eval ![v,N,X] guardN)^2)))) ≠ 0 := by
    apply_rules [guardS_ne v N X h,guardT_ne v N X h,guardC_ne v N X h,
      guardJ_ne v N X h,guardR_ne v N X h,guardB_ne v N X h,
      guardv_ne v N X h,guardN_ne v N X h,mul_ne_zero,pow_ne_zero,
      neg_ne_zero.mpr,one_ne_zero]
  simpa only [g3, eval, Int.cast_neg, Int.cast_one] using hv

def g4 : Expr 3 := (.mul (.mul (.int (1)) (.mul (.pow guardS 2) (.pow guardT 1))) (.mul (.mul (.pow guardC 2) (.pow guardJ 2)) (.mul (.pow guardv 6) (.pow guardN 4))))
theorem g4_ne (v N X : K) (h : Regular v N X) :
    eval ![v,N,X] g4 ≠ 0 := by
  have hv : ((((1 : K) * ((eval ![v,N,X] guardS)^2 * (eval ![v,N,X] guardT)^1)) * (((eval ![v,N,X] guardC)^2 * (eval ![v,N,X] guardJ)^2) * ((eval ![v,N,X] guardv)^6 * (eval ![v,N,X] guardN)^4)))) ≠ 0 := by
    apply_rules [guardS_ne v N X h,guardT_ne v N X h,guardC_ne v N X h,
      guardJ_ne v N X h,guardR_ne v N X h,guardB_ne v N X h,
      guardv_ne v N X h,guardN_ne v N X h,mul_ne_zero,pow_ne_zero,
      neg_ne_zero.mpr,one_ne_zero]
  simpa only [g4, eval, Int.cast_neg, Int.cast_one] using hv

def g5 : Expr 3 := (.mul (.mul (.mul (.int (-1)) (.pow guardS 2)) (.mul (.pow guardT 1) (.pow guardC 2))) (.mul (.mul (.pow guardJ 2) (.pow guardR 1)) (.mul (.pow guardv 6) (.pow guardN 4))))
theorem g5_ne (v N X : K) (h : Regular v N X) :
    eval ![v,N,X] g5 ≠ 0 := by
  have hv : (((((-1 : K) * (eval ![v,N,X] guardS)^2) * ((eval ![v,N,X] guardT)^1 * (eval ![v,N,X] guardC)^2)) * (((eval ![v,N,X] guardJ)^2 * (eval ![v,N,X] guardR)^1) * ((eval ![v,N,X] guardv)^6 * (eval ![v,N,X] guardN)^4)))) ≠ 0 := by
    apply_rules [guardS_ne v N X h,guardT_ne v N X h,guardC_ne v N X h,
      guardJ_ne v N X h,guardR_ne v N X h,guardB_ne v N X h,
      guardv_ne v N X h,guardN_ne v N X h,mul_ne_zero,pow_ne_zero,
      neg_ne_zero.mpr,one_ne_zero]
  simpa only [g5, eval, Int.cast_neg, Int.cast_one] using hv

def g6 : Expr 3 := (.mul (.mul (.mul (.int (-1)) (.pow guardS 2)) (.mul (.pow guardT 1) (.pow guardC 2))) (.mul (.mul (.pow guardJ 2) (.pow guardR 2)) (.mul (.pow guardv 6) (.pow guardN 4))))
theorem g6_ne (v N X : K) (h : Regular v N X) :
    eval ![v,N,X] g6 ≠ 0 := by
  have hv : (((((-1 : K) * (eval ![v,N,X] guardS)^2) * ((eval ![v,N,X] guardT)^1 * (eval ![v,N,X] guardC)^2)) * (((eval ![v,N,X] guardJ)^2 * (eval ![v,N,X] guardR)^2) * ((eval ![v,N,X] guardv)^6 * (eval ![v,N,X] guardN)^4)))) ≠ 0 := by
    apply_rules [guardS_ne v N X h,guardT_ne v N X h,guardC_ne v N X h,
      guardJ_ne v N X h,guardR_ne v N X h,guardB_ne v N X h,
      guardv_ne v N X h,guardN_ne v N X h,mul_ne_zero,pow_ne_zero,
      neg_ne_zero.mpr,one_ne_zero]
  simpa only [g6, eval, Int.cast_neg, Int.cast_one] using hv

def g7 : Expr 3 := (.mul (.mul (.mul (.int (1)) (.pow guardS 2)) (.mul (.pow guardT 1) (.pow guardC 2))) (.mul (.mul (.pow guardJ 2) (.pow guardR 2)) (.mul (.pow guardB 2) (.mul (.pow guardv 6) (.pow guardN 4)))))
theorem g7_ne (v N X : K) (h : Regular v N X) :
    eval ![v,N,X] g7 ≠ 0 := by
  have hv : (((((1 : K) * (eval ![v,N,X] guardS)^2) * ((eval ![v,N,X] guardT)^1 * (eval ![v,N,X] guardC)^2)) * (((eval ![v,N,X] guardJ)^2 * (eval ![v,N,X] guardR)^2) * ((eval ![v,N,X] guardB)^2 * ((eval ![v,N,X] guardv)^6 * (eval ![v,N,X] guardN)^4))))) ≠ 0 := by
    apply_rules [guardS_ne v N X h,guardT_ne v N X h,guardC_ne v N X h,
      guardJ_ne v N X h,guardR_ne v N X h,guardB_ne v N X h,
      guardv_ne v N X h,guardN_ne v N X h,mul_ne_zero,pow_ne_zero,
      neg_ne_zero.mpr,one_ne_zero]
  simpa only [g7, eval, Int.cast_neg, Int.cast_one] using hv

def originalGuards : Fin 20 → Expr 4 := Fin.cases originalCommon originalDenominatorCircuits
def factoredGuards : Fin 20 → Expr 3 := ![g7, g0, g1, g1, g1, g2, g3, g1, g1, g1, g1, g1, g1, g1, g1, g4, g1, g1, g5, g6]
theorem factor_binding (v N X : K) : ∀ i,
    eval (atOne ![v,N,X]) (originalGuards i)=eval ![v,N,X] (factoredGuards i) := by
  intro i
  have hsub := substitution_binding ![v,N,X] (originalGuards i)
  rw [← hsub]
  apply sub_eq_zero.mp
  fin_cases i
  · have hc := check_sound (.add (substitute sigma (originalGuards ⟨0, by decide⟩))
      (.mul (.int (-1)) (factoredGuards ⟨0, by decide⟩))) 51 4096 [4096] 0 (by decide) ![v,N,X]
    simpa only [eval, Int.cast_neg, Int.cast_one, neg_one_mul, sub_eq_add_neg] using hc
  · have hc := check_sound (.add (substitute sigma (originalGuards ⟨1, by decide⟩))
      (.mul (.int (-1)) (factoredGuards ⟨1, by decide⟩))) 27 256 [256] 0 (by decide) ![v,N,X]
    simpa only [eval, Int.cast_neg, Int.cast_one, neg_one_mul, sub_eq_add_neg] using hc
  · have hc := check_sound (.add (substitute sigma (originalGuards ⟨2, by decide⟩))
      (.mul (.int (-1)) (factoredGuards ⟨2, by decide⟩))) 1 4 [4] 0 (by decide) ![v,N,X]
    simpa only [eval, Int.cast_neg, Int.cast_one, neg_one_mul, sub_eq_add_neg] using hc
  · have hc := check_sound (.add (substitute sigma (originalGuards ⟨3, by decide⟩))
      (.mul (.int (-1)) (factoredGuards ⟨3, by decide⟩))) 1 4 [4] 0 (by decide) ![v,N,X]
    simpa only [eval, Int.cast_neg, Int.cast_one, neg_one_mul, sub_eq_add_neg] using hc
  · have hc := check_sound (.add (substitute sigma (originalGuards ⟨4, by decide⟩))
      (.mul (.int (-1)) (factoredGuards ⟨4, by decide⟩))) 1 4 [4] 0 (by decide) ![v,N,X]
    simpa only [eval, Int.cast_neg, Int.cast_one, neg_one_mul, sub_eq_add_neg] using hc
  · have hc := check_sound (.add (substitute sigma (originalGuards ⟨5, by decide⟩))
      (.mul (.int (-1)) (factoredGuards ⟨5, by decide⟩))) 39 2048 [2048] 0 (by decide) ![v,N,X]
    simpa only [eval, Int.cast_neg, Int.cast_one, neg_one_mul, sub_eq_add_neg] using hc
  · have hc := check_sound (.add (substitute sigma (originalGuards ⟨6, by decide⟩))
      (.mul (.int (-1)) (factoredGuards ⟨6, by decide⟩))) 43 2048 [2048] 0 (by decide) ![v,N,X]
    simpa only [eval, Int.cast_neg, Int.cast_one, neg_one_mul, sub_eq_add_neg] using hc
  · have hc := check_sound (.add (substitute sigma (originalGuards ⟨7, by decide⟩))
      (.mul (.int (-1)) (factoredGuards ⟨7, by decide⟩))) 1 4 [4] 0 (by decide) ![v,N,X]
    simpa only [eval, Int.cast_neg, Int.cast_one, neg_one_mul, sub_eq_add_neg] using hc
  · have hc := check_sound (.add (substitute sigma (originalGuards ⟨8, by decide⟩))
      (.mul (.int (-1)) (factoredGuards ⟨8, by decide⟩))) 1 4 [4] 0 (by decide) ![v,N,X]
    simpa only [eval, Int.cast_neg, Int.cast_one, neg_one_mul, sub_eq_add_neg] using hc
  · have hc := check_sound (.add (substitute sigma (originalGuards ⟨9, by decide⟩))
      (.mul (.int (-1)) (factoredGuards ⟨9, by decide⟩))) 1 4 [4] 0 (by decide) ![v,N,X]
    simpa only [eval, Int.cast_neg, Int.cast_one, neg_one_mul, sub_eq_add_neg] using hc
  · have hc := check_sound (.add (substitute sigma (originalGuards ⟨10, by decide⟩))
      (.mul (.int (-1)) (factoredGuards ⟨10, by decide⟩))) 1 4 [4] 0 (by decide) ![v,N,X]
    simpa only [eval, Int.cast_neg, Int.cast_one, neg_one_mul, sub_eq_add_neg] using hc
  · have hc := check_sound (.add (substitute sigma (originalGuards ⟨11, by decide⟩))
      (.mul (.int (-1)) (factoredGuards ⟨11, by decide⟩))) 1 4 [4] 0 (by decide) ![v,N,X]
    simpa only [eval, Int.cast_neg, Int.cast_one, neg_one_mul, sub_eq_add_neg] using hc
  · have hc := check_sound (.add (substitute sigma (originalGuards ⟨12, by decide⟩))
      (.mul (.int (-1)) (factoredGuards ⟨12, by decide⟩))) 1 4 [4] 0 (by decide) ![v,N,X]
    simpa only [eval, Int.cast_neg, Int.cast_one, neg_one_mul, sub_eq_add_neg] using hc
  · have hc := check_sound (.add (substitute sigma (originalGuards ⟨13, by decide⟩))
      (.mul (.int (-1)) (factoredGuards ⟨13, by decide⟩))) 1 4 [4] 0 (by decide) ![v,N,X]
    simpa only [eval, Int.cast_neg, Int.cast_one, neg_one_mul, sub_eq_add_neg] using hc
  · have hc := check_sound (.add (substitute sigma (originalGuards ⟨14, by decide⟩))
      (.mul (.int (-1)) (factoredGuards ⟨14, by decide⟩))) 1 4 [4] 0 (by decide) ![v,N,X]
    simpa only [eval, Int.cast_neg, Int.cast_one, neg_one_mul, sub_eq_add_neg] using hc
  · have hc := check_sound (.add (substitute sigma (originalGuards ⟨15, by decide⟩))
      (.mul (.int (-1)) (factoredGuards ⟨15, by decide⟩))) 39 512 [512] 0 (by decide) ![v,N,X]
    simpa only [eval, Int.cast_neg, Int.cast_one, neg_one_mul, sub_eq_add_neg] using hc
  · have hc := check_sound (.add (substitute sigma (originalGuards ⟨16, by decide⟩))
      (.mul (.int (-1)) (factoredGuards ⟨16, by decide⟩))) 1 4 [4] 0 (by decide) ![v,N,X]
    simpa only [eval, Int.cast_neg, Int.cast_one, neg_one_mul, sub_eq_add_neg] using hc
  · have hc := check_sound (.add (substitute sigma (originalGuards ⟨17, by decide⟩))
      (.mul (.int (-1)) (factoredGuards ⟨17, by decide⟩))) 1 4 [4] 0 (by decide) ![v,N,X]
    simpa only [eval, Int.cast_neg, Int.cast_one, neg_one_mul, sub_eq_add_neg] using hc
  · have hc := check_sound (.add (substitute sigma (originalGuards ⟨18, by decide⟩))
      (.mul (.int (-1)) (factoredGuards ⟨18, by decide⟩))) 41 1024 [1024] 0 (by decide) ![v,N,X]
    simpa only [eval, Int.cast_neg, Int.cast_one, neg_one_mul, sub_eq_add_neg] using hc
  · have hc := check_sound (.add (substitute sigma (originalGuards ⟨19, by decide⟩))
      (.mul (.int (-1)) (factoredGuards ⟨19, by decide⟩))) 43 2048 [2048] 0 (by decide) ![v,N,X]
    simpa only [eval, Int.cast_neg, Int.cast_one, neg_one_mul, sub_eq_add_neg] using hc
theorem factored_ne (v N X : K) (h : Regular v N X) :
    ∀ i, eval ![v,N,X] (factoredGuards i) ≠ 0 := by
  intro i
  fin_cases i
  · exact g7_ne v N X h
  · exact g0_ne v N X h
  · exact g1_ne v N X h
  · exact g1_ne v N X h
  · exact g1_ne v N X h
  · exact g2_ne v N X h
  · exact g3_ne v N X h
  · exact g1_ne v N X h
  · exact g1_ne v N X h
  · exact g1_ne v N X h
  · exact g1_ne v N X h
  · exact g1_ne v N X h
  · exact g1_ne v N X h
  · exact g1_ne v N X h
  · exact g1_ne v N X h
  · exact g4_ne v N X h
  · exact g1_ne v N X h
  · exact g1_ne v N X h
  · exact g5_ne v N X h
  · exact g6_ne v N X h
theorem original_denominators_ne (v N X : K) (h : Regular v N X) :
    ∀ i, eval (atOne ![v,N,X]) (originalDenominatorCircuits i) ≠ 0 := by
  intro i
  have hb := factor_binding v N X i.succ
  have hn := factored_ne v N X h i.succ
  rw [← hb] at hn
  simpa [originalGuards] using hn
theorem original_common_ne (v N X : K) (h : Regular v N X) :
    eval (atOne ![v,N,X]) originalCommon ≠ 0 := by
  have hb := factor_binding v N X 0
  have hn := factored_ne v N X h 0
  rw [← hb] at hn
  simpa [originalGuards] using hn
#print axioms factor_binding
#print axioms original_denominators_ne
#print axioms original_common_ne
end N99

end
end JonesRec.Holonomic.Born23ScalarGuards811
