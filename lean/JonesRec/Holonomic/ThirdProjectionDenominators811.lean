import JonesRec.Holonomic.ThirdSourceGuard811
import JonesRec.Recon.PackedModularCircuit
/-! Original29 projection denominators with exact factor product bindings.
Source denominator artifact SHA256: 06369159567084fe53947536bd8e95fa206c4c0eb08dd9482de775f49c8989ce -/
namespace JonesRec.Holonomic.ThirdProjectionDenominators811
open Recon.PolynomialCircuit ThirdSourceGuard811
noncomputable section
variable {K : Type*} [Field K]
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 100000000
def P0 : Expr 3 := (.mul (.int (1)) (.pow (.var 1) 1))
theorem P0_ne (v N X : K) (h : ProjectionRegular v N X) :
    eval ![v,N,X] P0 ≠ 0 := by
  convert h.N_ne using 1
  all_goals simp [P0,eval]
  all_goals ring
def P1 : Expr 3 := (.mul (.int (1)) (.pow (.var 0) 1))
theorem P1_ne (v N X : K) (h : ProjectionRegular v N X) :
    eval ![v,N,X] P1 ≠ 0 := by
  convert h.v_ne using 1
  all_goals simp [P1,eval]
  all_goals ring
def P2 : Expr 3 := (.add (.int (-1)) (.mul (.mul (.int (1)) (.pow (.var 0) 3)) (.pow (.var 1) 2)))
theorem P2_ne (v N X : K) (h : ProjectionRegular v N X) :
    eval ![v,N,X] P2 ≠ 0 := by
  convert h.oddMinus using 1
  all_goals simp [P2,eval]
  all_goals ring
def P3 : Expr 3 := (.add (.int (1)) (.mul (.mul (.int (1)) (.pow (.var 0) 3)) (.pow (.var 1) 2)))
theorem P3_ne (v N X : K) (h : ProjectionRegular v N X) :
    eval ![v,N,X] P3 ≠ 0 := by
  convert h.oddPlus using 1
  all_goals simp [P3,eval]
  all_goals ring
def P4 : Expr 3 := (.add (.int (-1)) (.mul (.mul (.int (1)) (.pow (.var 0) 2)) (.pow (.var 1) 1)))
theorem P4_ne (v N X : K) (h : ProjectionRegular v N X) :
    eval ![v,N,X] P4 ≠ 0 := by
  convert h.color2Minus using 1
  all_goals simp [P4,eval]
  all_goals ring
def P5 : Expr 3 := (.add (.int (1)) (.mul (.mul (.int (1)) (.pow (.var 0) 2)) (.pow (.var 1) 1)))
theorem P5_ne (v N X : K) (h : ProjectionRegular v N X) :
    eval ![v,N,X] P5 ≠ 0 := by
  convert h.color2Plus using 1
  all_goals simp [P5,eval]
  all_goals ring
def P6 : Expr 3 := (.add (.int (-1)) (.mul (.int (2)) (.pow (.var 2) 1)))
theorem P6_ne (v N X : K) (h : ProjectionRegular v N X) :
    eval ![v,N,X] P6 ≠ 0 := by
  convert h.frame using 1
  all_goals simp [P6,eval]
  all_goals ring
def P7 : Expr 3 := (.add (.int (-1)) (.mul (.mul (.int (1)) (.pow (.var 0) 1)) (.pow (.var 1) 1)))
theorem P7_ne (v N X : K) (h : ProjectionRegular v N X) :
    eval ![v,N,X] P7 ≠ 0 := by
  convert h.colorMinus using 1
  all_goals simp [P7,eval]
  all_goals ring
def P8 : Expr 3 := (.add (.int (1)) (.mul (.mul (.int (1)) (.pow (.var 0) 1)) (.pow (.var 1) 1)))
theorem P8_ne (v N X : K) (h : ProjectionRegular v N X) :
    eval ![v,N,X] P8 ≠ 0 := by
  convert h.colorPlus using 1
  all_goals simp [P8,eval]
  all_goals ring
namespace D0
def original : Expr 3 := (.int (1))
def factored : Expr 3 := (.int (1))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 1 4 [4] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ProjectionRegular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : (1 : K) ≠ 0 := one_ne_zero
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v) (n k : ℕ) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (projection_regular_at v hv n k)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D0
namespace D1
def original : Expr 3 := (.mul (.mul (.int (-1)) (.pow (.var 0) 10)) (.pow (.var 1) 4))
def factored : Expr 3 := (.mul (.mul (.int (-1)) (.pow P0 4)) (.pow P1 10))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 11 4 [4] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ProjectionRegular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : (((-1 : K)*(eval ![v,N,X] P0)^4)*(eval ![v,N,X] P1)^10) ≠ 0 := (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr one_ne_zero) (pow_ne_zero 4 (P0_ne v N X h))) (pow_ne_zero 10 (P1_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v) (n k : ℕ) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (projection_regular_at v hv n k)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D1
namespace D2
def original : Expr 3 := (.mul (.mul (.int (1)) (.pow (.var 0) 14)) (.pow (.var 1) 6))
def factored : Expr 3 := (.mul (.mul (.int (1)) (.pow P0 6)) (.pow P1 14))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 15 4 [4] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ProjectionRegular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : (((1 : K)*(eval ![v,N,X] P0)^6)*(eval ![v,N,X] P1)^14) ≠ 0 := (mul_ne_zero (mul_ne_zero one_ne_zero (pow_ne_zero 6 (P0_ne v N X h))) (pow_ne_zero 14 (P1_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v) (n k : ℕ) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (projection_regular_at v hv n k)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D2
namespace D3
def original : Expr 3 := (.add (.mul (.mul (.int (1)) (.pow (.var 0) 10)) (.pow (.var 1) 4)) (.mul (.mul (.int (-1)) (.pow (.var 0) 16)) (.pow (.var 1) 8)))
def factored : Expr 3 := (.mul (.mul (.mul (.mul (.int (-1)) (.pow P0 4)) (.pow P1 10)) (.pow P2 1)) (.pow P3 1))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 17 8 [8] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ProjectionRegular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : (((((-1 : K)*(eval ![v,N,X] P0)^4)*(eval ![v,N,X] P1)^10)*(eval ![v,N,X] P2)^1)*(eval ![v,N,X] P3)^1) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr one_ne_zero) (pow_ne_zero 4 (P0_ne v N X h))) (pow_ne_zero 10 (P1_ne v N X h))) (pow_ne_zero 1 (P2_ne v N X h))) (pow_ne_zero 1 (P3_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v) (n k : ℕ) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (projection_regular_at v hv n k)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D3
namespace D4
def original : Expr 3 := (.mul (.mul (.int (-1)) (.pow (.var 0) 14)) (.pow (.var 1) 6))
def factored : Expr 3 := (.mul (.mul (.int (-1)) (.pow P0 6)) (.pow P1 14))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 15 4 [4] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ProjectionRegular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : (((-1 : K)*(eval ![v,N,X] P0)^6)*(eval ![v,N,X] P1)^14) ≠ 0 := (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr one_ne_zero) (pow_ne_zero 6 (P0_ne v N X h))) (pow_ne_zero 14 (P1_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v) (n k : ℕ) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (projection_regular_at v hv n k)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D4
namespace D5
def original : Expr 3 := (.add (.mul (.int (-1)) (.pow (.var 0) 8)) (.mul (.mul (.int (1)) (.pow (.var 0) 14)) (.pow (.var 1) 4)))
def factored : Expr 3 := (.mul (.mul (.mul (.int (1)) (.pow P1 8)) (.pow P2 1)) (.pow P3 1))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 15 8 [8] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ProjectionRegular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : ((((1 : K)*(eval ![v,N,X] P1)^8)*(eval ![v,N,X] P2)^1)*(eval ![v,N,X] P3)^1) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero one_ne_zero (pow_ne_zero 8 (P1_ne v N X h))) (pow_ne_zero 1 (P2_ne v N X h))) (pow_ne_zero 1 (P3_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v) (n k : ℕ) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (projection_regular_at v hv n k)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D5
namespace D6
def original : Expr 3 := (.mul (.mul (.int (1)) (.pow (.var 0) 12)) (.pow (.var 1) 4))
def factored : Expr 3 := (.mul (.mul (.int (1)) (.pow P0 4)) (.pow P1 12))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 13 4 [4] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ProjectionRegular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : (((1 : K)*(eval ![v,N,X] P0)^4)*(eval ![v,N,X] P1)^12) ≠ 0 := (mul_ne_zero (mul_ne_zero one_ne_zero (pow_ne_zero 4 (P0_ne v N X h))) (pow_ne_zero 12 (P1_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v) (n k : ℕ) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (projection_regular_at v hv n k)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D6
namespace D7
def original : Expr 3 := (.mul (.mul (.int (1)) (.pow (.var 0) 16)) (.pow (.var 1) 6))
def factored : Expr 3 := (.mul (.mul (.int (1)) (.pow P0 6)) (.pow P1 16))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 17 4 [4] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ProjectionRegular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : (((1 : K)*(eval ![v,N,X] P0)^6)*(eval ![v,N,X] P1)^16) ≠ 0 := (mul_ne_zero (mul_ne_zero one_ne_zero (pow_ne_zero 6 (P0_ne v N X h))) (pow_ne_zero 16 (P1_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v) (n k : ℕ) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (projection_regular_at v hv n k)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D7
namespace D8
def original : Expr 3 := (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 12)) (.pow (.var 1) 4)) (.mul (.mul (.int (1)) (.pow (.var 0) 18)) (.pow (.var 1) 8)))
def factored : Expr 3 := (.mul (.mul (.mul (.mul (.int (1)) (.pow P0 4)) (.pow P1 12)) (.pow P2 1)) (.pow P3 1))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 19 8 [8] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ProjectionRegular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : (((((1 : K)*(eval ![v,N,X] P0)^4)*(eval ![v,N,X] P1)^12)*(eval ![v,N,X] P2)^1)*(eval ![v,N,X] P3)^1) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero one_ne_zero (pow_ne_zero 4 (P0_ne v N X h))) (pow_ne_zero 12 (P1_ne v N X h))) (pow_ne_zero 1 (P2_ne v N X h))) (pow_ne_zero 1 (P3_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v) (n k : ℕ) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (projection_regular_at v hv n k)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D8
namespace D9
def original : Expr 3 := (.add (.mul (.int (-1)) (.pow (.var 0) 10)) (.mul (.mul (.int (1)) (.pow (.var 0) 16)) (.pow (.var 1) 4)))
def factored : Expr 3 := (.mul (.mul (.mul (.int (1)) (.pow P1 10)) (.pow P2 1)) (.pow P3 1))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 17 8 [8] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ProjectionRegular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : ((((1 : K)*(eval ![v,N,X] P1)^10)*(eval ![v,N,X] P2)^1)*(eval ![v,N,X] P3)^1) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero one_ne_zero (pow_ne_zero 10 (P1_ne v N X h))) (pow_ne_zero 1 (P2_ne v N X h))) (pow_ne_zero 1 (P3_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v) (n k : ℕ) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (projection_regular_at v hv n k)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D9
namespace D10
def original : Expr 3 := (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.pow (.var 1) 2))
def factored : Expr 3 := (.mul (.mul (.int (-1)) (.pow P0 2)) (.pow P1 6))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 7 4 [4] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ProjectionRegular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : (((-1 : K)*(eval ![v,N,X] P0)^2)*(eval ![v,N,X] P1)^6) ≠ 0 := (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr one_ne_zero) (pow_ne_zero 2 (P0_ne v N X h))) (pow_ne_zero 6 (P1_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v) (n k : ℕ) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (projection_regular_at v hv n k)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D10
namespace D11
def original : Expr 3 := (.mul (.mul (.int (1)) (.pow (.var 0) 10)) (.pow (.var 1) 4))
def factored : Expr 3 := (.mul (.mul (.int (1)) (.pow P0 4)) (.pow P1 10))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 11 4 [4] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ProjectionRegular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : (((1 : K)*(eval ![v,N,X] P0)^4)*(eval ![v,N,X] P1)^10) ≠ 0 := (mul_ne_zero (mul_ne_zero one_ne_zero (pow_ne_zero 4 (P0_ne v N X h))) (pow_ne_zero 10 (P1_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v) (n k : ℕ) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (projection_regular_at v hv n k)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D11
namespace D12
def original : Expr 3 := (.add (.add (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.pow (.var 1) 2)) (.mul (.mul (.int (1)) (.pow (.var 0) 10)) (.pow (.var 1) 4))) (.mul (.mul (.int (1)) (.pow (.var 0) 12)) (.pow (.var 1) 6))) (.mul (.mul (.int (-1)) (.pow (.var 0) 16)) (.pow (.var 1) 8)))
def factored : Expr 3 := (.mul (.mul (.mul (.mul (.mul (.mul (.int (-1)) (.pow P0 2)) (.pow P1 6)) (.pow P4 1)) (.pow P5 1)) (.pow P2 1)) (.pow P3 1))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 17 32 [32] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ProjectionRegular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : (((((((-1 : K)*(eval ![v,N,X] P0)^2)*(eval ![v,N,X] P1)^6)*(eval ![v,N,X] P4)^1)*(eval ![v,N,X] P5)^1)*(eval ![v,N,X] P2)^1)*(eval ![v,N,X] P3)^1) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr one_ne_zero) (pow_ne_zero 2 (P0_ne v N X h))) (pow_ne_zero 6 (P1_ne v N X h))) (pow_ne_zero 1 (P4_ne v N X h))) (pow_ne_zero 1 (P5_ne v N X h))) (pow_ne_zero 1 (P2_ne v N X h))) (pow_ne_zero 1 (P3_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v) (n k : ℕ) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (projection_regular_at v hv n k)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D12
namespace D13
def original : Expr 3 := (.add (.mul (.int (-1)) (.pow (.var 0) 4)) (.mul (.mul (.int (1)) (.pow (.var 0) 10)) (.pow (.var 1) 4)))
def factored : Expr 3 := (.mul (.mul (.mul (.int (1)) (.pow P1 4)) (.pow P2 1)) (.pow P3 1))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 11 8 [8] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ProjectionRegular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : ((((1 : K)*(eval ![v,N,X] P1)^4)*(eval ![v,N,X] P2)^1)*(eval ![v,N,X] P3)^1) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero one_ne_zero (pow_ne_zero 4 (P1_ne v N X h))) (pow_ne_zero 1 (P2_ne v N X h))) (pow_ne_zero 1 (P3_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v) (n k : ℕ) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (projection_regular_at v hv n k)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D13
namespace D14
def original : Expr 3 := (.mul (.mul (.int (1)) (.pow (.var 0) 8)) (.pow (.var 1) 2))
def factored : Expr 3 := (.mul (.mul (.int (1)) (.pow P0 2)) (.pow P1 8))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 9 4 [4] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ProjectionRegular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : (((1 : K)*(eval ![v,N,X] P0)^2)*(eval ![v,N,X] P1)^8) ≠ 0 := (mul_ne_zero (mul_ne_zero one_ne_zero (pow_ne_zero 2 (P0_ne v N X h))) (pow_ne_zero 8 (P1_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v) (n k : ℕ) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (projection_regular_at v hv n k)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D14
namespace D15
def original : Expr 3 := (.add (.mul (.mul (.int (1)) (.pow (.var 0) 8)) (.pow (.var 1) 2)) (.mul (.mul (.int (-1)) (.pow (.var 0) 14)) (.pow (.var 1) 6)))
def factored : Expr 3 := (.mul (.mul (.mul (.mul (.int (-1)) (.pow P0 2)) (.pow P1 8)) (.pow P2 1)) (.pow P3 1))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 15 8 [8] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ProjectionRegular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : (((((-1 : K)*(eval ![v,N,X] P0)^2)*(eval ![v,N,X] P1)^8)*(eval ![v,N,X] P2)^1)*(eval ![v,N,X] P3)^1) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr one_ne_zero) (pow_ne_zero 2 (P0_ne v N X h))) (pow_ne_zero 8 (P1_ne v N X h))) (pow_ne_zero 1 (P2_ne v N X h))) (pow_ne_zero 1 (P3_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v) (n k : ℕ) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (projection_regular_at v hv n k)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D15
namespace D16
def original : Expr 3 := (.add (.mul (.int (1)) (.pow (.var 0) 6)) (.mul (.mul (.int (-1)) (.pow (.var 0) 12)) (.pow (.var 1) 4)))
def factored : Expr 3 := (.mul (.mul (.mul (.int (-1)) (.pow P1 6)) (.pow P2 1)) (.pow P3 1))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 13 8 [8] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ProjectionRegular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : ((((-1 : K)*(eval ![v,N,X] P1)^6)*(eval ![v,N,X] P2)^1)*(eval ![v,N,X] P3)^1) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr one_ne_zero) (pow_ne_zero 6 (P1_ne v N X h))) (pow_ne_zero 1 (P2_ne v N X h))) (pow_ne_zero 1 (P3_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v) (n k : ℕ) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (projection_regular_at v hv n k)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D16
namespace D17
def original : Expr 3 := (.add (.mul (.int (-1)) (.pow (.var 0) 2)) (.mul (.mul (.int (2)) (.pow (.var 0) 2)) (.pow (.var 2) 1)))
def factored : Expr 3 := (.mul (.mul (.int (1)) (.pow P6 1)) (.pow P1 2))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 3 8 [8] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ProjectionRegular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : (((1 : K)*(eval ![v,N,X] P6)^1)*(eval ![v,N,X] P1)^2) ≠ 0 := (mul_ne_zero (mul_ne_zero one_ne_zero (pow_ne_zero 1 (P6_ne v N X h))) (pow_ne_zero 2 (P1_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v) (n k : ℕ) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (projection_regular_at v hv n k)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D17
namespace D18
def original : Expr 3 := (.add (.mul (.int (-1)) (.pow (.var 0) 4)) (.mul (.mul (.int (2)) (.pow (.var 0) 4)) (.pow (.var 2) 1)))
def factored : Expr 3 := (.mul (.mul (.int (1)) (.pow P6 1)) (.pow P1 4))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 5 8 [8] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ProjectionRegular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : (((1 : K)*(eval ![v,N,X] P6)^1)*(eval ![v,N,X] P1)^4) ≠ 0 := (mul_ne_zero (mul_ne_zero one_ne_zero (pow_ne_zero 1 (P6_ne v N X h))) (pow_ne_zero 4 (P1_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v) (n k : ℕ) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (projection_regular_at v hv n k)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D18
namespace D19
def original : Expr 3 := (.mul (.int (1)) (.pow (.var 0) 4))
def factored : Expr 3 := (.mul (.int (1)) (.pow P1 4))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 5 4 [4] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ProjectionRegular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : ((1 : K)*(eval ![v,N,X] P1)^4) ≠ 0 := (mul_ne_zero one_ne_zero (pow_ne_zero 4 (P1_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v) (n k : ℕ) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (projection_regular_at v hv n k)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D19
namespace D20
def original : Expr 3 := (.add (.mul (.int (-1)) (.pow (.var 0) 6)) (.mul (.mul (.int (1)) (.pow (.var 0) 8)) (.pow (.var 1) 2)))
def factored : Expr 3 := (.mul (.mul (.mul (.int (1)) (.pow P1 6)) (.pow P7 1)) (.pow P8 1))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 9 8 [8] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ProjectionRegular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : ((((1 : K)*(eval ![v,N,X] P1)^6)*(eval ![v,N,X] P7)^1)*(eval ![v,N,X] P8)^1) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero one_ne_zero (pow_ne_zero 6 (P1_ne v N X h))) (pow_ne_zero 1 (P7_ne v N X h))) (pow_ne_zero 1 (P8_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v) (n k : ℕ) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (projection_regular_at v hv n k)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D20
namespace D21
def original : Expr 3 := (.add (.mul (.int (-1)) (.pow (.var 0) 8)) (.mul (.mul (.int (1)) (.pow (.var 0) 10)) (.pow (.var 1) 2)))
def factored : Expr 3 := (.mul (.mul (.mul (.int (1)) (.pow P1 8)) (.pow P7 1)) (.pow P8 1))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 11 8 [8] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ProjectionRegular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : ((((1 : K)*(eval ![v,N,X] P1)^8)*(eval ![v,N,X] P7)^1)*(eval ![v,N,X] P8)^1) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero one_ne_zero (pow_ne_zero 8 (P1_ne v N X h))) (pow_ne_zero 1 (P7_ne v N X h))) (pow_ne_zero 1 (P8_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v) (n k : ℕ) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (projection_regular_at v hv n k)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D21
namespace D22
def original : Expr 3 := (.add (.mul (.int (1)) (.pow (.var 0) 10)) (.mul (.mul (.int (-1)) (.pow (.var 0) 12)) (.pow (.var 1) 2)))
def factored : Expr 3 := (.mul (.mul (.mul (.int (-1)) (.pow P1 10)) (.pow P7 1)) (.pow P8 1))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 13 8 [8] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ProjectionRegular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : ((((-1 : K)*(eval ![v,N,X] P1)^10)*(eval ![v,N,X] P7)^1)*(eval ![v,N,X] P8)^1) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr one_ne_zero) (pow_ne_zero 10 (P1_ne v N X h))) (pow_ne_zero 1 (P7_ne v N X h))) (pow_ne_zero 1 (P8_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v) (n k : ℕ) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (projection_regular_at v hv n k)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D22
namespace D23
def original : Expr 3 := (.add (.add (.add (.mul (.int (-1)) (.pow (.var 0) 2)) (.mul (.mul (.int (1)) (.pow (.var 0) 4)) (.pow (.var 1) 2))) (.mul (.mul (.int (1)) (.pow (.var 0) 6)) (.pow (.var 1) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 8)) (.pow (.var 1) 4)))
def factored : Expr 3 := (.mul (.mul (.mul (.mul (.mul (.int (-1)) (.pow P1 2)) (.pow P7 1)) (.pow P8 1)) (.pow P4 1)) (.pow P5 1))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 9 32 [32] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ProjectionRegular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : ((((((-1 : K)*(eval ![v,N,X] P1)^2)*(eval ![v,N,X] P7)^1)*(eval ![v,N,X] P8)^1)*(eval ![v,N,X] P4)^1)*(eval ![v,N,X] P5)^1) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr one_ne_zero) (pow_ne_zero 2 (P1_ne v N X h))) (pow_ne_zero 1 (P7_ne v N X h))) (pow_ne_zero 1 (P8_ne v N X h))) (pow_ne_zero 1 (P4_ne v N X h))) (pow_ne_zero 1 (P5_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v) (n k : ℕ) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (projection_regular_at v hv n k)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D23
namespace D24
def original : Expr 3 := (.mul (.int (1)) (.pow (.var 0) 2))
def factored : Expr 3 := (.mul (.int (1)) (.pow P1 2))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 3 4 [4] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ProjectionRegular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : ((1 : K)*(eval ![v,N,X] P1)^2) ≠ 0 := (mul_ne_zero one_ne_zero (pow_ne_zero 2 (P1_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v) (n k : ℕ) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (projection_regular_at v hv n k)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D24
namespace D25
def original : Expr 3 := (.add (.mul (.int (1)) (.pow (.var 0) 4)) (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.pow (.var 1) 2)))
def factored : Expr 3 := (.mul (.mul (.mul (.int (-1)) (.pow P1 4)) (.pow P7 1)) (.pow P8 1))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 7 8 [8] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ProjectionRegular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : ((((-1 : K)*(eval ![v,N,X] P1)^4)*(eval ![v,N,X] P7)^1)*(eval ![v,N,X] P8)^1) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr one_ne_zero) (pow_ne_zero 4 (P1_ne v N X h))) (pow_ne_zero 1 (P7_ne v N X h))) (pow_ne_zero 1 (P8_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v) (n k : ℕ) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (projection_regular_at v hv n k)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D25
namespace D26
def original : Expr 3 := (.add (.mul (.int (-1)) (.pow (.var 0) 4)) (.mul (.mul (.int (1)) (.pow (.var 0) 6)) (.pow (.var 1) 2)))
def factored : Expr 3 := (.mul (.mul (.mul (.int (1)) (.pow P1 4)) (.pow P7 1)) (.pow P8 1))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 7 8 [8] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ProjectionRegular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : ((((1 : K)*(eval ![v,N,X] P1)^4)*(eval ![v,N,X] P7)^1)*(eval ![v,N,X] P8)^1) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero one_ne_zero (pow_ne_zero 4 (P1_ne v N X h))) (pow_ne_zero 1 (P7_ne v N X h))) (pow_ne_zero 1 (P8_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v) (n k : ℕ) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (projection_regular_at v hv n k)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D26
namespace D27
def original : Expr 3 := (.add (.mul (.int (1)) (.pow (.var 0) 8)) (.mul (.mul (.int (-1)) (.pow (.var 0) 10)) (.pow (.var 1) 2)))
def factored : Expr 3 := (.mul (.mul (.mul (.int (-1)) (.pow P1 8)) (.pow P7 1)) (.pow P8 1))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 11 8 [8] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ProjectionRegular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : ((((-1 : K)*(eval ![v,N,X] P1)^8)*(eval ![v,N,X] P7)^1)*(eval ![v,N,X] P8)^1) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr one_ne_zero) (pow_ne_zero 8 (P1_ne v N X h))) (pow_ne_zero 1 (P7_ne v N X h))) (pow_ne_zero 1 (P8_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v) (n k : ℕ) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (projection_regular_at v hv n k)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D27
namespace D28
def original : Expr 3 := (.mul (.int (-1)) (.pow (.var 0) 2))
def factored : Expr 3 := (.mul (.int (-1)) (.pow P1 2))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 3 4 [4] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ProjectionRegular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : ((-1 : K)*(eval ![v,N,X] P1)^2) ≠ 0 := (mul_ne_zero (neg_ne_zero.mpr one_ne_zero) (pow_ne_zero 2 (P1_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v) (n k : ℕ) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (projection_regular_at v hv n k)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D28
def coordinateDenominators : List ((ℕ × ℕ) × ℕ) := [((0,0),0),((1,1),0),((2,56),1),((2,60),2),((2,68),3),((2,72),4),((2,76),5),((2,88),6),((2,92),7),((2,104),8),((2,108),7),((2,112),9),((3,57),1),((3,61),2),((3,69),3),((3,73),4),((3,77),5),((3,89),6),((3,93),7),((3,105),8),((3,109),7),((3,113),9),((4,2),0),((5,3),0),((6,56),10),((6,60),11),((6,68),12),((6,72),1),((6,76),13),((6,88),14),((6,92),6),((6,104),15),((6,108),6),((6,112),16),((7,57),10),((7,61),11),((7,69),12),((7,73),1),((7,77),13),((7,89),14),((7,93),6),((7,105),15),((7,109),6),((7,113),16),((8,62),17),((8,94),18),((9,63),17),((9,95),18),((10,96),19),((11,97),19),((12,64),17),((12,98),18),((13,65),17),((13,99),18),((14,100),19),((15,101),19),((16,4),0),((17,5),0),((18,68),20),((18,76),21),((18,104),21),((18,112),22),((19,69),20),((19,77),21),((19,105),21),((19,113),22),((20,6),0),((21,7),0),((22,68),23),((22,72),24),((22,76),25),((22,104),25),((22,112),20),((23,69),23),((23,73),24),((23,77),25),((23,105),25),((23,113),20),((24,8),0),((25,9),0),((26,68),26),((26,76),20),((26,104),20),((26,112),27),((27,69),26),((27,77),20),((27,105),20),((27,113),27),((28,78),17),((28,114),18),((29,79),17),((29,115),18),((30,116),19),((31,117),19),((32,80),17),((32,118),18),((33,81),17),((33,119),18),((34,120),19),((35,121),19),((36,82),17),((36,122),18),((37,83),17),((37,123),18),((38,124),19),((39,125),19),((40,84),17),((40,126),18),((41,85),17),((41,127),18),((42,128),19),((43,129),19),((44,10),0),((45,11),0),((46,12),0),((47,13),0),((48,14),0),((49,15),0),((50,16),0),((51,17),0),((52,18),0),((53,19),0),((54,20),0),((55,21),0),((56,22),0),((57,23),0),((58,24),0),((59,25),0),((60,26),0),((61,27),0),((62,28),0),((63,29),0),((64,30),0),((65,31),0),((66,32),0),((67,33),0),((68,34),0),((69,35),0),((70,36),0),((71,37),0),((72,38),0),((73,39),0),((74,40),0),((75,41),0),((76,42),0),((77,43),0),((78,44),0),((79,45),0),((80,46),0),((81,47),0),((82,48),0),((83,49),0),((84,50),0),((85,51),0),((86,52),0),((87,53),0),((88,54),0),((89,55),0),((90,56),0),((91,57),0),((92,58),0),((93,59),0),((94,60),0),((95,61),0),((96,62),0),((97,63),0),((98,96),28),((99,97),28),((100,64),0),((101,65),0),((102,100),28),((103,101),28),((104,66),0),((105,67),0),((106,68),0),((107,69),0),((108,70),0),((109,71),0),((110,72),0),((111,73),0),((112,74),0),((113,75),0),((114,76),0),((115,77),0),((116,78),0),((117,79),0),((118,116),28),((119,117),28),((120,80),0),((121,81),0),((122,120),28),((123,121),28),((124,82),0),((125,83),0),((126,124),28),((127,125),28),((128,84),0),((129,85),0),((130,128),28),((131,129),28),((132,86),0),((133,87),0),((134,88),0),((135,89),0),((136,90),0),((137,91),0),((138,92),0),((139,93),0),((140,94),0),((141,95),0),((142,96),0),((143,97),0),((144,98),0),((145,99),0),((146,100),0),((147,101),0),((148,102),0),((149,103),0),((150,104),0),((151,105),0),((152,106),0),((153,107),0),((154,108),0),((155,109),0),((156,110),0),((157,111),0),((158,112),0),((159,113),0),((160,114),0),((161,115),0),((162,116),0),((163,117),0),((164,118),0),((165,119),0),((166,120),0),((167,121),0),((168,122),0),((169,123),0),((170,124),0),((171,125),0),((172,126),0),((173,127),0),((174,128),0),((175,129),0)]
theorem coordinate_checks : coordinateDenominators.all (fun x =>
    decide (x.1.1<176 ∧ x.1.2<130 ∧ x.2<29)) = true := by decide
theorem coordinate_reference_bounds : ∀ x ∈ coordinateDenominators,
    x.1.1<176 ∧ x.1.2<130 ∧ x.2<29 := by
  intro x hx
  have h := List.all_eq_true.mp coordinate_checks x hx
  simpa only [decide_eq_true_eq] using h
#print axioms coordinate_checks
#print axioms coordinate_reference_bounds
end
end JonesRec.Holonomic.ThirdProjectionDenominators811
