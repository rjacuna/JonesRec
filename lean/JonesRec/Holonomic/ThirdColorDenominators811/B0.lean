import JonesRec.Holonomic.ThirdColorDenominatorFactors811
/-! Original denominators 0..15, before any cancellation.
Source SHA256: 06369159567084fe53947536bd8e95fa206c4c0eb08dd9482de775f49c8989ce -/
namespace JonesRec.Holonomic.ThirdColorDenominators811.B0
open Recon.PolynomialCircuit ThirdColorDenominatorFactors811
noncomputable section
variable {K : Type*} [Field K]
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 100000000
namespace D0
def original : Expr 3 := (.add (.add (.add (.mul (.mul (.int (1)) (.pow (.var 0) 10)) (.pow (.var 1) 8)) (.mul (.mul (.int (-1)) (.pow (.var 0) 14)) (.pow (.var 1) 10))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 14)) (.pow (.var 1) 10)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 18)) (.pow (.var 1) 12)) (.pow (.var 2) 1)))
def factored : Expr 3 := (.mul (.mul (.mul (.mul (.mul (.int (1)) (.pow P0 8)) (.pow P1 10)) (.pow P2 1)) (.pow P3 1)) (.pow P4 1))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 19 16 [16] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ThirdColorGuard811.Regular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : ((((((1 : K)*(eval ![v,N,X] P0)^8)*(eval ![v,N,X] P1)^10)*(eval ![v,N,X] P2)^1)*(eval ![v,N,X] P3)^1)*(eval ![v,N,X] P4)^1) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero one_ne_zero (pow_ne_zero 8 (P0_ne v N X h))) (pow_ne_zero 10 (P1_ne v N X h))) (pow_ne_zero 1 (P2_ne v N X h))) (pow_ne_zero 1 (P3_ne v N X h))) (pow_ne_zero 1 (P4_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v)
    (n k : ℕ) (hk : k ≤ n) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (ThirdColorGuard811.regular_at v hv n k hk)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D0
namespace D1
def original : Expr 3 := (.add (.add (.add (.mul (.mul (.int (1)) (.pow (.var 0) 14)) (.pow (.var 1) 10)) (.mul (.mul (.int (-1)) (.pow (.var 0) 18)) (.pow (.var 1) 12))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 18)) (.pow (.var 1) 12)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 22)) (.pow (.var 1) 14)) (.pow (.var 2) 1)))
def factored : Expr 3 := (.mul (.mul (.mul (.mul (.mul (.int (1)) (.pow P0 10)) (.pow P1 14)) (.pow P2 1)) (.pow P3 1)) (.pow P4 1))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 23 16 [16] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ThirdColorGuard811.Regular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : ((((((1 : K)*(eval ![v,N,X] P0)^10)*(eval ![v,N,X] P1)^14)*(eval ![v,N,X] P2)^1)*(eval ![v,N,X] P3)^1)*(eval ![v,N,X] P4)^1) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero one_ne_zero (pow_ne_zero 10 (P0_ne v N X h))) (pow_ne_zero 14 (P1_ne v N X h))) (pow_ne_zero 1 (P2_ne v N X h))) (pow_ne_zero 1 (P3_ne v N X h))) (pow_ne_zero 1 (P4_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v)
    (n k : ℕ) (hk : k ≤ n) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (ThirdColorGuard811.regular_at v hv n k hk)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D1
namespace D2
def original : Expr 3 := (.add (.add (.add (.mul (.mul (.int (1)) (.pow (.var 0) 18)) (.pow (.var 1) 12)) (.mul (.mul (.int (-1)) (.pow (.var 0) 22)) (.pow (.var 1) 14))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 22)) (.pow (.var 1) 14)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 26)) (.pow (.var 1) 16)) (.pow (.var 2) 1)))
def factored : Expr 3 := (.mul (.mul (.mul (.mul (.mul (.int (1)) (.pow P0 12)) (.pow P1 18)) (.pow P2 1)) (.pow P3 1)) (.pow P4 1))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 27 16 [16] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ThirdColorGuard811.Regular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : ((((((1 : K)*(eval ![v,N,X] P0)^12)*(eval ![v,N,X] P1)^18)*(eval ![v,N,X] P2)^1)*(eval ![v,N,X] P3)^1)*(eval ![v,N,X] P4)^1) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero one_ne_zero (pow_ne_zero 12 (P0_ne v N X h))) (pow_ne_zero 18 (P1_ne v N X h))) (pow_ne_zero 1 (P2_ne v N X h))) (pow_ne_zero 1 (P3_ne v N X h))) (pow_ne_zero 1 (P4_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v)
    (n k : ℕ) (hk : k ≤ n) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (ThirdColorGuard811.regular_at v hv n k hk)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D2
namespace D3
def original : Expr 3 := (.add (.add (.add (.mul (.mul (.int (1)) (.pow (.var 0) 9)) (.pow (.var 1) 6)) (.mul (.mul (.int (-1)) (.pow (.var 0) 13)) (.pow (.var 1) 8))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 13)) (.pow (.var 1) 8)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 17)) (.pow (.var 1) 10)) (.pow (.var 2) 1)))
def factored : Expr 3 := (.mul (.mul (.mul (.mul (.mul (.int (1)) (.pow P0 6)) (.pow P1 9)) (.pow P2 1)) (.pow P3 1)) (.pow P4 1))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 18 16 [16] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ThirdColorGuard811.Regular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : ((((((1 : K)*(eval ![v,N,X] P0)^6)*(eval ![v,N,X] P1)^9)*(eval ![v,N,X] P2)^1)*(eval ![v,N,X] P3)^1)*(eval ![v,N,X] P4)^1) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero one_ne_zero (pow_ne_zero 6 (P0_ne v N X h))) (pow_ne_zero 9 (P1_ne v N X h))) (pow_ne_zero 1 (P2_ne v N X h))) (pow_ne_zero 1 (P3_ne v N X h))) (pow_ne_zero 1 (P4_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v)
    (n k : ℕ) (hk : k ≤ n) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (ThirdColorGuard811.regular_at v hv n k hk)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D3
namespace D4
def original : Expr 3 := (.add (.add (.add (.mul (.mul (.int (1)) (.pow (.var 0) 16)) (.pow (.var 1) 10)) (.mul (.mul (.int (-1)) (.pow (.var 0) 20)) (.pow (.var 1) 12))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 20)) (.pow (.var 1) 12)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 24)) (.pow (.var 1) 14)) (.pow (.var 2) 1)))
def factored : Expr 3 := (.mul (.mul (.mul (.mul (.mul (.int (1)) (.pow P0 10)) (.pow P1 16)) (.pow P2 1)) (.pow P3 1)) (.pow P4 1))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 25 16 [16] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ThirdColorGuard811.Regular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : ((((((1 : K)*(eval ![v,N,X] P0)^10)*(eval ![v,N,X] P1)^16)*(eval ![v,N,X] P2)^1)*(eval ![v,N,X] P3)^1)*(eval ![v,N,X] P4)^1) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero one_ne_zero (pow_ne_zero 10 (P0_ne v N X h))) (pow_ne_zero 16 (P1_ne v N X h))) (pow_ne_zero 1 (P2_ne v N X h))) (pow_ne_zero 1 (P3_ne v N X h))) (pow_ne_zero 1 (P4_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v)
    (n k : ℕ) (hk : k ≤ n) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (ThirdColorGuard811.regular_at v hv n k hk)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D4
namespace D5
def original : Expr 3 := (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 20)) (.pow (.var 1) 12)) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 24)) (.pow (.var 1) 14)) (.pow (.var 2) 1)))
def factored : Expr 3 := (.mul (.mul (.mul (.int (1)) (.pow P0 12)) (.pow P1 20)) (.pow P4 1))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 25 8 [8] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ThirdColorGuard811.Regular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : ((((1 : K)*(eval ![v,N,X] P0)^12)*(eval ![v,N,X] P1)^20)*(eval ![v,N,X] P4)^1) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero one_ne_zero (pow_ne_zero 12 (P0_ne v N X h))) (pow_ne_zero 20 (P1_ne v N X h))) (pow_ne_zero 1 (P4_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v)
    (n k : ℕ) (hk : k ≤ n) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (ThirdColorGuard811.regular_at v hv n k hk)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D5
namespace D6
def original : Expr 3 := (.add (.add (.add (.add (.add (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 12)) (.pow (.var 1) 8)) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 12)) (.pow (.var 1) 8)) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 16)) (.pow (.var 1) 10))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 16)) (.pow (.var 1) 10)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 16)) (.pow (.var 1) 10)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 20)) (.pow (.var 1) 12)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 20)) (.pow (.var 1) 12)) (.pow (.var 2) 2)))
def factored : Expr 3 := (.mul (.mul (.mul (.mul (.mul (.mul (.int (1)) (.pow P5 1)) (.pow P0 8)) (.pow P1 12)) (.pow P2 1)) (.pow P3 1)) (.pow P4 1))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 21 64 [64] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ThirdColorGuard811.Regular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : (((((((1 : K)*(eval ![v,N,X] P5)^1)*(eval ![v,N,X] P0)^8)*(eval ![v,N,X] P1)^12)*(eval ![v,N,X] P2)^1)*(eval ![v,N,X] P3)^1)*(eval ![v,N,X] P4)^1) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero one_ne_zero (pow_ne_zero 1 (P5_ne v N X h))) (pow_ne_zero 8 (P0_ne v N X h))) (pow_ne_zero 12 (P1_ne v N X h))) (pow_ne_zero 1 (P2_ne v N X h))) (pow_ne_zero 1 (P3_ne v N X h))) (pow_ne_zero 1 (P4_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v)
    (n k : ℕ) (hk : k ≤ n) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (ThirdColorGuard811.regular_at v hv n k hk)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D6
namespace D7
def original : Expr 3 := (.add (.add (.add (.add (.add (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 16)) (.pow (.var 1) 10)) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 16)) (.pow (.var 1) 10)) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 20)) (.pow (.var 1) 12))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 20)) (.pow (.var 1) 12)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 20)) (.pow (.var 1) 12)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 24)) (.pow (.var 1) 14)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 24)) (.pow (.var 1) 14)) (.pow (.var 2) 2)))
def factored : Expr 3 := (.mul (.mul (.mul (.mul (.mul (.mul (.int (1)) (.pow P5 1)) (.pow P0 10)) (.pow P1 16)) (.pow P2 1)) (.pow P3 1)) (.pow P4 1))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 25 64 [64] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ThirdColorGuard811.Regular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : (((((((1 : K)*(eval ![v,N,X] P5)^1)*(eval ![v,N,X] P0)^10)*(eval ![v,N,X] P1)^16)*(eval ![v,N,X] P2)^1)*(eval ![v,N,X] P3)^1)*(eval ![v,N,X] P4)^1) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero one_ne_zero (pow_ne_zero 1 (P5_ne v N X h))) (pow_ne_zero 10 (P0_ne v N X h))) (pow_ne_zero 16 (P1_ne v N X h))) (pow_ne_zero 1 (P2_ne v N X h))) (pow_ne_zero 1 (P3_ne v N X h))) (pow_ne_zero 1 (P4_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v)
    (n k : ℕ) (hk : k ≤ n) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (ThirdColorGuard811.regular_at v hv n k hk)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D7
namespace D8
def original : Expr 3 := (.add (.add (.add (.add (.add (.add (.add (.mul (.mul (.int (1)) (.pow (.var 0) 16)) (.pow (.var 1) 10)) (.mul (.mul (.int (-1)) (.pow (.var 0) 20)) (.pow (.var 1) 12))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 20)) (.pow (.var 1) 12)) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 22)) (.pow (.var 1) 14))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 24)) (.pow (.var 1) 14)) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 26)) (.pow (.var 1) 16))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 26)) (.pow (.var 1) 16)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 30)) (.pow (.var 1) 18)) (.pow (.var 2) 1)))
def factored : Expr 3 := (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.int (-1)) (.pow P0 10)) (.pow P1 16)) (.pow P2 1)) (.pow P3 1)) (.pow P6 1)) (.pow P7 1)) (.pow P4 1))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 31 64 [64] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ThirdColorGuard811.Regular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : ((((((((-1 : K)*(eval ![v,N,X] P0)^10)*(eval ![v,N,X] P1)^16)*(eval ![v,N,X] P2)^1)*(eval ![v,N,X] P3)^1)*(eval ![v,N,X] P6)^1)*(eval ![v,N,X] P7)^1)*(eval ![v,N,X] P4)^1) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr one_ne_zero) (pow_ne_zero 10 (P0_ne v N X h))) (pow_ne_zero 16 (P1_ne v N X h))) (pow_ne_zero 1 (P2_ne v N X h))) (pow_ne_zero 1 (P3_ne v N X h))) (pow_ne_zero 1 (P6_ne v N X h))) (pow_ne_zero 1 (P7_ne v N X h))) (pow_ne_zero 1 (P4_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v)
    (n k : ℕ) (hk : k ≤ n) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (ThirdColorGuard811.regular_at v hv n k hk)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D8
namespace D9
def original : Expr 3 := (.add (.add (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 12)) (.pow (.var 1) 4)) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 16)) (.pow (.var 1) 6)) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 18)) (.pow (.var 1) 8))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 22)) (.pow (.var 1) 10)) (.pow (.var 2) 1)))
def factored : Expr 3 := (.mul (.mul (.mul (.mul (.mul (.int (-1)) (.pow P0 4)) (.pow P1 12)) (.pow P6 1)) (.pow P7 1)) (.pow P4 1))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 23 16 [16] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ThirdColorGuard811.Regular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : ((((((-1 : K)*(eval ![v,N,X] P0)^4)*(eval ![v,N,X] P1)^12)*(eval ![v,N,X] P6)^1)*(eval ![v,N,X] P7)^1)*(eval ![v,N,X] P4)^1) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr one_ne_zero) (pow_ne_zero 4 (P0_ne v N X h))) (pow_ne_zero 12 (P1_ne v N X h))) (pow_ne_zero 1 (P6_ne v N X h))) (pow_ne_zero 1 (P7_ne v N X h))) (pow_ne_zero 1 (P4_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v)
    (n k : ℕ) (hk : k ≤ n) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (ThirdColorGuard811.regular_at v hv n k hk)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D9
namespace D10
def original : Expr 3 := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.mul (.int (1)) (.pow (.var 0) 7)) (.pow (.var 1) 4)) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 7)) (.pow (.var 1) 4)) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 11)) (.pow (.var 1) 6))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 11)) (.pow (.var 1) 6)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 11)) (.pow (.var 1) 6)) (.pow (.var 2) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 13)) (.pow (.var 1) 8))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 13)) (.pow (.var 1) 8)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 15)) (.pow (.var 1) 8)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 15)) (.pow (.var 1) 8)) (.pow (.var 2) 2))) (.mul (.mul (.int (1)) (.pow (.var 0) 17)) (.pow (.var 1) 10))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 17)) (.pow (.var 1) 10)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 17)) (.pow (.var 1) 10)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 21)) (.pow (.var 1) 12)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 21)) (.pow (.var 1) 12)) (.pow (.var 2) 2)))
def factored : Expr 3 := (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.int (1)) (.pow P5 1)) (.pow P0 4)) (.pow P1 7)) (.pow P2 1)) (.pow P3 1)) (.pow P6 1)) (.pow P7 1)) (.pow P4 1))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 22 128 [128] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ThirdColorGuard811.Regular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : (((((((((1 : K)*(eval ![v,N,X] P5)^1)*(eval ![v,N,X] P0)^4)*(eval ![v,N,X] P1)^7)*(eval ![v,N,X] P2)^1)*(eval ![v,N,X] P3)^1)*(eval ![v,N,X] P6)^1)*(eval ![v,N,X] P7)^1)*(eval ![v,N,X] P4)^1) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero one_ne_zero (pow_ne_zero 1 (P5_ne v N X h))) (pow_ne_zero 4 (P0_ne v N X h))) (pow_ne_zero 7 (P1_ne v N X h))) (pow_ne_zero 1 (P2_ne v N X h))) (pow_ne_zero 1 (P3_ne v N X h))) (pow_ne_zero 1 (P6_ne v N X h))) (pow_ne_zero 1 (P7_ne v N X h))) (pow_ne_zero 1 (P4_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v)
    (n k : ℕ) (hk : k ≤ n) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (ThirdColorGuard811.regular_at v hv n k hk)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D10
namespace D11
def original : Expr 3 := (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 18)) (.pow (.var 1) 10)) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 22)) (.pow (.var 1) 12)) (.pow (.var 2) 1)))
def factored : Expr 3 := (.mul (.mul (.mul (.int (1)) (.pow P0 10)) (.pow P1 18)) (.pow P4 1))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 23 8 [8] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ThirdColorGuard811.Regular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : ((((1 : K)*(eval ![v,N,X] P0)^10)*(eval ![v,N,X] P1)^18)*(eval ![v,N,X] P4)^1) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero one_ne_zero (pow_ne_zero 10 (P0_ne v N X h))) (pow_ne_zero 18 (P1_ne v N X h))) (pow_ne_zero 1 (P4_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v)
    (n k : ℕ) (hk : k ≤ n) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (ThirdColorGuard811.regular_at v hv n k hk)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D11
namespace D12
def original : Expr 3 := (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 22)) (.pow (.var 1) 12)) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 26)) (.pow (.var 1) 14)) (.pow (.var 2) 1)))
def factored : Expr 3 := (.mul (.mul (.mul (.int (1)) (.pow P0 12)) (.pow P1 22)) (.pow P4 1))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 27 8 [8] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ThirdColorGuard811.Regular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : ((((1 : K)*(eval ![v,N,X] P0)^12)*(eval ![v,N,X] P1)^22)*(eval ![v,N,X] P4)^1) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero one_ne_zero (pow_ne_zero 12 (P0_ne v N X h))) (pow_ne_zero 22 (P1_ne v N X h))) (pow_ne_zero 1 (P4_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v)
    (n k : ℕ) (hk : k ≤ n) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (ThirdColorGuard811.regular_at v hv n k hk)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D12
namespace D13
def original : Expr 3 := (.add (.add (.add (.mul (.mul (.int (1)) (.pow (.var 0) 14)) (.pow (.var 1) 8)) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 14)) (.pow (.var 1) 8)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 18)) (.pow (.var 1) 10)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 18)) (.pow (.var 1) 10)) (.pow (.var 2) 2)))
def factored : Expr 3 := (.mul (.mul (.mul (.mul (.int (1)) (.pow P5 1)) (.pow P0 8)) (.pow P1 14)) (.pow P4 1))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 19 16 [16] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ThirdColorGuard811.Regular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : (((((1 : K)*(eval ![v,N,X] P5)^1)*(eval ![v,N,X] P0)^8)*(eval ![v,N,X] P1)^14)*(eval ![v,N,X] P4)^1) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero one_ne_zero (pow_ne_zero 1 (P5_ne v N X h))) (pow_ne_zero 8 (P0_ne v N X h))) (pow_ne_zero 14 (P1_ne v N X h))) (pow_ne_zero 1 (P4_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v)
    (n k : ℕ) (hk : k ≤ n) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (ThirdColorGuard811.regular_at v hv n k hk)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D13
namespace D14
def original : Expr 3 := (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 14)) (.pow (.var 1) 8)) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 18)) (.pow (.var 1) 10)) (.pow (.var 2) 1)))
def factored : Expr 3 := (.mul (.mul (.mul (.int (1)) (.pow P0 8)) (.pow P1 14)) (.pow P4 1))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 19 8 [8] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ThirdColorGuard811.Regular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : ((((1 : K)*(eval ![v,N,X] P0)^8)*(eval ![v,N,X] P1)^14)*(eval ![v,N,X] P4)^1) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero one_ne_zero (pow_ne_zero 8 (P0_ne v N X h))) (pow_ne_zero 14 (P1_ne v N X h))) (pow_ne_zero 1 (P4_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v)
    (n k : ℕ) (hk : k ≤ n) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (ThirdColorGuard811.regular_at v hv n k hk)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D14
namespace D15
def original : Expr 3 := (.add (.add (.add (.mul (.mul (.int (1)) (.pow (.var 0) 18)) (.pow (.var 1) 10)) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 18)) (.pow (.var 1) 10)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 22)) (.pow (.var 1) 12)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 22)) (.pow (.var 1) 12)) (.pow (.var 2) 2)))
def factored : Expr 3 := (.mul (.mul (.mul (.mul (.int (1)) (.pow P5 1)) (.pow P0 10)) (.pow P1 18)) (.pow P4 1))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 23 16 [16] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ThirdColorGuard811.Regular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : (((((1 : K)*(eval ![v,N,X] P5)^1)*(eval ![v,N,X] P0)^10)*(eval ![v,N,X] P1)^18)*(eval ![v,N,X] P4)^1) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero one_ne_zero (pow_ne_zero 1 (P5_ne v N X h))) (pow_ne_zero 10 (P0_ne v N X h))) (pow_ne_zero 18 (P1_ne v N X h))) (pow_ne_zero 1 (P4_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v)
    (n k : ℕ) (hk : k ≤ n) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (ThirdColorGuard811.regular_at v hv n k hk)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D15
def coordinateDenominators : List ((ℕ × ℕ) × ℕ) := [((0,0),0),((0,1),0),((0,2),1),((0,3),1),((0,4),0),((0,5),0),((0,6),1),((0,7),1),((0,10),1),((0,11),1),((0,12),1),((0,13),1),((0,14),2),((0,15),2),((0,16),2),((0,17),2),((0,18),1),((0,19),1),((0,20),1),((0,21),1),((0,22),2),((0,23),2),((0,24),2),((0,25),2),((0,26),1),((0,27),1),((0,28),1),((0,29),1),((0,30),2),((0,31),2),((0,32),2),((0,33),2),((0,38),1),((0,39),1),((0,40),1),((0,41),1),((0,42),2),((0,43),2),((0,44),2),((0,45),2),((0,50),3),((0,51),3),((0,52),3),((0,53),3),((0,56),4),((0,57),4),((0,60),5),((0,61),5),((0,62),6),((0,63),6),((0,64),7),((0,65),7),((0,68),8),((0,69),8),((0,72),5),((0,73),5),((0,76),9),((0,77),9),((0,78),6),((0,79),6),((0,80),7),((0,81),7),((0,84),10),((0,85),10),((0,88),11),((0,89),11),((0,92),12),((0,93),12),((0,94),13),((0,95),13),((0,96),14),((0,97),14),((0,98),15),((0,99),15),((0,100),11),((0,101),11),((0,108),12),((0,109),12),((0,114),13),((0,115),13),((0,116),14),((0,117),14),((0,118),15),((0,119),15),((0,120),11),((0,121),11),((0,132),0),((0,133),0),((4,112),9),((4,113),9)]
theorem coordinate_checks : coordinateDenominators.all (fun x =>
    decide (x.1.1<174 ∧ x.1.2<174 ∧ 0≤x.2 ∧ x.2<16))=true := by decide
#print axioms coordinate_checks
end
end JonesRec.Holonomic.ThirdColorDenominators811.B0
