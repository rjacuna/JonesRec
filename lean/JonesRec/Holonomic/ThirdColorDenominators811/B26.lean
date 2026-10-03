import JonesRec.Holonomic.ThirdColorDenominatorFactors811
/-! Original denominators 416..431, before any cancellation.
Source SHA256: 06369159567084fe53947536bd8e95fa206c4c0eb08dd9482de775f49c8989ce -/
namespace JonesRec.Holonomic.ThirdColorDenominators811.B26
open Recon.PolynomialCircuit ThirdColorDenominatorFactors811
noncomputable section
variable {K : Type*} [Field K]
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 100000000
namespace D416
def original : Expr 3 := (.add (.add (.add (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 4)) (.pow (.var 1) 6)) (.pow (.var 2) 1)) (.mul (.mul (.int (1)) (.pow (.var 0) 8)) (.pow (.var 1) 8))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 8)) (.pow (.var 1) 8)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 12)) (.pow (.var 1) 10)) (.pow (.var 2) 1)))
def factored : Expr 3 := (.mul (.mul (.mul (.mul (.int (-1)) (.pow P1 4)) (.pow P0 6)) (.pow P10 1)) (.pow P4 1))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 13 16 [16] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ThirdColorGuard811.Regular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : (((((-1 : K)*(eval ![v,N,X] P1)^4)*(eval ![v,N,X] P0)^6)*(eval ![v,N,X] P10)^1)*(eval ![v,N,X] P4)^1) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr one_ne_zero) (pow_ne_zero 4 (P1_ne v N X h))) (pow_ne_zero 6 (P0_ne v N X h))) (pow_ne_zero 1 (P10_ne v N X h))) (pow_ne_zero 1 (P4_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v)
    (n k : ℕ) (hk : k ≤ n) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (ThirdColorGuard811.regular_at v hv n k hk)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D416
namespace D417
def original : Expr 3 := (.add (.add (.add (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 8)) (.pow (.var 1) 8)) (.pow (.var 2) 1)) (.mul (.mul (.int (-1)) (.pow (.var 0) 12)) (.pow (.var 1) 10))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 12)) (.pow (.var 1) 10)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 16)) (.pow (.var 1) 12)) (.pow (.var 2) 1)))
def factored : Expr 3 := (.mul (.mul (.mul (.mul (.int (1)) (.pow P0 8)) (.pow P1 8)) (.pow P10 1)) (.pow P4 1))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 17 16 [16] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ThirdColorGuard811.Regular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : (((((1 : K)*(eval ![v,N,X] P0)^8)*(eval ![v,N,X] P1)^8)*(eval ![v,N,X] P10)^1)*(eval ![v,N,X] P4)^1) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero one_ne_zero (pow_ne_zero 8 (P0_ne v N X h))) (pow_ne_zero 8 (P1_ne v N X h))) (pow_ne_zero 1 (P10_ne v N X h))) (pow_ne_zero 1 (P4_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v)
    (n k : ℕ) (hk : k ≤ n) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (ThirdColorGuard811.regular_at v hv n k hk)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D417
namespace D418
def original : Expr 3 := (.add (.add (.add (.add (.add (.add (.add (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 4)) (.pow (.var 1) 6)) (.pow (.var 2) 1)) (.mul (.mul (.int (1)) (.pow (.var 0) 8)) (.pow (.var 1) 8))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 8)) (.pow (.var 1) 8)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 10)) (.pow (.var 1) 10)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 12)) (.pow (.var 1) 10)) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 14)) (.pow (.var 1) 12))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 14)) (.pow (.var 1) 12)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 18)) (.pow (.var 1) 14)) (.pow (.var 2) 1)))
def factored : Expr 3 := (.mul (.mul (.mul (.mul (.mul (.mul (.int (1)) (.pow P1 4)) (.pow P0 6)) (.pow P6 1)) (.pow P7 1)) (.pow P10 1)) (.pow P4 1))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 19 32 [32] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ThirdColorGuard811.Regular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : (((((((1 : K)*(eval ![v,N,X] P1)^4)*(eval ![v,N,X] P0)^6)*(eval ![v,N,X] P6)^1)*(eval ![v,N,X] P7)^1)*(eval ![v,N,X] P10)^1)*(eval ![v,N,X] P4)^1) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero one_ne_zero (pow_ne_zero 4 (P1_ne v N X h))) (pow_ne_zero 6 (P0_ne v N X h))) (pow_ne_zero 1 (P6_ne v N X h))) (pow_ne_zero 1 (P7_ne v N X h))) (pow_ne_zero 1 (P10_ne v N X h))) (pow_ne_zero 1 (P4_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v)
    (n k : ℕ) (hk : k ≤ n) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (ThirdColorGuard811.regular_at v hv n k hk)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D418
namespace D419
def original : Expr 3 := (.add (.add (.add (.add (.add (.add (.add (.mul (.mul (.int (1)) (.pow (.var 1) 2)) (.pow (.var 2) 1)) (.mul (.mul (.int (-1)) (.pow (.var 0) 4)) (.pow (.var 1) 4))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 4)) (.pow (.var 1) 4)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.pow (.var 1) 6)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 8)) (.pow (.var 1) 6)) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 10)) (.pow (.var 1) 8))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 10)) (.pow (.var 1) 8)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 14)) (.pow (.var 1) 10)) (.pow (.var 2) 1)))
def factored : Expr 3 := (.mul (.mul (.mul (.mul (.mul (.int (-1)) (.pow P0 2)) (.pow P6 1)) (.pow P7 1)) (.pow P10 1)) (.pow P4 1))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 15 32 [32] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ThirdColorGuard811.Regular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : ((((((-1 : K)*(eval ![v,N,X] P0)^2)*(eval ![v,N,X] P6)^1)*(eval ![v,N,X] P7)^1)*(eval ![v,N,X] P10)^1)*(eval ![v,N,X] P4)^1) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr one_ne_zero) (pow_ne_zero 2 (P0_ne v N X h))) (pow_ne_zero 1 (P6_ne v N X h))) (pow_ne_zero 1 (P7_ne v N X h))) (pow_ne_zero 1 (P10_ne v N X h))) (pow_ne_zero 1 (P4_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v)
    (n k : ℕ) (hk : k ≤ n) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (ThirdColorGuard811.regular_at v hv n k hk)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D419
namespace D420
def original : Expr 3 := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 8)) (.pow (.var 1) 8)) (.pow (.var 2) 1)) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 10)) (.pow (.var 1) 10)) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 12)) (.pow (.var 1) 10))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 12)) (.pow (.var 1) 10)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 12)) (.pow (.var 1) 10)) (.pow (.var 2) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 14)) (.pow (.var 1) 12))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 14)) (.pow (.var 1) 12)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 14)) (.pow (.var 1) 12)) (.pow (.var 2) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 16)) (.pow (.var 1) 12))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 16)) (.pow (.var 1) 12)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 16)) (.pow (.var 1) 12)) (.pow (.var 2) 2))) (.mul (.mul (.int (1)) (.pow (.var 0) 18)) (.pow (.var 1) 14))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 18)) (.pow (.var 1) 14)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 18)) (.pow (.var 1) 14)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 20)) (.pow (.var 1) 14)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 22)) (.pow (.var 1) 16)) (.pow (.var 2) 1)))
def factored : Expr 3 := (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.int (-1)) (.pow P0 8)) (.pow P1 8)) (.pow P13 1)) (.pow P14 1)) (.pow P2 1)) (.pow P3 1)) (.pow P10 1)) (.pow P4 1))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 23 128 [128] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ThirdColorGuard811.Regular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : (((((((((-1 : K)*(eval ![v,N,X] P0)^8)*(eval ![v,N,X] P1)^8)*(eval ![v,N,X] P13)^1)*(eval ![v,N,X] P14)^1)*(eval ![v,N,X] P2)^1)*(eval ![v,N,X] P3)^1)*(eval ![v,N,X] P10)^1)*(eval ![v,N,X] P4)^1) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr one_ne_zero) (pow_ne_zero 8 (P0_ne v N X h))) (pow_ne_zero 8 (P1_ne v N X h))) (pow_ne_zero 1 (P13_ne v N X h))) (pow_ne_zero 1 (P14_ne v N X h))) (pow_ne_zero 1 (P2_ne v N X h))) (pow_ne_zero 1 (P3_ne v N X h))) (pow_ne_zero 1 (P10_ne v N X h))) (pow_ne_zero 1 (P4_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v)
    (n k : ℕ) (hk : k ≤ n) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (ThirdColorGuard811.regular_at v hv n k hk)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D420
namespace D421
def original : Expr 3 := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 8)) (.pow (.var 1) 8)) (.pow (.var 2) 1)) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 10)) (.pow (.var 1) 10)) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 12)) (.pow (.var 1) 10))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 12)) (.pow (.var 1) 10)) (.pow (.var 2) 2))) (.mul (.mul (.int (1)) (.pow (.var 0) 14)) (.pow (.var 1) 12))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 14)) (.pow (.var 1) 12)) (.pow (.var 2) 2))) (.mul (.mul (.int (1)) (.pow (.var 0) 20)) (.pow (.var 1) 14))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 20)) (.pow (.var 1) 14)) (.pow (.var 2) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 22)) (.pow (.var 1) 16))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 22)) (.pow (.var 1) 16)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 24)) (.pow (.var 1) 16)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 26)) (.pow (.var 1) 18)) (.pow (.var 2) 1)))
def factored : Expr 3 := (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.int (1)) (.pow P0 8)) (.pow P1 8)) (.pow P13 1)) (.pow P14 1)) (.pow P2 1)) (.pow P3 1)) (.pow P10 1)) (.pow P11 1)) (.pow P4 1))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 27 256 [256] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ThirdColorGuard811.Regular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : ((((((((((1 : K)*(eval ![v,N,X] P0)^8)*(eval ![v,N,X] P1)^8)*(eval ![v,N,X] P13)^1)*(eval ![v,N,X] P14)^1)*(eval ![v,N,X] P2)^1)*(eval ![v,N,X] P3)^1)*(eval ![v,N,X] P10)^1)*(eval ![v,N,X] P11)^1)*(eval ![v,N,X] P4)^1) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero one_ne_zero (pow_ne_zero 8 (P0_ne v N X h))) (pow_ne_zero 8 (P1_ne v N X h))) (pow_ne_zero 1 (P13_ne v N X h))) (pow_ne_zero 1 (P14_ne v N X h))) (pow_ne_zero 1 (P2_ne v N X h))) (pow_ne_zero 1 (P3_ne v N X h))) (pow_ne_zero 1 (P10_ne v N X h))) (pow_ne_zero 1 (P11_ne v N X h))) (pow_ne_zero 1 (P4_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v)
    (n k : ℕ) (hk : k ≤ n) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (ThirdColorGuard811.regular_at v hv n k hk)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D421
namespace D422
def original : Expr 3 := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 12)) (.pow (.var 1) 10)) (.pow (.var 2) 1)) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 14)) (.pow (.var 1) 12)) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 16)) (.pow (.var 1) 12))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 16)) (.pow (.var 1) 12)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 16)) (.pow (.var 1) 12)) (.pow (.var 2) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 18)) (.pow (.var 1) 14))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 18)) (.pow (.var 1) 14)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 18)) (.pow (.var 1) 14)) (.pow (.var 2) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 20)) (.pow (.var 1) 14))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 20)) (.pow (.var 1) 14)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 20)) (.pow (.var 1) 14)) (.pow (.var 2) 2))) (.mul (.mul (.int (1)) (.pow (.var 0) 22)) (.pow (.var 1) 16))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 22)) (.pow (.var 1) 16)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 22)) (.pow (.var 1) 16)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 24)) (.pow (.var 1) 16)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 26)) (.pow (.var 1) 18)) (.pow (.var 2) 1)))
def factored : Expr 3 := (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.int (-1)) (.pow P0 10)) (.pow P1 12)) (.pow P13 1)) (.pow P14 1)) (.pow P2 1)) (.pow P3 1)) (.pow P10 1)) (.pow P4 1))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 27 128 [128] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ThirdColorGuard811.Regular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : (((((((((-1 : K)*(eval ![v,N,X] P0)^10)*(eval ![v,N,X] P1)^12)*(eval ![v,N,X] P13)^1)*(eval ![v,N,X] P14)^1)*(eval ![v,N,X] P2)^1)*(eval ![v,N,X] P3)^1)*(eval ![v,N,X] P10)^1)*(eval ![v,N,X] P4)^1) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr one_ne_zero) (pow_ne_zero 10 (P0_ne v N X h))) (pow_ne_zero 12 (P1_ne v N X h))) (pow_ne_zero 1 (P13_ne v N X h))) (pow_ne_zero 1 (P14_ne v N X h))) (pow_ne_zero 1 (P2_ne v N X h))) (pow_ne_zero 1 (P3_ne v N X h))) (pow_ne_zero 1 (P10_ne v N X h))) (pow_ne_zero 1 (P4_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v)
    (n k : ℕ) (hk : k ≤ n) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (ThirdColorGuard811.regular_at v hv n k hk)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D422
namespace D423
def original : Expr 3 := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 12)) (.pow (.var 1) 10)) (.pow (.var 2) 1)) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 14)) (.pow (.var 1) 12)) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 16)) (.pow (.var 1) 12))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 16)) (.pow (.var 1) 12)) (.pow (.var 2) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 18)) (.pow (.var 1) 14))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 18)) (.pow (.var 1) 14)) (.pow (.var 2) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 24)) (.pow (.var 1) 16))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 24)) (.pow (.var 1) 16)) (.pow (.var 2) 2))) (.mul (.mul (.int (1)) (.pow (.var 0) 26)) (.pow (.var 1) 18))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 26)) (.pow (.var 1) 18)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 28)) (.pow (.var 1) 18)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 30)) (.pow (.var 1) 20)) (.pow (.var 2) 1)))
def factored : Expr 3 := (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.int (-1)) (.pow P0 10)) (.pow P1 12)) (.pow P13 1)) (.pow P14 1)) (.pow P2 1)) (.pow P3 1)) (.pow P10 1)) (.pow P11 1)) (.pow P4 1))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 31 256 [256] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ThirdColorGuard811.Regular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : ((((((((((-1 : K)*(eval ![v,N,X] P0)^10)*(eval ![v,N,X] P1)^12)*(eval ![v,N,X] P13)^1)*(eval ![v,N,X] P14)^1)*(eval ![v,N,X] P2)^1)*(eval ![v,N,X] P3)^1)*(eval ![v,N,X] P10)^1)*(eval ![v,N,X] P11)^1)*(eval ![v,N,X] P4)^1) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr one_ne_zero) (pow_ne_zero 10 (P0_ne v N X h))) (pow_ne_zero 12 (P1_ne v N X h))) (pow_ne_zero 1 (P13_ne v N X h))) (pow_ne_zero 1 (P14_ne v N X h))) (pow_ne_zero 1 (P2_ne v N X h))) (pow_ne_zero 1 (P3_ne v N X h))) (pow_ne_zero 1 (P10_ne v N X h))) (pow_ne_zero 1 (P11_ne v N X h))) (pow_ne_zero 1 (P4_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v)
    (n k : ℕ) (hk : k ≤ n) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (ThirdColorGuard811.regular_at v hv n k hk)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D423
namespace D424
def original : Expr 3 := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 8)) (.pow (.var 1) 8)) (.pow (.var 2) 1)) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 10)) (.pow (.var 1) 10)) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 12)) (.pow (.var 1) 10))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 12)) (.pow (.var 1) 10)) (.pow (.var 2) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 14)) (.pow (.var 1) 12))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 14)) (.pow (.var 1) 12)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 14)) (.pow (.var 1) 12)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 16)) (.pow (.var 1) 14)) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 18)) (.pow (.var 1) 14))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 18)) (.pow (.var 1) 14)) (.pow (.var 2) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 20)) (.pow (.var 1) 14))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 20)) (.pow (.var 1) 14)) (.pow (.var 2) 2))) (.mul (.mul (.int (1)) (.pow (.var 0) 20)) (.pow (.var 1) 16))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 20)) (.pow (.var 1) 16)) (.pow (.var 2) 2))) (.mul (.mul (.int (1)) (.pow (.var 0) 22)) (.pow (.var 1) 16))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 22)) (.pow (.var 1) 16)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 24)) (.pow (.var 1) 16)) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 26)) (.pow (.var 1) 18))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 26)) (.pow (.var 1) 18)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 26)) (.pow (.var 1) 18)) (.pow (.var 2) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 28)) (.pow (.var 1) 20))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 28)) (.pow (.var 1) 20)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 30)) (.pow (.var 1) 20)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 32)) (.pow (.var 1) 22)) (.pow (.var 2) 1)))
def factored : Expr 3 := (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.int (1)) (.pow P0 8)) (.pow P1 8)) (.pow P13 1)) (.pow P14 1)) (.pow P2 1)) (.pow P3 1)) (.pow P6 1)) (.pow P7 1)) (.pow P10 1)) (.pow P11 1)) (.pow P4 1))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 33 1024 [1024] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ThirdColorGuard811.Regular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : ((((((((((((1 : K)*(eval ![v,N,X] P0)^8)*(eval ![v,N,X] P1)^8)*(eval ![v,N,X] P13)^1)*(eval ![v,N,X] P14)^1)*(eval ![v,N,X] P2)^1)*(eval ![v,N,X] P3)^1)*(eval ![v,N,X] P6)^1)*(eval ![v,N,X] P7)^1)*(eval ![v,N,X] P10)^1)*(eval ![v,N,X] P11)^1)*(eval ![v,N,X] P4)^1) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero one_ne_zero (pow_ne_zero 8 (P0_ne v N X h))) (pow_ne_zero 8 (P1_ne v N X h))) (pow_ne_zero 1 (P13_ne v N X h))) (pow_ne_zero 1 (P14_ne v N X h))) (pow_ne_zero 1 (P2_ne v N X h))) (pow_ne_zero 1 (P3_ne v N X h))) (pow_ne_zero 1 (P6_ne v N X h))) (pow_ne_zero 1 (P7_ne v N X h))) (pow_ne_zero 1 (P10_ne v N X h))) (pow_ne_zero 1 (P11_ne v N X h))) (pow_ne_zero 1 (P4_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v)
    (n k : ℕ) (hk : k ≤ n) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (ThirdColorGuard811.regular_at v hv n k hk)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D424
namespace D425
def original : Expr 3 := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 12)) (.pow (.var 1) 10)) (.pow (.var 2) 1)) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 14)) (.pow (.var 1) 12)) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 16)) (.pow (.var 1) 12))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 16)) (.pow (.var 1) 12)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 16)) (.pow (.var 1) 12)) (.pow (.var 2) 2))) (.mul (.mul (.int (1)) (.pow (.var 0) 18)) (.pow (.var 1) 14))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 18)) (.pow (.var 1) 14)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 18)) (.pow (.var 1) 14)) (.pow (.var 2) 2))) (.mul (.mul (.int (1)) (.pow (.var 0) 20)) (.pow (.var 1) 14))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 20)) (.pow (.var 1) 14)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 20)) (.pow (.var 1) 14)) (.pow (.var 2) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 22)) (.pow (.var 1) 16))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 22)) (.pow (.var 1) 16)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 22)) (.pow (.var 1) 16)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 24)) (.pow (.var 1) 16)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 26)) (.pow (.var 1) 18)) (.pow (.var 2) 1)))
def factored : Expr 3 := (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.int (1)) (.pow P0 10)) (.pow P1 12)) (.pow P13 1)) (.pow P14 1)) (.pow P2 1)) (.pow P3 1)) (.pow P10 1)) (.pow P4 1))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 27 128 [128] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ThirdColorGuard811.Regular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : (((((((((1 : K)*(eval ![v,N,X] P0)^10)*(eval ![v,N,X] P1)^12)*(eval ![v,N,X] P13)^1)*(eval ![v,N,X] P14)^1)*(eval ![v,N,X] P2)^1)*(eval ![v,N,X] P3)^1)*(eval ![v,N,X] P10)^1)*(eval ![v,N,X] P4)^1) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero one_ne_zero (pow_ne_zero 10 (P0_ne v N X h))) (pow_ne_zero 12 (P1_ne v N X h))) (pow_ne_zero 1 (P13_ne v N X h))) (pow_ne_zero 1 (P14_ne v N X h))) (pow_ne_zero 1 (P2_ne v N X h))) (pow_ne_zero 1 (P3_ne v N X h))) (pow_ne_zero 1 (P10_ne v N X h))) (pow_ne_zero 1 (P4_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v)
    (n k : ℕ) (hk : k ≤ n) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (ThirdColorGuard811.regular_at v hv n k hk)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D425
namespace D426
def original : Expr 3 := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 8)) (.pow (.var 1) 8)) (.pow (.var 2) 1)) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 10)) (.pow (.var 1) 10)) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 12)) (.pow (.var 1) 10))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 12)) (.pow (.var 1) 10)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 12)) (.pow (.var 1) 10)) (.pow (.var 2) 2))) (.mul (.mul (.int (1)) (.pow (.var 0) 14)) (.pow (.var 1) 12))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 14)) (.pow (.var 1) 12)) (.pow (.var 2) 2))) (.mul (.mul (.int (1)) (.pow (.var 0) 16)) (.pow (.var 1) 12))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 16)) (.pow (.var 1) 12)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 16)) (.pow (.var 1) 12)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 16)) (.pow (.var 1) 14)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 20)) (.pow (.var 1) 14)) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 20)) (.pow (.var 1) 16))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 20)) (.pow (.var 1) 16)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 20)) (.pow (.var 1) 16)) (.pow (.var 2) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 22)) (.pow (.var 1) 16))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 22)) (.pow (.var 1) 16)) (.pow (.var 2) 2))) (.mul (.mul (.int (1)) (.pow (.var 0) 24)) (.pow (.var 1) 18))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 24)) (.pow (.var 1) 18)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 24)) (.pow (.var 1) 18)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 26)) (.pow (.var 1) 18)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 28)) (.pow (.var 1) 20)) (.pow (.var 2) 1)))
def factored : Expr 3 := (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.int (-1)) (.pow P0 8)) (.pow P1 8)) (.pow P13 1)) (.pow P14 1)) (.pow P2 1)) (.pow P3 1)) (.pow P6 1)) (.pow P7 1)) (.pow P10 1)) (.pow P4 1))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 29 512 [512] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ThirdColorGuard811.Regular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : (((((((((((-1 : K)*(eval ![v,N,X] P0)^8)*(eval ![v,N,X] P1)^8)*(eval ![v,N,X] P13)^1)*(eval ![v,N,X] P14)^1)*(eval ![v,N,X] P2)^1)*(eval ![v,N,X] P3)^1)*(eval ![v,N,X] P6)^1)*(eval ![v,N,X] P7)^1)*(eval ![v,N,X] P10)^1)*(eval ![v,N,X] P4)^1) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr one_ne_zero) (pow_ne_zero 8 (P0_ne v N X h))) (pow_ne_zero 8 (P1_ne v N X h))) (pow_ne_zero 1 (P13_ne v N X h))) (pow_ne_zero 1 (P14_ne v N X h))) (pow_ne_zero 1 (P2_ne v N X h))) (pow_ne_zero 1 (P3_ne v N X h))) (pow_ne_zero 1 (P6_ne v N X h))) (pow_ne_zero 1 (P7_ne v N X h))) (pow_ne_zero 1 (P10_ne v N X h))) (pow_ne_zero 1 (P4_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v)
    (n k : ℕ) (hk : k ≤ n) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (ThirdColorGuard811.regular_at v hv n k hk)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D426
namespace D427
def original : Expr 3 := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 8)) (.pow (.var 1) 8)) (.pow (.var 2) 1)) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 10)) (.pow (.var 1) 10)) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 12)) (.pow (.var 1) 10))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 12)) (.pow (.var 1) 10)) (.pow (.var 2) 2))) (.mul (.mul (.int (1)) (.pow (.var 0) 14)) (.pow (.var 1) 12))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 14)) (.pow (.var 1) 12)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 14)) (.pow (.var 1) 12)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 16)) (.pow (.var 1) 14)) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 18)) (.pow (.var 1) 14))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 18)) (.pow (.var 1) 14)) (.pow (.var 2) 2))) (.mul (.mul (.int (1)) (.pow (.var 0) 20)) (.pow (.var 1) 14))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 20)) (.pow (.var 1) 14)) (.pow (.var 2) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 20)) (.pow (.var 1) 16))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 20)) (.pow (.var 1) 16)) (.pow (.var 2) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 22)) (.pow (.var 1) 16))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 22)) (.pow (.var 1) 16)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 24)) (.pow (.var 1) 16)) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 26)) (.pow (.var 1) 18))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 26)) (.pow (.var 1) 18)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 26)) (.pow (.var 1) 18)) (.pow (.var 2) 2))) (.mul (.mul (.int (1)) (.pow (.var 0) 28)) (.pow (.var 1) 20))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 28)) (.pow (.var 1) 20)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 30)) (.pow (.var 1) 20)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 32)) (.pow (.var 1) 22)) (.pow (.var 2) 1)))
def factored : Expr 3 := (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.int (-1)) (.pow P0 8)) (.pow P1 8)) (.pow P13 1)) (.pow P14 1)) (.pow P2 1)) (.pow P3 1)) (.pow P6 1)) (.pow P7 1)) (.pow P10 1)) (.pow P11 1)) (.pow P4 1))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 33 1024 [1024] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ThirdColorGuard811.Regular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : ((((((((((((-1 : K)*(eval ![v,N,X] P0)^8)*(eval ![v,N,X] P1)^8)*(eval ![v,N,X] P13)^1)*(eval ![v,N,X] P14)^1)*(eval ![v,N,X] P2)^1)*(eval ![v,N,X] P3)^1)*(eval ![v,N,X] P6)^1)*(eval ![v,N,X] P7)^1)*(eval ![v,N,X] P10)^1)*(eval ![v,N,X] P11)^1)*(eval ![v,N,X] P4)^1) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr one_ne_zero) (pow_ne_zero 8 (P0_ne v N X h))) (pow_ne_zero 8 (P1_ne v N X h))) (pow_ne_zero 1 (P13_ne v N X h))) (pow_ne_zero 1 (P14_ne v N X h))) (pow_ne_zero 1 (P2_ne v N X h))) (pow_ne_zero 1 (P3_ne v N X h))) (pow_ne_zero 1 (P6_ne v N X h))) (pow_ne_zero 1 (P7_ne v N X h))) (pow_ne_zero 1 (P10_ne v N X h))) (pow_ne_zero 1 (P11_ne v N X h))) (pow_ne_zero 1 (P4_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v)
    (n k : ℕ) (hk : k ≤ n) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (ThirdColorGuard811.regular_at v hv n k hk)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D427
namespace D428
def original : Expr 3 := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 12)) (.pow (.var 1) 10)) (.pow (.var 2) 1)) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 14)) (.pow (.var 1) 12)) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 16)) (.pow (.var 1) 12))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 16)) (.pow (.var 1) 12)) (.pow (.var 2) 2))) (.mul (.mul (.int (1)) (.pow (.var 0) 18)) (.pow (.var 1) 14))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 18)) (.pow (.var 1) 14)) (.pow (.var 2) 2))) (.mul (.mul (.int (1)) (.pow (.var 0) 24)) (.pow (.var 1) 16))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 24)) (.pow (.var 1) 16)) (.pow (.var 2) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 26)) (.pow (.var 1) 18))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 26)) (.pow (.var 1) 18)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 28)) (.pow (.var 1) 18)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 30)) (.pow (.var 1) 20)) (.pow (.var 2) 1)))
def factored : Expr 3 := (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.int (1)) (.pow P0 10)) (.pow P1 12)) (.pow P13 1)) (.pow P14 1)) (.pow P2 1)) (.pow P3 1)) (.pow P10 1)) (.pow P11 1)) (.pow P4 1))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 31 256 [256] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ThirdColorGuard811.Regular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : ((((((((((1 : K)*(eval ![v,N,X] P0)^10)*(eval ![v,N,X] P1)^12)*(eval ![v,N,X] P13)^1)*(eval ![v,N,X] P14)^1)*(eval ![v,N,X] P2)^1)*(eval ![v,N,X] P3)^1)*(eval ![v,N,X] P10)^1)*(eval ![v,N,X] P11)^1)*(eval ![v,N,X] P4)^1) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero one_ne_zero (pow_ne_zero 10 (P0_ne v N X h))) (pow_ne_zero 12 (P1_ne v N X h))) (pow_ne_zero 1 (P13_ne v N X h))) (pow_ne_zero 1 (P14_ne v N X h))) (pow_ne_zero 1 (P2_ne v N X h))) (pow_ne_zero 1 (P3_ne v N X h))) (pow_ne_zero 1 (P10_ne v N X h))) (pow_ne_zero 1 (P11_ne v N X h))) (pow_ne_zero 1 (P4_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v)
    (n k : ℕ) (hk : k ≤ n) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (ThirdColorGuard811.regular_at v hv n k hk)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D428
namespace D429
def original : Expr 3 := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 4)) (.pow (.var 1) 4)) (.pow (.var 2) 1)) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.pow (.var 1) 6)) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 8)) (.pow (.var 1) 6))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 8)) (.pow (.var 1) 6)) (.pow (.var 2) 2))) (.mul (.mul (.int (1)) (.pow (.var 0) 10)) (.pow (.var 1) 8))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 10)) (.pow (.var 1) 8)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 10)) (.pow (.var 1) 8)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 12)) (.pow (.var 1) 8)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 12)) (.pow (.var 1) 10)) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 14)) (.pow (.var 1) 10))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 14)) (.pow (.var 1) 10)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 14)) (.pow (.var 1) 10)) (.pow (.var 2) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 16)) (.pow (.var 1) 12))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 16)) (.pow (.var 1) 12)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 18)) (.pow (.var 1) 12)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 20)) (.pow (.var 1) 14)) (.pow (.var 2) 1)))
def factored : Expr 3 := (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.int (1)) (.pow P0 4)) (.pow P1 4)) (.pow P13 1)) (.pow P14 1)) (.pow P6 1)) (.pow P7 1)) (.pow P10 1)) (.pow P4 1))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 21 128 [128] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ThirdColorGuard811.Regular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : (((((((((1 : K)*(eval ![v,N,X] P0)^4)*(eval ![v,N,X] P1)^4)*(eval ![v,N,X] P13)^1)*(eval ![v,N,X] P14)^1)*(eval ![v,N,X] P6)^1)*(eval ![v,N,X] P7)^1)*(eval ![v,N,X] P10)^1)*(eval ![v,N,X] P4)^1) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero one_ne_zero (pow_ne_zero 4 (P0_ne v N X h))) (pow_ne_zero 4 (P1_ne v N X h))) (pow_ne_zero 1 (P13_ne v N X h))) (pow_ne_zero 1 (P14_ne v N X h))) (pow_ne_zero 1 (P6_ne v N X h))) (pow_ne_zero 1 (P7_ne v N X h))) (pow_ne_zero 1 (P10_ne v N X h))) (pow_ne_zero 1 (P4_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v)
    (n k : ℕ) (hk : k ≤ n) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (ThirdColorGuard811.regular_at v hv n k hk)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D429
namespace D430
def original : Expr 3 := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 4)) (.pow (.var 1) 4)) (.pow (.var 2) 1)) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.pow (.var 1) 6)) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 8)) (.pow (.var 1) 6))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 8)) (.pow (.var 1) 6)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 8)) (.pow (.var 1) 6)) (.pow (.var 2) 2))) (.mul (.mul (.int (1)) (.pow (.var 0) 10)) (.pow (.var 1) 8))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 10)) (.pow (.var 1) 8)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 10)) (.pow (.var 1) 8)) (.pow (.var 2) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 12)) (.pow (.var 1) 8))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 12)) (.pow (.var 1) 8)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 12)) (.pow (.var 1) 8)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 12)) (.pow (.var 1) 10)) (.pow (.var 2) 1))) (.mul (.mul (.int (2)) (.pow (.var 0) 14)) (.pow (.var 1) 10))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 14)) (.pow (.var 1) 10)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 14)) (.pow (.var 1) 10)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 16)) (.pow (.var 1) 10)) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 16)) (.pow (.var 1) 12))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 16)) (.pow (.var 1) 12)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 16)) (.pow (.var 1) 12)) (.pow (.var 2) 2))) (.mul (.mul (.int (1)) (.pow (.var 0) 18)) (.pow (.var 1) 12))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 18)) (.pow (.var 1) 12)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 18)) (.pow (.var 1) 12)) (.pow (.var 2) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 20)) (.pow (.var 1) 14))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 20)) (.pow (.var 1) 14)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 20)) (.pow (.var 1) 14)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 22)) (.pow (.var 1) 14)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 24)) (.pow (.var 1) 16)) (.pow (.var 2) 1)))
def factored : Expr 3 := (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.int (1)) (.pow P0 4)) (.pow P1 4)) (.pow P13 1)) (.pow P14 1)) (.pow P6 1)) (.pow P7 1)) (.pow P10 1)) (.pow P11 1)) (.pow P4 1))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 25 256 [256] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ThirdColorGuard811.Regular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : ((((((((((1 : K)*(eval ![v,N,X] P0)^4)*(eval ![v,N,X] P1)^4)*(eval ![v,N,X] P13)^1)*(eval ![v,N,X] P14)^1)*(eval ![v,N,X] P6)^1)*(eval ![v,N,X] P7)^1)*(eval ![v,N,X] P10)^1)*(eval ![v,N,X] P11)^1)*(eval ![v,N,X] P4)^1) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero one_ne_zero (pow_ne_zero 4 (P0_ne v N X h))) (pow_ne_zero 4 (P1_ne v N X h))) (pow_ne_zero 1 (P13_ne v N X h))) (pow_ne_zero 1 (P14_ne v N X h))) (pow_ne_zero 1 (P6_ne v N X h))) (pow_ne_zero 1 (P7_ne v N X h))) (pow_ne_zero 1 (P10_ne v N X h))) (pow_ne_zero 1 (P11_ne v N X h))) (pow_ne_zero 1 (P4_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v)
    (n k : ℕ) (hk : k ≤ n) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (ThirdColorGuard811.regular_at v hv n k hk)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D430
namespace D431
def original : Expr 3 := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 8)) (.pow (.var 1) 8)) (.pow (.var 2) 1)) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 10)) (.pow (.var 1) 10)) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 12)) (.pow (.var 1) 10))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 12)) (.pow (.var 1) 10)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 12)) (.pow (.var 1) 10)) (.pow (.var 2) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 14)) (.pow (.var 1) 12))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 14)) (.pow (.var 1) 12)) (.pow (.var 2) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 16)) (.pow (.var 1) 12))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 16)) (.pow (.var 1) 12)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 16)) (.pow (.var 1) 12)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 16)) (.pow (.var 1) 14)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 20)) (.pow (.var 1) 14)) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 20)) (.pow (.var 1) 16))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 20)) (.pow (.var 1) 16)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 20)) (.pow (.var 1) 16)) (.pow (.var 2) 2))) (.mul (.mul (.int (1)) (.pow (.var 0) 22)) (.pow (.var 1) 16))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 22)) (.pow (.var 1) 16)) (.pow (.var 2) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 24)) (.pow (.var 1) 18))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 24)) (.pow (.var 1) 18)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 24)) (.pow (.var 1) 18)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 26)) (.pow (.var 1) 18)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 28)) (.pow (.var 1) 20)) (.pow (.var 2) 1)))
def factored : Expr 3 := (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.int (1)) (.pow P0 8)) (.pow P1 8)) (.pow P13 1)) (.pow P14 1)) (.pow P2 1)) (.pow P3 1)) (.pow P6 1)) (.pow P7 1)) (.pow P10 1)) (.pow P4 1))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 29 512 [512] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ThirdColorGuard811.Regular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : (((((((((((1 : K)*(eval ![v,N,X] P0)^8)*(eval ![v,N,X] P1)^8)*(eval ![v,N,X] P13)^1)*(eval ![v,N,X] P14)^1)*(eval ![v,N,X] P2)^1)*(eval ![v,N,X] P3)^1)*(eval ![v,N,X] P6)^1)*(eval ![v,N,X] P7)^1)*(eval ![v,N,X] P10)^1)*(eval ![v,N,X] P4)^1) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero one_ne_zero (pow_ne_zero 8 (P0_ne v N X h))) (pow_ne_zero 8 (P1_ne v N X h))) (pow_ne_zero 1 (P13_ne v N X h))) (pow_ne_zero 1 (P14_ne v N X h))) (pow_ne_zero 1 (P2_ne v N X h))) (pow_ne_zero 1 (P3_ne v N X h))) (pow_ne_zero 1 (P6_ne v N X h))) (pow_ne_zero 1 (P7_ne v N X h))) (pow_ne_zero 1 (P10_ne v N X h))) (pow_ne_zero 1 (P4_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v)
    (n k : ℕ) (hk : k ≤ n) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (ThirdColorGuard811.regular_at v hv n k hk)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D431
def coordinateDenominators : List ((ℕ × ℕ) × ℕ) := [((10,0),416),((10,1),416),((10,2),417),((10,3),417),((10,4),418),((10,5),418),((10,6),417),((10,7),417),((10,8),419),((10,9),419),((10,10),420),((10,11),420),((10,12),421),((10,13),421),((10,14),422),((10,15),422),((10,16),423),((10,17),423),((10,18),420),((10,19),420),((10,20),424),((10,21),424),((10,22),425),((10,23),425),((10,24),423),((10,25),423),((10,26),426),((10,27),426),((10,28),427),((10,29),427),((10,30),425),((10,31),425),((10,32),428),((10,33),428),((10,34),429),((10,35),429),((10,36),430),((10,37),430),((10,38),431),((10,39),426),((10,42),422),((10,43),422),((10,44),428),((10,45),428)]
theorem coordinate_checks : coordinateDenominators.all (fun x =>
    decide (x.1.1<174 ∧ x.1.2<174 ∧ 416≤x.2 ∧ x.2<432))=true := by decide
#print axioms coordinate_checks
end
end JonesRec.Holonomic.ThirdColorDenominators811.B26
