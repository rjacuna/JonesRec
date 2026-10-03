import JonesRec.Holonomic.ThirdColorDenominatorFactors811
/-! Original denominators 2496..2511, before any cancellation.
Source SHA256: 06369159567084fe53947536bd8e95fa206c4c0eb08dd9482de775f49c8989ce -/
namespace JonesRec.Holonomic.ThirdColorDenominators811.B156
open Recon.PolynomialCircuit ThirdColorDenominatorFactors811
noncomputable section
variable {K : Type*} [Field K]
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 100000000
namespace D2496
def original : Expr 3 := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 12)) (.pow (.var 1) 6)) (.pow (.var 2) 1)) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 14)) (.pow (.var 1) 8)) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 16)) (.pow (.var 1) 8))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 16)) (.pow (.var 1) 8)) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 18)) (.pow (.var 1) 10))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 18)) (.pow (.var 1) 10)) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 20)) (.pow (.var 1) 10))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 20)) (.pow (.var 1) 12)) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 22)) (.pow (.var 1) 12))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 22)) (.pow (.var 1) 12)) (.pow (.var 2) 1))) (.mul (.mul (.int (-2)) (.pow (.var 0) 24)) (.pow (.var 1) 14))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 24)) (.pow (.var 1) 14)) (.pow (.var 2) 1))) (.mul (.mul (.int (-2)) (.pow (.var 0) 26)) (.pow (.var 1) 14))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 26)) (.pow (.var 1) 16)) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 28)) (.pow (.var 1) 16))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 28)) (.pow (.var 1) 16)) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 30)) (.pow (.var 1) 18))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 30)) (.pow (.var 1) 18)) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 32)) (.pow (.var 1) 18))) (.mul (.mul (.int (-1)) (.pow (.var 0) 34)) (.pow (.var 1) 20)))
def factored : Expr 3 := (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.int (-1)) (.pow P0 6)) (.pow P1 12)) (.pow P13 1)) (.pow P14 1)) (.pow P2 1)) (.pow P3 1)) (.pow P6 2)) (.pow P7 2)) (.pow P10 1))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 35 1024 [1024] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ThirdColorGuard811.Regular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : ((((((((((-1 : K)*(eval ![v,N,X] P0)^6)*(eval ![v,N,X] P1)^12)*(eval ![v,N,X] P13)^1)*(eval ![v,N,X] P14)^1)*(eval ![v,N,X] P2)^1)*(eval ![v,N,X] P3)^1)*(eval ![v,N,X] P6)^2)*(eval ![v,N,X] P7)^2)*(eval ![v,N,X] P10)^1) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr one_ne_zero) (pow_ne_zero 6 (P0_ne v N X h))) (pow_ne_zero 12 (P1_ne v N X h))) (pow_ne_zero 1 (P13_ne v N X h))) (pow_ne_zero 1 (P14_ne v N X h))) (pow_ne_zero 1 (P2_ne v N X h))) (pow_ne_zero 1 (P3_ne v N X h))) (pow_ne_zero 2 (P6_ne v N X h))) (pow_ne_zero 2 (P7_ne v N X h))) (pow_ne_zero 1 (P10_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v)
    (n k : ℕ) (hk : k ≤ n) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (ThirdColorGuard811.regular_at v hv n k hk)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D2496
namespace D2497
def original : Expr 3 := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 14)) (.pow (.var 1) 6)) (.pow (.var 2) 1)) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 16)) (.pow (.var 1) 8)) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 18)) (.pow (.var 1) 8))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 18)) (.pow (.var 1) 8)) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 20)) (.pow (.var 1) 10))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 20)) (.pow (.var 1) 10)) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 22)) (.pow (.var 1) 10))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 22)) (.pow (.var 1) 12)) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 24)) (.pow (.var 1) 12))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 24)) (.pow (.var 1) 12)) (.pow (.var 2) 1))) (.mul (.mul (.int (2)) (.pow (.var 0) 26)) (.pow (.var 1) 14))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 26)) (.pow (.var 1) 14)) (.pow (.var 2) 1))) (.mul (.mul (.int (2)) (.pow (.var 0) 28)) (.pow (.var 1) 14))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 28)) (.pow (.var 1) 16)) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 30)) (.pow (.var 1) 16))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 30)) (.pow (.var 1) 16)) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 32)) (.pow (.var 1) 18))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 32)) (.pow (.var 1) 18)) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 34)) (.pow (.var 1) 18))) (.mul (.mul (.int (1)) (.pow (.var 0) 36)) (.pow (.var 1) 20)))
def factored : Expr 3 := (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.int (1)) (.pow P0 6)) (.pow P1 14)) (.pow P13 1)) (.pow P14 1)) (.pow P2 1)) (.pow P3 1)) (.pow P6 2)) (.pow P7 2)) (.pow P10 1))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 37 1024 [1024] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ThirdColorGuard811.Regular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : ((((((((((1 : K)*(eval ![v,N,X] P0)^6)*(eval ![v,N,X] P1)^14)*(eval ![v,N,X] P13)^1)*(eval ![v,N,X] P14)^1)*(eval ![v,N,X] P2)^1)*(eval ![v,N,X] P3)^1)*(eval ![v,N,X] P6)^2)*(eval ![v,N,X] P7)^2)*(eval ![v,N,X] P10)^1) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero one_ne_zero (pow_ne_zero 6 (P0_ne v N X h))) (pow_ne_zero 14 (P1_ne v N X h))) (pow_ne_zero 1 (P13_ne v N X h))) (pow_ne_zero 1 (P14_ne v N X h))) (pow_ne_zero 1 (P2_ne v N X h))) (pow_ne_zero 1 (P3_ne v N X h))) (pow_ne_zero 2 (P6_ne v N X h))) (pow_ne_zero 2 (P7_ne v N X h))) (pow_ne_zero 1 (P10_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v)
    (n k : ℕ) (hk : k ≤ n) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (ThirdColorGuard811.regular_at v hv n k hk)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D2497
namespace D2498
def original : Expr 3 := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 14)) (.pow (.var 1) 8)) (.pow (.var 2) 1)) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 16)) (.pow (.var 1) 10)) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 18)) (.pow (.var 1) 10))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 18)) (.pow (.var 1) 10)) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 20)) (.pow (.var 1) 12))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 20)) (.pow (.var 1) 12)) (.pow (.var 2) 1))) (.mul (.mul (.int (-2)) (.pow (.var 0) 22)) (.pow (.var 1) 12))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 22)) (.pow (.var 1) 12)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-3)) (.pow (.var 0) 22)) (.pow (.var 1) 14)) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 24)) (.pow (.var 1) 14))) (.mul (.mul (.mul (.int (-5)) (.pow (.var 0) 24)) (.pow (.var 1) 14)) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 26)) (.pow (.var 1) 14))) (.mul (.mul (.int (3)) (.pow (.var 0) 26)) (.pow (.var 1) 16))) (.mul (.mul (.mul (.int (3)) (.pow (.var 0) 26)) (.pow (.var 1) 16)) (.pow (.var 2) 1))) (.mul (.mul (.int (5)) (.pow (.var 0) 28)) (.pow (.var 1) 16))) (.mul (.mul (.mul (.int (3)) (.pow (.var 0) 28)) (.pow (.var 1) 16)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (3)) (.pow (.var 0) 28)) (.pow (.var 1) 18)) (.pow (.var 2) 1))) (.mul (.mul (.int (-3)) (.pow (.var 0) 30)) (.pow (.var 1) 18))) (.mul (.mul (.mul (.int (3)) (.pow (.var 0) 30)) (.pow (.var 1) 18)) (.pow (.var 2) 1))) (.mul (.mul (.int (-3)) (.pow (.var 0) 32)) (.pow (.var 1) 18))) (.mul (.mul (.int (-3)) (.pow (.var 0) 32)) (.pow (.var 1) 20))) (.mul (.mul (.mul (.int (-5)) (.pow (.var 0) 32)) (.pow (.var 1) 20)) (.pow (.var 2) 1))) (.mul (.mul (.int (-3)) (.pow (.var 0) 34)) (.pow (.var 1) 20))) (.mul (.mul (.mul (.int (-3)) (.pow (.var 0) 34)) (.pow (.var 1) 20)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 34)) (.pow (.var 1) 22)) (.pow (.var 2) 1))) (.mul (.mul (.int (5)) (.pow (.var 0) 36)) (.pow (.var 1) 22))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 36)) (.pow (.var 1) 22)) (.pow (.var 2) 1))) (.mul (.mul (.int (3)) (.pow (.var 0) 38)) (.pow (.var 1) 22))) (.mul (.mul (.int (1)) (.pow (.var 0) 38)) (.pow (.var 1) 24))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 38)) (.pow (.var 1) 24)) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 40)) (.pow (.var 1) 24))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 40)) (.pow (.var 1) 24)) (.pow (.var 2) 1))) (.mul (.mul (.int (-2)) (.pow (.var 0) 42)) (.pow (.var 1) 26))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 42)) (.pow (.var 1) 26)) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 44)) (.pow (.var 1) 26))) (.mul (.mul (.int (1)) (.pow (.var 0) 46)) (.pow (.var 1) 28)))
def factored : Expr 3 := (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.int (1)) (.pow P0 8)) (.pow P1 14)) (.pow P13 1)) (.pow P14 1)) (.pow P2 2)) (.pow P3 2)) (.pow P6 3)) (.pow P7 3)) (.pow P10 1))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 47 16384 [16384] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ThirdColorGuard811.Regular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : ((((((((((1 : K)*(eval ![v,N,X] P0)^8)*(eval ![v,N,X] P1)^14)*(eval ![v,N,X] P13)^1)*(eval ![v,N,X] P14)^1)*(eval ![v,N,X] P2)^2)*(eval ![v,N,X] P3)^2)*(eval ![v,N,X] P6)^3)*(eval ![v,N,X] P7)^3)*(eval ![v,N,X] P10)^1) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero one_ne_zero (pow_ne_zero 8 (P0_ne v N X h))) (pow_ne_zero 14 (P1_ne v N X h))) (pow_ne_zero 1 (P13_ne v N X h))) (pow_ne_zero 1 (P14_ne v N X h))) (pow_ne_zero 2 (P2_ne v N X h))) (pow_ne_zero 2 (P3_ne v N X h))) (pow_ne_zero 3 (P6_ne v N X h))) (pow_ne_zero 3 (P7_ne v N X h))) (pow_ne_zero 1 (P10_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v)
    (n k : ℕ) (hk : k ≤ n) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (ThirdColorGuard811.regular_at v hv n k hk)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D2498
namespace D2499
def original : Expr 3 := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 16)) (.pow (.var 1) 8)) (.pow (.var 2) 1)) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 18)) (.pow (.var 1) 10)) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 20)) (.pow (.var 1) 10))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 20)) (.pow (.var 1) 10)) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 22)) (.pow (.var 1) 12))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 22)) (.pow (.var 1) 12)) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 24)) (.pow (.var 1) 12))) (.mul (.mul (.mul (.int (3)) (.pow (.var 0) 24)) (.pow (.var 1) 14)) (.pow (.var 2) 1))) (.mul (.mul (.int (2)) (.pow (.var 0) 26)) (.pow (.var 1) 14))) (.mul (.mul (.mul (.int (3)) (.pow (.var 0) 26)) (.pow (.var 1) 14)) (.pow (.var 2) 1))) (.mul (.mul (.int (-3)) (.pow (.var 0) 28)) (.pow (.var 1) 16))) (.mul (.mul (.int (-3)) (.pow (.var 0) 30)) (.pow (.var 1) 16))) (.mul (.mul (.mul (.int (-3)) (.pow (.var 0) 30)) (.pow (.var 1) 18)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-3)) (.pow (.var 0) 32)) (.pow (.var 1) 18)) (.pow (.var 2) 1))) (.mul (.mul (.int (3)) (.pow (.var 0) 34)) (.pow (.var 1) 20))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 34)) (.pow (.var 1) 20)) (.pow (.var 2) 1))) (.mul (.mul (.int (3)) (.pow (.var 0) 36)) (.pow (.var 1) 20))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 36)) (.pow (.var 1) 22)) (.pow (.var 2) 1))) (.mul (.mul (.int (-2)) (.pow (.var 0) 38)) (.pow (.var 1) 22))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 38)) (.pow (.var 1) 22)) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 40)) (.pow (.var 1) 24))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 40)) (.pow (.var 1) 24)) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 42)) (.pow (.var 1) 24))) (.mul (.mul (.int (1)) (.pow (.var 0) 44)) (.pow (.var 1) 26)))
def factored : Expr 3 := (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.int (1)) (.pow P0 8)) (.pow P1 16)) (.pow P13 1)) (.pow P14 1)) (.pow P2 1)) (.pow P3 1)) (.pow P6 3)) (.pow P7 3)) (.pow P10 1))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 45 4096 [4096] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ThirdColorGuard811.Regular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : ((((((((((1 : K)*(eval ![v,N,X] P0)^8)*(eval ![v,N,X] P1)^16)*(eval ![v,N,X] P13)^1)*(eval ![v,N,X] P14)^1)*(eval ![v,N,X] P2)^1)*(eval ![v,N,X] P3)^1)*(eval ![v,N,X] P6)^3)*(eval ![v,N,X] P7)^3)*(eval ![v,N,X] P10)^1) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero one_ne_zero (pow_ne_zero 8 (P0_ne v N X h))) (pow_ne_zero 16 (P1_ne v N X h))) (pow_ne_zero 1 (P13_ne v N X h))) (pow_ne_zero 1 (P14_ne v N X h))) (pow_ne_zero 1 (P2_ne v N X h))) (pow_ne_zero 1 (P3_ne v N X h))) (pow_ne_zero 3 (P6_ne v N X h))) (pow_ne_zero 3 (P7_ne v N X h))) (pow_ne_zero 1 (P10_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v)
    (n k : ℕ) (hk : k ≤ n) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (ThirdColorGuard811.regular_at v hv n k hk)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D2499
namespace D2500
def original : Expr 3 := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 9)) (.pow (.var 1) 4)) (.pow (.var 2) 1)) (.mul (.mul (.int (-1)) (.pow (.var 0) 13)) (.pow (.var 1) 6))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 13)) (.pow (.var 1) 6)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-3)) (.pow (.var 0) 15)) (.pow (.var 1) 8)) (.pow (.var 2) 1))) (.mul (.mul (.int (2)) (.pow (.var 0) 17)) (.pow (.var 1) 8))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 17)) (.pow (.var 1) 8)) (.pow (.var 2) 1))) (.mul (.mul (.int (3)) (.pow (.var 0) 19)) (.pow (.var 1) 10))) (.mul (.mul (.mul (.int (6)) (.pow (.var 0) 19)) (.pow (.var 1) 10)) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 21)) (.pow (.var 1) 10))) (.mul (.mul (.mul (.int (3)) (.pow (.var 0) 21)) (.pow (.var 1) 12)) (.pow (.var 2) 1))) (.mul (.mul (.int (-6)) (.pow (.var 0) 23)) (.pow (.var 1) 12))) (.mul (.mul (.mul (.int (-3)) (.pow (.var 0) 23)) (.pow (.var 1) 12)) (.pow (.var 2) 1))) (.mul (.mul (.int (-3)) (.pow (.var 0) 25)) (.pow (.var 1) 14))) (.mul (.mul (.mul (.int (-6)) (.pow (.var 0) 25)) (.pow (.var 1) 14)) (.pow (.var 2) 1))) (.mul (.mul (.int (3)) (.pow (.var 0) 27)) (.pow (.var 1) 14))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 27)) (.pow (.var 1) 16)) (.pow (.var 2) 1))) (.mul (.mul (.int (6)) (.pow (.var 0) 29)) (.pow (.var 1) 16))) (.mul (.mul (.mul (.int (3)) (.pow (.var 0) 29)) (.pow (.var 1) 16)) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 31)) (.pow (.var 1) 18))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 31)) (.pow (.var 1) 18)) (.pow (.var 2) 1))) (.mul (.mul (.int (-3)) (.pow (.var 0) 33)) (.pow (.var 1) 18))) (.mul (.mul (.int (-2)) (.pow (.var 0) 35)) (.pow (.var 1) 20))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 35)) (.pow (.var 1) 20)) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 39)) (.pow (.var 1) 22)))
def factored : Expr 3 := (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.int (1)) (.pow P0 4)) (.pow P1 9)) (.pow P2 2)) (.pow P3 2)) (.pow P6 3)) (.pow P7 3)) (.pow P10 1))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 40 4096 [4096] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ThirdColorGuard811.Regular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : ((((((((1 : K)*(eval ![v,N,X] P0)^4)*(eval ![v,N,X] P1)^9)*(eval ![v,N,X] P2)^2)*(eval ![v,N,X] P3)^2)*(eval ![v,N,X] P6)^3)*(eval ![v,N,X] P7)^3)*(eval ![v,N,X] P10)^1) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero one_ne_zero (pow_ne_zero 4 (P0_ne v N X h))) (pow_ne_zero 9 (P1_ne v N X h))) (pow_ne_zero 2 (P2_ne v N X h))) (pow_ne_zero 2 (P3_ne v N X h))) (pow_ne_zero 3 (P6_ne v N X h))) (pow_ne_zero 3 (P7_ne v N X h))) (pow_ne_zero 1 (P10_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v)
    (n k : ℕ) (hk : k ≤ n) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (ThirdColorGuard811.regular_at v hv n k hk)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D2500
namespace D2501
def original : Expr 3 := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 16)) (.pow (.var 1) 8)) (.pow (.var 2) 1)) (.mul (.mul (.int (1)) (.pow (.var 0) 20)) (.pow (.var 1) 10))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 20)) (.pow (.var 1) 10)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (3)) (.pow (.var 0) 22)) (.pow (.var 1) 12)) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 24)) (.pow (.var 1) 12))) (.mul (.mul (.int (-3)) (.pow (.var 0) 26)) (.pow (.var 1) 14))) (.mul (.mul (.mul (.int (-3)) (.pow (.var 0) 26)) (.pow (.var 1) 14)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-3)) (.pow (.var 0) 28)) (.pow (.var 1) 16)) (.pow (.var 2) 1))) (.mul (.mul (.int (3)) (.pow (.var 0) 30)) (.pow (.var 1) 16))) (.mul (.mul (.int (3)) (.pow (.var 0) 32)) (.pow (.var 1) 18))) (.mul (.mul (.mul (.int (3)) (.pow (.var 0) 32)) (.pow (.var 1) 18)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 34)) (.pow (.var 1) 20)) (.pow (.var 2) 1))) (.mul (.mul (.int (-3)) (.pow (.var 0) 36)) (.pow (.var 1) 20))) (.mul (.mul (.int (-1)) (.pow (.var 0) 38)) (.pow (.var 1) 22))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 38)) (.pow (.var 1) 22)) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 42)) (.pow (.var 1) 24)))
def factored : Expr 3 := (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.int (1)) (.pow P0 8)) (.pow P1 16)) (.pow P2 1)) (.pow P3 1)) (.pow P6 3)) (.pow P7 3)) (.pow P10 1))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 43 1024 [1024] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ThirdColorGuard811.Regular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : ((((((((1 : K)*(eval ![v,N,X] P0)^8)*(eval ![v,N,X] P1)^16)*(eval ![v,N,X] P2)^1)*(eval ![v,N,X] P3)^1)*(eval ![v,N,X] P6)^3)*(eval ![v,N,X] P7)^3)*(eval ![v,N,X] P10)^1) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero one_ne_zero (pow_ne_zero 8 (P0_ne v N X h))) (pow_ne_zero 16 (P1_ne v N X h))) (pow_ne_zero 1 (P2_ne v N X h))) (pow_ne_zero 1 (P3_ne v N X h))) (pow_ne_zero 3 (P6_ne v N X h))) (pow_ne_zero 3 (P7_ne v N X h))) (pow_ne_zero 1 (P10_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v)
    (n k : ℕ) (hk : k ≤ n) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (ThirdColorGuard811.regular_at v hv n k hk)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D2501
namespace D2502
def original : Expr 3 := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 14)) (.pow (.var 1) 6)) (.pow (.var 2) 1)) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 16)) (.pow (.var 1) 8)) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 18)) (.pow (.var 1) 8))) (.mul (.mul (.int (-1)) (.pow (.var 0) 20)) (.pow (.var 1) 10))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 20)) (.pow (.var 1) 10)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 22)) (.pow (.var 1) 12)) (.pow (.var 2) 1))) (.mul (.mul (.int (-2)) (.pow (.var 0) 24)) (.pow (.var 1) 12))) (.mul (.mul (.int (2)) (.pow (.var 0) 26)) (.pow (.var 1) 14))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 26)) (.pow (.var 1) 14)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 28)) (.pow (.var 1) 16)) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 30)) (.pow (.var 1) 16))) (.mul (.mul (.int (-1)) (.pow (.var 0) 32)) (.pow (.var 1) 18)))
def factored : Expr 3 := (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.int (-1)) (.pow P0 6)) (.pow P1 14)) (.pow P13 1)) (.pow P14 1)) (.pow P6 2)) (.pow P7 2)) (.pow P10 1))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 33 256 [256] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ThirdColorGuard811.Regular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : ((((((((-1 : K)*(eval ![v,N,X] P0)^6)*(eval ![v,N,X] P1)^14)*(eval ![v,N,X] P13)^1)*(eval ![v,N,X] P14)^1)*(eval ![v,N,X] P6)^2)*(eval ![v,N,X] P7)^2)*(eval ![v,N,X] P10)^1) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr one_ne_zero) (pow_ne_zero 6 (P0_ne v N X h))) (pow_ne_zero 14 (P1_ne v N X h))) (pow_ne_zero 1 (P13_ne v N X h))) (pow_ne_zero 1 (P14_ne v N X h))) (pow_ne_zero 2 (P6_ne v N X h))) (pow_ne_zero 2 (P7_ne v N X h))) (pow_ne_zero 1 (P10_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v)
    (n k : ℕ) (hk : k ≤ n) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (ThirdColorGuard811.regular_at v hv n k hk)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D2502
namespace D2503
def original : Expr 3 := (.add (.add (.add (.add (.add (.add (.add (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 18)) (.pow (.var 1) 8)) (.pow (.var 2) 1)) (.mul (.mul (.int (-1)) (.pow (.var 0) 22)) (.pow (.var 1) 10))) (.mul (.mul (.mul (.int (-3)) (.pow (.var 0) 24)) (.pow (.var 1) 12)) (.pow (.var 2) 1))) (.mul (.mul (.int (3)) (.pow (.var 0) 28)) (.pow (.var 1) 14))) (.mul (.mul (.mul (.int (3)) (.pow (.var 0) 30)) (.pow (.var 1) 16)) (.pow (.var 2) 1))) (.mul (.mul (.int (-3)) (.pow (.var 0) 34)) (.pow (.var 1) 18))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 36)) (.pow (.var 1) 20)) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 40)) (.pow (.var 1) 22)))
def factored : Expr 3 := (.mul (.mul (.mul (.mul (.mul (.int (1)) (.pow P0 8)) (.pow P1 18)) (.pow P6 3)) (.pow P7 3)) (.pow P10 1))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 41 256 [256] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ThirdColorGuard811.Regular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : ((((((1 : K)*(eval ![v,N,X] P0)^8)*(eval ![v,N,X] P1)^18)*(eval ![v,N,X] P6)^3)*(eval ![v,N,X] P7)^3)*(eval ![v,N,X] P10)^1) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero one_ne_zero (pow_ne_zero 8 (P0_ne v N X h))) (pow_ne_zero 18 (P1_ne v N X h))) (pow_ne_zero 3 (P6_ne v N X h))) (pow_ne_zero 3 (P7_ne v N X h))) (pow_ne_zero 1 (P10_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v)
    (n k : ℕ) (hk : k ≤ n) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (ThirdColorGuard811.regular_at v hv n k hk)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D2503
namespace D2504
def original : Expr 3 := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 16)) (.pow (.var 1) 6)) (.pow (.var 2) 1)) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 18)) (.pow (.var 1) 8)) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 20)) (.pow (.var 1) 8))) (.mul (.mul (.int (-1)) (.pow (.var 0) 22)) (.pow (.var 1) 10))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 22)) (.pow (.var 1) 10)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 24)) (.pow (.var 1) 12)) (.pow (.var 2) 1))) (.mul (.mul (.int (-2)) (.pow (.var 0) 26)) (.pow (.var 1) 12))) (.mul (.mul (.int (2)) (.pow (.var 0) 28)) (.pow (.var 1) 14))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 28)) (.pow (.var 1) 14)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 30)) (.pow (.var 1) 16)) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 32)) (.pow (.var 1) 16))) (.mul (.mul (.int (-1)) (.pow (.var 0) 34)) (.pow (.var 1) 18)))
def factored : Expr 3 := (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.int (-1)) (.pow P0 6)) (.pow P1 16)) (.pow P13 1)) (.pow P14 1)) (.pow P6 2)) (.pow P7 2)) (.pow P10 1))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 35 256 [256] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ThirdColorGuard811.Regular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : ((((((((-1 : K)*(eval ![v,N,X] P0)^6)*(eval ![v,N,X] P1)^16)*(eval ![v,N,X] P13)^1)*(eval ![v,N,X] P14)^1)*(eval ![v,N,X] P6)^2)*(eval ![v,N,X] P7)^2)*(eval ![v,N,X] P10)^1) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr one_ne_zero) (pow_ne_zero 6 (P0_ne v N X h))) (pow_ne_zero 16 (P1_ne v N X h))) (pow_ne_zero 1 (P13_ne v N X h))) (pow_ne_zero 1 (P14_ne v N X h))) (pow_ne_zero 2 (P6_ne v N X h))) (pow_ne_zero 2 (P7_ne v N X h))) (pow_ne_zero 1 (P10_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v)
    (n k : ℕ) (hk : k ≤ n) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (ThirdColorGuard811.regular_at v hv n k hk)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D2504
namespace D2505
def original : Expr 3 := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 11)) (.pow (.var 1) 4)) (.pow (.var 2) 1)) (.mul (.mul (.int (1)) (.pow (.var 0) 15)) (.pow (.var 1) 6))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 15)) (.pow (.var 1) 6)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (3)) (.pow (.var 0) 17)) (.pow (.var 1) 8)) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 19)) (.pow (.var 1) 8))) (.mul (.mul (.int (-3)) (.pow (.var 0) 21)) (.pow (.var 1) 10))) (.mul (.mul (.mul (.int (-3)) (.pow (.var 0) 21)) (.pow (.var 1) 10)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-3)) (.pow (.var 0) 23)) (.pow (.var 1) 12)) (.pow (.var 2) 1))) (.mul (.mul (.int (3)) (.pow (.var 0) 25)) (.pow (.var 1) 12))) (.mul (.mul (.int (3)) (.pow (.var 0) 27)) (.pow (.var 1) 14))) (.mul (.mul (.mul (.int (3)) (.pow (.var 0) 27)) (.pow (.var 1) 14)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 29)) (.pow (.var 1) 16)) (.pow (.var 2) 1))) (.mul (.mul (.int (-3)) (.pow (.var 0) 31)) (.pow (.var 1) 16))) (.mul (.mul (.int (-1)) (.pow (.var 0) 33)) (.pow (.var 1) 18))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 33)) (.pow (.var 1) 18)) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 37)) (.pow (.var 1) 20)))
def factored : Expr 3 := (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.int (1)) (.pow P0 4)) (.pow P1 11)) (.pow P2 1)) (.pow P3 1)) (.pow P6 3)) (.pow P7 3)) (.pow P10 1))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 38 1024 [1024] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ThirdColorGuard811.Regular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : ((((((((1 : K)*(eval ![v,N,X] P0)^4)*(eval ![v,N,X] P1)^11)*(eval ![v,N,X] P2)^1)*(eval ![v,N,X] P3)^1)*(eval ![v,N,X] P6)^3)*(eval ![v,N,X] P7)^3)*(eval ![v,N,X] P10)^1) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero one_ne_zero (pow_ne_zero 4 (P0_ne v N X h))) (pow_ne_zero 11 (P1_ne v N X h))) (pow_ne_zero 1 (P2_ne v N X h))) (pow_ne_zero 1 (P3_ne v N X h))) (pow_ne_zero 3 (P6_ne v N X h))) (pow_ne_zero 3 (P7_ne v N X h))) (pow_ne_zero 1 (P10_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v)
    (n k : ℕ) (hk : k ≤ n) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (ThirdColorGuard811.regular_at v hv n k hk)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D2505
namespace D2506
def original : Expr 3 := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 12)) (.pow (.var 1) 8)) (.pow (.var 2) 1)) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 14)) (.pow (.var 1) 10)) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 16)) (.pow (.var 1) 10))) (.mul (.mul (.mul (.int (-3)) (.pow (.var 0) 16)) (.pow (.var 1) 10)) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 18)) (.pow (.var 1) 12))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 18)) (.pow (.var 1) 12)) (.pow (.var 2) 1))) (.mul (.mul (.int (3)) (.pow (.var 0) 20)) (.pow (.var 1) 12))) (.mul (.mul (.mul (.int (3)) (.pow (.var 0) 20)) (.pow (.var 1) 12)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 20)) (.pow (.var 1) 14)) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 22)) (.pow (.var 1) 14))) (.mul (.mul (.mul (.int (3)) (.pow (.var 0) 22)) (.pow (.var 1) 14)) (.pow (.var 2) 1))) (.mul (.mul (.int (-3)) (.pow (.var 0) 24)) (.pow (.var 1) 14))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 24)) (.pow (.var 1) 14)) (.pow (.var 2) 1))) (.mul (.mul (.int (-2)) (.pow (.var 0) 24)) (.pow (.var 1) 16))) (.mul (.mul (.mul (.int (-5)) (.pow (.var 0) 24)) (.pow (.var 1) 16)) (.pow (.var 2) 1))) (.mul (.mul (.int (-3)) (.pow (.var 0) 26)) (.pow (.var 1) 16))) (.mul (.mul (.mul (.int (-5)) (.pow (.var 0) 26)) (.pow (.var 1) 16)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 26)) (.pow (.var 1) 18)) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 28)) (.pow (.var 1) 16))) (.mul (.mul (.int (5)) (.pow (.var 0) 28)) (.pow (.var 1) 18))) (.mul (.mul (.mul (.int (3)) (.pow (.var 0) 28)) (.pow (.var 1) 18)) (.pow (.var 2) 1))) (.mul (.mul (.int (5)) (.pow (.var 0) 30)) (.pow (.var 1) 18))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 30)) (.pow (.var 1) 18)) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 30)) (.pow (.var 1) 20))) (.mul (.mul (.mul (.int (3)) (.pow (.var 0) 30)) (.pow (.var 1) 20)) (.pow (.var 2) 1))) (.mul (.mul (.int (-3)) (.pow (.var 0) 32)) (.pow (.var 1) 20))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 32)) (.pow (.var 1) 20)) (.pow (.var 2) 1))) (.mul (.mul (.int (-2)) (.pow (.var 0) 34)) (.pow (.var 1) 20))) (.mul (.mul (.int (-3)) (.pow (.var 0) 34)) (.pow (.var 1) 22))) (.mul (.mul (.mul (.int (-3)) (.pow (.var 0) 34)) (.pow (.var 1) 22)) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 36)) (.pow (.var 1) 22))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 36)) (.pow (.var 1) 22)) (.pow (.var 2) 1))) (.mul (.mul (.int (3)) (.pow (.var 0) 38)) (.pow (.var 1) 24))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 38)) (.pow (.var 1) 24)) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 40)) (.pow (.var 1) 24))) (.mul (.mul (.int (-1)) (.pow (.var 0) 42)) (.pow (.var 1) 26)))
def factored : Expr 3 := (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.int (-1)) (.pow P0 8)) (.pow P1 12)) (.pow P13 1)) (.pow P14 1)) (.pow P2 3)) (.pow P3 3)) (.pow P6 2)) (.pow P7 2)) (.pow P10 1))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 43 16384 [16384] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ThirdColorGuard811.Regular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : ((((((((((-1 : K)*(eval ![v,N,X] P0)^8)*(eval ![v,N,X] P1)^12)*(eval ![v,N,X] P13)^1)*(eval ![v,N,X] P14)^1)*(eval ![v,N,X] P2)^3)*(eval ![v,N,X] P3)^3)*(eval ![v,N,X] P6)^2)*(eval ![v,N,X] P7)^2)*(eval ![v,N,X] P10)^1) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr one_ne_zero) (pow_ne_zero 8 (P0_ne v N X h))) (pow_ne_zero 12 (P1_ne v N X h))) (pow_ne_zero 1 (P13_ne v N X h))) (pow_ne_zero 1 (P14_ne v N X h))) (pow_ne_zero 3 (P2_ne v N X h))) (pow_ne_zero 3 (P3_ne v N X h))) (pow_ne_zero 2 (P6_ne v N X h))) (pow_ne_zero 2 (P7_ne v N X h))) (pow_ne_zero 1 (P10_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v)
    (n k : ℕ) (hk : k ≤ n) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (ThirdColorGuard811.regular_at v hv n k hk)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D2506
namespace D2507
def original : Expr 3 := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 3)) (.pow (.var 1) 2)) (.pow (.var 2) 1)) (.mul (.mul (.int (1)) (.pow (.var 0) 7)) (.pow (.var 1) 4))) (.mul (.mul (.mul (.int (3)) (.pow (.var 0) 7)) (.pow (.var 1) 4)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (3)) (.pow (.var 0) 9)) (.pow (.var 1) 6)) (.pow (.var 2) 1))) (.mul (.mul (.int (-3)) (.pow (.var 0) 11)) (.pow (.var 1) 6))) (.mul (.mul (.mul (.int (-3)) (.pow (.var 0) 11)) (.pow (.var 1) 6)) (.pow (.var 2) 1))) (.mul (.mul (.int (-3)) (.pow (.var 0) 13)) (.pow (.var 1) 8))) (.mul (.mul (.mul (.int (-9)) (.pow (.var 0) 13)) (.pow (.var 1) 8)) (.pow (.var 2) 1))) (.mul (.mul (.int (3)) (.pow (.var 0) 15)) (.pow (.var 1) 8))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 15)) (.pow (.var 1) 8)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-3)) (.pow (.var 0) 15)) (.pow (.var 1) 10)) (.pow (.var 2) 1))) (.mul (.mul (.int (9)) (.pow (.var 0) 17)) (.pow (.var 1) 10))) (.mul (.mul (.mul (.int (9)) (.pow (.var 0) 17)) (.pow (.var 1) 10)) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 19)) (.pow (.var 1) 10))) (.mul (.mul (.int (3)) (.pow (.var 0) 19)) (.pow (.var 1) 12))) (.mul (.mul (.mul (.int (9)) (.pow (.var 0) 19)) (.pow (.var 1) 12)) (.pow (.var 2) 1))) (.mul (.mul (.int (-9)) (.pow (.var 0) 21)) (.pow (.var 1) 12))) (.mul (.mul (.mul (.int (-3)) (.pow (.var 0) 21)) (.pow (.var 1) 12)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 21)) (.pow (.var 1) 14)) (.pow (.var 2) 1))) (.mul (.mul (.int (-9)) (.pow (.var 0) 23)) (.pow (.var 1) 14))) (.mul (.mul (.mul (.int (-9)) (.pow (.var 0) 23)) (.pow (.var 1) 14)) (.pow (.var 2) 1))) (.mul (.mul (.int (3)) (.pow (.var 0) 25)) (.pow (.var 1) 14))) (.mul (.mul (.int (-1)) (.pow (.var 0) 25)) (.pow (.var 1) 16))) (.mul (.mul (.mul (.int (-3)) (.pow (.var 0) 25)) (.pow (.var 1) 16)) (.pow (.var 2) 1))) (.mul (.mul (.int (9)) (.pow (.var 0) 27)) (.pow (.var 1) 16))) (.mul (.mul (.mul (.int (3)) (.pow (.var 0) 27)) (.pow (.var 1) 16)) (.pow (.var 2) 1))) (.mul (.mul (.int (3)) (.pow (.var 0) 29)) (.pow (.var 1) 18))) (.mul (.mul (.mul (.int (3)) (.pow (.var 0) 29)) (.pow (.var 1) 18)) (.pow (.var 2) 1))) (.mul (.mul (.int (-3)) (.pow (.var 0) 31)) (.pow (.var 1) 18))) (.mul (.mul (.int (-3)) (.pow (.var 0) 33)) (.pow (.var 1) 20))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 33)) (.pow (.var 1) 20)) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 37)) (.pow (.var 1) 22)))
def factored : Expr 3 := (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.int (1)) (.pow P0 2)) (.pow P1 3)) (.pow P2 3)) (.pow P3 3)) (.pow P6 3)) (.pow P7 3)) (.pow P10 1))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 38 16384 [16384] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ThirdColorGuard811.Regular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : ((((((((1 : K)*(eval ![v,N,X] P0)^2)*(eval ![v,N,X] P1)^3)*(eval ![v,N,X] P2)^3)*(eval ![v,N,X] P3)^3)*(eval ![v,N,X] P6)^3)*(eval ![v,N,X] P7)^3)*(eval ![v,N,X] P10)^1) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero one_ne_zero (pow_ne_zero 2 (P0_ne v N X h))) (pow_ne_zero 3 (P1_ne v N X h))) (pow_ne_zero 3 (P2_ne v N X h))) (pow_ne_zero 3 (P3_ne v N X h))) (pow_ne_zero 3 (P6_ne v N X h))) (pow_ne_zero 3 (P7_ne v N X h))) (pow_ne_zero 1 (P10_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v)
    (n k : ℕ) (hk : k ≤ n) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (ThirdColorGuard811.regular_at v hv n k hk)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D2507
namespace D2508
def original : Expr 3 := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 10)) (.pow (.var 1) 6)) (.pow (.var 2) 1)) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 10)) (.pow (.var 1) 8)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 12)) (.pow (.var 1) 8)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 12)) (.pow (.var 1) 10)) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 14)) (.pow (.var 1) 8))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 14)) (.pow (.var 1) 8)) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 14)) (.pow (.var 1) 10))) (.mul (.mul (.mul (.int (-4)) (.pow (.var 0) 14)) (.pow (.var 1) 10)) (.pow (.var 2) 1))) (.mul (.mul (.int (-2)) (.pow (.var 0) 16)) (.pow (.var 1) 10))) (.mul (.mul (.mul (.int (-3)) (.pow (.var 0) 16)) (.pow (.var 1) 10)) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 16)) (.pow (.var 1) 12))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 16)) (.pow (.var 1) 12)) (.pow (.var 2) 1))) (.mul (.mul (.int (-2)) (.pow (.var 0) 18)) (.pow (.var 1) 10))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 18)) (.pow (.var 1) 10)) (.pow (.var 2) 1))) (.mul (.mul (.int (4)) (.pow (.var 0) 18)) (.pow (.var 1) 12))) (.mul (.mul (.mul (.int (3)) (.pow (.var 0) 18)) (.pow (.var 1) 12)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 18)) (.pow (.var 1) 14)) (.pow (.var 2) 1))) (.mul (.mul (.int (3)) (.pow (.var 0) 20)) (.pow (.var 1) 12))) (.mul (.mul (.int (-2)) (.pow (.var 0) 20)) (.pow (.var 1) 14))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 20)) (.pow (.var 1) 14)) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 22)) (.pow (.var 1) 12))) (.mul (.mul (.int (-3)) (.pow (.var 0) 22)) (.pow (.var 1) 14))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 22)) (.pow (.var 1) 14)) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 22)) (.pow (.var 1) 16))) (.mul (.mul (.mul (.int (-3)) (.pow (.var 0) 22)) (.pow (.var 1) 16)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 24)) (.pow (.var 1) 14)) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 24)) (.pow (.var 1) 16))) (.mul (.mul (.mul (.int (-4)) (.pow (.var 0) 24)) (.pow (.var 1) 16)) (.pow (.var 2) 1))) (.mul (.mul (.int (-2)) (.pow (.var 0) 26)) (.pow (.var 1) 16))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 26)) (.pow (.var 1) 16)) (.pow (.var 2) 1))) (.mul (.mul (.int (3)) (.pow (.var 0) 26)) (.pow (.var 1) 18))) (.mul (.mul (.mul (.int (3)) (.pow (.var 0) 26)) (.pow (.var 1) 18)) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 28)) (.pow (.var 1) 16))) (.mul (.mul (.int (4)) (.pow (.var 0) 28)) (.pow (.var 1) 18))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 28)) (.pow (.var 1) 18)) (.pow (.var 2) 1))) (.mul (.mul (.int (2)) (.pow (.var 0) 30)) (.pow (.var 1) 18))) (.mul (.mul (.int (-3)) (.pow (.var 0) 30)) (.pow (.var 1) 20))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 30)) (.pow (.var 1) 20)) (.pow (.var 2) 1))) (.mul (.mul (.int (-2)) (.pow (.var 0) 32)) (.pow (.var 1) 20))) (.mul (.mul (.int (1)) (.pow (.var 0) 34)) (.pow (.var 1) 22)))
def factored : Expr 3 := (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.int (1)) (.pow P0 6)) (.pow P1 10)) (.pow P13 1)) (.pow P14 1)) (.pow P2 2)) (.pow P3 2)) (.pow P6 1)) (.pow P7 1)) (.pow P10 1)) (.pow P9 1))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 35 4096 [4096] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ThirdColorGuard811.Regular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : (((((((((((1 : K)*(eval ![v,N,X] P0)^6)*(eval ![v,N,X] P1)^10)*(eval ![v,N,X] P13)^1)*(eval ![v,N,X] P14)^1)*(eval ![v,N,X] P2)^2)*(eval ![v,N,X] P3)^2)*(eval ![v,N,X] P6)^1)*(eval ![v,N,X] P7)^1)*(eval ![v,N,X] P10)^1)*(eval ![v,N,X] P9)^1) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero one_ne_zero (pow_ne_zero 6 (P0_ne v N X h))) (pow_ne_zero 10 (P1_ne v N X h))) (pow_ne_zero 1 (P13_ne v N X h))) (pow_ne_zero 1 (P14_ne v N X h))) (pow_ne_zero 2 (P2_ne v N X h))) (pow_ne_zero 2 (P3_ne v N X h))) (pow_ne_zero 1 (P6_ne v N X h))) (pow_ne_zero 1 (P7_ne v N X h))) (pow_ne_zero 1 (P10_ne v N X h))) (pow_ne_zero 1 (P9_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v)
    (n k : ℕ) (hk : k ≤ n) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (ThirdColorGuard811.regular_at v hv n k hk)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D2508
namespace D2509
def original : Expr 3 := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.mul (.int (1)) (.pow (.var 0) 1)) (.pow (.var 2) 1)) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 1)) (.pow (.var 1) 2)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-3)) (.pow (.var 0) 3)) (.pow (.var 1) 2)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 3)) (.pow (.var 1) 4)) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 5)) (.pow (.var 1) 2))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 5)) (.pow (.var 1) 2)) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 5)) (.pow (.var 1) 4))) (.mul (.mul (.mul (.int (6)) (.pow (.var 0) 5)) (.pow (.var 1) 4)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 5)) (.pow (.var 1) 6)) (.pow (.var 2) 1))) (.mul (.mul (.int (3)) (.pow (.var 0) 7)) (.pow (.var 1) 4))) (.mul (.mul (.mul (.int (4)) (.pow (.var 0) 7)) (.pow (.var 1) 4)) (.pow (.var 2) 1))) (.mul (.mul (.int (-2)) (.pow (.var 0) 7)) (.pow (.var 1) 6))) (.mul (.mul (.mul (.int (-5)) (.pow (.var 0) 7)) (.pow (.var 1) 6)) (.pow (.var 2) 1))) (.mul (.mul (.int (2)) (.pow (.var 0) 9)) (.pow (.var 1) 4))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 9)) (.pow (.var 1) 4)) (.pow (.var 2) 1))) (.mul (.mul (.int (-6)) (.pow (.var 0) 9)) (.pow (.var 1) 6))) (.mul (.mul (.mul (.int (-3)) (.pow (.var 0) 9)) (.pow (.var 1) 6)) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 9)) (.pow (.var 1) 8))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 9)) (.pow (.var 1) 8)) (.pow (.var 2) 1))) (.mul (.mul (.int (-4)) (.pow (.var 0) 11)) (.pow (.var 1) 6))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 11)) (.pow (.var 1) 6)) (.pow (.var 2) 1))) (.mul (.mul (.int (5)) (.pow (.var 0) 11)) (.pow (.var 1) 8))) (.mul (.mul (.mul (.int (-4)) (.pow (.var 0) 11)) (.pow (.var 1) 8)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 11)) (.pow (.var 1) 10)) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 13)) (.pow (.var 1) 6))) (.mul (.mul (.int (3)) (.pow (.var 0) 13)) (.pow (.var 1) 8))) (.mul (.mul (.mul (.int (-7)) (.pow (.var 0) 13)) (.pow (.var 1) 8)) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 13)) (.pow (.var 1) 10))) (.mul (.mul (.mul (.int (10)) (.pow (.var 0) 13)) (.pow (.var 1) 10)) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 15)) (.pow (.var 1) 8))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 15)) (.pow (.var 1) 8)) (.pow (.var 2) 1))) (.mul (.mul (.int (4)) (.pow (.var 0) 15)) (.pow (.var 1) 10))) (.mul (.mul (.mul (.int (12)) (.pow (.var 0) 15)) (.pow (.var 1) 10)) (.pow (.var 2) 1))) (.mul (.mul (.int (-2)) (.pow (.var 0) 15)) (.pow (.var 1) 12))) (.mul (.mul (.mul (.int (-4)) (.pow (.var 0) 15)) (.pow (.var 1) 12)) (.pow (.var 2) 1))) (.mul (.mul (.int (7)) (.pow (.var 0) 17)) (.pow (.var 1) 10))) (.mul (.mul (.mul (.int (4)) (.pow (.var 0) 17)) (.pow (.var 1) 10)) (.pow (.var 2) 1))) (.mul (.mul (.int (-10)) (.pow (.var 0) 17)) (.pow (.var 1) 12))) (.mul (.mul (.mul (.int (-9)) (.pow (.var 0) 17)) (.pow (.var 1) 12)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 17)) (.pow (.var 1) 14)) (.pow (.var 2) 1))) (.mul (.mul (.int (2)) (.pow (.var 0) 19)) (.pow (.var 1) 10))) (.mul (.mul (.int (-12)) (.pow (.var 0) 19)) (.pow (.var 1) 12))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 19)) (.pow (.var 1) 12)) (.pow (.var 2) 1))) (.mul (.mul (.int (4)) (.pow (.var 0) 19)) (.pow (.var 1) 14))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 19)) (.pow (.var 1) 14)) (.pow (.var 2) 1))) (.mul (.mul (.int (-4)) (.pow (.var 0) 21)) (.pow (.var 1) 12))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 21)) (.pow (.var 1) 12)) (.pow (.var 2) 1))) (.mul (.mul (.int (9)) (.pow (.var 0) 21)) (.pow (.var 1) 14))) (.mul (.mul (.mul (.int (-3)) (.pow (.var 0) 21)) (.pow (.var 1) 14)) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 21)) (.pow (.var 1) 16))) (.mul (.mul (.mul (.int (3)) (.pow (.var 0) 21)) (.pow (.var 1) 16)) (.pow (.var 2) 1))) (.mul (.mul (.int (2)) (.pow (.var 0) 23)) (.pow (.var 1) 14))) (.mul (.mul (.mul (.int (-3)) (.pow (.var 0) 23)) (.pow (.var 1) 14)) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 23)) (.pow (.var 1) 16))) (.mul (.mul (.mul (.int (6)) (.pow (.var 0) 23)) (.pow (.var 1) 16)) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 25)) (.pow (.var 1) 14))) (.mul (.mul (.int (3)) (.pow (.var 0) 25)) (.pow (.var 1) 16))) (.mul (.mul (.mul (.int (4)) (.pow (.var 0) 25)) (.pow (.var 1) 16)) (.pow (.var 2) 1))) (.mul (.mul (.int (-3)) (.pow (.var 0) 25)) (.pow (.var 1) 18))) (.mul (.mul (.mul (.int (-3)) (.pow (.var 0) 25)) (.pow (.var 1) 18)) (.pow (.var 2) 1))) (.mul (.mul (.int (3)) (.pow (.var 0) 27)) (.pow (.var 1) 16))) (.mul (.mul (.int (-6)) (.pow (.var 0) 27)) (.pow (.var 1) 18))) (.mul (.mul (.mul (.int (-3)) (.pow (.var 0) 27)) (.pow (.var 1) 18)) (.pow (.var 2) 1))) (.mul (.mul (.int (-4)) (.pow (.var 0) 29)) (.pow (.var 1) 18))) (.mul (.mul (.int (3)) (.pow (.var 0) 29)) (.pow (.var 1) 20))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 29)) (.pow (.var 1) 20)) (.pow (.var 2) 1))) (.mul (.mul (.int (3)) (.pow (.var 0) 31)) (.pow (.var 1) 20))) (.mul (.mul (.int (-1)) (.pow (.var 0) 33)) (.pow (.var 1) 22)))
def factored : Expr 3 := (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.int (-1)) (.pow P1 1)) (.pow P13 2)) (.pow P14 2)) (.pow P2 2)) (.pow P3 2)) (.pow P6 2)) (.pow P7 2)) (.pow P10 1)) (.pow P9 1))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 34 65536 [65536] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ThirdColorGuard811.Regular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : ((((((((((-1 : K)*(eval ![v,N,X] P1)^1)*(eval ![v,N,X] P13)^2)*(eval ![v,N,X] P14)^2)*(eval ![v,N,X] P2)^2)*(eval ![v,N,X] P3)^2)*(eval ![v,N,X] P6)^2)*(eval ![v,N,X] P7)^2)*(eval ![v,N,X] P10)^1)*(eval ![v,N,X] P9)^1) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr one_ne_zero) (pow_ne_zero 1 (P1_ne v N X h))) (pow_ne_zero 2 (P13_ne v N X h))) (pow_ne_zero 2 (P14_ne v N X h))) (pow_ne_zero 2 (P2_ne v N X h))) (pow_ne_zero 2 (P3_ne v N X h))) (pow_ne_zero 2 (P6_ne v N X h))) (pow_ne_zero 2 (P7_ne v N X h))) (pow_ne_zero 1 (P10_ne v N X h))) (pow_ne_zero 1 (P9_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v)
    (n k : ℕ) (hk : k ≤ n) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (ThirdColorGuard811.regular_at v hv n k hk)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D2509
namespace D2510
def original : Expr 3 := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.int (1)) (.pow (.var 2) 1)) (.mul (.mul (.int (-1)) (.pow (.var 0) 4)) (.pow (.var 1) 2))) (.mul (.mul (.mul (.int (-3)) (.pow (.var 0) 4)) (.pow (.var 1) 2)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 6)) (.pow (.var 1) 2)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-3)) (.pow (.var 0) 6)) (.pow (.var 1) 4)) (.pow (.var 2) 1))) (.mul (.mul (.int (3)) (.pow (.var 0) 8)) (.pow (.var 1) 4))) (.mul (.mul (.mul (.int (3)) (.pow (.var 0) 8)) (.pow (.var 1) 4)) (.pow (.var 2) 1))) (.mul (.mul (.int (2)) (.pow (.var 0) 10)) (.pow (.var 1) 4))) (.mul (.mul (.mul (.int (6)) (.pow (.var 0) 10)) (.pow (.var 1) 4)) (.pow (.var 2) 1))) (.mul (.mul (.int (3)) (.pow (.var 0) 10)) (.pow (.var 1) 6))) (.mul (.mul (.mul (.int (9)) (.pow (.var 0) 10)) (.pow (.var 1) 6)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 12)) (.pow (.var 1) 4)) (.pow (.var 2) 1))) (.mul (.mul (.int (-3)) (.pow (.var 0) 12)) (.pow (.var 1) 6))) (.mul (.mul (.mul (.int (5)) (.pow (.var 0) 12)) (.pow (.var 1) 6)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (3)) (.pow (.var 0) 12)) (.pow (.var 1) 8)) (.pow (.var 2) 1))) (.mul (.mul (.int (-6)) (.pow (.var 0) 14)) (.pow (.var 1) 6))) (.mul (.mul (.mul (.int (-6)) (.pow (.var 0) 14)) (.pow (.var 1) 6)) (.pow (.var 2) 1))) (.mul (.mul (.int (-9)) (.pow (.var 0) 14)) (.pow (.var 1) 8))) (.mul (.mul (.mul (.int (-9)) (.pow (.var 0) 14)) (.pow (.var 1) 8)) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 16)) (.pow (.var 1) 6))) (.mul (.mul (.mul (.int (-3)) (.pow (.var 0) 16)) (.pow (.var 1) 6)) (.pow (.var 2) 1))) (.mul (.mul (.int (-5)) (.pow (.var 0) 16)) (.pow (.var 1) 8))) (.mul (.mul (.mul (.int (-18)) (.pow (.var 0) 16)) (.pow (.var 1) 8)) (.pow (.var 2) 1))) (.mul (.mul (.int (-3)) (.pow (.var 0) 16)) (.pow (.var 1) 10))) (.mul (.mul (.mul (.int (-9)) (.pow (.var 0) 16)) (.pow (.var 1) 10)) (.pow (.var 2) 1))) (.mul (.mul (.int (6)) (.pow (.var 0) 18)) (.pow (.var 1) 8))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 18)) (.pow (.var 1) 8)) (.pow (.var 2) 1))) (.mul (.mul (.int (9)) (.pow (.var 0) 18)) (.pow (.var 1) 10))) (.mul (.mul (.mul (.int (-3)) (.pow (.var 0) 18)) (.pow (.var 1) 10)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 18)) (.pow (.var 1) 12)) (.pow (.var 2) 1))) (.mul (.mul (.int (3)) (.pow (.var 0) 20)) (.pow (.var 1) 8))) (.mul (.mul (.mul (.int (3)) (.pow (.var 0) 20)) (.pow (.var 1) 8)) (.pow (.var 2) 1))) (.mul (.mul (.int (18)) (.pow (.var 0) 20)) (.pow (.var 1) 10))) (.mul (.mul (.mul (.int (18)) (.pow (.var 0) 20)) (.pow (.var 1) 10)) (.pow (.var 2) 1))) (.mul (.mul (.int (9)) (.pow (.var 0) 20)) (.pow (.var 1) 12))) (.mul (.mul (.mul (.int (9)) (.pow (.var 0) 20)) (.pow (.var 1) 12)) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 22)) (.pow (.var 1) 10))) (.mul (.mul (.mul (.int (9)) (.pow (.var 0) 22)) (.pow (.var 1) 10)) (.pow (.var 2) 1))) (.mul (.mul (.int (3)) (.pow (.var 0) 22)) (.pow (.var 1) 12))) (.mul (.mul (.mul (.int (18)) (.pow (.var 0) 22)) (.pow (.var 1) 12)) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 22)) (.pow (.var 1) 14))) (.mul (.mul (.mul (.int (3)) (.pow (.var 0) 22)) (.pow (.var 1) 14)) (.pow (.var 2) 1))) (.mul (.mul (.int (-3)) (.pow (.var 0) 24)) (.pow (.var 1) 10))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 24)) (.pow (.var 1) 10)) (.pow (.var 2) 1))) (.mul (.mul (.int (-18)) (.pow (.var 0) 24)) (.pow (.var 1) 12))) (.mul (.mul (.mul (.int (-3)) (.pow (.var 0) 24)) (.pow (.var 1) 12)) (.pow (.var 2) 1))) (.mul (.mul (.int (-9)) (.pow (.var 0) 24)) (.pow (.var 1) 14))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 24)) (.pow (.var 1) 14)) (.pow (.var 2) 1))) (.mul (.mul (.int (-9)) (.pow (.var 0) 26)) (.pow (.var 1) 12))) (.mul (.mul (.mul (.int (-9)) (.pow (.var 0) 26)) (.pow (.var 1) 12)) (.pow (.var 2) 1))) (.mul (.mul (.int (-18)) (.pow (.var 0) 26)) (.pow (.var 1) 14))) (.mul (.mul (.mul (.int (-18)) (.pow (.var 0) 26)) (.pow (.var 1) 14)) (.pow (.var 2) 1))) (.mul (.mul (.int (-3)) (.pow (.var 0) 26)) (.pow (.var 1) 16))) (.mul (.mul (.mul (.int (-3)) (.pow (.var 0) 26)) (.pow (.var 1) 16)) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 28)) (.pow (.var 1) 12))) (.mul (.mul (.int (3)) (.pow (.var 0) 28)) (.pow (.var 1) 14))) (.mul (.mul (.mul (.int (-9)) (.pow (.var 0) 28)) (.pow (.var 1) 14)) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 28)) (.pow (.var 1) 16))) (.mul (.mul (.mul (.int (-6)) (.pow (.var 0) 28)) (.pow (.var 1) 16)) (.pow (.var 2) 1))) (.mul (.mul (.int (9)) (.pow (.var 0) 30)) (.pow (.var 1) 14))) (.mul (.mul (.mul (.int (3)) (.pow (.var 0) 30)) (.pow (.var 1) 14)) (.pow (.var 2) 1))) (.mul (.mul (.int (18)) (.pow (.var 0) 30)) (.pow (.var 1) 16))) (.mul (.mul (.mul (.int (5)) (.pow (.var 0) 30)) (.pow (.var 1) 16)) (.pow (.var 2) 1))) (.mul (.mul (.int (3)) (.pow (.var 0) 30)) (.pow (.var 1) 18))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 30)) (.pow (.var 1) 18)) (.pow (.var 2) 1))) (.mul (.mul (.int (9)) (.pow (.var 0) 32)) (.pow (.var 1) 16))) (.mul (.mul (.mul (.int (9)) (.pow (.var 0) 32)) (.pow (.var 1) 16)) (.pow (.var 2) 1))) (.mul (.mul (.int (6)) (.pow (.var 0) 32)) (.pow (.var 1) 18))) (.mul (.mul (.mul (.int (6)) (.pow (.var 0) 32)) (.pow (.var 1) 18)) (.pow (.var 2) 1))) (.mul (.mul (.int (-3)) (.pow (.var 0) 34)) (.pow (.var 1) 16))) (.mul (.mul (.int (-5)) (.pow (.var 0) 34)) (.pow (.var 1) 18))) (.mul (.mul (.mul (.int (3)) (.pow (.var 0) 34)) (.pow (.var 1) 18)) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 34)) (.pow (.var 1) 20))) (.mul (.mul (.int (-9)) (.pow (.var 0) 36)) (.pow (.var 1) 18))) (.mul (.mul (.mul (.int (-3)) (.pow (.var 0) 36)) (.pow (.var 1) 18)) (.pow (.var 2) 1))) (.mul (.mul (.int (-6)) (.pow (.var 0) 36)) (.pow (.var 1) 20))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 36)) (.pow (.var 1) 20)) (.pow (.var 2) 1))) (.mul (.mul (.int (-3)) (.pow (.var 0) 38)) (.pow (.var 1) 20))) (.mul (.mul (.mul (.int (-3)) (.pow (.var 0) 38)) (.pow (.var 1) 20)) (.pow (.var 2) 1))) (.mul (.mul (.int (3)) (.pow (.var 0) 40)) (.pow (.var 1) 20))) (.mul (.mul (.int (2)) (.pow (.var 0) 40)) (.pow (.var 1) 22))) (.mul (.mul (.int (3)) (.pow (.var 0) 42)) (.pow (.var 1) 22))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 42)) (.pow (.var 1) 22)) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 46)) (.pow (.var 1) 24)))
def factored : Expr 3 := (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.int (-1)) (.pow P2 3)) (.pow P3 3)) (.pow P15 2)) (.pow P16 2)) (.pow P6 3)) (.pow P7 3)) (.pow P10 1))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 47 262144 [262144] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ThirdColorGuard811.Regular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : ((((((((-1 : K)*(eval ![v,N,X] P2)^3)*(eval ![v,N,X] P3)^3)*(eval ![v,N,X] P15)^2)*(eval ![v,N,X] P16)^2)*(eval ![v,N,X] P6)^3)*(eval ![v,N,X] P7)^3)*(eval ![v,N,X] P10)^1) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr one_ne_zero) (pow_ne_zero 3 (P2_ne v N X h))) (pow_ne_zero 3 (P3_ne v N X h))) (pow_ne_zero 2 (P15_ne v N X h))) (pow_ne_zero 2 (P16_ne v N X h))) (pow_ne_zero 3 (P6_ne v N X h))) (pow_ne_zero 3 (P7_ne v N X h))) (pow_ne_zero 1 (P10_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v)
    (n k : ℕ) (hk : k ≤ n) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (ThirdColorGuard811.regular_at v hv n k hk)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D2510
namespace D2511
def original : Expr 3 := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.int (-1)) (.pow (.var 2) 1)) (.mul (.mul (.int (1)) (.pow (.var 1) 2)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 2)) (.pow (.var 1) 2)) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 4)) (.pow (.var 1) 2))) (.mul (.mul (.mul (.int (3)) (.pow (.var 0) 4)) (.pow (.var 1) 2)) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 4)) (.pow (.var 1) 4))) (.mul (.mul (.mul (.int (-4)) (.pow (.var 0) 4)) (.pow (.var 1) 4)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 6)) (.pow (.var 1) 2)) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.pow (.var 1) 4))) (.mul (.mul (.mul (.int (-4)) (.pow (.var 0) 6)) (.pow (.var 1) 4)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.pow (.var 1) 6)) (.pow (.var 2) 1))) (.mul (.mul (.int (-3)) (.pow (.var 0) 8)) (.pow (.var 1) 4))) (.mul (.mul (.mul (.int (-5)) (.pow (.var 0) 8)) (.pow (.var 1) 4)) (.pow (.var 2) 1))) (.mul (.mul (.int (4)) (.pow (.var 0) 8)) (.pow (.var 1) 6))) (.mul (.mul (.mul (.int (5)) (.pow (.var 0) 8)) (.pow (.var 1) 6)) (.pow (.var 2) 1))) (.mul (.mul (.int (-2)) (.pow (.var 0) 10)) (.pow (.var 1) 4))) (.mul (.mul (.mul (.int (-6)) (.pow (.var 0) 10)) (.pow (.var 1) 4)) (.pow (.var 2) 1))) (.mul (.mul (.int (4)) (.pow (.var 0) 10)) (.pow (.var 1) 6))) (.mul (.mul (.mul (.int (8)) (.pow (.var 0) 10)) (.pow (.var 1) 6)) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 10)) (.pow (.var 1) 8))) (.mul (.mul (.mul (.int (4)) (.pow (.var 0) 10)) (.pow (.var 1) 8)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 12)) (.pow (.var 1) 4)) (.pow (.var 2) 1))) (.mul (.mul (.int (5)) (.pow (.var 0) 12)) (.pow (.var 1) 6))) (.mul (.mul (.mul (.int (6)) (.pow (.var 0) 12)) (.pow (.var 1) 6)) (.pow (.var 2) 1))) (.mul (.mul (.int (-5)) (.pow (.var 0) 12)) (.pow (.var 1) 8))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 12)) (.pow (.var 1) 8)) (.pow (.var 2) 1))) (.mul (.mul (.int (6)) (.pow (.var 0) 14)) (.pow (.var 1) 6))) (.mul (.mul (.mul (.int (7)) (.pow (.var 0) 14)) (.pow (.var 1) 6)) (.pow (.var 2) 1))) (.mul (.mul (.int (-8)) (.pow (.var 0) 14)) (.pow (.var 1) 8))) (.mul (.mul (.mul (.int (-8)) (.pow (.var 0) 14)) (.pow (.var 1) 8)) (.pow (.var 2) 1))) (.mul (.mul (.int (-4)) (.pow (.var 0) 14)) (.pow (.var 1) 10))) (.mul (.mul (.mul (.int (-6)) (.pow (.var 0) 14)) (.pow (.var 1) 10)) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 16)) (.pow (.var 1) 6))) (.mul (.mul (.mul (.int (3)) (.pow (.var 0) 16)) (.pow (.var 1) 6)) (.pow (.var 2) 1))) (.mul (.mul (.int (-6)) (.pow (.var 0) 16)) (.pow (.var 1) 8))) (.mul (.mul (.mul (.int (-4)) (.pow (.var 0) 16)) (.pow (.var 1) 8)) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 16)) (.pow (.var 1) 10))) (.mul (.mul (.mul (.int (-10)) (.pow (.var 0) 16)) (.pow (.var 1) 10)) (.pow (.var 2) 1))) (.mul (.mul (.int (-7)) (.pow (.var 0) 18)) (.pow (.var 1) 8))) (.mul (.mul (.mul (.int (-4)) (.pow (.var 0) 18)) (.pow (.var 1) 8)) (.pow (.var 2) 1))) (.mul (.mul (.int (8)) (.pow (.var 0) 18)) (.pow (.var 1) 10))) (.mul (.mul (.int (6)) (.pow (.var 0) 18)) (.pow (.var 1) 12))) (.mul (.mul (.mul (.int (4)) (.pow (.var 0) 18)) (.pow (.var 1) 12)) (.pow (.var 2) 1))) (.mul (.mul (.int (-3)) (.pow (.var 0) 20)) (.pow (.var 1) 8))) (.mul (.mul (.mul (.int (-3)) (.pow (.var 0) 20)) (.pow (.var 1) 8)) (.pow (.var 2) 1))) (.mul (.mul (.int (4)) (.pow (.var 0) 20)) (.pow (.var 1) 10))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 20)) (.pow (.var 1) 10)) (.pow (.var 2) 1))) (.mul (.mul (.int (10)) (.pow (.var 0) 20)) (.pow (.var 1) 12))) (.mul (.mul (.mul (.int (13)) (.pow (.var 0) 20)) (.pow (.var 1) 12)) (.pow (.var 2) 1))) (.mul (.mul (.int (4)) (.pow (.var 0) 22)) (.pow (.var 1) 10))) (.mul (.mul (.mul (.int (8)) (.pow (.var 0) 22)) (.pow (.var 1) 12)) (.pow (.var 2) 1))) (.mul (.mul (.int (-4)) (.pow (.var 0) 22)) (.pow (.var 1) 14))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 22)) (.pow (.var 1) 14)) (.pow (.var 2) 1))) (.mul (.mul (.int (3)) (.pow (.var 0) 24)) (.pow (.var 1) 10))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 24)) (.pow (.var 1) 10)) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 24)) (.pow (.var 1) 12))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 24)) (.pow (.var 1) 12)) (.pow (.var 2) 1))) (.mul (.mul (.int (-13)) (.pow (.var 0) 24)) (.pow (.var 1) 14))) (.mul (.mul (.mul (.int (-8)) (.pow (.var 0) 24)) (.pow (.var 1) 14)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 26)) (.pow (.var 1) 12)) (.pow (.var 2) 1))) (.mul (.mul (.int (-8)) (.pow (.var 0) 26)) (.pow (.var 1) 14))) (.mul (.mul (.mul (.int (-8)) (.pow (.var 0) 26)) (.pow (.var 1) 14)) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 26)) (.pow (.var 1) 16))) (.mul (.mul (.int (-1)) (.pow (.var 0) 28)) (.pow (.var 1) 12))) (.mul (.mul (.int (-1)) (.pow (.var 0) 28)) (.pow (.var 1) 14))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 28)) (.pow (.var 1) 14)) (.pow (.var 2) 1))) (.mul (.mul (.int (8)) (.pow (.var 0) 28)) (.pow (.var 1) 16))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 28)) (.pow (.var 1) 16)) (.pow (.var 2) 1))) (.mul (.mul (.int (-2)) (.pow (.var 0) 30)) (.pow (.var 1) 14))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 30)) (.pow (.var 1) 14)) (.pow (.var 2) 1))) (.mul (.mul (.int (8)) (.pow (.var 0) 30)) (.pow (.var 1) 16))) (.mul (.mul (.mul (.int (4)) (.pow (.var 0) 30)) (.pow (.var 1) 16)) (.pow (.var 2) 1))) (.mul (.mul (.int (2)) (.pow (.var 0) 32)) (.pow (.var 1) 16))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 32)) (.pow (.var 1) 16)) (.pow (.var 2) 1))) (.mul (.mul (.int (-2)) (.pow (.var 0) 32)) (.pow (.var 1) 18))) (.mul (.mul (.int (1)) (.pow (.var 0) 34)) (.pow (.var 1) 16))) (.mul (.mul (.int (-4)) (.pow (.var 0) 34)) (.pow (.var 1) 18))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 34)) (.pow (.var 1) 18)) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 36)) (.pow (.var 1) 18))) (.mul (.mul (.int (1)) (.pow (.var 0) 38)) (.pow (.var 1) 20)))
def factored : Expr 3 := (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.int (1)) (.pow P2 3)) (.pow P3 3)) (.pow P15 2)) (.pow P16 2)) (.pow P6 1)) (.pow P7 1)) (.pow P10 1)) (.pow P9 1))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 39 65536 [65536] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ThirdColorGuard811.Regular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : (((((((((1 : K)*(eval ![v,N,X] P2)^3)*(eval ![v,N,X] P3)^3)*(eval ![v,N,X] P15)^2)*(eval ![v,N,X] P16)^2)*(eval ![v,N,X] P6)^1)*(eval ![v,N,X] P7)^1)*(eval ![v,N,X] P10)^1)*(eval ![v,N,X] P9)^1) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero one_ne_zero (pow_ne_zero 3 (P2_ne v N X h))) (pow_ne_zero 3 (P3_ne v N X h))) (pow_ne_zero 2 (P15_ne v N X h))) (pow_ne_zero 2 (P16_ne v N X h))) (pow_ne_zero 1 (P6_ne v N X h))) (pow_ne_zero 1 (P7_ne v N X h))) (pow_ne_zero 1 (P10_ne v N X h))) (pow_ne_zero 1 (P9_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v)
    (n k : ℕ) (hk : k ≤ n) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (ThirdColorGuard811.regular_at v hv n k hk)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D2511
def coordinateDenominators : List ((ℕ × ℕ) × ℕ) := [((103,67),2496),((103,69),2496),((103,75),2497),((103,77),2497),((103,79),2498),((103,83),2499),((103,85),2500),((103,115),2501),((103,117),2502),((103,123),2503),((103,125),2504),((103,127),2505),((103,153),2506),((103,161),2507),((103,169),2508),((103,173),2509),((104,160),2510),((104,161),2510),((104,169),2511),((116,161),2510),((143,159),2500),((143,161),2500)]
theorem coordinate_checks : coordinateDenominators.all (fun x =>
    decide (x.1.1<174 ∧ x.1.2<174 ∧ 2496≤x.2 ∧ x.2<2512))=true := by decide
#print axioms coordinate_checks
end
end JonesRec.Holonomic.ThirdColorDenominators811.B156
