import JonesRec.Holonomic.ThirdColorDenominatorFactors811
/-! Original denominators 1072..1087, before any cancellation.
Source SHA256: 06369159567084fe53947536bd8e95fa206c4c0eb08dd9482de775f49c8989ce -/
namespace JonesRec.Holonomic.ThirdColorDenominators811.B67
open Recon.PolynomialCircuit ThirdColorDenominatorFactors811
noncomputable section
variable {K : Type*} [Field K]
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 100000000
namespace D1072
def original : Expr 3 := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 18)) (.pow (.var 1) 8)) (.pow (.var 2) 2)) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 22)) (.pow (.var 1) 10)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 22)) (.pow (.var 1) 10)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-3)) (.pow (.var 0) 24)) (.pow (.var 1) 12)) (.pow (.var 2) 2))) (.mul (.mul (.int (1)) (.pow (.var 0) 26)) (.pow (.var 1) 12))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 26)) (.pow (.var 1) 12)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (6)) (.pow (.var 0) 28)) (.pow (.var 1) 14)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (3)) (.pow (.var 0) 28)) (.pow (.var 1) 14)) (.pow (.var 2) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 30)) (.pow (.var 1) 14))) (.mul (.mul (.mul (.int (3)) (.pow (.var 0) 30)) (.pow (.var 1) 16)) (.pow (.var 2) 2))) (.mul (.mul (.int (-3)) (.pow (.var 0) 32)) (.pow (.var 1) 16))) (.mul (.mul (.mul (.int (-6)) (.pow (.var 0) 32)) (.pow (.var 1) 16)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-6)) (.pow (.var 0) 34)) (.pow (.var 1) 18)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-3)) (.pow (.var 0) 34)) (.pow (.var 1) 18)) (.pow (.var 2) 2))) (.mul (.mul (.int (3)) (.pow (.var 0) 36)) (.pow (.var 1) 18))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 36)) (.pow (.var 1) 20)) (.pow (.var 2) 2))) (.mul (.mul (.int (3)) (.pow (.var 0) 38)) (.pow (.var 1) 20))) (.mul (.mul (.mul (.int (6)) (.pow (.var 0) 38)) (.pow (.var 1) 20)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 40)) (.pow (.var 1) 22)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 40)) (.pow (.var 1) 22)) (.pow (.var 2) 2))) (.mul (.mul (.int (-3)) (.pow (.var 0) 42)) (.pow (.var 1) 22))) (.mul (.mul (.int (-1)) (.pow (.var 0) 44)) (.pow (.var 1) 24))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 44)) (.pow (.var 1) 24)) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 48)) (.pow (.var 1) 26)))
def factored : Expr 3 := (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.int (1)) (.pow P0 8)) (.pow P1 18)) (.pow P2 1)) (.pow P3 1)) (.pow P6 3)) (.pow P7 3)) (.pow P10 2))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 49 2048 [2048] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ThirdColorGuard811.Regular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : ((((((((1 : K)*(eval ![v,N,X] P0)^8)*(eval ![v,N,X] P1)^18)*(eval ![v,N,X] P2)^1)*(eval ![v,N,X] P3)^1)*(eval ![v,N,X] P6)^3)*(eval ![v,N,X] P7)^3)*(eval ![v,N,X] P10)^2) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero one_ne_zero (pow_ne_zero 8 (P0_ne v N X h))) (pow_ne_zero 18 (P1_ne v N X h))) (pow_ne_zero 1 (P2_ne v N X h))) (pow_ne_zero 1 (P3_ne v N X h))) (pow_ne_zero 3 (P6_ne v N X h))) (pow_ne_zero 3 (P7_ne v N X h))) (pow_ne_zero 2 (P10_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v)
    (n k : ℕ) (hk : k ≤ n) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (ThirdColorGuard811.regular_at v hv n k hk)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D1072
namespace D1073
def original : Expr 3 := (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 12)) (.pow (.var 1) 4)) (.pow (.var 2) 2)) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 16)) (.pow (.var 1) 6)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 18)) (.pow (.var 1) 8)) (.pow (.var 2) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 20)) (.pow (.var 1) 8))) (.mul (.mul (.mul (.int (-4)) (.pow (.var 0) 22)) (.pow (.var 1) 10)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 24)) (.pow (.var 1) 12)) (.pow (.var 2) 2))) (.mul (.mul (.int (2)) (.pow (.var 0) 26)) (.pow (.var 1) 12))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 28)) (.pow (.var 1) 14)) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 32)) (.pow (.var 1) 16)))
def factored : Expr 3 := (.mul (.mul (.mul (.mul (.mul (.int (-1)) (.pow P0 4)) (.pow P1 12)) (.pow P6 2)) (.pow P7 2)) (.pow P10 2))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 33 128 [128] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ThirdColorGuard811.Regular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : ((((((-1 : K)*(eval ![v,N,X] P0)^4)*(eval ![v,N,X] P1)^12)*(eval ![v,N,X] P6)^2)*(eval ![v,N,X] P7)^2)*(eval ![v,N,X] P10)^2) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr one_ne_zero) (pow_ne_zero 4 (P0_ne v N X h))) (pow_ne_zero 12 (P1_ne v N X h))) (pow_ne_zero 2 (P6_ne v N X h))) (pow_ne_zero 2 (P7_ne v N X h))) (pow_ne_zero 2 (P10_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v)
    (n k : ℕ) (hk : k ≤ n) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (ThirdColorGuard811.regular_at v hv n k hk)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D1073
namespace D1074
def original : Expr 3 := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 20)) (.pow (.var 1) 8)) (.pow (.var 2) 2)) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 24)) (.pow (.var 1) 10)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (3)) (.pow (.var 0) 26)) (.pow (.var 1) 12)) (.pow (.var 2) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 28)) (.pow (.var 1) 12))) (.mul (.mul (.mul (.int (-6)) (.pow (.var 0) 30)) (.pow (.var 1) 14)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-3)) (.pow (.var 0) 32)) (.pow (.var 1) 16)) (.pow (.var 2) 2))) (.mul (.mul (.int (3)) (.pow (.var 0) 34)) (.pow (.var 1) 16))) (.mul (.mul (.mul (.int (6)) (.pow (.var 0) 36)) (.pow (.var 1) 18)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 38)) (.pow (.var 1) 20)) (.pow (.var 2) 2))) (.mul (.mul (.int (-3)) (.pow (.var 0) 40)) (.pow (.var 1) 20))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 42)) (.pow (.var 1) 22)) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 46)) (.pow (.var 1) 24)))
def factored : Expr 3 := (.mul (.mul (.mul (.mul (.mul (.int (1)) (.pow P0 8)) (.pow P1 20)) (.pow P6 3)) (.pow P7 3)) (.pow P10 2))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 47 512 [512] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ThirdColorGuard811.Regular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : ((((((1 : K)*(eval ![v,N,X] P0)^8)*(eval ![v,N,X] P1)^20)*(eval ![v,N,X] P6)^3)*(eval ![v,N,X] P7)^3)*(eval ![v,N,X] P10)^2) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero one_ne_zero (pow_ne_zero 8 (P0_ne v N X h))) (pow_ne_zero 20 (P1_ne v N X h))) (pow_ne_zero 3 (P6_ne v N X h))) (pow_ne_zero 3 (P7_ne v N X h))) (pow_ne_zero 2 (P10_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v)
    (n k : ℕ) (hk : k ≤ n) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (ThirdColorGuard811.regular_at v hv n k hk)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D1074
namespace D1075
def original : Expr 3 := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 14)) (.pow (.var 1) 8)) (.pow (.var 2) 2)) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 14)) (.pow (.var 1) 8)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 18)) (.pow (.var 1) 10)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 18)) (.pow (.var 1) 10)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (4)) (.pow (.var 0) 18)) (.pow (.var 1) 10)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-3)) (.pow (.var 0) 20)) (.pow (.var 1) 12)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (6)) (.pow (.var 0) 20)) (.pow (.var 1) 12)) (.pow (.var 2) 3))) (.mul (.mul (.int (1)) (.pow (.var 0) 22)) (.pow (.var 1) 12))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 22)) (.pow (.var 1) 12)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-7)) (.pow (.var 0) 22)) (.pow (.var 1) 12)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 22)) (.pow (.var 1) 12)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (6)) (.pow (.var 0) 24)) (.pow (.var 1) 14)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-6)) (.pow (.var 0) 24)) (.pow (.var 1) 14)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-12)) (.pow (.var 0) 24)) (.pow (.var 1) 14)) (.pow (.var 2) 3))) (.mul (.mul (.int (-2)) (.pow (.var 0) 26)) (.pow (.var 1) 14))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 26)) (.pow (.var 1) 14)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (4)) (.pow (.var 0) 26)) (.pow (.var 1) 14)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (3)) (.pow (.var 0) 26)) (.pow (.var 1) 16)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-6)) (.pow (.var 0) 26)) (.pow (.var 1) 16)) (.pow (.var 2) 3))) (.mul (.mul (.int (-3)) (.pow (.var 0) 28)) (.pow (.var 1) 16))) (.mul (.mul (.mul (.int (-6)) (.pow (.var 0) 28)) (.pow (.var 1) 16)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (21)) (.pow (.var 0) 28)) (.pow (.var 1) 16)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (6)) (.pow (.var 0) 28)) (.pow (.var 1) 16)) (.pow (.var 2) 3))) (.mul (.mul (.int (1)) (.pow (.var 0) 30)) (.pow (.var 1) 16))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 30)) (.pow (.var 1) 16)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-6)) (.pow (.var 0) 30)) (.pow (.var 1) 18)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (6)) (.pow (.var 0) 30)) (.pow (.var 1) 18)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (12)) (.pow (.var 0) 30)) (.pow (.var 1) 18)) (.pow (.var 2) 3))) (.mul (.mul (.int (6)) (.pow (.var 0) 32)) (.pow (.var 1) 18))) (.mul (.mul (.mul (.int (-6)) (.pow (.var 0) 32)) (.pow (.var 1) 18)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-12)) (.pow (.var 0) 32)) (.pow (.var 1) 18)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 32)) (.pow (.var 1) 20)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 32)) (.pow (.var 1) 20)) (.pow (.var 2) 3))) (.mul (.mul (.int (3)) (.pow (.var 0) 34)) (.pow (.var 1) 20))) (.mul (.mul (.mul (.int (6)) (.pow (.var 0) 34)) (.pow (.var 1) 20)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-21)) (.pow (.var 0) 34)) (.pow (.var 1) 20)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-6)) (.pow (.var 0) 34)) (.pow (.var 1) 20)) (.pow (.var 2) 3))) (.mul (.mul (.int (-3)) (.pow (.var 0) 36)) (.pow (.var 1) 20))) (.mul (.mul (.mul (.int (6)) (.pow (.var 0) 36)) (.pow (.var 1) 20)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 36)) (.pow (.var 1) 22)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 36)) (.pow (.var 1) 22)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-4)) (.pow (.var 0) 36)) (.pow (.var 1) 22)) (.pow (.var 2) 3))) (.mul (.mul (.int (-6)) (.pow (.var 0) 38)) (.pow (.var 1) 22))) (.mul (.mul (.mul (.int (6)) (.pow (.var 0) 38)) (.pow (.var 1) 22)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (12)) (.pow (.var 0) 38)) (.pow (.var 1) 22)) (.pow (.var 2) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 40)) (.pow (.var 1) 24))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 40)) (.pow (.var 1) 24)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (7)) (.pow (.var 0) 40)) (.pow (.var 1) 24)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 40)) (.pow (.var 1) 24)) (.pow (.var 2) 3))) (.mul (.mul (.int (3)) (.pow (.var 0) 42)) (.pow (.var 1) 24))) (.mul (.mul (.mul (.int (-6)) (.pow (.var 0) 42)) (.pow (.var 1) 24)) (.pow (.var 2) 1))) (.mul (.mul (.int (2)) (.pow (.var 0) 44)) (.pow (.var 1) 26))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 44)) (.pow (.var 1) 26)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-4)) (.pow (.var 0) 44)) (.pow (.var 1) 26)) (.pow (.var 2) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 48)) (.pow (.var 1) 28))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 48)) (.pow (.var 1) 28)) (.pow (.var 2) 1)))
def factored : Expr 3 := (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.int (1)) (.pow P5 1)) (.pow P0 8)) (.pow P1 14)) (.pow P2 2)) (.pow P3 2)) (.pow P6 3)) (.pow P7 3)) (.pow P10 2))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 49 16384 [16384] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ThirdColorGuard811.Regular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : (((((((((1 : K)*(eval ![v,N,X] P5)^1)*(eval ![v,N,X] P0)^8)*(eval ![v,N,X] P1)^14)*(eval ![v,N,X] P2)^2)*(eval ![v,N,X] P3)^2)*(eval ![v,N,X] P6)^3)*(eval ![v,N,X] P7)^3)*(eval ![v,N,X] P10)^2) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero one_ne_zero (pow_ne_zero 1 (P5_ne v N X h))) (pow_ne_zero 8 (P0_ne v N X h))) (pow_ne_zero 14 (P1_ne v N X h))) (pow_ne_zero 2 (P2_ne v N X h))) (pow_ne_zero 2 (P3_ne v N X h))) (pow_ne_zero 3 (P6_ne v N X h))) (pow_ne_zero 3 (P7_ne v N X h))) (pow_ne_zero 2 (P10_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v)
    (n k : ℕ) (hk : k ≤ n) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (ThirdColorGuard811.regular_at v hv n k hk)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D1075
namespace D1076
def original : Expr 3 := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 16)) (.pow (.var 1) 8)) (.pow (.var 2) 2)) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 16)) (.pow (.var 1) 8)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 20)) (.pow (.var 1) 10)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-3)) (.pow (.var 0) 20)) (.pow (.var 1) 10)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 20)) (.pow (.var 1) 10)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (3)) (.pow (.var 0) 22)) (.pow (.var 1) 12)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-6)) (.pow (.var 0) 22)) (.pow (.var 1) 12)) (.pow (.var 2) 3))) (.mul (.mul (.int (-1)) (.pow (.var 0) 24)) (.pow (.var 1) 12))) (.mul (.mul (.mul (.int (4)) (.pow (.var 0) 24)) (.pow (.var 1) 12)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-6)) (.pow (.var 0) 26)) (.pow (.var 1) 14)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (9)) (.pow (.var 0) 26)) (.pow (.var 1) 14)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (6)) (.pow (.var 0) 26)) (.pow (.var 1) 14)) (.pow (.var 2) 3))) (.mul (.mul (.int (1)) (.pow (.var 0) 28)) (.pow (.var 1) 14))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 28)) (.pow (.var 1) 14)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-3)) (.pow (.var 0) 28)) (.pow (.var 1) 16)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (6)) (.pow (.var 0) 28)) (.pow (.var 1) 16)) (.pow (.var 2) 3))) (.mul (.mul (.int (3)) (.pow (.var 0) 30)) (.pow (.var 1) 16))) (.mul (.mul (.mul (.int (-12)) (.pow (.var 0) 30)) (.pow (.var 1) 16)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (6)) (.pow (.var 0) 32)) (.pow (.var 1) 18)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-9)) (.pow (.var 0) 32)) (.pow (.var 1) 18)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-6)) (.pow (.var 0) 32)) (.pow (.var 1) 18)) (.pow (.var 2) 3))) (.mul (.mul (.int (-3)) (.pow (.var 0) 34)) (.pow (.var 1) 18))) (.mul (.mul (.mul (.int (6)) (.pow (.var 0) 34)) (.pow (.var 1) 18)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 34)) (.pow (.var 1) 20)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 34)) (.pow (.var 1) 20)) (.pow (.var 2) 3))) (.mul (.mul (.int (-3)) (.pow (.var 0) 36)) (.pow (.var 1) 20))) (.mul (.mul (.mul (.int (12)) (.pow (.var 0) 36)) (.pow (.var 1) 20)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 38)) (.pow (.var 1) 22)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (3)) (.pow (.var 0) 38)) (.pow (.var 1) 22)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 38)) (.pow (.var 1) 22)) (.pow (.var 2) 3))) (.mul (.mul (.int (3)) (.pow (.var 0) 40)) (.pow (.var 1) 22))) (.mul (.mul (.mul (.int (-6)) (.pow (.var 0) 40)) (.pow (.var 1) 22)) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 42)) (.pow (.var 1) 24))) (.mul (.mul (.mul (.int (-4)) (.pow (.var 0) 42)) (.pow (.var 1) 24)) (.pow (.var 2) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 46)) (.pow (.var 1) 26))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 46)) (.pow (.var 1) 26)) (.pow (.var 2) 1)))
def factored : Expr 3 := (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.int (1)) (.pow P5 1)) (.pow P0 8)) (.pow P1 16)) (.pow P2 1)) (.pow P3 1)) (.pow P6 3)) (.pow P7 3)) (.pow P10 2))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 47 4096 [4096] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ThirdColorGuard811.Regular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : (((((((((1 : K)*(eval ![v,N,X] P5)^1)*(eval ![v,N,X] P0)^8)*(eval ![v,N,X] P1)^16)*(eval ![v,N,X] P2)^1)*(eval ![v,N,X] P3)^1)*(eval ![v,N,X] P6)^3)*(eval ![v,N,X] P7)^3)*(eval ![v,N,X] P10)^2) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero one_ne_zero (pow_ne_zero 1 (P5_ne v N X h))) (pow_ne_zero 8 (P0_ne v N X h))) (pow_ne_zero 16 (P1_ne v N X h))) (pow_ne_zero 1 (P2_ne v N X h))) (pow_ne_zero 1 (P3_ne v N X h))) (pow_ne_zero 3 (P6_ne v N X h))) (pow_ne_zero 3 (P7_ne v N X h))) (pow_ne_zero 2 (P10_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v)
    (n k : ℕ) (hk : k ≤ n) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (ThirdColorGuard811.regular_at v hv n k hk)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D1076
namespace D1077
def original : Expr 3 := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 9)) (.pow (.var 1) 4)) (.pow (.var 2) 2)) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 9)) (.pow (.var 1) 4)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 13)) (.pow (.var 1) 6)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 13)) (.pow (.var 1) 6)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (4)) (.pow (.var 0) 13)) (.pow (.var 1) 6)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-3)) (.pow (.var 0) 15)) (.pow (.var 1) 8)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (6)) (.pow (.var 0) 15)) (.pow (.var 1) 8)) (.pow (.var 2) 3))) (.mul (.mul (.int (1)) (.pow (.var 0) 17)) (.pow (.var 1) 8))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 17)) (.pow (.var 1) 8)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-7)) (.pow (.var 0) 17)) (.pow (.var 1) 8)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 17)) (.pow (.var 1) 8)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (6)) (.pow (.var 0) 19)) (.pow (.var 1) 10)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-6)) (.pow (.var 0) 19)) (.pow (.var 1) 10)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-12)) (.pow (.var 0) 19)) (.pow (.var 1) 10)) (.pow (.var 2) 3))) (.mul (.mul (.int (-2)) (.pow (.var 0) 21)) (.pow (.var 1) 10))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 21)) (.pow (.var 1) 10)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (4)) (.pow (.var 0) 21)) (.pow (.var 1) 10)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (3)) (.pow (.var 0) 21)) (.pow (.var 1) 12)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-6)) (.pow (.var 0) 21)) (.pow (.var 1) 12)) (.pow (.var 2) 3))) (.mul (.mul (.int (-3)) (.pow (.var 0) 23)) (.pow (.var 1) 12))) (.mul (.mul (.mul (.int (-6)) (.pow (.var 0) 23)) (.pow (.var 1) 12)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (21)) (.pow (.var 0) 23)) (.pow (.var 1) 12)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (6)) (.pow (.var 0) 23)) (.pow (.var 1) 12)) (.pow (.var 2) 3))) (.mul (.mul (.int (1)) (.pow (.var 0) 25)) (.pow (.var 1) 12))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 25)) (.pow (.var 1) 12)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-6)) (.pow (.var 0) 25)) (.pow (.var 1) 14)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (6)) (.pow (.var 0) 25)) (.pow (.var 1) 14)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (12)) (.pow (.var 0) 25)) (.pow (.var 1) 14)) (.pow (.var 2) 3))) (.mul (.mul (.int (6)) (.pow (.var 0) 27)) (.pow (.var 1) 14))) (.mul (.mul (.mul (.int (-6)) (.pow (.var 0) 27)) (.pow (.var 1) 14)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-12)) (.pow (.var 0) 27)) (.pow (.var 1) 14)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 27)) (.pow (.var 1) 16)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 27)) (.pow (.var 1) 16)) (.pow (.var 2) 3))) (.mul (.mul (.int (3)) (.pow (.var 0) 29)) (.pow (.var 1) 16))) (.mul (.mul (.mul (.int (6)) (.pow (.var 0) 29)) (.pow (.var 1) 16)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-21)) (.pow (.var 0) 29)) (.pow (.var 1) 16)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-6)) (.pow (.var 0) 29)) (.pow (.var 1) 16)) (.pow (.var 2) 3))) (.mul (.mul (.int (-3)) (.pow (.var 0) 31)) (.pow (.var 1) 16))) (.mul (.mul (.mul (.int (6)) (.pow (.var 0) 31)) (.pow (.var 1) 16)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 31)) (.pow (.var 1) 18)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 31)) (.pow (.var 1) 18)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-4)) (.pow (.var 0) 31)) (.pow (.var 1) 18)) (.pow (.var 2) 3))) (.mul (.mul (.int (-6)) (.pow (.var 0) 33)) (.pow (.var 1) 18))) (.mul (.mul (.mul (.int (6)) (.pow (.var 0) 33)) (.pow (.var 1) 18)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (12)) (.pow (.var 0) 33)) (.pow (.var 1) 18)) (.pow (.var 2) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 35)) (.pow (.var 1) 20))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 35)) (.pow (.var 1) 20)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (7)) (.pow (.var 0) 35)) (.pow (.var 1) 20)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 35)) (.pow (.var 1) 20)) (.pow (.var 2) 3))) (.mul (.mul (.int (3)) (.pow (.var 0) 37)) (.pow (.var 1) 20))) (.mul (.mul (.mul (.int (-6)) (.pow (.var 0) 37)) (.pow (.var 1) 20)) (.pow (.var 2) 1))) (.mul (.mul (.int (2)) (.pow (.var 0) 39)) (.pow (.var 1) 22))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 39)) (.pow (.var 1) 22)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-4)) (.pow (.var 0) 39)) (.pow (.var 1) 22)) (.pow (.var 2) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 43)) (.pow (.var 1) 24))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 43)) (.pow (.var 1) 24)) (.pow (.var 2) 1)))
def factored : Expr 3 := (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.int (1)) (.pow P5 1)) (.pow P0 4)) (.pow P1 9)) (.pow P2 2)) (.pow P3 2)) (.pow P6 3)) (.pow P7 3)) (.pow P10 2))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 44 16384 [16384] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ThirdColorGuard811.Regular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : (((((((((1 : K)*(eval ![v,N,X] P5)^1)*(eval ![v,N,X] P0)^4)*(eval ![v,N,X] P1)^9)*(eval ![v,N,X] P2)^2)*(eval ![v,N,X] P3)^2)*(eval ![v,N,X] P6)^3)*(eval ![v,N,X] P7)^3)*(eval ![v,N,X] P10)^2) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero one_ne_zero (pow_ne_zero 1 (P5_ne v N X h))) (pow_ne_zero 4 (P0_ne v N X h))) (pow_ne_zero 9 (P1_ne v N X h))) (pow_ne_zero 2 (P2_ne v N X h))) (pow_ne_zero 2 (P3_ne v N X h))) (pow_ne_zero 3 (P6_ne v N X h))) (pow_ne_zero 3 (P7_ne v N X h))) (pow_ne_zero 2 (P10_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v)
    (n k : ℕ) (hk : k ≤ n) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (ThirdColorGuard811.regular_at v hv n k hk)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D1077
namespace D1078
def original : Expr 3 := (.add (.add (.add (.add (.add (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 20)) (.pow (.var 1) 8)) (.pow (.var 2) 1)) (.mul (.mul (.int (1)) (.pow (.var 0) 24)) (.pow (.var 1) 10))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 26)) (.pow (.var 1) 12)) (.pow (.var 2) 1))) (.mul (.mul (.int (-2)) (.pow (.var 0) 30)) (.pow (.var 1) 14))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 32)) (.pow (.var 1) 16)) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 36)) (.pow (.var 1) 18)))
def factored : Expr 3 := (.mul (.mul (.mul (.mul (.mul (.int (1)) (.pow P0 8)) (.pow P1 20)) (.pow P6 2)) (.pow P7 2)) (.pow P10 1))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 37 64 [64] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ThirdColorGuard811.Regular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : ((((((1 : K)*(eval ![v,N,X] P0)^8)*(eval ![v,N,X] P1)^20)*(eval ![v,N,X] P6)^2)*(eval ![v,N,X] P7)^2)*(eval ![v,N,X] P10)^1) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero one_ne_zero (pow_ne_zero 8 (P0_ne v N X h))) (pow_ne_zero 20 (P1_ne v N X h))) (pow_ne_zero 2 (P6_ne v N X h))) (pow_ne_zero 2 (P7_ne v N X h))) (pow_ne_zero 1 (P10_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v)
    (n k : ℕ) (hk : k ≤ n) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (ThirdColorGuard811.regular_at v hv n k hk)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D1078
namespace D1079
def original : Expr 3 := (.add (.add (.add (.add (.add (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 22)) (.pow (.var 1) 8)) (.pow (.var 2) 1)) (.mul (.mul (.int (1)) (.pow (.var 0) 26)) (.pow (.var 1) 10))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 28)) (.pow (.var 1) 12)) (.pow (.var 2) 1))) (.mul (.mul (.int (-2)) (.pow (.var 0) 32)) (.pow (.var 1) 14))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 34)) (.pow (.var 1) 16)) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 38)) (.pow (.var 1) 18)))
def factored : Expr 3 := (.mul (.mul (.mul (.mul (.mul (.int (1)) (.pow P0 8)) (.pow P1 22)) (.pow P6 2)) (.pow P7 2)) (.pow P10 1))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 39 64 [64] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ThirdColorGuard811.Regular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : ((((((1 : K)*(eval ![v,N,X] P0)^8)*(eval ![v,N,X] P1)^22)*(eval ![v,N,X] P6)^2)*(eval ![v,N,X] P7)^2)*(eval ![v,N,X] P10)^1) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero one_ne_zero (pow_ne_zero 8 (P0_ne v N X h))) (pow_ne_zero 22 (P1_ne v N X h))) (pow_ne_zero 2 (P6_ne v N X h))) (pow_ne_zero 2 (P7_ne v N X h))) (pow_ne_zero 1 (P10_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v)
    (n k : ℕ) (hk : k ≤ n) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (ThirdColorGuard811.regular_at v hv n k hk)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D1079
namespace D1080
def original : Expr 3 := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 16)) (.pow (.var 1) 8)) (.pow (.var 2) 2)) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 20)) (.pow (.var 1) 10)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 20)) (.pow (.var 1) 10)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (4)) (.pow (.var 0) 22)) (.pow (.var 1) 12)) (.pow (.var 2) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 24)) (.pow (.var 1) 12))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 24)) (.pow (.var 1) 12)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-8)) (.pow (.var 0) 26)) (.pow (.var 1) 14)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (4)) (.pow (.var 0) 26)) (.pow (.var 1) 14)) (.pow (.var 2) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 28)) (.pow (.var 1) 14))) (.mul (.mul (.mul (.int (-6)) (.pow (.var 0) 28)) (.pow (.var 1) 16)) (.pow (.var 2) 2))) (.mul (.mul (.int (4)) (.pow (.var 0) 30)) (.pow (.var 1) 16))) (.mul (.mul (.mul (.int (-8)) (.pow (.var 0) 30)) (.pow (.var 1) 16)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (12)) (.pow (.var 0) 32)) (.pow (.var 1) 18)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-6)) (.pow (.var 0) 32)) (.pow (.var 1) 18)) (.pow (.var 2) 2))) (.mul (.mul (.int (4)) (.pow (.var 0) 34)) (.pow (.var 1) 18))) (.mul (.mul (.mul (.int (4)) (.pow (.var 0) 34)) (.pow (.var 1) 20)) (.pow (.var 2) 2))) (.mul (.mul (.int (-6)) (.pow (.var 0) 36)) (.pow (.var 1) 20))) (.mul (.mul (.mul (.int (12)) (.pow (.var 0) 36)) (.pow (.var 1) 20)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-8)) (.pow (.var 0) 38)) (.pow (.var 1) 22)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (4)) (.pow (.var 0) 38)) (.pow (.var 1) 22)) (.pow (.var 2) 2))) (.mul (.mul (.int (-6)) (.pow (.var 0) 40)) (.pow (.var 1) 22))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 40)) (.pow (.var 1) 24)) (.pow (.var 2) 2))) (.mul (.mul (.int (4)) (.pow (.var 0) 42)) (.pow (.var 1) 24))) (.mul (.mul (.mul (.int (-8)) (.pow (.var 0) 42)) (.pow (.var 1) 24)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 44)) (.pow (.var 1) 26)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 44)) (.pow (.var 1) 26)) (.pow (.var 2) 2))) (.mul (.mul (.int (4)) (.pow (.var 0) 46)) (.pow (.var 1) 26))) (.mul (.mul (.int (-1)) (.pow (.var 0) 48)) (.pow (.var 1) 28))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 48)) (.pow (.var 1) 28)) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 52)) (.pow (.var 1) 30)))
def factored : Expr 3 := (.mul (.mul (.mul (.mul (.mul (.mul (.int (-1)) (.pow P0 8)) (.pow P1 16)) (.pow P6 4)) (.pow P7 4)) (.pow P11 1)) (.pow P10 2))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 53 4096 [4096] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ThirdColorGuard811.Regular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : (((((((-1 : K)*(eval ![v,N,X] P0)^8)*(eval ![v,N,X] P1)^16)*(eval ![v,N,X] P6)^4)*(eval ![v,N,X] P7)^4)*(eval ![v,N,X] P11)^1)*(eval ![v,N,X] P10)^2) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr one_ne_zero) (pow_ne_zero 8 (P0_ne v N X h))) (pow_ne_zero 16 (P1_ne v N X h))) (pow_ne_zero 4 (P6_ne v N X h))) (pow_ne_zero 4 (P7_ne v N X h))) (pow_ne_zero 1 (P11_ne v N X h))) (pow_ne_zero 2 (P10_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v)
    (n k : ℕ) (hk : k ≤ n) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (ThirdColorGuard811.regular_at v hv n k hk)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D1080
namespace D1081
def original : Expr 3 := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 18)) (.pow (.var 1) 8)) (.pow (.var 2) 2)) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 18)) (.pow (.var 1) 8)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 22)) (.pow (.var 1) 10)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (4)) (.pow (.var 0) 22)) (.pow (.var 1) 10)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-3)) (.pow (.var 0) 24)) (.pow (.var 1) 12)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (6)) (.pow (.var 0) 24)) (.pow (.var 1) 12)) (.pow (.var 2) 3))) (.mul (.mul (.int (1)) (.pow (.var 0) 26)) (.pow (.var 1) 12))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 26)) (.pow (.var 1) 12)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (6)) (.pow (.var 0) 28)) (.pow (.var 1) 14)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-12)) (.pow (.var 0) 28)) (.pow (.var 1) 14)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (3)) (.pow (.var 0) 30)) (.pow (.var 1) 16)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-6)) (.pow (.var 0) 30)) (.pow (.var 1) 16)) (.pow (.var 2) 3))) (.mul (.mul (.int (-3)) (.pow (.var 0) 32)) (.pow (.var 1) 16))) (.mul (.mul (.mul (.int (6)) (.pow (.var 0) 32)) (.pow (.var 1) 16)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-6)) (.pow (.var 0) 34)) (.pow (.var 1) 18)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (12)) (.pow (.var 0) 34)) (.pow (.var 1) 18)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 36)) (.pow (.var 1) 20)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 36)) (.pow (.var 1) 20)) (.pow (.var 2) 3))) (.mul (.mul (.int (3)) (.pow (.var 0) 38)) (.pow (.var 1) 20))) (.mul (.mul (.mul (.int (-6)) (.pow (.var 0) 38)) (.pow (.var 1) 20)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 40)) (.pow (.var 1) 22)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-4)) (.pow (.var 0) 40)) (.pow (.var 1) 22)) (.pow (.var 2) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 44)) (.pow (.var 1) 24))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 44)) (.pow (.var 1) 24)) (.pow (.var 2) 1)))
def factored : Expr 3 := (.mul (.mul (.mul (.mul (.mul (.mul (.int (1)) (.pow P5 1)) (.pow P0 8)) (.pow P1 18)) (.pow P6 3)) (.pow P7 3)) (.pow P10 2))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 45 1024 [1024] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ThirdColorGuard811.Regular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : (((((((1 : K)*(eval ![v,N,X] P5)^1)*(eval ![v,N,X] P0)^8)*(eval ![v,N,X] P1)^18)*(eval ![v,N,X] P6)^3)*(eval ![v,N,X] P7)^3)*(eval ![v,N,X] P10)^2) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero one_ne_zero (pow_ne_zero 1 (P5_ne v N X h))) (pow_ne_zero 8 (P0_ne v N X h))) (pow_ne_zero 18 (P1_ne v N X h))) (pow_ne_zero 3 (P6_ne v N X h))) (pow_ne_zero 3 (P7_ne v N X h))) (pow_ne_zero 2 (P10_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v)
    (n k : ℕ) (hk : k ≤ n) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (ThirdColorGuard811.regular_at v hv n k hk)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D1081
namespace D1082
def original : Expr 3 := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 18)) (.pow (.var 1) 8)) (.pow (.var 2) 2)) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 22)) (.pow (.var 1) 10)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 22)) (.pow (.var 1) 10)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (4)) (.pow (.var 0) 24)) (.pow (.var 1) 12)) (.pow (.var 2) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 26)) (.pow (.var 1) 12))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 26)) (.pow (.var 1) 12)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-8)) (.pow (.var 0) 28)) (.pow (.var 1) 14)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (4)) (.pow (.var 0) 28)) (.pow (.var 1) 14)) (.pow (.var 2) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 30)) (.pow (.var 1) 14))) (.mul (.mul (.mul (.int (-6)) (.pow (.var 0) 30)) (.pow (.var 1) 16)) (.pow (.var 2) 2))) (.mul (.mul (.int (4)) (.pow (.var 0) 32)) (.pow (.var 1) 16))) (.mul (.mul (.mul (.int (-8)) (.pow (.var 0) 32)) (.pow (.var 1) 16)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (12)) (.pow (.var 0) 34)) (.pow (.var 1) 18)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-6)) (.pow (.var 0) 34)) (.pow (.var 1) 18)) (.pow (.var 2) 2))) (.mul (.mul (.int (4)) (.pow (.var 0) 36)) (.pow (.var 1) 18))) (.mul (.mul (.mul (.int (4)) (.pow (.var 0) 36)) (.pow (.var 1) 20)) (.pow (.var 2) 2))) (.mul (.mul (.int (-6)) (.pow (.var 0) 38)) (.pow (.var 1) 20))) (.mul (.mul (.mul (.int (12)) (.pow (.var 0) 38)) (.pow (.var 1) 20)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-8)) (.pow (.var 0) 40)) (.pow (.var 1) 22)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (4)) (.pow (.var 0) 40)) (.pow (.var 1) 22)) (.pow (.var 2) 2))) (.mul (.mul (.int (-6)) (.pow (.var 0) 42)) (.pow (.var 1) 22))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 42)) (.pow (.var 1) 24)) (.pow (.var 2) 2))) (.mul (.mul (.int (4)) (.pow (.var 0) 44)) (.pow (.var 1) 24))) (.mul (.mul (.mul (.int (-8)) (.pow (.var 0) 44)) (.pow (.var 1) 24)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 46)) (.pow (.var 1) 26)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 46)) (.pow (.var 1) 26)) (.pow (.var 2) 2))) (.mul (.mul (.int (4)) (.pow (.var 0) 48)) (.pow (.var 1) 26))) (.mul (.mul (.int (-1)) (.pow (.var 0) 50)) (.pow (.var 1) 28))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 50)) (.pow (.var 1) 28)) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 54)) (.pow (.var 1) 30)))
def factored : Expr 3 := (.mul (.mul (.mul (.mul (.mul (.mul (.int (-1)) (.pow P0 8)) (.pow P1 18)) (.pow P6 4)) (.pow P7 4)) (.pow P11 1)) (.pow P10 2))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 55 4096 [4096] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ThirdColorGuard811.Regular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : (((((((-1 : K)*(eval ![v,N,X] P0)^8)*(eval ![v,N,X] P1)^18)*(eval ![v,N,X] P6)^4)*(eval ![v,N,X] P7)^4)*(eval ![v,N,X] P11)^1)*(eval ![v,N,X] P10)^2) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr one_ne_zero) (pow_ne_zero 8 (P0_ne v N X h))) (pow_ne_zero 18 (P1_ne v N X h))) (pow_ne_zero 4 (P6_ne v N X h))) (pow_ne_zero 4 (P7_ne v N X h))) (pow_ne_zero 1 (P11_ne v N X h))) (pow_ne_zero 2 (P10_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v)
    (n k : ℕ) (hk : k ≤ n) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (ThirdColorGuard811.regular_at v hv n k hk)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D1082
namespace D1083
def original : Expr 3 := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 11)) (.pow (.var 1) 4)) (.pow (.var 2) 2)) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 11)) (.pow (.var 1) 4)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 15)) (.pow (.var 1) 6)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-3)) (.pow (.var 0) 15)) (.pow (.var 1) 6)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 15)) (.pow (.var 1) 6)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (3)) (.pow (.var 0) 17)) (.pow (.var 1) 8)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-6)) (.pow (.var 0) 17)) (.pow (.var 1) 8)) (.pow (.var 2) 3))) (.mul (.mul (.int (-1)) (.pow (.var 0) 19)) (.pow (.var 1) 8))) (.mul (.mul (.mul (.int (4)) (.pow (.var 0) 19)) (.pow (.var 1) 8)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-6)) (.pow (.var 0) 21)) (.pow (.var 1) 10)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (9)) (.pow (.var 0) 21)) (.pow (.var 1) 10)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (6)) (.pow (.var 0) 21)) (.pow (.var 1) 10)) (.pow (.var 2) 3))) (.mul (.mul (.int (1)) (.pow (.var 0) 23)) (.pow (.var 1) 10))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 23)) (.pow (.var 1) 10)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-3)) (.pow (.var 0) 23)) (.pow (.var 1) 12)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (6)) (.pow (.var 0) 23)) (.pow (.var 1) 12)) (.pow (.var 2) 3))) (.mul (.mul (.int (3)) (.pow (.var 0) 25)) (.pow (.var 1) 12))) (.mul (.mul (.mul (.int (-12)) (.pow (.var 0) 25)) (.pow (.var 1) 12)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (6)) (.pow (.var 0) 27)) (.pow (.var 1) 14)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-9)) (.pow (.var 0) 27)) (.pow (.var 1) 14)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-6)) (.pow (.var 0) 27)) (.pow (.var 1) 14)) (.pow (.var 2) 3))) (.mul (.mul (.int (-3)) (.pow (.var 0) 29)) (.pow (.var 1) 14))) (.mul (.mul (.mul (.int (6)) (.pow (.var 0) 29)) (.pow (.var 1) 14)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 29)) (.pow (.var 1) 16)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 29)) (.pow (.var 1) 16)) (.pow (.var 2) 3))) (.mul (.mul (.int (-3)) (.pow (.var 0) 31)) (.pow (.var 1) 16))) (.mul (.mul (.mul (.int (12)) (.pow (.var 0) 31)) (.pow (.var 1) 16)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 33)) (.pow (.var 1) 18)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (3)) (.pow (.var 0) 33)) (.pow (.var 1) 18)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 33)) (.pow (.var 1) 18)) (.pow (.var 2) 3))) (.mul (.mul (.int (3)) (.pow (.var 0) 35)) (.pow (.var 1) 18))) (.mul (.mul (.mul (.int (-6)) (.pow (.var 0) 35)) (.pow (.var 1) 18)) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 37)) (.pow (.var 1) 20))) (.mul (.mul (.mul (.int (-4)) (.pow (.var 0) 37)) (.pow (.var 1) 20)) (.pow (.var 2) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 41)) (.pow (.var 1) 22))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 41)) (.pow (.var 1) 22)) (.pow (.var 2) 1)))
def factored : Expr 3 := (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.int (1)) (.pow P5 1)) (.pow P0 4)) (.pow P1 11)) (.pow P2 1)) (.pow P3 1)) (.pow P6 3)) (.pow P7 3)) (.pow P10 2))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 42 4096 [4096] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ThirdColorGuard811.Regular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : (((((((((1 : K)*(eval ![v,N,X] P5)^1)*(eval ![v,N,X] P0)^4)*(eval ![v,N,X] P1)^11)*(eval ![v,N,X] P2)^1)*(eval ![v,N,X] P3)^1)*(eval ![v,N,X] P6)^3)*(eval ![v,N,X] P7)^3)*(eval ![v,N,X] P10)^2) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero one_ne_zero (pow_ne_zero 1 (P5_ne v N X h))) (pow_ne_zero 4 (P0_ne v N X h))) (pow_ne_zero 11 (P1_ne v N X h))) (pow_ne_zero 1 (P2_ne v N X h))) (pow_ne_zero 1 (P3_ne v N X h))) (pow_ne_zero 3 (P6_ne v N X h))) (pow_ne_zero 3 (P7_ne v N X h))) (pow_ne_zero 2 (P10_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v)
    (n k : ℕ) (hk : k ≤ n) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (ThirdColorGuard811.regular_at v hv n k hk)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D1083
namespace D1084
def original : Expr 3 := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 11)) (.pow (.var 1) 4)) (.pow (.var 2) 2)) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 15)) (.pow (.var 1) 6)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 15)) (.pow (.var 1) 6)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-4)) (.pow (.var 0) 17)) (.pow (.var 1) 8)) (.pow (.var 2) 2))) (.mul (.mul (.int (1)) (.pow (.var 0) 19)) (.pow (.var 1) 8))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 19)) (.pow (.var 1) 8)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (8)) (.pow (.var 0) 21)) (.pow (.var 1) 10)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-4)) (.pow (.var 0) 21)) (.pow (.var 1) 10)) (.pow (.var 2) 2))) (.mul (.mul (.int (1)) (.pow (.var 0) 23)) (.pow (.var 1) 10))) (.mul (.mul (.mul (.int (6)) (.pow (.var 0) 23)) (.pow (.var 1) 12)) (.pow (.var 2) 2))) (.mul (.mul (.int (-4)) (.pow (.var 0) 25)) (.pow (.var 1) 12))) (.mul (.mul (.mul (.int (8)) (.pow (.var 0) 25)) (.pow (.var 1) 12)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-12)) (.pow (.var 0) 27)) (.pow (.var 1) 14)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (6)) (.pow (.var 0) 27)) (.pow (.var 1) 14)) (.pow (.var 2) 2))) (.mul (.mul (.int (-4)) (.pow (.var 0) 29)) (.pow (.var 1) 14))) (.mul (.mul (.mul (.int (-4)) (.pow (.var 0) 29)) (.pow (.var 1) 16)) (.pow (.var 2) 2))) (.mul (.mul (.int (6)) (.pow (.var 0) 31)) (.pow (.var 1) 16))) (.mul (.mul (.mul (.int (-12)) (.pow (.var 0) 31)) (.pow (.var 1) 16)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (8)) (.pow (.var 0) 33)) (.pow (.var 1) 18)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-4)) (.pow (.var 0) 33)) (.pow (.var 1) 18)) (.pow (.var 2) 2))) (.mul (.mul (.int (6)) (.pow (.var 0) 35)) (.pow (.var 1) 18))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 35)) (.pow (.var 1) 20)) (.pow (.var 2) 2))) (.mul (.mul (.int (-4)) (.pow (.var 0) 37)) (.pow (.var 1) 20))) (.mul (.mul (.mul (.int (8)) (.pow (.var 0) 37)) (.pow (.var 1) 20)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 39)) (.pow (.var 1) 22)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 39)) (.pow (.var 1) 22)) (.pow (.var 2) 2))) (.mul (.mul (.int (-4)) (.pow (.var 0) 41)) (.pow (.var 1) 22))) (.mul (.mul (.int (1)) (.pow (.var 0) 43)) (.pow (.var 1) 24))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 43)) (.pow (.var 1) 24)) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 47)) (.pow (.var 1) 26)))
def factored : Expr 3 := (.mul (.mul (.mul (.mul (.mul (.mul (.int (1)) (.pow P0 4)) (.pow P1 11)) (.pow P6 4)) (.pow P7 4)) (.pow P11 1)) (.pow P10 2))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 48 4096 [4096] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ThirdColorGuard811.Regular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : (((((((1 : K)*(eval ![v,N,X] P0)^4)*(eval ![v,N,X] P1)^11)*(eval ![v,N,X] P6)^4)*(eval ![v,N,X] P7)^4)*(eval ![v,N,X] P11)^1)*(eval ![v,N,X] P10)^2) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero one_ne_zero (pow_ne_zero 4 (P0_ne v N X h))) (pow_ne_zero 11 (P1_ne v N X h))) (pow_ne_zero 4 (P6_ne v N X h))) (pow_ne_zero 4 (P7_ne v N X h))) (pow_ne_zero 1 (P11_ne v N X h))) (pow_ne_zero 2 (P10_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v)
    (n k : ℕ) (hk : k ≤ n) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (ThirdColorGuard811.regular_at v hv n k hk)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D1084
namespace D1085
def original : Expr 3 := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 14)) (.pow (.var 1) 8)) (.pow (.var 2) 1)) (.mul (.mul (.int (-1)) (.pow (.var 0) 18)) (.pow (.var 1) 10))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 18)) (.pow (.var 1) 10)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 20)) (.pow (.var 1) 12)) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 22)) (.pow (.var 1) 12))) (.mul (.mul (.int (2)) (.pow (.var 0) 24)) (.pow (.var 1) 14))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 24)) (.pow (.var 1) 14)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 26)) (.pow (.var 1) 16)) (.pow (.var 2) 1))) (.mul (.mul (.int (-2)) (.pow (.var 0) 28)) (.pow (.var 1) 16))) (.mul (.mul (.int (-1)) (.pow (.var 0) 30)) (.pow (.var 1) 18))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 30)) (.pow (.var 1) 18)) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 34)) (.pow (.var 1) 20)))
def factored : Expr 3 := (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.int (1)) (.pow P0 8)) (.pow P1 14)) (.pow P2 1)) (.pow P3 1)) (.pow P6 2)) (.pow P7 2)) (.pow P10 1))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 35 256 [256] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ThirdColorGuard811.Regular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : ((((((((1 : K)*(eval ![v,N,X] P0)^8)*(eval ![v,N,X] P1)^14)*(eval ![v,N,X] P2)^1)*(eval ![v,N,X] P3)^1)*(eval ![v,N,X] P6)^2)*(eval ![v,N,X] P7)^2)*(eval ![v,N,X] P10)^1) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero one_ne_zero (pow_ne_zero 8 (P0_ne v N X h))) (pow_ne_zero 14 (P1_ne v N X h))) (pow_ne_zero 1 (P2_ne v N X h))) (pow_ne_zero 1 (P3_ne v N X h))) (pow_ne_zero 2 (P6_ne v N X h))) (pow_ne_zero 2 (P7_ne v N X h))) (pow_ne_zero 1 (P10_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v)
    (n k : ℕ) (hk : k ≤ n) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (ThirdColorGuard811.regular_at v hv n k hk)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D1085
namespace D1086
def original : Expr 3 := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 14)) (.pow (.var 1) 10)) (.pow (.var 2) 2)) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 14)) (.pow (.var 1) 10)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 18)) (.pow (.var 1) 12)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 18)) (.pow (.var 1) 12)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (4)) (.pow (.var 0) 18)) (.pow (.var 1) 12)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 20)) (.pow (.var 1) 14)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (4)) (.pow (.var 0) 20)) (.pow (.var 1) 14)) (.pow (.var 2) 3))) (.mul (.mul (.int (1)) (.pow (.var 0) 22)) (.pow (.var 1) 14))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 22)) (.pow (.var 1) 14)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-7)) (.pow (.var 0) 22)) (.pow (.var 1) 14)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 22)) (.pow (.var 1) 14)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (4)) (.pow (.var 0) 24)) (.pow (.var 1) 16)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-4)) (.pow (.var 0) 24)) (.pow (.var 1) 16)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-8)) (.pow (.var 0) 24)) (.pow (.var 1) 16)) (.pow (.var 2) 3))) (.mul (.mul (.int (-2)) (.pow (.var 0) 26)) (.pow (.var 1) 16))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 26)) (.pow (.var 1) 16)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (4)) (.pow (.var 0) 26)) (.pow (.var 1) 16)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 26)) (.pow (.var 1) 18)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 26)) (.pow (.var 1) 18)) (.pow (.var 2) 3))) (.mul (.mul (.int (-2)) (.pow (.var 0) 28)) (.pow (.var 1) 18))) (.mul (.mul (.mul (.int (-4)) (.pow (.var 0) 28)) (.pow (.var 1) 18)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (14)) (.pow (.var 0) 28)) (.pow (.var 1) 18)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (4)) (.pow (.var 0) 28)) (.pow (.var 1) 18)) (.pow (.var 2) 3))) (.mul (.mul (.int (1)) (.pow (.var 0) 30)) (.pow (.var 1) 18))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 30)) (.pow (.var 1) 18)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 30)) (.pow (.var 1) 20)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 30)) (.pow (.var 1) 20)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (4)) (.pow (.var 0) 30)) (.pow (.var 1) 20)) (.pow (.var 2) 3))) (.mul (.mul (.int (4)) (.pow (.var 0) 32)) (.pow (.var 1) 20))) (.mul (.mul (.mul (.int (-4)) (.pow (.var 0) 32)) (.pow (.var 1) 20)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-8)) (.pow (.var 0) 32)) (.pow (.var 1) 20)) (.pow (.var 2) 2))) (.mul (.mul (.int (1)) (.pow (.var 0) 34)) (.pow (.var 1) 22))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 34)) (.pow (.var 1) 22)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-7)) (.pow (.var 0) 34)) (.pow (.var 1) 22)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 34)) (.pow (.var 1) 22)) (.pow (.var 2) 3))) (.mul (.mul (.int (-2)) (.pow (.var 0) 36)) (.pow (.var 1) 22))) (.mul (.mul (.mul (.int (4)) (.pow (.var 0) 36)) (.pow (.var 1) 22)) (.pow (.var 2) 1))) (.mul (.mul (.int (-2)) (.pow (.var 0) 38)) (.pow (.var 1) 24))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 38)) (.pow (.var 1) 24)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (4)) (.pow (.var 0) 38)) (.pow (.var 1) 24)) (.pow (.var 2) 2))) (.mul (.mul (.int (1)) (.pow (.var 0) 42)) (.pow (.var 1) 26))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 42)) (.pow (.var 1) 26)) (.pow (.var 2) 1)))
def factored : Expr 3 := (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.int (-1)) (.pow P5 1)) (.pow P0 10)) (.pow P1 14)) (.pow P2 2)) (.pow P3 2)) (.pow P6 2)) (.pow P7 2)) (.pow P10 2))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 43 4096 [4096] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ThirdColorGuard811.Regular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : (((((((((-1 : K)*(eval ![v,N,X] P5)^1)*(eval ![v,N,X] P0)^10)*(eval ![v,N,X] P1)^14)*(eval ![v,N,X] P2)^2)*(eval ![v,N,X] P3)^2)*(eval ![v,N,X] P6)^2)*(eval ![v,N,X] P7)^2)*(eval ![v,N,X] P10)^2) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr one_ne_zero) (pow_ne_zero 1 (P5_ne v N X h))) (pow_ne_zero 10 (P0_ne v N X h))) (pow_ne_zero 14 (P1_ne v N X h))) (pow_ne_zero 2 (P2_ne v N X h))) (pow_ne_zero 2 (P3_ne v N X h))) (pow_ne_zero 2 (P6_ne v N X h))) (pow_ne_zero 2 (P7_ne v N X h))) (pow_ne_zero 2 (P10_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v)
    (n k : ℕ) (hk : k ≤ n) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (ThirdColorGuard811.regular_at v hv n k hk)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D1086
namespace D1087
def original : Expr 3 := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 16)) (.pow (.var 1) 10)) (.pow (.var 2) 2)) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 16)) (.pow (.var 1) 10)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 20)) (.pow (.var 1) 12)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-3)) (.pow (.var 0) 20)) (.pow (.var 1) 12)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 20)) (.pow (.var 1) 12)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (3)) (.pow (.var 0) 22)) (.pow (.var 1) 14)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-6)) (.pow (.var 0) 22)) (.pow (.var 1) 14)) (.pow (.var 2) 3))) (.mul (.mul (.int (-1)) (.pow (.var 0) 24)) (.pow (.var 1) 14))) (.mul (.mul (.mul (.int (5)) (.pow (.var 0) 24)) (.pow (.var 1) 14)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 24)) (.pow (.var 1) 14)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-6)) (.pow (.var 0) 26)) (.pow (.var 1) 16)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (9)) (.pow (.var 0) 26)) (.pow (.var 1) 16)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (6)) (.pow (.var 0) 26)) (.pow (.var 1) 16)) (.pow (.var 2) 3))) (.mul (.mul (.int (1)) (.pow (.var 0) 28)) (.pow (.var 1) 16))) (.mul (.mul (.mul (.int (-4)) (.pow (.var 0) 28)) (.pow (.var 1) 16)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (3)) (.pow (.var 0) 28)) (.pow (.var 1) 16)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 28)) (.pow (.var 1) 16)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-3)) (.pow (.var 0) 28)) (.pow (.var 1) 18)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (6)) (.pow (.var 0) 28)) (.pow (.var 1) 18)) (.pow (.var 2) 3))) (.mul (.mul (.int (3)) (.pow (.var 0) 30)) (.pow (.var 1) 18))) (.mul (.mul (.mul (.int (-15)) (.pow (.var 0) 30)) (.pow (.var 1) 18)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (6)) (.pow (.var 0) 30)) (.pow (.var 1) 18)) (.pow (.var 2) 3))) (.mul (.mul (.int (1)) (.pow (.var 0) 32)) (.pow (.var 1) 18))) (.mul (.mul (.mul (.int (-4)) (.pow (.var 0) 32)) (.pow (.var 1) 18)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (6)) (.pow (.var 0) 32)) (.pow (.var 1) 20)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-9)) (.pow (.var 0) 32)) (.pow (.var 1) 20)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-6)) (.pow (.var 0) 32)) (.pow (.var 1) 20)) (.pow (.var 2) 3))) (.mul (.mul (.int (-3)) (.pow (.var 0) 34)) (.pow (.var 1) 20))) (.mul (.mul (.mul (.int (12)) (.pow (.var 0) 34)) (.pow (.var 1) 20)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-9)) (.pow (.var 0) 34)) (.pow (.var 1) 20)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-6)) (.pow (.var 0) 34)) (.pow (.var 1) 20)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 34)) (.pow (.var 1) 22)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 34)) (.pow (.var 1) 22)) (.pow (.var 2) 3))) (.mul (.mul (.int (-1)) (.pow (.var 0) 36)) (.pow (.var 1) 20))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 36)) (.pow (.var 1) 20)) (.pow (.var 2) 1))) (.mul (.mul (.int (-3)) (.pow (.var 0) 36)) (.pow (.var 1) 22))) (.mul (.mul (.mul (.int (15)) (.pow (.var 0) 36)) (.pow (.var 1) 22)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-6)) (.pow (.var 0) 36)) (.pow (.var 1) 22)) (.pow (.var 2) 3))) (.mul (.mul (.int (-3)) (.pow (.var 0) 38)) (.pow (.var 1) 22))) (.mul (.mul (.mul (.int (12)) (.pow (.var 0) 38)) (.pow (.var 1) 22)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 38)) (.pow (.var 1) 24)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (3)) (.pow (.var 0) 38)) (.pow (.var 1) 24)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 38)) (.pow (.var 1) 24)) (.pow (.var 2) 3))) (.mul (.mul (.int (3)) (.pow (.var 0) 40)) (.pow (.var 1) 24))) (.mul (.mul (.mul (.int (-12)) (.pow (.var 0) 40)) (.pow (.var 1) 24)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (9)) (.pow (.var 0) 40)) (.pow (.var 1) 24)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (6)) (.pow (.var 0) 40)) (.pow (.var 1) 24)) (.pow (.var 2) 3))) (.mul (.mul (.int (3)) (.pow (.var 0) 42)) (.pow (.var 1) 24))) (.mul (.mul (.mul (.int (-6)) (.pow (.var 0) 42)) (.pow (.var 1) 24)) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 42)) (.pow (.var 1) 26))) (.mul (.mul (.mul (.int (-5)) (.pow (.var 0) 42)) (.pow (.var 1) 26)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 42)) (.pow (.var 1) 26)) (.pow (.var 2) 3))) (.mul (.mul (.int (3)) (.pow (.var 0) 44)) (.pow (.var 1) 26))) (.mul (.mul (.mul (.int (-12)) (.pow (.var 0) 44)) (.pow (.var 1) 26)) (.pow (.var 2) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 46)) (.pow (.var 1) 28))) (.mul (.mul (.mul (.int (4)) (.pow (.var 0) 46)) (.pow (.var 1) 28)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-3)) (.pow (.var 0) 46)) (.pow (.var 1) 28)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 46)) (.pow (.var 1) 28)) (.pow (.var 2) 3))) (.mul (.mul (.int (-3)) (.pow (.var 0) 48)) (.pow (.var 1) 28))) (.mul (.mul (.mul (.int (6)) (.pow (.var 0) 48)) (.pow (.var 1) 28)) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 50)) (.pow (.var 1) 30))) (.mul (.mul (.mul (.int (4)) (.pow (.var 0) 50)) (.pow (.var 1) 30)) (.pow (.var 2) 2))) (.mul (.mul (.int (1)) (.pow (.var 0) 54)) (.pow (.var 1) 32))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 54)) (.pow (.var 1) 32)) (.pow (.var 2) 1)))
def factored : Expr 3 := (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.int (-1)) (.pow P5 1)) (.pow P0 10)) (.pow P1 16)) (.pow P2 2)) (.pow P3 2)) (.pow P6 3)) (.pow P7 3)) (.pow P11 1)) (.pow P10 2))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 55 32768 [32768] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ThirdColorGuard811.Regular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : ((((((((((-1 : K)*(eval ![v,N,X] P5)^1)*(eval ![v,N,X] P0)^10)*(eval ![v,N,X] P1)^16)*(eval ![v,N,X] P2)^2)*(eval ![v,N,X] P3)^2)*(eval ![v,N,X] P6)^3)*(eval ![v,N,X] P7)^3)*(eval ![v,N,X] P11)^1)*(eval ![v,N,X] P10)^2) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr one_ne_zero) (pow_ne_zero 1 (P5_ne v N X h))) (pow_ne_zero 10 (P0_ne v N X h))) (pow_ne_zero 16 (P1_ne v N X h))) (pow_ne_zero 2 (P2_ne v N X h))) (pow_ne_zero 2 (P3_ne v N X h))) (pow_ne_zero 3 (P6_ne v N X h))) (pow_ne_zero 3 (P7_ne v N X h))) (pow_ne_zero 1 (P11_ne v N X h))) (pow_ne_zero 2 (P10_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v)
    (n k : ℕ) (hk : k ≤ n) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (ThirdColorGuard811.regular_at v hv n k hk)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D1087
def coordinateDenominators : List ((ℕ × ℕ) × ℕ) := [((27,69),1072),((27,75),1073),((27,77),1074),((27,79),1075),((27,83),1076),((27,85),1077),((27,105),1078),((27,113),1079),((27,115),1076),((27,117),1080),((27,123),1081),((27,125),1082),((27,127),1083),((27,129),1084),((27,145),1085),((27,151),1086),((27,153),1087),((39,129),1084),((67,125),1078),((67,145),1085)]
theorem coordinate_checks : coordinateDenominators.all (fun x =>
    decide (x.1.1<174 ∧ x.1.2<174 ∧ 1072≤x.2 ∧ x.2<1088))=true := by decide
#print axioms coordinate_checks
end
end JonesRec.Holonomic.ThirdColorDenominators811.B67
