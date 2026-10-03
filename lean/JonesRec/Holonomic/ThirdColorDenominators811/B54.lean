import JonesRec.Holonomic.ThirdColorDenominatorFactors811
/-! Original denominators 864..879, before any cancellation.
Source SHA256: 06369159567084fe53947536bd8e95fa206c4c0eb08dd9482de775f49c8989ce -/
namespace JonesRec.Holonomic.ThirdColorDenominators811.B54
open Recon.PolynomialCircuit ThirdColorDenominatorFactors811
noncomputable section
variable {K : Type*} [Field K]
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 100000000
namespace D864
def original : Expr 3 := (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 16)) (.pow (.var 1) 10)) (.pow (.var 2) 2)) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 20)) (.pow (.var 1) 12)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 22)) (.pow (.var 1) 14)) (.pow (.var 2) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 24)) (.pow (.var 1) 14))) (.mul (.mul (.mul (.int (-4)) (.pow (.var 0) 26)) (.pow (.var 1) 16)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 28)) (.pow (.var 1) 18)) (.pow (.var 2) 2))) (.mul (.mul (.int (2)) (.pow (.var 0) 30)) (.pow (.var 1) 18))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 32)) (.pow (.var 1) 20)) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 36)) (.pow (.var 1) 22)))
def factored : Expr 3 := (.mul (.mul (.mul (.mul (.mul (.int (-1)) (.pow P0 10)) (.pow P1 16)) (.pow P6 2)) (.pow P7 2)) (.pow P10 2))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 37 128 [128] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ThirdColorGuard811.Regular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : ((((((-1 : K)*(eval ![v,N,X] P0)^10)*(eval ![v,N,X] P1)^16)*(eval ![v,N,X] P6)^2)*(eval ![v,N,X] P7)^2)*(eval ![v,N,X] P10)^2) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr one_ne_zero) (pow_ne_zero 10 (P0_ne v N X h))) (pow_ne_zero 16 (P1_ne v N X h))) (pow_ne_zero 2 (P6_ne v N X h))) (pow_ne_zero 2 (P7_ne v N X h))) (pow_ne_zero 2 (P10_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v)
    (n k : ℕ) (hk : k ≤ n) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (ThirdColorGuard811.regular_at v hv n k hk)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D864
namespace D865
def original : Expr 3 := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 16)) (.pow (.var 1) 10)) (.pow (.var 2) 2)) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 20)) (.pow (.var 1) 12)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (3)) (.pow (.var 0) 22)) (.pow (.var 1) 14)) (.pow (.var 2) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 24)) (.pow (.var 1) 14))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 24)) (.pow (.var 1) 14)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-6)) (.pow (.var 0) 26)) (.pow (.var 1) 16)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 28)) (.pow (.var 1) 16)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-3)) (.pow (.var 0) 28)) (.pow (.var 1) 18)) (.pow (.var 2) 2))) (.mul (.mul (.int (3)) (.pow (.var 0) 30)) (.pow (.var 1) 18))) (.mul (.mul (.mul (.int (-3)) (.pow (.var 0) 30)) (.pow (.var 1) 18)) (.pow (.var 2) 2))) (.mul (.mul (.int (1)) (.pow (.var 0) 32)) (.pow (.var 1) 18))) (.mul (.mul (.mul (.int (6)) (.pow (.var 0) 32)) (.pow (.var 1) 20)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (6)) (.pow (.var 0) 34)) (.pow (.var 1) 20)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 34)) (.pow (.var 1) 22)) (.pow (.var 2) 2))) (.mul (.mul (.int (-3)) (.pow (.var 0) 36)) (.pow (.var 1) 22))) (.mul (.mul (.mul (.int (3)) (.pow (.var 0) 36)) (.pow (.var 1) 22)) (.pow (.var 2) 2))) (.mul (.mul (.int (-3)) (.pow (.var 0) 38)) (.pow (.var 1) 22))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 38)) (.pow (.var 1) 24)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-6)) (.pow (.var 0) 40)) (.pow (.var 1) 24)) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 42)) (.pow (.var 1) 26))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 42)) (.pow (.var 1) 26)) (.pow (.var 2) 2))) (.mul (.mul (.int (3)) (.pow (.var 0) 44)) (.pow (.var 1) 26))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 46)) (.pow (.var 1) 28)) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 50)) (.pow (.var 1) 30)))
def factored : Expr 3 := (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.int (-1)) (.pow P0 10)) (.pow P1 16)) (.pow P2 1)) (.pow P3 1)) (.pow P6 3)) (.pow P7 3)) (.pow P11 1)) (.pow P10 2))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 51 4096 [4096] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ThirdColorGuard811.Regular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : (((((((((-1 : K)*(eval ![v,N,X] P0)^10)*(eval ![v,N,X] P1)^16)*(eval ![v,N,X] P2)^1)*(eval ![v,N,X] P3)^1)*(eval ![v,N,X] P6)^3)*(eval ![v,N,X] P7)^3)*(eval ![v,N,X] P11)^1)*(eval ![v,N,X] P10)^2) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr one_ne_zero) (pow_ne_zero 10 (P0_ne v N X h))) (pow_ne_zero 16 (P1_ne v N X h))) (pow_ne_zero 1 (P2_ne v N X h))) (pow_ne_zero 1 (P3_ne v N X h))) (pow_ne_zero 3 (P6_ne v N X h))) (pow_ne_zero 3 (P7_ne v N X h))) (pow_ne_zero 1 (P11_ne v N X h))) (pow_ne_zero 2 (P10_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v)
    (n k : ℕ) (hk : k ≤ n) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (ThirdColorGuard811.regular_at v hv n k hk)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D865
namespace D866
def original : Expr 3 := (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 18)) (.pow (.var 1) 10)) (.pow (.var 2) 2)) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 22)) (.pow (.var 1) 12)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 24)) (.pow (.var 1) 14)) (.pow (.var 2) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 26)) (.pow (.var 1) 14))) (.mul (.mul (.mul (.int (-4)) (.pow (.var 0) 28)) (.pow (.var 1) 16)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 30)) (.pow (.var 1) 18)) (.pow (.var 2) 2))) (.mul (.mul (.int (2)) (.pow (.var 0) 32)) (.pow (.var 1) 18))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 34)) (.pow (.var 1) 20)) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 38)) (.pow (.var 1) 22)))
def factored : Expr 3 := (.mul (.mul (.mul (.mul (.mul (.int (-1)) (.pow P0 10)) (.pow P1 18)) (.pow P6 2)) (.pow P7 2)) (.pow P10 2))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 39 128 [128] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ThirdColorGuard811.Regular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : ((((((-1 : K)*(eval ![v,N,X] P0)^10)*(eval ![v,N,X] P1)^18)*(eval ![v,N,X] P6)^2)*(eval ![v,N,X] P7)^2)*(eval ![v,N,X] P10)^2) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr one_ne_zero) (pow_ne_zero 10 (P0_ne v N X h))) (pow_ne_zero 18 (P1_ne v N X h))) (pow_ne_zero 2 (P6_ne v N X h))) (pow_ne_zero 2 (P7_ne v N X h))) (pow_ne_zero 2 (P10_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v)
    (n k : ℕ) (hk : k ≤ n) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (ThirdColorGuard811.regular_at v hv n k hk)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D866
namespace D867
def original : Expr 3 := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 18)) (.pow (.var 1) 10)) (.pow (.var 2) 2)) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 22)) (.pow (.var 1) 12)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 22)) (.pow (.var 1) 12)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-3)) (.pow (.var 0) 24)) (.pow (.var 1) 14)) (.pow (.var 2) 2))) (.mul (.mul (.int (1)) (.pow (.var 0) 26)) (.pow (.var 1) 14))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 26)) (.pow (.var 1) 14)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (6)) (.pow (.var 0) 28)) (.pow (.var 1) 16)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-3)) (.pow (.var 0) 28)) (.pow (.var 1) 16)) (.pow (.var 2) 2))) (.mul (.mul (.int (1)) (.pow (.var 0) 30)) (.pow (.var 1) 16))) (.mul (.mul (.mul (.int (3)) (.pow (.var 0) 30)) (.pow (.var 1) 18)) (.pow (.var 2) 2))) (.mul (.mul (.int (-3)) (.pow (.var 0) 32)) (.pow (.var 1) 18))) (.mul (.mul (.mul (.int (6)) (.pow (.var 0) 32)) (.pow (.var 1) 18)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-6)) (.pow (.var 0) 34)) (.pow (.var 1) 20)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (3)) (.pow (.var 0) 34)) (.pow (.var 1) 20)) (.pow (.var 2) 2))) (.mul (.mul (.int (-3)) (.pow (.var 0) 36)) (.pow (.var 1) 20))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 36)) (.pow (.var 1) 22)) (.pow (.var 2) 2))) (.mul (.mul (.int (3)) (.pow (.var 0) 38)) (.pow (.var 1) 22))) (.mul (.mul (.mul (.int (-6)) (.pow (.var 0) 38)) (.pow (.var 1) 22)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 40)) (.pow (.var 1) 24)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 40)) (.pow (.var 1) 24)) (.pow (.var 2) 2))) (.mul (.mul (.int (3)) (.pow (.var 0) 42)) (.pow (.var 1) 24))) (.mul (.mul (.int (-1)) (.pow (.var 0) 44)) (.pow (.var 1) 26))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 44)) (.pow (.var 1) 26)) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 48)) (.pow (.var 1) 28)))
def factored : Expr 3 := (.mul (.mul (.mul (.mul (.mul (.mul (.int (-1)) (.pow P0 10)) (.pow P1 18)) (.pow P6 3)) (.pow P7 3)) (.pow P11 1)) (.pow P10 2))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 49 1024 [1024] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ThirdColorGuard811.Regular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : (((((((-1 : K)*(eval ![v,N,X] P0)^10)*(eval ![v,N,X] P1)^18)*(eval ![v,N,X] P6)^3)*(eval ![v,N,X] P7)^3)*(eval ![v,N,X] P11)^1)*(eval ![v,N,X] P10)^2) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr one_ne_zero) (pow_ne_zero 10 (P0_ne v N X h))) (pow_ne_zero 18 (P1_ne v N X h))) (pow_ne_zero 3 (P6_ne v N X h))) (pow_ne_zero 3 (P7_ne v N X h))) (pow_ne_zero 1 (P11_ne v N X h))) (pow_ne_zero 2 (P10_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v)
    (n k : ℕ) (hk : k ≤ n) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (ThirdColorGuard811.regular_at v hv n k hk)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D867
namespace D868
def original : Expr 3 := (.add (.add (.add (.add (.add (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 17)) (.pow (.var 1) 10)) (.pow (.var 2) 2)) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 21)) (.pow (.var 1) 12)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 23)) (.pow (.var 1) 14)) (.pow (.var 2) 2))) (.mul (.mul (.int (1)) (.pow (.var 0) 25)) (.pow (.var 1) 14))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 27)) (.pow (.var 1) 16)) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 31)) (.pow (.var 1) 18)))
def factored : Expr 3 := (.mul (.mul (.mul (.mul (.mul (.int (-1)) (.pow P0 10)) (.pow P1 17)) (.pow P6 1)) (.pow P7 1)) (.pow P10 2))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 32 32 [32] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ThirdColorGuard811.Regular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : ((((((-1 : K)*(eval ![v,N,X] P0)^10)*(eval ![v,N,X] P1)^17)*(eval ![v,N,X] P6)^1)*(eval ![v,N,X] P7)^1)*(eval ![v,N,X] P10)^2) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr one_ne_zero) (pow_ne_zero 10 (P0_ne v N X h))) (pow_ne_zero 17 (P1_ne v N X h))) (pow_ne_zero 1 (P6_ne v N X h))) (pow_ne_zero 1 (P7_ne v N X h))) (pow_ne_zero 2 (P10_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v)
    (n k : ℕ) (hk : k ≤ n) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (ThirdColorGuard811.regular_at v hv n k hk)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D868
namespace D869
def original : Expr 3 := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 17)) (.pow (.var 1) 10)) (.pow (.var 2) 2)) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 21)) (.pow (.var 1) 12)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 23)) (.pow (.var 1) 14)) (.pow (.var 2) 2))) (.mul (.mul (.int (1)) (.pow (.var 0) 25)) (.pow (.var 1) 14))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 25)) (.pow (.var 1) 14)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (4)) (.pow (.var 0) 27)) (.pow (.var 1) 16)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 29)) (.pow (.var 1) 16)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 29)) (.pow (.var 1) 18)) (.pow (.var 2) 2))) (.mul (.mul (.int (-2)) (.pow (.var 0) 31)) (.pow (.var 1) 18))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 31)) (.pow (.var 1) 18)) (.pow (.var 2) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 33)) (.pow (.var 1) 18))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 33)) (.pow (.var 1) 20)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-4)) (.pow (.var 0) 35)) (.pow (.var 1) 20)) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 37)) (.pow (.var 1) 22))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 37)) (.pow (.var 1) 22)) (.pow (.var 2) 2))) (.mul (.mul (.int (2)) (.pow (.var 0) 39)) (.pow (.var 1) 22))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 41)) (.pow (.var 1) 24)) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 45)) (.pow (.var 1) 26)))
def factored : Expr 3 := (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.int (-1)) (.pow P0 10)) (.pow P1 17)) (.pow P2 1)) (.pow P3 1)) (.pow P6 2)) (.pow P7 2)) (.pow P11 1)) (.pow P10 2))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 46 1024 [1024] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ThirdColorGuard811.Regular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : (((((((((-1 : K)*(eval ![v,N,X] P0)^10)*(eval ![v,N,X] P1)^17)*(eval ![v,N,X] P2)^1)*(eval ![v,N,X] P3)^1)*(eval ![v,N,X] P6)^2)*(eval ![v,N,X] P7)^2)*(eval ![v,N,X] P11)^1)*(eval ![v,N,X] P10)^2) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr one_ne_zero) (pow_ne_zero 10 (P0_ne v N X h))) (pow_ne_zero 17 (P1_ne v N X h))) (pow_ne_zero 1 (P2_ne v N X h))) (pow_ne_zero 1 (P3_ne v N X h))) (pow_ne_zero 2 (P6_ne v N X h))) (pow_ne_zero 2 (P7_ne v N X h))) (pow_ne_zero 1 (P11_ne v N X h))) (pow_ne_zero 2 (P10_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v)
    (n k : ℕ) (hk : k ≤ n) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (ThirdColorGuard811.regular_at v hv n k hk)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D869
namespace D870
def original : Expr 3 := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 18)) (.pow (.var 1) 8)) (.pow (.var 2) 3)) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 18)) (.pow (.var 1) 8)) (.pow (.var 2) 4))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 22)) (.pow (.var 1) 10)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 22)) (.pow (.var 1) 10)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-4)) (.pow (.var 0) 22)) (.pow (.var 1) 10)) (.pow (.var 2) 4))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 24)) (.pow (.var 1) 12)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-4)) (.pow (.var 0) 24)) (.pow (.var 1) 12)) (.pow (.var 2) 4))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 26)) (.pow (.var 1) 12)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 26)) (.pow (.var 1) 12)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (7)) (.pow (.var 0) 26)) (.pow (.var 1) 12)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 26)) (.pow (.var 1) 12)) (.pow (.var 2) 4))) (.mul (.mul (.mul (.int (-4)) (.pow (.var 0) 28)) (.pow (.var 1) 14)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (4)) (.pow (.var 0) 28)) (.pow (.var 1) 14)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (8)) (.pow (.var 0) 28)) (.pow (.var 1) 14)) (.pow (.var 2) 4))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 30)) (.pow (.var 1) 14)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 30)) (.pow (.var 1) 14)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-4)) (.pow (.var 0) 30)) (.pow (.var 1) 14)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 30)) (.pow (.var 1) 16)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 30)) (.pow (.var 1) 16)) (.pow (.var 2) 4))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 32)) (.pow (.var 1) 16)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (4)) (.pow (.var 0) 32)) (.pow (.var 1) 16)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-14)) (.pow (.var 0) 32)) (.pow (.var 1) 16)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-4)) (.pow (.var 0) 32)) (.pow (.var 1) 16)) (.pow (.var 2) 4))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 34)) (.pow (.var 1) 16)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 34)) (.pow (.var 1) 16)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 34)) (.pow (.var 1) 18)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 34)) (.pow (.var 1) 18)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-4)) (.pow (.var 0) 34)) (.pow (.var 1) 18)) (.pow (.var 2) 4))) (.mul (.mul (.mul (.int (-4)) (.pow (.var 0) 36)) (.pow (.var 1) 18)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (4)) (.pow (.var 0) 36)) (.pow (.var 1) 18)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (8)) (.pow (.var 0) 36)) (.pow (.var 1) 18)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 38)) (.pow (.var 1) 20)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 38)) (.pow (.var 1) 20)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (7)) (.pow (.var 0) 38)) (.pow (.var 1) 20)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 38)) (.pow (.var 1) 20)) (.pow (.var 2) 4))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 40)) (.pow (.var 1) 20)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-4)) (.pow (.var 0) 40)) (.pow (.var 1) 20)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 42)) (.pow (.var 1) 22)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 42)) (.pow (.var 1) 22)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-4)) (.pow (.var 0) 42)) (.pow (.var 1) 22)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 46)) (.pow (.var 1) 24)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 46)) (.pow (.var 1) 24)) (.pow (.var 2) 2)))
def factored : Expr 3 := (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.int (1)) (.pow P12 1)) (.pow P5 1)) (.pow P0 8)) (.pow P1 18)) (.pow P2 2)) (.pow P3 2)) (.pow P6 2)) (.pow P7 2)) (.pow P10 2))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 47 4096 [4096] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ThirdColorGuard811.Regular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : ((((((((((1 : K)*(eval ![v,N,X] P12)^1)*(eval ![v,N,X] P5)^1)*(eval ![v,N,X] P0)^8)*(eval ![v,N,X] P1)^18)*(eval ![v,N,X] P2)^2)*(eval ![v,N,X] P3)^2)*(eval ![v,N,X] P6)^2)*(eval ![v,N,X] P7)^2)*(eval ![v,N,X] P10)^2) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero one_ne_zero (pow_ne_zero 1 (P12_ne v N X h))) (pow_ne_zero 1 (P5_ne v N X h))) (pow_ne_zero 8 (P0_ne v N X h))) (pow_ne_zero 18 (P1_ne v N X h))) (pow_ne_zero 2 (P2_ne v N X h))) (pow_ne_zero 2 (P3_ne v N X h))) (pow_ne_zero 2 (P6_ne v N X h))) (pow_ne_zero 2 (P7_ne v N X h))) (pow_ne_zero 2 (P10_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v)
    (n k : ℕ) (hk : k ≤ n) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (ThirdColorGuard811.regular_at v hv n k hk)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D870
namespace D871
def original : Expr 3 := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 18)) (.pow (.var 1) 8)) (.pow (.var 2) 3)) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 18)) (.pow (.var 1) 8)) (.pow (.var 2) 4))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 22)) (.pow (.var 1) 10)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 22)) (.pow (.var 1) 10)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (4)) (.pow (.var 0) 22)) (.pow (.var 1) 10)) (.pow (.var 2) 4))) (.mul (.mul (.mul (.int (-3)) (.pow (.var 0) 24)) (.pow (.var 1) 12)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (6)) (.pow (.var 0) 24)) (.pow (.var 1) 12)) (.pow (.var 2) 4))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 26)) (.pow (.var 1) 12)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 26)) (.pow (.var 1) 12)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-7)) (.pow (.var 0) 26)) (.pow (.var 1) 12)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 26)) (.pow (.var 1) 12)) (.pow (.var 2) 4))) (.mul (.mul (.mul (.int (6)) (.pow (.var 0) 28)) (.pow (.var 1) 14)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-6)) (.pow (.var 0) 28)) (.pow (.var 1) 14)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-12)) (.pow (.var 0) 28)) (.pow (.var 1) 14)) (.pow (.var 2) 4))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 30)) (.pow (.var 1) 14)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 30)) (.pow (.var 1) 14)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (4)) (.pow (.var 0) 30)) (.pow (.var 1) 14)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (3)) (.pow (.var 0) 30)) (.pow (.var 1) 16)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-6)) (.pow (.var 0) 30)) (.pow (.var 1) 16)) (.pow (.var 2) 4))) (.mul (.mul (.mul (.int (-3)) (.pow (.var 0) 32)) (.pow (.var 1) 16)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-6)) (.pow (.var 0) 32)) (.pow (.var 1) 16)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (21)) (.pow (.var 0) 32)) (.pow (.var 1) 16)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (6)) (.pow (.var 0) 32)) (.pow (.var 1) 16)) (.pow (.var 2) 4))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 34)) (.pow (.var 1) 16)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 34)) (.pow (.var 1) 16)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-6)) (.pow (.var 0) 34)) (.pow (.var 1) 18)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (6)) (.pow (.var 0) 34)) (.pow (.var 1) 18)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (12)) (.pow (.var 0) 34)) (.pow (.var 1) 18)) (.pow (.var 2) 4))) (.mul (.mul (.mul (.int (6)) (.pow (.var 0) 36)) (.pow (.var 1) 18)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-6)) (.pow (.var 0) 36)) (.pow (.var 1) 18)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-12)) (.pow (.var 0) 36)) (.pow (.var 1) 18)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 36)) (.pow (.var 1) 20)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 36)) (.pow (.var 1) 20)) (.pow (.var 2) 4))) (.mul (.mul (.mul (.int (3)) (.pow (.var 0) 38)) (.pow (.var 1) 20)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (6)) (.pow (.var 0) 38)) (.pow (.var 1) 20)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-21)) (.pow (.var 0) 38)) (.pow (.var 1) 20)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-6)) (.pow (.var 0) 38)) (.pow (.var 1) 20)) (.pow (.var 2) 4))) (.mul (.mul (.mul (.int (-3)) (.pow (.var 0) 40)) (.pow (.var 1) 20)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (6)) (.pow (.var 0) 40)) (.pow (.var 1) 20)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 40)) (.pow (.var 1) 22)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 40)) (.pow (.var 1) 22)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-4)) (.pow (.var 0) 40)) (.pow (.var 1) 22)) (.pow (.var 2) 4))) (.mul (.mul (.mul (.int (-6)) (.pow (.var 0) 42)) (.pow (.var 1) 22)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (6)) (.pow (.var 0) 42)) (.pow (.var 1) 22)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (12)) (.pow (.var 0) 42)) (.pow (.var 1) 22)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 44)) (.pow (.var 1) 24)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 44)) (.pow (.var 1) 24)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (7)) (.pow (.var 0) 44)) (.pow (.var 1) 24)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 44)) (.pow (.var 1) 24)) (.pow (.var 2) 4))) (.mul (.mul (.mul (.int (3)) (.pow (.var 0) 46)) (.pow (.var 1) 24)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-6)) (.pow (.var 0) 46)) (.pow (.var 1) 24)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 48)) (.pow (.var 1) 26)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 48)) (.pow (.var 1) 26)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-4)) (.pow (.var 0) 48)) (.pow (.var 1) 26)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 52)) (.pow (.var 1) 28)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 52)) (.pow (.var 1) 28)) (.pow (.var 2) 2)))
def factored : Expr 3 := (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.int (1)) (.pow P12 1)) (.pow P5 1)) (.pow P0 8)) (.pow P1 18)) (.pow P2 2)) (.pow P3 2)) (.pow P6 3)) (.pow P7 3)) (.pow P10 2))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 53 16384 [16384] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ThirdColorGuard811.Regular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : ((((((((((1 : K)*(eval ![v,N,X] P12)^1)*(eval ![v,N,X] P5)^1)*(eval ![v,N,X] P0)^8)*(eval ![v,N,X] P1)^18)*(eval ![v,N,X] P2)^2)*(eval ![v,N,X] P3)^2)*(eval ![v,N,X] P6)^3)*(eval ![v,N,X] P7)^3)*(eval ![v,N,X] P10)^2) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero one_ne_zero (pow_ne_zero 1 (P12_ne v N X h))) (pow_ne_zero 1 (P5_ne v N X h))) (pow_ne_zero 8 (P0_ne v N X h))) (pow_ne_zero 18 (P1_ne v N X h))) (pow_ne_zero 2 (P2_ne v N X h))) (pow_ne_zero 2 (P3_ne v N X h))) (pow_ne_zero 3 (P6_ne v N X h))) (pow_ne_zero 3 (P7_ne v N X h))) (pow_ne_zero 2 (P10_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v)
    (n k : ℕ) (hk : k ≤ n) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (ThirdColorGuard811.regular_at v hv n k hk)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D871
namespace D872
def original : Expr 3 := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 20)) (.pow (.var 1) 8)) (.pow (.var 2) 3)) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 20)) (.pow (.var 1) 8)) (.pow (.var 2) 4))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 24)) (.pow (.var 1) 10)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-3)) (.pow (.var 0) 24)) (.pow (.var 1) 10)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 24)) (.pow (.var 1) 10)) (.pow (.var 2) 4))) (.mul (.mul (.mul (.int (3)) (.pow (.var 0) 26)) (.pow (.var 1) 12)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-6)) (.pow (.var 0) 26)) (.pow (.var 1) 12)) (.pow (.var 2) 4))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 28)) (.pow (.var 1) 12)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (4)) (.pow (.var 0) 28)) (.pow (.var 1) 12)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-6)) (.pow (.var 0) 30)) (.pow (.var 1) 14)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (9)) (.pow (.var 0) 30)) (.pow (.var 1) 14)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (6)) (.pow (.var 0) 30)) (.pow (.var 1) 14)) (.pow (.var 2) 4))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 32)) (.pow (.var 1) 14)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 32)) (.pow (.var 1) 14)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-3)) (.pow (.var 0) 32)) (.pow (.var 1) 16)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (6)) (.pow (.var 0) 32)) (.pow (.var 1) 16)) (.pow (.var 2) 4))) (.mul (.mul (.mul (.int (3)) (.pow (.var 0) 34)) (.pow (.var 1) 16)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-12)) (.pow (.var 0) 34)) (.pow (.var 1) 16)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (6)) (.pow (.var 0) 36)) (.pow (.var 1) 18)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-9)) (.pow (.var 0) 36)) (.pow (.var 1) 18)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-6)) (.pow (.var 0) 36)) (.pow (.var 1) 18)) (.pow (.var 2) 4))) (.mul (.mul (.mul (.int (-3)) (.pow (.var 0) 38)) (.pow (.var 1) 18)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (6)) (.pow (.var 0) 38)) (.pow (.var 1) 18)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 38)) (.pow (.var 1) 20)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 38)) (.pow (.var 1) 20)) (.pow (.var 2) 4))) (.mul (.mul (.mul (.int (-3)) (.pow (.var 0) 40)) (.pow (.var 1) 20)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (12)) (.pow (.var 0) 40)) (.pow (.var 1) 20)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 42)) (.pow (.var 1) 22)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (3)) (.pow (.var 0) 42)) (.pow (.var 1) 22)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 42)) (.pow (.var 1) 22)) (.pow (.var 2) 4))) (.mul (.mul (.mul (.int (3)) (.pow (.var 0) 44)) (.pow (.var 1) 22)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-6)) (.pow (.var 0) 44)) (.pow (.var 1) 22)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 46)) (.pow (.var 1) 24)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-4)) (.pow (.var 0) 46)) (.pow (.var 1) 24)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 50)) (.pow (.var 1) 26)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 50)) (.pow (.var 1) 26)) (.pow (.var 2) 2)))
def factored : Expr 3 := (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.int (1)) (.pow P12 1)) (.pow P5 1)) (.pow P0 8)) (.pow P1 20)) (.pow P2 1)) (.pow P3 1)) (.pow P6 3)) (.pow P7 3)) (.pow P10 2))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 51 4096 [4096] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ThirdColorGuard811.Regular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : ((((((((((1 : K)*(eval ![v,N,X] P12)^1)*(eval ![v,N,X] P5)^1)*(eval ![v,N,X] P0)^8)*(eval ![v,N,X] P1)^20)*(eval ![v,N,X] P2)^1)*(eval ![v,N,X] P3)^1)*(eval ![v,N,X] P6)^3)*(eval ![v,N,X] P7)^3)*(eval ![v,N,X] P10)^2) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero one_ne_zero (pow_ne_zero 1 (P12_ne v N X h))) (pow_ne_zero 1 (P5_ne v N X h))) (pow_ne_zero 8 (P0_ne v N X h))) (pow_ne_zero 20 (P1_ne v N X h))) (pow_ne_zero 1 (P2_ne v N X h))) (pow_ne_zero 1 (P3_ne v N X h))) (pow_ne_zero 3 (P6_ne v N X h))) (pow_ne_zero 3 (P7_ne v N X h))) (pow_ne_zero 2 (P10_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v)
    (n k : ℕ) (hk : k ≤ n) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (ThirdColorGuard811.regular_at v hv n k hk)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D872
namespace D873
def original : Expr 3 := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 19)) (.pow (.var 1) 8)) (.pow (.var 2) 3)) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 19)) (.pow (.var 1) 8)) (.pow (.var 2) 4))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 23)) (.pow (.var 1) 10)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 23)) (.pow (.var 1) 10)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-4)) (.pow (.var 0) 23)) (.pow (.var 1) 10)) (.pow (.var 2) 4))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 25)) (.pow (.var 1) 12)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-4)) (.pow (.var 0) 25)) (.pow (.var 1) 12)) (.pow (.var 2) 4))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 27)) (.pow (.var 1) 12)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 27)) (.pow (.var 1) 12)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (7)) (.pow (.var 0) 27)) (.pow (.var 1) 12)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 27)) (.pow (.var 1) 12)) (.pow (.var 2) 4))) (.mul (.mul (.mul (.int (-4)) (.pow (.var 0) 29)) (.pow (.var 1) 14)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (4)) (.pow (.var 0) 29)) (.pow (.var 1) 14)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (8)) (.pow (.var 0) 29)) (.pow (.var 1) 14)) (.pow (.var 2) 4))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 31)) (.pow (.var 1) 14)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 31)) (.pow (.var 1) 14)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-4)) (.pow (.var 0) 31)) (.pow (.var 1) 14)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 31)) (.pow (.var 1) 16)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 31)) (.pow (.var 1) 16)) (.pow (.var 2) 4))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 33)) (.pow (.var 1) 16)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (4)) (.pow (.var 0) 33)) (.pow (.var 1) 16)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-14)) (.pow (.var 0) 33)) (.pow (.var 1) 16)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-4)) (.pow (.var 0) 33)) (.pow (.var 1) 16)) (.pow (.var 2) 4))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 35)) (.pow (.var 1) 16)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 35)) (.pow (.var 1) 16)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 35)) (.pow (.var 1) 18)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 35)) (.pow (.var 1) 18)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-4)) (.pow (.var 0) 35)) (.pow (.var 1) 18)) (.pow (.var 2) 4))) (.mul (.mul (.mul (.int (-4)) (.pow (.var 0) 37)) (.pow (.var 1) 18)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (4)) (.pow (.var 0) 37)) (.pow (.var 1) 18)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (8)) (.pow (.var 0) 37)) (.pow (.var 1) 18)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 39)) (.pow (.var 1) 20)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 39)) (.pow (.var 1) 20)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (7)) (.pow (.var 0) 39)) (.pow (.var 1) 20)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 39)) (.pow (.var 1) 20)) (.pow (.var 2) 4))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 41)) (.pow (.var 1) 20)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-4)) (.pow (.var 0) 41)) (.pow (.var 1) 20)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 43)) (.pow (.var 1) 22)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 43)) (.pow (.var 1) 22)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-4)) (.pow (.var 0) 43)) (.pow (.var 1) 22)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 47)) (.pow (.var 1) 24)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 47)) (.pow (.var 1) 24)) (.pow (.var 2) 2)))
def factored : Expr 3 := (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.int (1)) (.pow P12 1)) (.pow P5 1)) (.pow P0 8)) (.pow P1 19)) (.pow P2 2)) (.pow P3 2)) (.pow P6 2)) (.pow P7 2)) (.pow P10 2))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 48 4096 [4096] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ThirdColorGuard811.Regular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : ((((((((((1 : K)*(eval ![v,N,X] P12)^1)*(eval ![v,N,X] P5)^1)*(eval ![v,N,X] P0)^8)*(eval ![v,N,X] P1)^19)*(eval ![v,N,X] P2)^2)*(eval ![v,N,X] P3)^2)*(eval ![v,N,X] P6)^2)*(eval ![v,N,X] P7)^2)*(eval ![v,N,X] P10)^2) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero one_ne_zero (pow_ne_zero 1 (P12_ne v N X h))) (pow_ne_zero 1 (P5_ne v N X h))) (pow_ne_zero 8 (P0_ne v N X h))) (pow_ne_zero 19 (P1_ne v N X h))) (pow_ne_zero 2 (P2_ne v N X h))) (pow_ne_zero 2 (P3_ne v N X h))) (pow_ne_zero 2 (P6_ne v N X h))) (pow_ne_zero 2 (P7_ne v N X h))) (pow_ne_zero 2 (P10_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v)
    (n k : ℕ) (hk : k ≤ n) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (ThirdColorGuard811.regular_at v hv n k hk)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D873
namespace D874
def original : Expr 3 := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 20)) (.pow (.var 1) 8)) (.pow (.var 2) 3)) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 20)) (.pow (.var 1) 8)) (.pow (.var 2) 4))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 24)) (.pow (.var 1) 10)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 24)) (.pow (.var 1) 10)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (4)) (.pow (.var 0) 24)) (.pow (.var 1) 10)) (.pow (.var 2) 4))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 26)) (.pow (.var 1) 12)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (4)) (.pow (.var 0) 26)) (.pow (.var 1) 12)) (.pow (.var 2) 4))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 28)) (.pow (.var 1) 12)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 28)) (.pow (.var 1) 12)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-7)) (.pow (.var 0) 28)) (.pow (.var 1) 12)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 28)) (.pow (.var 1) 12)) (.pow (.var 2) 4))) (.mul (.mul (.mul (.int (4)) (.pow (.var 0) 30)) (.pow (.var 1) 14)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-4)) (.pow (.var 0) 30)) (.pow (.var 1) 14)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-8)) (.pow (.var 0) 30)) (.pow (.var 1) 14)) (.pow (.var 2) 4))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 32)) (.pow (.var 1) 14)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 32)) (.pow (.var 1) 14)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (4)) (.pow (.var 0) 32)) (.pow (.var 1) 14)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 32)) (.pow (.var 1) 16)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 32)) (.pow (.var 1) 16)) (.pow (.var 2) 4))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 34)) (.pow (.var 1) 16)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-4)) (.pow (.var 0) 34)) (.pow (.var 1) 16)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (14)) (.pow (.var 0) 34)) (.pow (.var 1) 16)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (4)) (.pow (.var 0) 34)) (.pow (.var 1) 16)) (.pow (.var 2) 4))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 36)) (.pow (.var 1) 16)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 36)) (.pow (.var 1) 16)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 36)) (.pow (.var 1) 18)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 36)) (.pow (.var 1) 18)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (4)) (.pow (.var 0) 36)) (.pow (.var 1) 18)) (.pow (.var 2) 4))) (.mul (.mul (.mul (.int (4)) (.pow (.var 0) 38)) (.pow (.var 1) 18)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-4)) (.pow (.var 0) 38)) (.pow (.var 1) 18)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-8)) (.pow (.var 0) 38)) (.pow (.var 1) 18)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 40)) (.pow (.var 1) 20)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 40)) (.pow (.var 1) 20)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-7)) (.pow (.var 0) 40)) (.pow (.var 1) 20)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 40)) (.pow (.var 1) 20)) (.pow (.var 2) 4))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 42)) (.pow (.var 1) 20)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (4)) (.pow (.var 0) 42)) (.pow (.var 1) 20)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 44)) (.pow (.var 1) 22)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 44)) (.pow (.var 1) 22)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (4)) (.pow (.var 0) 44)) (.pow (.var 1) 22)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 48)) (.pow (.var 1) 24)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 48)) (.pow (.var 1) 24)) (.pow (.var 2) 2)))
def factored : Expr 3 := (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.int (-1)) (.pow P12 1)) (.pow P5 1)) (.pow P0 8)) (.pow P1 20)) (.pow P2 2)) (.pow P3 2)) (.pow P6 2)) (.pow P7 2)) (.pow P10 2))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 49 4096 [4096] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ThirdColorGuard811.Regular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : ((((((((((-1 : K)*(eval ![v,N,X] P12)^1)*(eval ![v,N,X] P5)^1)*(eval ![v,N,X] P0)^8)*(eval ![v,N,X] P1)^20)*(eval ![v,N,X] P2)^2)*(eval ![v,N,X] P3)^2)*(eval ![v,N,X] P6)^2)*(eval ![v,N,X] P7)^2)*(eval ![v,N,X] P10)^2) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr one_ne_zero) (pow_ne_zero 1 (P12_ne v N X h))) (pow_ne_zero 1 (P5_ne v N X h))) (pow_ne_zero 8 (P0_ne v N X h))) (pow_ne_zero 20 (P1_ne v N X h))) (pow_ne_zero 2 (P2_ne v N X h))) (pow_ne_zero 2 (P3_ne v N X h))) (pow_ne_zero 2 (P6_ne v N X h))) (pow_ne_zero 2 (P7_ne v N X h))) (pow_ne_zero 2 (P10_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v)
    (n k : ℕ) (hk : k ≤ n) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (ThirdColorGuard811.regular_at v hv n k hk)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D874
namespace D875
def original : Expr 3 := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 16)) (.pow (.var 1) 8)) (.pow (.var 2) 2)) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 20)) (.pow (.var 1) 10)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 20)) (.pow (.var 1) 10)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (3)) (.pow (.var 0) 22)) (.pow (.var 1) 12)) (.pow (.var 2) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 24)) (.pow (.var 1) 12))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 24)) (.pow (.var 1) 12)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-6)) (.pow (.var 0) 26)) (.pow (.var 1) 14)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (3)) (.pow (.var 0) 26)) (.pow (.var 1) 14)) (.pow (.var 2) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 28)) (.pow (.var 1) 14))) (.mul (.mul (.mul (.int (-3)) (.pow (.var 0) 28)) (.pow (.var 1) 16)) (.pow (.var 2) 2))) (.mul (.mul (.int (3)) (.pow (.var 0) 30)) (.pow (.var 1) 16))) (.mul (.mul (.mul (.int (-6)) (.pow (.var 0) 30)) (.pow (.var 1) 16)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (6)) (.pow (.var 0) 32)) (.pow (.var 1) 18)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-3)) (.pow (.var 0) 32)) (.pow (.var 1) 18)) (.pow (.var 2) 2))) (.mul (.mul (.int (3)) (.pow (.var 0) 34)) (.pow (.var 1) 18))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 34)) (.pow (.var 1) 20)) (.pow (.var 2) 2))) (.mul (.mul (.int (-3)) (.pow (.var 0) 36)) (.pow (.var 1) 20))) (.mul (.mul (.mul (.int (6)) (.pow (.var 0) 36)) (.pow (.var 1) 20)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 38)) (.pow (.var 1) 22)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 38)) (.pow (.var 1) 22)) (.pow (.var 2) 2))) (.mul (.mul (.int (-3)) (.pow (.var 0) 40)) (.pow (.var 1) 22))) (.mul (.mul (.int (1)) (.pow (.var 0) 42)) (.pow (.var 1) 24))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 42)) (.pow (.var 1) 24)) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 46)) (.pow (.var 1) 26)))
def factored : Expr 3 := (.mul (.mul (.mul (.mul (.mul (.mul (.int (1)) (.pow P0 8)) (.pow P1 16)) (.pow P6 3)) (.pow P7 3)) (.pow P11 1)) (.pow P10 2))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 47 1024 [1024] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ThirdColorGuard811.Regular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : (((((((1 : K)*(eval ![v,N,X] P0)^8)*(eval ![v,N,X] P1)^16)*(eval ![v,N,X] P6)^3)*(eval ![v,N,X] P7)^3)*(eval ![v,N,X] P11)^1)*(eval ![v,N,X] P10)^2) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero one_ne_zero (pow_ne_zero 8 (P0_ne v N X h))) (pow_ne_zero 16 (P1_ne v N X h))) (pow_ne_zero 3 (P6_ne v N X h))) (pow_ne_zero 3 (P7_ne v N X h))) (pow_ne_zero 1 (P11_ne v N X h))) (pow_ne_zero 2 (P10_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v)
    (n k : ℕ) (hk : k ≤ n) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (ThirdColorGuard811.regular_at v hv n k hk)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D875
namespace D876
def original : Expr 3 := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 20)) (.pow (.var 1) 8)) (.pow (.var 2) 3)) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 20)) (.pow (.var 1) 8)) (.pow (.var 2) 4))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 24)) (.pow (.var 1) 10)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 24)) (.pow (.var 1) 10)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-4)) (.pow (.var 0) 24)) (.pow (.var 1) 10)) (.pow (.var 2) 4))) (.mul (.mul (.mul (.int (3)) (.pow (.var 0) 26)) (.pow (.var 1) 12)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-6)) (.pow (.var 0) 26)) (.pow (.var 1) 12)) (.pow (.var 2) 4))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 28)) (.pow (.var 1) 12)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 28)) (.pow (.var 1) 12)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (7)) (.pow (.var 0) 28)) (.pow (.var 1) 12)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 28)) (.pow (.var 1) 12)) (.pow (.var 2) 4))) (.mul (.mul (.mul (.int (-6)) (.pow (.var 0) 30)) (.pow (.var 1) 14)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (6)) (.pow (.var 0) 30)) (.pow (.var 1) 14)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (12)) (.pow (.var 0) 30)) (.pow (.var 1) 14)) (.pow (.var 2) 4))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 32)) (.pow (.var 1) 14)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 32)) (.pow (.var 1) 14)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-4)) (.pow (.var 0) 32)) (.pow (.var 1) 14)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-3)) (.pow (.var 0) 32)) (.pow (.var 1) 16)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (6)) (.pow (.var 0) 32)) (.pow (.var 1) 16)) (.pow (.var 2) 4))) (.mul (.mul (.mul (.int (3)) (.pow (.var 0) 34)) (.pow (.var 1) 16)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (6)) (.pow (.var 0) 34)) (.pow (.var 1) 16)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-21)) (.pow (.var 0) 34)) (.pow (.var 1) 16)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-6)) (.pow (.var 0) 34)) (.pow (.var 1) 16)) (.pow (.var 2) 4))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 36)) (.pow (.var 1) 16)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 36)) (.pow (.var 1) 16)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (6)) (.pow (.var 0) 36)) (.pow (.var 1) 18)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-6)) (.pow (.var 0) 36)) (.pow (.var 1) 18)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-12)) (.pow (.var 0) 36)) (.pow (.var 1) 18)) (.pow (.var 2) 4))) (.mul (.mul (.mul (.int (-6)) (.pow (.var 0) 38)) (.pow (.var 1) 18)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (6)) (.pow (.var 0) 38)) (.pow (.var 1) 18)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (12)) (.pow (.var 0) 38)) (.pow (.var 1) 18)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 38)) (.pow (.var 1) 20)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 38)) (.pow (.var 1) 20)) (.pow (.var 2) 4))) (.mul (.mul (.mul (.int (-3)) (.pow (.var 0) 40)) (.pow (.var 1) 20)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-6)) (.pow (.var 0) 40)) (.pow (.var 1) 20)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (21)) (.pow (.var 0) 40)) (.pow (.var 1) 20)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (6)) (.pow (.var 0) 40)) (.pow (.var 1) 20)) (.pow (.var 2) 4))) (.mul (.mul (.mul (.int (3)) (.pow (.var 0) 42)) (.pow (.var 1) 20)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-6)) (.pow (.var 0) 42)) (.pow (.var 1) 20)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 42)) (.pow (.var 1) 22)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 42)) (.pow (.var 1) 22)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (4)) (.pow (.var 0) 42)) (.pow (.var 1) 22)) (.pow (.var 2) 4))) (.mul (.mul (.mul (.int (6)) (.pow (.var 0) 44)) (.pow (.var 1) 22)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-6)) (.pow (.var 0) 44)) (.pow (.var 1) 22)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-12)) (.pow (.var 0) 44)) (.pow (.var 1) 22)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 46)) (.pow (.var 1) 24)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 46)) (.pow (.var 1) 24)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-7)) (.pow (.var 0) 46)) (.pow (.var 1) 24)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 46)) (.pow (.var 1) 24)) (.pow (.var 2) 4))) (.mul (.mul (.mul (.int (-3)) (.pow (.var 0) 48)) (.pow (.var 1) 24)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (6)) (.pow (.var 0) 48)) (.pow (.var 1) 24)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 50)) (.pow (.var 1) 26)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 50)) (.pow (.var 1) 26)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (4)) (.pow (.var 0) 50)) (.pow (.var 1) 26)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 54)) (.pow (.var 1) 28)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 54)) (.pow (.var 1) 28)) (.pow (.var 2) 2)))
def factored : Expr 3 := (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.int (-1)) (.pow P12 1)) (.pow P5 1)) (.pow P0 8)) (.pow P1 20)) (.pow P2 2)) (.pow P3 2)) (.pow P6 3)) (.pow P7 3)) (.pow P10 2))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 55 16384 [16384] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ThirdColorGuard811.Regular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : ((((((((((-1 : K)*(eval ![v,N,X] P12)^1)*(eval ![v,N,X] P5)^1)*(eval ![v,N,X] P0)^8)*(eval ![v,N,X] P1)^20)*(eval ![v,N,X] P2)^2)*(eval ![v,N,X] P3)^2)*(eval ![v,N,X] P6)^3)*(eval ![v,N,X] P7)^3)*(eval ![v,N,X] P10)^2) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr one_ne_zero) (pow_ne_zero 1 (P12_ne v N X h))) (pow_ne_zero 1 (P5_ne v N X h))) (pow_ne_zero 8 (P0_ne v N X h))) (pow_ne_zero 20 (P1_ne v N X h))) (pow_ne_zero 2 (P2_ne v N X h))) (pow_ne_zero 2 (P3_ne v N X h))) (pow_ne_zero 3 (P6_ne v N X h))) (pow_ne_zero 3 (P7_ne v N X h))) (pow_ne_zero 2 (P10_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v)
    (n k : ℕ) (hk : k ≤ n) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (ThirdColorGuard811.regular_at v hv n k hk)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D876
namespace D877
def original : Expr 3 := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 16)) (.pow (.var 1) 8)) (.pow (.var 2) 2)) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 20)) (.pow (.var 1) 10)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 20)) (.pow (.var 1) 10)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-4)) (.pow (.var 0) 22)) (.pow (.var 1) 12)) (.pow (.var 2) 2))) (.mul (.mul (.int (1)) (.pow (.var 0) 24)) (.pow (.var 1) 12))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 24)) (.pow (.var 1) 12)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (8)) (.pow (.var 0) 26)) (.pow (.var 1) 14)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-4)) (.pow (.var 0) 26)) (.pow (.var 1) 14)) (.pow (.var 2) 2))) (.mul (.mul (.int (1)) (.pow (.var 0) 28)) (.pow (.var 1) 14))) (.mul (.mul (.mul (.int (6)) (.pow (.var 0) 28)) (.pow (.var 1) 16)) (.pow (.var 2) 2))) (.mul (.mul (.int (-4)) (.pow (.var 0) 30)) (.pow (.var 1) 16))) (.mul (.mul (.mul (.int (8)) (.pow (.var 0) 30)) (.pow (.var 1) 16)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-12)) (.pow (.var 0) 32)) (.pow (.var 1) 18)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (6)) (.pow (.var 0) 32)) (.pow (.var 1) 18)) (.pow (.var 2) 2))) (.mul (.mul (.int (-4)) (.pow (.var 0) 34)) (.pow (.var 1) 18))) (.mul (.mul (.mul (.int (-4)) (.pow (.var 0) 34)) (.pow (.var 1) 20)) (.pow (.var 2) 2))) (.mul (.mul (.int (6)) (.pow (.var 0) 36)) (.pow (.var 1) 20))) (.mul (.mul (.mul (.int (-12)) (.pow (.var 0) 36)) (.pow (.var 1) 20)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (8)) (.pow (.var 0) 38)) (.pow (.var 1) 22)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-4)) (.pow (.var 0) 38)) (.pow (.var 1) 22)) (.pow (.var 2) 2))) (.mul (.mul (.int (6)) (.pow (.var 0) 40)) (.pow (.var 1) 22))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 40)) (.pow (.var 1) 24)) (.pow (.var 2) 2))) (.mul (.mul (.int (-4)) (.pow (.var 0) 42)) (.pow (.var 1) 24))) (.mul (.mul (.mul (.int (8)) (.pow (.var 0) 42)) (.pow (.var 1) 24)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 44)) (.pow (.var 1) 26)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 44)) (.pow (.var 1) 26)) (.pow (.var 2) 2))) (.mul (.mul (.int (-4)) (.pow (.var 0) 46)) (.pow (.var 1) 26))) (.mul (.mul (.int (1)) (.pow (.var 0) 48)) (.pow (.var 1) 28))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 48)) (.pow (.var 1) 28)) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 52)) (.pow (.var 1) 30)))
def factored : Expr 3 := (.mul (.mul (.mul (.mul (.mul (.mul (.int (1)) (.pow P0 8)) (.pow P1 16)) (.pow P6 4)) (.pow P7 4)) (.pow P11 1)) (.pow P10 2))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 53 4096 [4096] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ThirdColorGuard811.Regular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : (((((((1 : K)*(eval ![v,N,X] P0)^8)*(eval ![v,N,X] P1)^16)*(eval ![v,N,X] P6)^4)*(eval ![v,N,X] P7)^4)*(eval ![v,N,X] P11)^1)*(eval ![v,N,X] P10)^2) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero one_ne_zero (pow_ne_zero 8 (P0_ne v N X h))) (pow_ne_zero 16 (P1_ne v N X h))) (pow_ne_zero 4 (P6_ne v N X h))) (pow_ne_zero 4 (P7_ne v N X h))) (pow_ne_zero 1 (P11_ne v N X h))) (pow_ne_zero 2 (P10_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v)
    (n k : ℕ) (hk : k ≤ n) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (ThirdColorGuard811.regular_at v hv n k hk)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D877
namespace D878
def original : Expr 3 := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 22)) (.pow (.var 1) 8)) (.pow (.var 2) 3)) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 22)) (.pow (.var 1) 8)) (.pow (.var 2) 4))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 26)) (.pow (.var 1) 10)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (3)) (.pow (.var 0) 26)) (.pow (.var 1) 10)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 26)) (.pow (.var 1) 10)) (.pow (.var 2) 4))) (.mul (.mul (.mul (.int (-3)) (.pow (.var 0) 28)) (.pow (.var 1) 12)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (6)) (.pow (.var 0) 28)) (.pow (.var 1) 12)) (.pow (.var 2) 4))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 30)) (.pow (.var 1) 12)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-4)) (.pow (.var 0) 30)) (.pow (.var 1) 12)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (6)) (.pow (.var 0) 32)) (.pow (.var 1) 14)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-9)) (.pow (.var 0) 32)) (.pow (.var 1) 14)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-6)) (.pow (.var 0) 32)) (.pow (.var 1) 14)) (.pow (.var 2) 4))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 34)) (.pow (.var 1) 14)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 34)) (.pow (.var 1) 14)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (3)) (.pow (.var 0) 34)) (.pow (.var 1) 16)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-6)) (.pow (.var 0) 34)) (.pow (.var 1) 16)) (.pow (.var 2) 4))) (.mul (.mul (.mul (.int (-3)) (.pow (.var 0) 36)) (.pow (.var 1) 16)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (12)) (.pow (.var 0) 36)) (.pow (.var 1) 16)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-6)) (.pow (.var 0) 38)) (.pow (.var 1) 18)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (9)) (.pow (.var 0) 38)) (.pow (.var 1) 18)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (6)) (.pow (.var 0) 38)) (.pow (.var 1) 18)) (.pow (.var 2) 4))) (.mul (.mul (.mul (.int (3)) (.pow (.var 0) 40)) (.pow (.var 1) 18)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-6)) (.pow (.var 0) 40)) (.pow (.var 1) 18)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 40)) (.pow (.var 1) 20)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 40)) (.pow (.var 1) 20)) (.pow (.var 2) 4))) (.mul (.mul (.mul (.int (3)) (.pow (.var 0) 42)) (.pow (.var 1) 20)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-12)) (.pow (.var 0) 42)) (.pow (.var 1) 20)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 44)) (.pow (.var 1) 22)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-3)) (.pow (.var 0) 44)) (.pow (.var 1) 22)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 44)) (.pow (.var 1) 22)) (.pow (.var 2) 4))) (.mul (.mul (.mul (.int (-3)) (.pow (.var 0) 46)) (.pow (.var 1) 22)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (6)) (.pow (.var 0) 46)) (.pow (.var 1) 22)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 48)) (.pow (.var 1) 24)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (4)) (.pow (.var 0) 48)) (.pow (.var 1) 24)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 52)) (.pow (.var 1) 26)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 52)) (.pow (.var 1) 26)) (.pow (.var 2) 2)))
def factored : Expr 3 := (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.int (-1)) (.pow P12 1)) (.pow P5 1)) (.pow P0 8)) (.pow P1 22)) (.pow P2 1)) (.pow P3 1)) (.pow P6 3)) (.pow P7 3)) (.pow P10 2))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 53 4096 [4096] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ThirdColorGuard811.Regular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : ((((((((((-1 : K)*(eval ![v,N,X] P12)^1)*(eval ![v,N,X] P5)^1)*(eval ![v,N,X] P0)^8)*(eval ![v,N,X] P1)^22)*(eval ![v,N,X] P2)^1)*(eval ![v,N,X] P3)^1)*(eval ![v,N,X] P6)^3)*(eval ![v,N,X] P7)^3)*(eval ![v,N,X] P10)^2) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr one_ne_zero) (pow_ne_zero 1 (P12_ne v N X h))) (pow_ne_zero 1 (P5_ne v N X h))) (pow_ne_zero 8 (P0_ne v N X h))) (pow_ne_zero 22 (P1_ne v N X h))) (pow_ne_zero 1 (P2_ne v N X h))) (pow_ne_zero 1 (P3_ne v N X h))) (pow_ne_zero 3 (P6_ne v N X h))) (pow_ne_zero 3 (P7_ne v N X h))) (pow_ne_zero 2 (P10_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v)
    (n k : ℕ) (hk : k ≤ n) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (ThirdColorGuard811.regular_at v hv n k hk)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D878
namespace D879
def original : Expr 3 := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 18)) (.pow (.var 1) 8)) (.pow (.var 2) 2)) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 22)) (.pow (.var 1) 10)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 22)) (.pow (.var 1) 10)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-4)) (.pow (.var 0) 24)) (.pow (.var 1) 12)) (.pow (.var 2) 2))) (.mul (.mul (.int (1)) (.pow (.var 0) 26)) (.pow (.var 1) 12))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 26)) (.pow (.var 1) 12)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (8)) (.pow (.var 0) 28)) (.pow (.var 1) 14)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-4)) (.pow (.var 0) 28)) (.pow (.var 1) 14)) (.pow (.var 2) 2))) (.mul (.mul (.int (1)) (.pow (.var 0) 30)) (.pow (.var 1) 14))) (.mul (.mul (.mul (.int (6)) (.pow (.var 0) 30)) (.pow (.var 1) 16)) (.pow (.var 2) 2))) (.mul (.mul (.int (-4)) (.pow (.var 0) 32)) (.pow (.var 1) 16))) (.mul (.mul (.mul (.int (8)) (.pow (.var 0) 32)) (.pow (.var 1) 16)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-12)) (.pow (.var 0) 34)) (.pow (.var 1) 18)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (6)) (.pow (.var 0) 34)) (.pow (.var 1) 18)) (.pow (.var 2) 2))) (.mul (.mul (.int (-4)) (.pow (.var 0) 36)) (.pow (.var 1) 18))) (.mul (.mul (.mul (.int (-4)) (.pow (.var 0) 36)) (.pow (.var 1) 20)) (.pow (.var 2) 2))) (.mul (.mul (.int (6)) (.pow (.var 0) 38)) (.pow (.var 1) 20))) (.mul (.mul (.mul (.int (-12)) (.pow (.var 0) 38)) (.pow (.var 1) 20)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (8)) (.pow (.var 0) 40)) (.pow (.var 1) 22)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-4)) (.pow (.var 0) 40)) (.pow (.var 1) 22)) (.pow (.var 2) 2))) (.mul (.mul (.int (6)) (.pow (.var 0) 42)) (.pow (.var 1) 22))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 42)) (.pow (.var 1) 24)) (.pow (.var 2) 2))) (.mul (.mul (.int (-4)) (.pow (.var 0) 44)) (.pow (.var 1) 24))) (.mul (.mul (.mul (.int (8)) (.pow (.var 0) 44)) (.pow (.var 1) 24)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 46)) (.pow (.var 1) 26)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 46)) (.pow (.var 1) 26)) (.pow (.var 2) 2))) (.mul (.mul (.int (-4)) (.pow (.var 0) 48)) (.pow (.var 1) 26))) (.mul (.mul (.int (1)) (.pow (.var 0) 50)) (.pow (.var 1) 28))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 50)) (.pow (.var 1) 28)) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 54)) (.pow (.var 1) 30)))
def factored : Expr 3 := (.mul (.mul (.mul (.mul (.mul (.mul (.int (1)) (.pow P0 8)) (.pow P1 18)) (.pow P6 4)) (.pow P7 4)) (.pow P11 1)) (.pow P10 2))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 55 4096 [4096] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ThirdColorGuard811.Regular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : (((((((1 : K)*(eval ![v,N,X] P0)^8)*(eval ![v,N,X] P1)^18)*(eval ![v,N,X] P6)^4)*(eval ![v,N,X] P7)^4)*(eval ![v,N,X] P11)^1)*(eval ![v,N,X] P10)^2) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero one_ne_zero (pow_ne_zero 8 (P0_ne v N X h))) (pow_ne_zero 18 (P1_ne v N X h))) (pow_ne_zero 4 (P6_ne v N X h))) (pow_ne_zero 4 (P7_ne v N X h))) (pow_ne_zero 1 (P11_ne v N X h))) (pow_ne_zero 2 (P10_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v)
    (n k : ℕ) (hk : k ≤ n) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (ThirdColorGuard811.regular_at v hv n k hk)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D879
def coordinateDenominators : List ((ℕ × ℕ) × ℕ) := [((19,39),864),((19,41),865),((19,47),866),((19,49),867),((19,51),868),((19,53),869),((19,63),870),((19,79),871),((19,83),872),((19,85),873),((19,95),874),((19,97),875),((19,115),876),((19,117),877),((19,123),878),((19,125),879),((27,41),865),((27,47),866),((27,49),867),((39,39),864),((39,41),865),((39,47),866),((39,49),867),((39,79),871),((39,83),872),((39,115),876),((39,117),877),((39,123),878),((39,125),879),((51,85),870),((51,127),874)]
theorem coordinate_checks : coordinateDenominators.all (fun x =>
    decide (x.1.1<174 ∧ x.1.2<174 ∧ 864≤x.2 ∧ x.2<880))=true := by decide
#print axioms coordinate_checks
end
end JonesRec.Holonomic.ThirdColorDenominators811.B54
