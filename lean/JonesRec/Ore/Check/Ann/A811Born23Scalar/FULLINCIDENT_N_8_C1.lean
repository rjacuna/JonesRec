import JonesRec.Recon.PolynomialCircuitSubstitution
import JonesRec.Recon.ClearedRationalIdentity
import Mathlib.Tactic.FinCases

/-! Original scalar law 85, with the source identity X2=1.
Immutable portable source SHA256: 3bc68c589ce36c9d1e9e26a17894436ef7a84833a0ceba903b4a82ea6a5c4d22
Original variable order: v, N, X1, X2; X3 is absent.
All nineteen original fractions and preproduct guards are retained.
This module proves scalar algebra, not sequence annihilation. -/
namespace JonesRec.Ore.Check.A811Born23Scalar.FULLINCIDENT_N_8_C1
open Recon.PolynomialCircuit Recon.ClearedRationalIdentity
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000000

def p0 : Expr 4 := (.int 1)
def p1 : Expr 4 := (.int 0)
def p2_chunk0 : Expr 4 := (.add (.add (.mul (.pow (.var 0) 12) (.mul (.pow (.var 1) 8) (.pow (.var 2) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 3)))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 8) (.var 2))) (.mul (.pow (.var 0) 10) (.mul (.pow (.var 1) 6) (.pow (.var 2) 2)))))
def p2_chunk1 : Expr 4 := (.add (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 6) (.var 2))) (.mul (.pow (.var 0) 8) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2)))) (.add (.mul (.pow (.var 0) 6) (.pow (.var 1) 6)) (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2)))))
def p2_chunk2 : Expr 4 := (.add (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.var 2))) (.mul (.pow (.var 0) 6) (.mul (.pow (.var 1) 2) (.pow (.var 2) 3)))) (.add (.mul (.pow (.var 0) 4) (.mul (.pow (.var 1) 4) (.var 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2)))))
def p2 : Expr 4 := (.add (.add p2_chunk0 p2_chunk1) (.add p2_chunk2 (.add (.add (.mul (.pow (.var 0) 2) (.mul (.pow (.var 1) 2) (.var 2))) (.mul (.int (-1)) (.mul (.pow (.var 0) 2) (.pow (.var 2) 2)))) (.add (.mul (.int (-1)) (.pow (.var 1) 2)) (.var 2)))))
def p3 : Expr 4 := (.add (.add (.mul (.pow (.var 0) 2) (.mul (.pow (.var 1) 2) (.var 2))) (.mul (.int (-1)) (.mul (.pow (.var 0) 2) (.pow (.var 2) 2)))) (.add (.mul (.int (-1)) (.pow (.var 1) 2)) (.var 2)))
def p4_chunk0 : Expr 4 := (.add (.add (.mul (.pow (.var 0) 26) (.pow (.var 1) 16)) (.add (.mul (.int (-2)) (.mul (.pow (.var 0) 24) (.pow (.var 1) 16))) (.mul (.mul (.int (-2)) (.pow (.var 0) 24)) (.mul (.pow (.var 1) 14) (.var 2))))) (.add (.mul (.pow (.var 0) 22) (.pow (.var 1) 16)) (.add (.mul (.mul (.int (4)) (.pow (.var 0) 22)) (.mul (.pow (.var 1) 14) (.var 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 22)) (.mul (.pow (.var 1) 14) (.var 3))))))
def p4_chunk1 : Expr 4 := (.add (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 20)) (.mul (.pow (.var 1) 12) (.pow (.var 2) 2))) (.mul (.mul (.int (2)) (.pow (.var 0) 20)) (.mul (.pow (.var 1) 12) (.mul (.var 2) (.var 3))))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 18)) (.mul (.pow (.var 1) 14) (.var 3))) (.mul (.int (-2)) (.mul (.pow (.var 0) 20) (.pow (.var 1) 12)))))
def p4_chunk2 : Expr 4 := (.add (.mul (.pow (.var 0) 18) (.mul (.pow (.var 1) 12) (.pow (.var 2) 2))) (.add (.mul (.mul (.int (-4)) (.pow (.var 0) 18)) (.mul (.pow (.var 1) 12) (.mul (.var 2) (.var 3)))) (.mul (.mul (.int (-1)) (.pow (.var 0) 18)) (.mul (.pow (.var 1) 10) (.mul (.pow (.var 2) 2) (.var 3))))))
def p4_chunk3 : Expr 4 := (.add (.add (.mul (.int (4)) (.mul (.pow (.var 0) 18) (.pow (.var 1) 12))) (.mul (.mul (.int (2)) (.pow (.var 0) 16)) (.mul (.pow (.var 1) 12) (.mul (.var 2) (.var 3))))) (.add (.mul (.mul (.int (4)) (.pow (.var 0) 18)) (.mul (.pow (.var 1) 10) (.var 2))) (.mul (.mul (.int (2)) (.pow (.var 0) 16)) (.mul (.pow (.var 1) 10) (.mul (.pow (.var 2) 2) (.var 3))))))
def p4_chunk4 : Expr 4 := (.add (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 10) (.mul (.pow (.var 2) 2) (.var 3)))) (.mul (.mul (.int (-2)) (.pow (.var 0) 16)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 2)))) (.add (.mul (.mul (.int (4)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 10) (.var 2))) (.mul (.mul (.int (-4)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 10) (.var 3)))))
def p4_chunk5 : Expr 4 := (.add (.add p4_chunk2 p4_chunk3) (.add (.add (.mul (.int (-2)) (.mul (.pow (.var 0) 16) (.pow (.var 1) 12))) (.add (.mul (.mul (.int (-8)) (.pow (.var 0) 16)) (.mul (.pow (.var 1) 10) (.var 2))) (.mul (.mul (.int (2)) (.pow (.var 0) 16)) (.mul (.pow (.var 1) 10) (.var 3))))) p4_chunk4))
def p4_chunk6 : Expr 4 := (.add (.add p4_chunk0 (.add (.add (.mul (.pow (.var 0) 22) (.mul (.pow (.var 1) 12) (.pow (.var 2) 2))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 20)) (.mul (.pow (.var 1) 14) (.var 2))) (.mul (.mul (.int (2)) (.pow (.var 0) 20)) (.mul (.pow (.var 1) 14) (.var 3))))) p4_chunk1)) p4_chunk5)
def p4_chunk7 : Expr 4 := (.add (.add (.mul (.mul (.int (4)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 2))) (.add (.mul (.mul (.int (-4)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 8) (.mul (.var 2) (.var 3)))) (.mul (.mul (.int (2)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 10) (.var 3))))) (.add (.mul (.pow (.var 0) 14) (.pow (.var 1) 8)) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 2))) (.mul (.mul (.int (8)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 8) (.mul (.var 2) (.var 3)))))))
def p4_chunk8 : Expr 4 := (.add (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 6) (.var 2))) (.mul (.mul (.int (-4)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 6) (.mul (.pow (.var 2) 2) (.var 3))))) (.add (.mul (.pow (.var 0) 10) (.pow (.var 1) 8)) (.mul (.mul (.int (4)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 6) (.var 2)))))
def p4_chunk9 : Expr 4 := (.add (.add (.mul (.mul (.int (2)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 6) (.mul (.pow (.var 2) 2) (.var 3)))) (.add (.mul (.int (-2)) (.mul (.pow (.var 0) 12) (.pow (.var 1) 8))) (.mul (.mul (.int (-4)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 8) (.mul (.var 2) (.var 3)))))) p4_chunk8)
def p4_chunk10 : Expr 4 := (.add (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 6) (.var 2))) (.mul (.mul (.int (2)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 6) (.var 3)))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))) (.mul (.mul (.int (2)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 4) (.mul (.var 2) (.var 3))))))
def p4_chunk11 : Expr 4 := (.add (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 6) (.var 3))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 6) (.mul (.pow (.var 2) 2) (.var 3)))) (.mul (.pow (.var 0) 10) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))))) p4_chunk10)
def p4_chunk12 : Expr 4 := (.add (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 2) (.mul (.pow (.var 2) 2) (.var 3)))) (.mul (.mul (.int (2)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 4) (.mul (.var 2) (.var 3))))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.mul (.pow (.var 2) 2) (.var 3)))) (.mul (.mul (.int (-1)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.mul (.pow (.var 2) 2) (.var 3))))))
def p4_chunk13 : Expr 4 := (.add p4_chunk11 (.add (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 6) (.var 3))) (.add (.mul (.pow (.var 0) 6) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))) (.mul (.mul (.int (-4)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.mul (.var 2) (.var 3)))))) p4_chunk12))
def p4 : Expr 4 := (.add p4_chunk6 (.add (.add p4_chunk7 p4_chunk9) p4_chunk13))
def p5 : Expr 4 := (.add (.mul (.pow (.var 0) 4) (.mul (.pow (.var 1) 2) (.var 2))) (.int (-1)))
def p6_chunk0 : Expr 4 := (.add (.add (.mul (.mul (.int (2)) (.pow (.var 0) 22)) (.mul (.pow (.var 1) 12) (.var 3))) (.mul (.mul (.int (-1)) (.pow (.var 0) 20)) (.mul (.pow (.var 1) 12) (.var 3)))) (.add (.mul (.int (-2)) (.mul (.pow (.var 0) 22) (.pow (.var 1) 10))) (.add (.mul (.int (4)) (.mul (.pow (.var 0) 20) (.pow (.var 1) 10))) (.mul (.int (-2)) (.mul (.pow (.var 0) 18) (.pow (.var 1) 10))))))
def p6_chunk1 : Expr 4 := (.add (.add (.mul (.mul (.int (2)) (.pow (.var 0) 18)) (.mul (.pow (.var 1) 8) (.var 3))) (.mul (.mul (.int (-4)) (.pow (.var 0) 16)) (.mul (.pow (.var 1) 8) (.var 3)))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 8) (.var 3))) (.mul (.pow (.var 0) 16) (.pow (.var 1) 6))))
def p6_chunk2 : Expr 4 := (.add (.add (.mul (.int (-2)) (.mul (.pow (.var 0) 14) (.pow (.var 1) 6))) (.mul (.pow (.var 0) 12) (.pow (.var 1) 6))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 4) (.var 3))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 4) (.var 3))) (.mul (.mul (.int (-1)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 4) (.var 3))))))
def p6_chunk3 : Expr 4 := (.add (.add (.add (.add (.mul (.pow (.var 0) 28) (.pow (.var 1) 14)) (.mul (.int (-2)) (.mul (.pow (.var 0) 26) (.pow (.var 1) 14)))) (.add (.mul (.pow (.var 0) 24) (.pow (.var 1) 14)) (.mul (.mul (.int (-1)) (.pow (.var 0) 24)) (.mul (.pow (.var 1) 12) (.var 3))))) p6_chunk0) (.add p6_chunk1 p6_chunk2))
def p6 : Expr 4 := p6_chunk3
def p7_chunk0 : Expr 4 := (.add (.add (.mul (.mul (.int (2)) (.pow (.var 0) 24)) (.mul (.pow (.var 1) 12) (.var 3))) (.mul (.mul (.int (-1)) (.pow (.var 0) 22)) (.mul (.pow (.var 1) 12) (.var 3)))) (.add (.mul (.int (-2)) (.mul (.pow (.var 0) 24) (.pow (.var 1) 10))) (.add (.mul (.int (4)) (.mul (.pow (.var 0) 22) (.pow (.var 1) 10))) (.mul (.int (-2)) (.mul (.pow (.var 0) 20) (.pow (.var 1) 10))))))
def p7_chunk1 : Expr 4 := (.add (.add (.mul (.mul (.int (2)) (.pow (.var 0) 20)) (.mul (.pow (.var 1) 8) (.var 3))) (.mul (.mul (.int (-4)) (.pow (.var 0) 18)) (.mul (.pow (.var 1) 8) (.var 3)))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 16)) (.mul (.pow (.var 1) 8) (.var 3))) (.mul (.pow (.var 0) 18) (.pow (.var 1) 6))))
def p7_chunk2 : Expr 4 := (.add (.add (.mul (.int (-2)) (.mul (.pow (.var 0) 16) (.pow (.var 1) 6))) (.mul (.pow (.var 0) 14) (.pow (.var 1) 6))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 4) (.var 3))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 4) (.var 3))) (.mul (.mul (.int (-1)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 4) (.var 3))))))
def p7_chunk3 : Expr 4 := (.add (.add (.add (.add (.mul (.pow (.var 0) 30) (.pow (.var 1) 14)) (.mul (.int (-2)) (.mul (.pow (.var 0) 28) (.pow (.var 1) 14)))) (.add (.mul (.pow (.var 0) 26) (.pow (.var 1) 14)) (.mul (.mul (.int (-1)) (.pow (.var 0) 26)) (.mul (.pow (.var 1) 12) (.var 3))))) p7_chunk0) (.add p7_chunk1 p7_chunk2))
def p7 : Expr 4 := p7_chunk3
def p8_chunk0 : Expr 4 := (.add (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 26)) (.mul (.pow (.var 1) 12) (.var 3))) (.mul (.pow (.var 0) 24) (.mul (.pow (.var 1) 12) (.var 3)))) (.add (.mul (.int (2)) (.mul (.pow (.var 0) 26) (.pow (.var 1) 10))) (.add (.mul (.int (-4)) (.mul (.pow (.var 0) 24) (.pow (.var 1) 10))) (.mul (.int (2)) (.mul (.pow (.var 0) 22) (.pow (.var 1) 10))))))
def p8_chunk1 : Expr 4 := (.add (.add (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 32) (.pow (.var 1) 14))) (.mul (.int (2)) (.mul (.pow (.var 0) 30) (.pow (.var 1) 14)))) (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 28) (.pow (.var 1) 14))) (.mul (.pow (.var 0) 28) (.mul (.pow (.var 1) 12) (.var 3))))) p8_chunk0)
def p8_chunk2 : Expr 4 := (.add (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 22)) (.mul (.pow (.var 1) 8) (.var 3))) (.mul (.mul (.int (4)) (.pow (.var 0) 20)) (.mul (.pow (.var 1) 8) (.var 3)))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 18)) (.mul (.pow (.var 1) 8) (.var 3))) (.mul (.int (-1)) (.mul (.pow (.var 0) 20) (.pow (.var 1) 6)))))
def p8_chunk3 : Expr 4 := (.add (.add (.mul (.int (2)) (.mul (.pow (.var 0) 18) (.pow (.var 1) 6))) (.mul (.int (-1)) (.mul (.pow (.var 0) 16) (.pow (.var 1) 6)))) (.add (.mul (.pow (.var 0) 16) (.mul (.pow (.var 1) 4) (.var 3))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 4) (.var 3))) (.mul (.pow (.var 0) 12) (.mul (.pow (.var 1) 4) (.var 3))))))
def p8 : Expr 4 := (.add p8_chunk1 (.add p8_chunk2 p8_chunk3))

def originalNumeratorCircuits : Fin 19 → Expr 4 := ![p1, p1, p1, p1, p1, p1, p1, p1, p1, p1, p1, p1, p1, p1, p1, p1, p1, p1, p1]
def originalDenominatorCircuits : Fin 19 → Expr 4 := ![p0, p0, p0, p0, p0, p0, p0, p0, p0, p0, p0, p0, p0, p0, p0, p0, p0, p0, p0]
def originalClearedCircuits : Fin 19 → Expr 4 := ![p1, p1, p1, p1, p1, p1, p1, p1, p1, p1, p1, p1, p1, p1, p1, p1, p1, p1, p1]
def originalSourceFactorGuards : Fin 10 → Expr 4 := ![p0, p2, p3, p4, p0, p0, p5, p6, p7, p8]
def originalCommon : Expr 4 := p0
def sigma : Fin 4 → Expr 3 := ![.var 0, .var 1, .var 2, .int 1]
def atOne {K : Type*} [CommRing K] (xs : Fin 3 → K) : Fin 4 → K :=
  ![xs 0, xs 1, xs 2, 1]
def numerators : Fin 19 → Expr 3 := fun i => substitute sigma (originalNumeratorCircuits i)
def denominators : Fin 19 → Expr 3 := fun i => substitute sigma (originalDenominatorCircuits i)
def cleared : Fin 19 → Expr 3 := fun i => substitute sigma (originalClearedCircuits i)
def common : Expr 3 := substitute sigma originalCommon
def zeroCircuit : Expr 3 := (.add (substitute sigma p1) (.add (substitute sigma p1) (.add (substitute sigma p1) (.add (substitute sigma p1) (.add (substitute sigma p1) (.add (substitute sigma p1) (.add (substitute sigma p1) (.add (substitute sigma p1) (.add (substitute sigma p1) (.add (substitute sigma p1) (.add (substitute sigma p1) (.add (substitute sigma p1) (.add (substitute sigma p1) (.add (substitute sigma p1) (.add (substitute sigma p1) (.add (substitute sigma p1) (.add (substitute sigma p1) (.add (substitute sigma p1) (.add (substitute sigma p1) (.int 0))))))))))))))))))))

theorem substitution_binding {K : Type*} [CommRing K] (xs : Fin 3 → K) (e : Expr 4) :
    eval xs (substitute sigma e) = eval (atOne xs) e := by
  rw [eval_substitute]
  congr 1
  funext i
  fin_cases i <;> simp [sigma, atOne, eval]

theorem cross_zero {K : Type*} [CommRing K] (xs : Fin 3 → K) :
    ∀ i, eval xs (crossTerm (numerators i) (denominators i) common (cleared i)) = 0 := by
  intro i
  fin_cases i
  · exact check_sound _ 1 2 [2] 0 (by decide) xs
  · exact check_sound _ 1 2 [2] 0 (by decide) xs
  · exact check_sound _ 1 2 [2] 0 (by decide) xs
  · exact check_sound _ 1 2 [2] 0 (by decide) xs
  · exact check_sound _ 1 2 [2] 0 (by decide) xs
  · exact check_sound _ 1 2 [2] 0 (by decide) xs
  · exact check_sound _ 1 2 [2] 0 (by decide) xs
  · exact check_sound _ 1 2 [2] 0 (by decide) xs
  · exact check_sound _ 1 2 [2] 0 (by decide) xs
  · exact check_sound _ 1 2 [2] 0 (by decide) xs
  · exact check_sound _ 1 2 [2] 0 (by decide) xs
  · exact check_sound _ 1 2 [2] 0 (by decide) xs
  · exact check_sound _ 1 2 [2] 0 (by decide) xs
  · exact check_sound _ 1 2 [2] 0 (by decide) xs
  · exact check_sound _ 1 2 [2] 0 (by decide) xs
  · exact check_sound _ 1 2 [2] 0 (by decide) xs
  · exact check_sound _ 1 2 [2] 0 (by decide) xs
  · exact check_sound _ 1 2 [2] 0 (by decide) xs
  · exact check_sound _ 1 2 [2] 0 (by decide) xs

theorem cleared_sum_zero {K : Type*} [CommRing K] (xs : Fin 3 → K) :
    ∑ i, eval xs (cleared i) = 0 := by
  have h := check_sound zeroCircuit 1 2 [2] 0 (by decide) xs
  simpa [zeroCircuit, cleared, originalClearedCircuits,
    Fin.sum_univ_succ, eval] using h

theorem original_rational_algebra_at_one {K : Type*} [Field K] (xs : Fin 3 → K)
    (hden : ∀ i, eval (atOne xs) (originalDenominatorCircuits i) ≠ 0)
    (hcommon : eval (atOne xs) originalCommon ≠ 0) :
    ∑ i, eval (atOne xs) (originalNumeratorCircuits i) /
      eval (atOne xs) (originalDenominatorCircuits i) = 0 := by
  have hd (i : Fin 19) : eval xs (denominators i) ≠ 0 := by
    simpa only [denominators, substitution_binding] using hden i
  have hc : eval xs common ≠ 0 := by
    simpa only [common, substitution_binding] using hcommon
  have h := sum_eq_zero_of_cross xs numerators denominators cleared common hd hc
    (cross_zero xs) (cleared_sum_zero xs)
  simpa only [numerators, denominators, substitution_binding] using h

#print axioms substitution_binding
#print axioms cross_zero
#print axioms cleared_sum_zero
#print axioms original_rational_algebra_at_one
end JonesRec.Ore.Check.A811Born23Scalar.FULLINCIDENT_N_8_C1
