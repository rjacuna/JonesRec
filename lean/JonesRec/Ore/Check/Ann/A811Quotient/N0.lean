import JonesRec.Recon.ClearedRationalIdentity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-! Exported scalar quotient algebra, n coordinate 0.
Portable input SHA256: 0cefae6952f8b8f58282ec6328c2c51210ce37abbdbded8335c4697ed24d4532
Formal variable order: v, N, X1, X2, X3.
No sequence annihilation or boundary assertion follows from this module. -/
namespace JonesRec.Ore.Check.A811Quotient.N0
open Recon.PolynomialCircuit Recon.ClearedRationalIdentity
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000000

def p0 : Expr 5 := (.add (.add (.add (.add (.mul (.mul (.pow (.var 0) 22) (.pow (.var 1) 14)) (.mul (.var 2) (.mul (.var 3) (.var 4)))) (.mul (.mul (.int (-1)) (.mul (.pow (.var 0) 18) (.pow (.var 1) 12))) (.mul (.var 2) (.mul (.var 3) (.var 4))))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 18)) (.mul (.pow (.var 1) 12) (.mul (.var 2) (.var 3)))) (.mul (.mul (.int (-1)) (.pow (.var 0) 18)) (.mul (.pow (.var 1) 12) (.mul (.var 2) (.var 4)))))) (.add (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 18)) (.mul (.pow (.var 1) 12) (.mul (.var 3) (.var 4)))) (.mul (.mul (.pow (.var 0) 14) (.pow (.var 1) 10)) (.mul (.var 2) (.var 3)))) (.add (.mul (.mul (.pow (.var 0) 14) (.pow (.var 1) 10)) (.mul (.var 2) (.var 4))) (.mul (.mul (.pow (.var 0) 14) (.pow (.var 1) 10)) (.mul (.var 3) (.var 4)))))) (.add (.add (.add (.mul (.pow (.var 0) 14) (.mul (.pow (.var 1) 10) (.var 2))) (.mul (.pow (.var 0) 14) (.mul (.pow (.var 1) 10) (.var 3)))) (.add (.mul (.pow (.var 0) 14) (.mul (.pow (.var 1) 10) (.var 4))) (.mul (.mul (.int (-1)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 8) (.var 2))))) (.add (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 8) (.var 3))) (.mul (.mul (.int (-1)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 8) (.var 4)))) (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 10) (.pow (.var 1) 8))) (.mul (.pow (.var 0) 6) (.pow (.var 1) 6))))))
def p1 : Expr 5 := (.add (.add (.add (.add (.mul (.pow (.var 0) 8) (.pow (.var 1) 8)) (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 6) (.var 2)))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 6) (.var 3))) (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 6) (.var 4))))) (.add (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 6))) (.mul (.mul (.pow (.var 0) 4) (.pow (.var 1) 4)) (.mul (.var 2) (.var 3)))) (.add (.mul (.mul (.pow (.var 0) 4) (.pow (.var 1) 4)) (.mul (.var 2) (.var 4))) (.mul (.mul (.pow (.var 0) 4) (.pow (.var 1) 4)) (.mul (.var 3) (.var 4)))))) (.add (.add (.add (.mul (.pow (.var 0) 4) (.mul (.pow (.var 1) 4) (.var 2))) (.mul (.pow (.var 0) 4) (.mul (.pow (.var 1) 4) (.var 3)))) (.add (.mul (.pow (.var 0) 4) (.mul (.pow (.var 1) 4) (.var 4))) (.mul (.mul (.int (-1)) (.mul (.pow (.var 0) 2) (.pow (.var 1) 2))) (.mul (.var 2) (.mul (.var 3) (.var 4)))))) (.add (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.mul (.var 2) (.var 3)))) (.mul (.mul (.int (-1)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.mul (.var 2) (.var 4))))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.mul (.var 3) (.var 4)))) (.mul (.var 2) (.mul (.var 3) (.var 4)))))))
def p2 : Expr 5 := (.int 0)
def p3 : Expr 5 := (.add (.add (.add (.mul (.pow (.var 0) 6) (.pow (.var 1) 6)) (.mul (.mul (.int (-1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 4) (.var 3)))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 4) (.var 4))) (.mul (.int (-1)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 4))))) (.add (.add (.mul (.mul (.pow (.var 0) 2) (.pow (.var 1) 2)) (.mul (.var 3) (.var 4))) (.mul (.pow (.var 0) 2) (.mul (.pow (.var 1) 2) (.var 3)))) (.add (.mul (.pow (.var 0) 2) (.mul (.pow (.var 1) 2) (.var 4))) (.mul (.int (-1)) (.mul (.var 3) (.var 4))))))
def p4 : Expr 5 := (.add (.add (.add (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 12) (.pow (.var 1) 10))) (.mul (.pow (.var 0) 10) (.mul (.pow (.var 1) 8) (.var 3)))) (.add (.mul (.pow (.var 0) 10) (.mul (.pow (.var 1) 8) (.var 4))) (.mul (.pow (.var 0) 10) (.pow (.var 1) 8)))) (.add (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 6) (.mul (.var 3) (.var 4)))) (.mul (.mul (.int (-1)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 6) (.var 3)))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 6) (.var 4))) (.mul (.pow (.var 0) 6) (.pow (.var 1) 6))))) (.add (.add (.add (.mul (.mul (.pow (.var 0) 6) (.pow (.var 1) 4)) (.mul (.var 3) (.var 4))) (.mul (.mul (.int (-1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 4) (.var 3)))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 4) (.var 4))) (.mul (.int (-1)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 4))))) (.add (.add (.mul (.mul (.pow (.var 0) 2) (.pow (.var 1) 2)) (.mul (.var 3) (.var 4))) (.mul (.pow (.var 0) 2) (.mul (.pow (.var 1) 2) (.var 3)))) (.add (.mul (.pow (.var 0) 2) (.mul (.pow (.var 1) 2) (.var 4))) (.mul (.int (-1)) (.mul (.var 3) (.var 4)))))))
def p5 : Expr 5 := (.add (.add (.add (.add (.mul (.mul (.pow (.var 0) 18) (.pow (.var 1) 12)) (.mul (.var 2) (.mul (.var 3) (.var 4)))) (.mul (.mul (.int (-1)) (.mul (.pow (.var 0) 14) (.pow (.var 1) 10))) (.mul (.var 2) (.mul (.var 3) (.var 4))))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 10) (.mul (.var 2) (.var 3)))) (.mul (.mul (.int (-1)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 10) (.mul (.var 2) (.var 4)))))) (.add (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 10) (.mul (.var 3) (.var 4)))) (.mul (.mul (.pow (.var 0) 10) (.pow (.var 1) 8)) (.mul (.var 2) (.var 3)))) (.add (.mul (.mul (.pow (.var 0) 10) (.pow (.var 1) 8)) (.mul (.var 2) (.var 4))) (.mul (.mul (.pow (.var 0) 10) (.pow (.var 1) 8)) (.mul (.var 3) (.var 4)))))) (.add (.add (.add (.mul (.pow (.var 0) 10) (.mul (.pow (.var 1) 8) (.var 2))) (.mul (.pow (.var 0) 10) (.mul (.pow (.var 1) 8) (.var 3)))) (.add (.mul (.pow (.var 0) 10) (.mul (.pow (.var 1) 8) (.var 4))) (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 6) (.var 2))))) (.add (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 6) (.var 3))) (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 6) (.var 4)))) (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 6))) (.mul (.pow (.var 0) 2) (.pow (.var 1) 4))))))
def p6 : Expr 5 := (.int 1)
def p7 : Expr 5 := (.add (.add (.add (.mul (.mul (.pow (.var 0) 18) (.pow (.var 1) 12)) (.mul (.var 3) (.var 4))) (.mul (.mul (.int (-1)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 10) (.mul (.var 3) (.var 4))))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 10) (.var 3))) (.mul (.mul (.int (-1)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 10) (.var 4))))) (.add (.add (.mul (.pow (.var 0) 10) (.mul (.pow (.var 1) 8) (.var 3))) (.mul (.pow (.var 0) 10) (.mul (.pow (.var 1) 8) (.var 4)))) (.add (.mul (.pow (.var 0) 10) (.pow (.var 1) 8)) (.mul (.int (-1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 6))))))
def p8 : Expr 5 := (.add (.add (.add (.add (.mul (.pow (.var 0) 12) (.pow (.var 1) 10)) (.mul (.mul (.int (-1)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 8) (.var 2)))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 8) (.var 3))) (.mul (.mul (.int (-1)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 8) (.var 4))))) (.add (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 10) (.pow (.var 1) 8))) (.mul (.mul (.pow (.var 0) 8) (.pow (.var 1) 6)) (.mul (.var 2) (.var 3)))) (.add (.mul (.mul (.pow (.var 0) 8) (.pow (.var 1) 6)) (.mul (.var 2) (.var 4))) (.mul (.mul (.pow (.var 0) 8) (.pow (.var 1) 6)) (.mul (.var 3) (.var 4)))))) (.add (.add (.add (.mul (.pow (.var 0) 8) (.mul (.pow (.var 1) 6) (.var 2))) (.mul (.pow (.var 0) 8) (.mul (.pow (.var 1) 6) (.var 3)))) (.add (.mul (.pow (.var 0) 8) (.mul (.pow (.var 1) 6) (.var 4))) (.mul (.mul (.int (-1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 4))) (.mul (.var 2) (.mul (.var 3) (.var 4)))))) (.add (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.mul (.var 2) (.var 3)))) (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.mul (.var 2) (.var 4))))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.mul (.var 3) (.var 4)))) (.mul (.mul (.pow (.var 0) 4) (.pow (.var 1) 2)) (.mul (.var 2) (.mul (.var 3) (.var 4))))))))
def p9 : Expr 5 := (.add (.add (.add (.add (.mul (.pow (.var 0) 10) (.mul (.pow (.var 1) 8) (.var 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 6) (.mul (.var 2) (.var 3))))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 6) (.mul (.var 2) (.var 4)))) (.mul (.mul (.int (-1)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 6) (.var 2))))) (.add (.add (.mul (.mul (.pow (.var 0) 6) (.pow (.var 1) 4)) (.mul (.var 2) (.mul (.var 3) (.var 4)))) (.mul (.int (-1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 6)))) (.add (.mul (.mul (.pow (.var 0) 6) (.pow (.var 1) 4)) (.mul (.var 2) (.var 3))) (.mul (.mul (.pow (.var 0) 6) (.pow (.var 1) 4)) (.mul (.var 2) (.var 4)))))) (.add (.add (.add (.mul (.pow (.var 0) 4) (.mul (.pow (.var 1) 4) (.var 3))) (.mul (.pow (.var 0) 4) (.mul (.pow (.var 1) 4) (.var 4)))) (.add (.mul (.mul (.int (-1)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 2))) (.mul (.var 2) (.mul (.var 3) (.var 4)))) (.mul (.pow (.var 0) 4) (.pow (.var 1) 4)))) (.add (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.mul (.var 3) (.var 4)))) (.mul (.mul (.int (-1)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.var 3)))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.var 4))) (.mul (.var 3) (.var 4))))))

def numerators : Fin 5 → Expr 5 := ![p1, p2, p2, p3, p4]
def denominators : Fin 5 → Expr 5 := ![p5, p6, p6, p7, p0]
def cleared : Fin 5 → Expr 5 := ![p8, p2, p2, p9, p4]
def common : Expr 5 := p0
def zeroCircuit : Expr 5 := (.add p8 (.add p2 (.add p2 (.add p9 (.add p4 (.int 0))))))

theorem cleared_check : check zeroCircuit 13 64 [64] 0 = true := by
  decide

theorem cross_zero {K : Type*} [CommRing K] (xs : Fin 5 → K) :
    ∀ i, eval xs (crossTerm (numerators i) (denominators i) common (cleared i)) = 0 := by
  intro i
  fin_cases i
  · dsimp [crossTerm, numerators, denominators, cleared, common, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, eval]
    ring
  · dsimp [crossTerm, numerators, denominators, cleared, common, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, eval]
    ring
  · dsimp [crossTerm, numerators, denominators, cleared, common, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, eval]
    ring
  · dsimp [crossTerm, numerators, denominators, cleared, common, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, eval]
    ring
  · dsimp [crossTerm, numerators, denominators, cleared, common, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, eval]
    ring

theorem cleared_sum_zero {K : Type*} [CommRing K] (xs : Fin 5 → K) :
    ∑ i, eval xs (cleared i) = 0 := by
  have h := check_sound zeroCircuit 13 64 [64] 0 cleared_check xs
  simpa [zeroCircuit, cleared, Fin.sum_univ_succ, eval] using h

theorem algebra {K : Type*} [Field K] (xs : Fin 5 → K)
    (hden : ∀ i, eval xs (denominators i) ≠ 0)
    (hcommon : eval xs common ≠ 0) :
    ∑ i, eval xs (numerators i) / eval xs (denominators i) = 0 :=
  sum_eq_zero_of_cross xs numerators denominators cleared common hden hcommon
    (cross_zero xs) (cleared_sum_zero xs)

#print axioms algebra
end JonesRec.Ore.Check.A811Quotient.N0
