import JonesRec.Recon.ClearedRationalIdentity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-! Exported scalar quotient algebra, C2TROW13 coordinate 3.
Portable input SHA256: b8b438dd90239233818354734e1a52da04dc7cf3bd0807f1bbdca22183814e31
Formal variable order: v, X3, N, X2.
No sequence annihilation or boundary assertion follows from this module. -/
namespace JonesRec.Ore.Check.Ann.A811Component2Corrected.C2TROW133
open Recon.PolynomialCircuit Recon.ClearedRationalIdentity
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000000

def p0 : Expr 4 := (.add (.add (.add (.add (.mul (.mul (.pow (.var 0) 8) (.pow (.var 1) 2)) (.mul (.pow (.var 2) 2) (.pow (.var 3) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 3) (.pow (.var 3) 2)))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 6)) (.mul (.var 1) (.mul (.pow (.var 2) 2) (.pow (.var 3) 2)))) (.mul (.mul (.int (-2)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 2) (.mul (.pow (.var 2) 2) (.var 3)))))) (.add (.add (.mul (.mul (.int (2)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 2) (.pow (.var 3) 2))) (.mul (.mul (.int (2)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 3) (.var 3)))) (.add (.mul (.pow (.var 0) 4) (.mul (.pow (.var 2) 2) (.pow (.var 3) 2))) (.add (.mul (.mul (.int (4)) (.pow (.var 0) 4)) (.mul (.var 1) (.mul (.pow (.var 2) 2) (.var 3)))) (.mul (.pow (.var 0) 4) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2))))))) (.add (.add (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 4)) (.mul (.var 1) (.pow (.var 3) 2))) (.mul (.mul (.int (-4)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.var 3)))) (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 3))) (.mul (.mul (.int (-2)) (.pow (.var 0) 2)) (.mul (.pow (.var 2) 2) (.var 3))))) (.add (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 2)) (.mul (.var 1) (.pow (.var 2) 2))) (.mul (.mul (.int (2)) (.pow (.var 0) 2)) (.mul (.var 1) (.var 3)))) (.add (.mul (.int (2)) (.mul (.pow (.var 0) 2) (.pow (.var 1) 2))) (.add (.pow (.var 2) 2) (.mul (.int (-1)) (.var 1)))))))
def p1 : Expr 4 := (.int 0)
def p2 : Expr 4 := (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 6) (.pow (.var 2) 2))) (.mul (.pow (.var 0) 4) (.var 1)))
def p3 : Expr 4 := (.add (.mul (.pow (.var 0) 6) (.pow (.var 2) 2)) (.mul (.int (-1)) (.mul (.pow (.var 0) 4) (.var 1))))
def p4 : Expr 4 := (.int 1)
def p5 : Expr 4 := (.add (.add (.add (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 2) (.mul (.pow (.var 2) 2) (.pow (.var 3) 2)))) (.mul (.pow (.var 0) 8) (.mul (.pow (.var 1) 3) (.pow (.var 3) 2)))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 6)) (.mul (.var 1) (.mul (.pow (.var 2) 2) (.pow (.var 3) 2)))) (.mul (.mul (.int (2)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 2) (.mul (.pow (.var 2) 2) (.var 3)))))) (.add (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 2) (.pow (.var 3) 2))) (.mul (.mul (.int (-2)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 3) (.var 3)))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 4)) (.mul (.pow (.var 2) 2) (.pow (.var 3) 2))) (.add (.mul (.mul (.int (-4)) (.pow (.var 0) 4)) (.mul (.var 1) (.mul (.pow (.var 2) 2) (.var 3)))) (.mul (.mul (.int (-1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2))))))) (.add (.add (.add (.mul (.pow (.var 0) 4) (.mul (.var 1) (.pow (.var 3) 2))) (.mul (.mul (.int (4)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.var 3)))) (.add (.mul (.pow (.var 0) 4) (.pow (.var 1) 3)) (.mul (.mul (.int (2)) (.pow (.var 0) 2)) (.mul (.pow (.var 2) 2) (.var 3))))) (.add (.add (.mul (.mul (.int (2)) (.pow (.var 0) 2)) (.mul (.var 1) (.pow (.var 2) 2))) (.mul (.mul (.int (-2)) (.pow (.var 0) 2)) (.mul (.var 1) (.var 3)))) (.add (.mul (.int (-2)) (.mul (.pow (.var 0) 2) (.pow (.var 1) 2))) (.add (.mul (.int (-1)) (.pow (.var 2) 2)) (.var 1))))))

def numerators : Fin 25 → Expr 4 := ![p1, p1, p1, p2, p1, p1, p1, p1, p1, p1, p1, p1, p1, p1, p1, p1, p1, p1, p1, p1, p1, p1, p3, p1, p1]
def denominators : Fin 25 → Expr 4 := ![p4, p4, p4, p5, p4, p4, p4, p4, p4, p4, p4, p4, p4, p4, p4, p4, p4, p4, p4, p4, p4, p4, p5, p4, p4]
def cleared : Fin 25 → Expr 4 := ![p1, p1, p1, p3, p1, p1, p1, p1, p1, p1, p1, p1, p1, p1, p1, p1, p1, p1, p1, p1, p1, p1, p2, p1, p1]
def common : Expr 4 := p0
def zeroCircuit : Expr 4 := (.add p1 (.add p1 (.add p1 (.add p3 (.add p1 (.add p1 (.add p1 (.add p1 (.add p1 (.add p1 (.add p1 (.add p1 (.add p1 (.add p1 (.add p1 (.add p1 (.add p1 (.add p1 (.add p1 (.add p1 (.add p1 (.add p1 (.add p2 (.add p1 (.add p1 (.int 0))))))))))))))))))))))))))

theorem cleared_check : check zeroCircuit 7 8 [8] 0 = true := by
  decide

theorem cross_zero {K : Type*} [CommRing K] (xs : Fin 4 → K) :
    ∀ i, eval xs (crossTerm (numerators i) (denominators i) common (cleared i)) = 0 := by
  intro i
  fin_cases i
  · dsimp [crossTerm, numerators, denominators, cleared, common, p0, p1, p2, p3, p4, p5, eval]
    ring
  · dsimp [crossTerm, numerators, denominators, cleared, common, p0, p1, p2, p3, p4, p5, eval]
    ring
  · dsimp [crossTerm, numerators, denominators, cleared, common, p0, p1, p2, p3, p4, p5, eval]
    ring
  · dsimp [crossTerm, numerators, denominators, cleared, common, p0, p1, p2, p3, p4, p5, eval]
    ring
  · dsimp [crossTerm, numerators, denominators, cleared, common, p0, p1, p2, p3, p4, p5, eval]
    ring
  · dsimp [crossTerm, numerators, denominators, cleared, common, p0, p1, p2, p3, p4, p5, eval]
    ring
  · dsimp [crossTerm, numerators, denominators, cleared, common, p0, p1, p2, p3, p4, p5, eval]
    ring
  · dsimp [crossTerm, numerators, denominators, cleared, common, p0, p1, p2, p3, p4, p5, eval]
    ring
  · dsimp [crossTerm, numerators, denominators, cleared, common, p0, p1, p2, p3, p4, p5, eval]
    ring
  · dsimp [crossTerm, numerators, denominators, cleared, common, p0, p1, p2, p3, p4, p5, eval]
    ring
  · dsimp [crossTerm, numerators, denominators, cleared, common, p0, p1, p2, p3, p4, p5, eval]
    ring
  · dsimp [crossTerm, numerators, denominators, cleared, common, p0, p1, p2, p3, p4, p5, eval]
    ring
  · dsimp [crossTerm, numerators, denominators, cleared, common, p0, p1, p2, p3, p4, p5, eval]
    ring
  · dsimp [crossTerm, numerators, denominators, cleared, common, p0, p1, p2, p3, p4, p5, eval]
    ring
  · dsimp [crossTerm, numerators, denominators, cleared, common, p0, p1, p2, p3, p4, p5, eval]
    ring
  · dsimp [crossTerm, numerators, denominators, cleared, common, p0, p1, p2, p3, p4, p5, eval]
    ring
  · dsimp [crossTerm, numerators, denominators, cleared, common, p0, p1, p2, p3, p4, p5, eval]
    ring
  · dsimp [crossTerm, numerators, denominators, cleared, common, p0, p1, p2, p3, p4, p5, eval]
    ring
  · dsimp [crossTerm, numerators, denominators, cleared, common, p0, p1, p2, p3, p4, p5, eval]
    ring
  · dsimp [crossTerm, numerators, denominators, cleared, common, p0, p1, p2, p3, p4, p5, eval]
    ring
  · dsimp [crossTerm, numerators, denominators, cleared, common, p0, p1, p2, p3, p4, p5, eval]
    ring
  · dsimp [crossTerm, numerators, denominators, cleared, common, p0, p1, p2, p3, p4, p5, eval]
    ring
  · dsimp [crossTerm, numerators, denominators, cleared, common, p0, p1, p2, p3, p4, p5, eval]
    ring
  · dsimp [crossTerm, numerators, denominators, cleared, common, p0, p1, p2, p3, p4, p5, eval]
    ring
  · dsimp [crossTerm, numerators, denominators, cleared, common, p0, p1, p2, p3, p4, p5, eval]
    ring

theorem cleared_sum_zero {K : Type*} [CommRing K] (xs : Fin 4 → K) :
    ∑ i, eval xs (cleared i) = 0 := by
  have h := check_sound zeroCircuit 7 8 [8] 0 cleared_check xs
  simpa [zeroCircuit, cleared, Fin.sum_univ_succ, eval] using h

theorem algebra {K : Type*} [Field K] (xs : Fin 4 → K)
    (hden : ∀ i, eval xs (denominators i) ≠ 0)
    (hcommon : eval xs common ≠ 0) :
    ∑ i, eval xs (numerators i) / eval xs (denominators i) = 0 :=
  sum_eq_zero_of_cross xs numerators denominators cleared common hden hcommon
    (cross_zero xs) (cleared_sum_zero xs)

#print axioms algebra
end JonesRec.Ore.Check.Ann.A811Component2Corrected.C2TROW133
