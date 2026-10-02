import JonesRec.Recon.ClearedRationalIdentity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-! Exported scalar quotient algebra, ZROW1 coordinate 3.
Portable input SHA256: 2fd4418890949263fc7955ca9bec9d0cae5d1c1b2357bf24149dc142d8a55781
Formal variable order: v, N, X3.
No sequence annihilation or boundary assertion follows from this module. -/
namespace JonesRec.Ore.Check.A811ZeroOrbit.ZROW13
open Recon.PolynomialCircuit Recon.ClearedRationalIdentity
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000000

def p0 : Expr 3 := (.add (.add (.add (.add (.mul (.pow (.var 0) 24) (.mul (.pow (.var 1) 14) (.pow (.var 2) 4))) (.mul (.mul (.int (-2)) (.pow (.var 0) 22)) (.mul (.pow (.var 1) 14) (.pow (.var 2) 3)))) (.add (.mul (.mul (.int (-3)) (.pow (.var 0) 22)) (.mul (.pow (.var 1) 12) (.pow (.var 2) 4))) (.mul (.pow (.var 0) 20) (.mul (.pow (.var 1) 14) (.pow (.var 2) 2))))) (.add (.add (.mul (.mul (.int (5)) (.pow (.var 0) 20)) (.mul (.pow (.var 1) 12) (.pow (.var 2) 3))) (.mul (.mul (.int (3)) (.pow (.var 0) 20)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 4)))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 18)) (.mul (.pow (.var 1) 12) (.pow (.var 2) 2))) (.add (.mul (.mul (.int (-3)) (.pow (.var 0) 18)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 3))) (.mul (.mul (.int (-1)) (.pow (.var 0) 18)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 4))))))) (.add (.add (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 16)) (.mul (.pow (.var 1) 12) (.var 2))) (.mul (.mul (.int (-3)) (.pow (.var 0) 16)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 2)))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 16)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 3))) (.mul (.mul (.int (3)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 10) (.var 2))))) (.add (.add (.mul (.mul (.int (5)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 2))) (.mul (.pow (.var 0) 14) (.mul (.pow (.var 1) 6) (.pow (.var 2) 3)))) (.add (.mul (.mul (.int (-3)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 8) (.var 2))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 2))) (.mul (.pow (.var 0) 10) (.mul (.pow (.var 1) 6) (.var 2))))))))
def p1 : Expr 3 := (.add (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 8) (.pow (.var 1) 6))) (.mul (.pow (.var 0) 6) (.mul (.pow (.var 1) 4) (.var 2)))) (.add (.mul (.pow (.var 0) 2) (.pow (.var 1) 2)) (.mul (.int (-1)) (.var 2))))
def p2 : Expr 3 := (.int 0)
def p3 : Expr 3 := (.add (.mul (.pow (.var 0) 6) (.pow (.var 1) 4)) (.int (-1)))
def p4 : Expr 3 := (.add (.mul (.pow (.var 0) 12) (.pow (.var 1) 8)) (.add (.mul (.int (-2)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 4))) (.int 1)))
def p5 : Expr 3 := (.add (.add (.mul (.int (2)) (.mul (.pow (.var 0) 10) (.pow (.var 1) 6))) (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 8) (.pow (.var 1) 4))) (.mul (.int (-1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 4))))) (.add (.mul (.int (-2)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 2))) (.add (.pow (.var 0) 2) (.int 1))))
def p6 : Expr 3 := (.add (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 10) (.pow (.var 1) 6))) (.mul (.pow (.var 0) 6) (.pow (.var 1) 4))) (.add (.mul (.pow (.var 0) 4) (.pow (.var 1) 2)) (.int (-1))))
def p7 : Expr 3 := (.add (.add (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 20)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 4))) (.mul (.mul (.int (2)) (.pow (.var 0) 18)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 3)))) (.add (.mul (.pow (.var 0) 18) (.mul (.pow (.var 1) 8) (.pow (.var 2) 4))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 16)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 16)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 3)))))) (.add (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 3)))) (.add (.mul (.pow (.var 0) 12) (.mul (.pow (.var 1) 8) (.var 2))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 6) (.var 2)))))))
def p8 : Expr 3 := (.int 1)
def p9 : Expr 3 := (.add (.mul (.pow (.var 0) 10) (.mul (.pow (.var 1) 6) (.var 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 4) (.var 2))))
def p10 : Expr 3 := (.add (.add (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 16)) (.mul (.pow (.var 1) 10) (.var 2))) (.mul (.mul (.int (3)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 8) (.var 2)))) (.add (.mul (.pow (.var 0) 12) (.pow (.var 1) 8)) (.mul (.mul (.int (-3)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 6) (.var 2))))) (.add (.add (.mul (.int (-3)) (.mul (.pow (.var 0) 10) (.pow (.var 1) 6))) (.mul (.pow (.var 0) 10) (.mul (.pow (.var 1) 4) (.var 2)))) (.add (.mul (.int (3)) (.mul (.pow (.var 0) 8) (.pow (.var 1) 4))) (.mul (.int (-1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 2))))))
def p11 : Expr 3 := (.add (.add (.add (.mul (.pow (.var 0) 16) (.mul (.pow (.var 1) 10) (.var 2))) (.mul (.int (-1)) (.mul (.pow (.var 0) 14) (.pow (.var 1) 10)))) (.add (.mul (.mul (.int (-3)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 8) (.var 2))) (.mul (.int (3)) (.mul (.pow (.var 0) 12) (.pow (.var 1) 8))))) (.add (.add (.mul (.mul (.int (3)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 6) (.var 2))) (.mul (.int (-3)) (.mul (.pow (.var 0) 10) (.pow (.var 1) 6)))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 4) (.var 2))) (.mul (.pow (.var 0) 8) (.pow (.var 1) 4)))))
def p12 : Expr 3 := (.add (.add (.add (.mul (.pow (.var 0) 18) (.mul (.pow (.var 1) 10) (.pow (.var 2) 2))) (.mul (.mul (.int (-2)) (.pow (.var 0) 16)) (.mul (.pow (.var 1) 10) (.var 2)))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 16)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 2))) (.mul (.pow (.var 0) 14) (.pow (.var 1) 10)))) (.add (.add (.mul (.mul (.int (4)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 8) (.var 2))) (.mul (.pow (.var 0) 14) (.mul (.pow (.var 1) 6) (.pow (.var 2) 2)))) (.add (.mul (.int (-2)) (.mul (.pow (.var 0) 12) (.pow (.var 1) 8))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 6) (.var 2))) (.mul (.pow (.var 0) 10) (.pow (.var 1) 6))))))
def p13 : Expr 3 := (.add (.add (.add (.mul (.pow (.var 0) 12) (.pow (.var 1) 10)) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 8) (.var 2))) (.mul (.int (-2)) (.mul (.pow (.var 0) 10) (.pow (.var 1) 8))))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 6) (.var 2))) (.add (.mul (.pow (.var 0) 8) (.pow (.var 1) 6)) (.mul (.int (-1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 6)))))) (.add (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.var 2))) (.add (.mul (.pow (.var 0) 4) (.mul (.pow (.var 1) 4) (.var 2))) (.mul (.int (2)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 4))))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.var 2))) (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 2) (.pow (.var 1) 2))) (.var 2)))))
def p14 : Expr 3 := (.add (.add (.add (.add (.mul (.pow (.var 0) 20) (.mul (.pow (.var 1) 12) (.pow (.var 2) 3))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 18)) (.mul (.pow (.var 1) 12) (.pow (.var 2) 2))) (.mul (.mul (.int (-2)) (.pow (.var 0) 18)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 3))))) (.add (.mul (.pow (.var 0) 16) (.mul (.pow (.var 1) 12) (.var 2))) (.add (.mul (.mul (.int (3)) (.pow (.var 0) 16)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 2))) (.mul (.pow (.var 0) 16) (.mul (.pow (.var 1) 8) (.pow (.var 2) 3)))))) (.add (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 3))) (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 12) (.pow (.var 1) 10))) (.mul (.mul (.int (2)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 2))))) (.add (.mul (.mul (.int (-3)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 8) (.var 2))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 3))) (.mul (.mul (.int (-1)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 2))))))) (.add (.add (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 8) (.var 2))) (.add (.mul (.int (2)) (.mul (.pow (.var 0) 10) (.pow (.var 1) 8))) (.mul (.mul (.int (-3)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 2))))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 6) (.var 2))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 3))) (.mul (.int (-1)) (.mul (.pow (.var 0) 8) (.pow (.var 1) 6)))))) (.add (.add (.mul (.pow (.var 0) 6) (.pow (.var 1) 6)) (.add (.mul (.mul (.int (3)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.var 2))) (.mul (.pow (.var 0) 6) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2))))) (.add (.mul (.int (-2)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 4))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.var 2))) (.mul (.pow (.var 0) 2) (.pow (.var 1) 2)))))))
def p15 : Expr 3 := (.add (.add (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 20)) (.mul (.pow (.var 1) 12) (.pow (.var 2) 3))) (.mul (.mul (.int (2)) (.pow (.var 0) 18)) (.mul (.pow (.var 1) 12) (.pow (.var 2) 2)))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 16)) (.mul (.pow (.var 1) 12) (.var 2))) (.mul (.mul (.int (2)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 3))))) (.add (.add (.mul (.mul (.int (-4)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 2))) (.mul (.mul (.int (2)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 8) (.var 2)))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 3))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 4) (.var 2)))))))
def p16 : Expr 3 := (.add (.add (.add (.add (.mul (.mul (.int (2)) (.pow (.var 0) 18)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 3))) (.mul (.mul (.int (-2)) (.pow (.var 0) 16)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 2)))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 16)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 3))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 3))) (.mul (.mul (.int (-1)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 2)))))) (.add (.add (.mul (.pow (.var 0) 12) (.mul (.pow (.var 1) 8) (.pow (.var 2) 2))) (.mul (.mul (.int (2)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 8) (.var 2)))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 3))) (.add (.mul (.pow (.var 0) 12) (.mul (.pow (.var 1) 6) (.pow (.var 2) 2))) (.mul (.mul (.int (3)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 2))))))) (.add (.add (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 6) (.var 2))) (.mul (.pow (.var 0) 10) (.mul (.pow (.var 1) 4) (.pow (.var 2) 3)))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 6) (.var 2))) (.add (.mul (.pow (.var 0) 8) (.mul (.pow (.var 1) 4) (.pow (.var 2) 3))) (.mul (.pow (.var 0) 8) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2)))))) (.add (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.var 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2))))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2))) (.add (.mul (.pow (.var 0) 4) (.mul (.pow (.var 1) 2) (.var 2))) (.mul (.pow (.var 0) 2) (.mul (.pow (.var 1) 2) (.var 2))))))))
def p17 : Expr 3 := (.add (.add (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 16)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 2))) (.add (.mul (.pow (.var 0) 14) (.mul (.pow (.var 1) 8) (.pow (.var 2) 2))) (.mul (.pow (.var 0) 12) (.mul (.pow (.var 1) 8) (.pow (.var 2) 2))))) (.add (.mul (.pow (.var 0) 12) (.mul (.pow (.var 1) 8) (.var 2))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 6) (.var 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 6) (.var 2)))))) (.add (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))) (.mul (.pow (.var 0) 4) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2))))) (.add (.mul (.pow (.var 0) 4) (.mul (.pow (.var 1) 2) (.var 2))) (.add (.mul (.pow (.var 0) 2) (.mul (.pow (.var 1) 2) (.var 2))) (.mul (.int (-1)) (.var 2))))))

def numerators : Fin 7 → Expr 3 := ![p1, p2, p3, p2, p4, p5, p6]
def denominators : Fin 7 → Expr 3 := ![p7, p8, p9, p8, p10, p11, p12]
def cleared : Fin 7 → Expr 3 := ![p13, p2, p14, p2, p15, p16, p17]
def common : Expr 3 := p0
def zeroCircuit : Expr 3 := (.add p13 (.add p2 (.add p14 (.add p2 (.add p15 (.add p16 (.add p17 (.int 0))))))))

theorem cleared_check : check zeroCircuit 21 128 [128] 0 = true := by
  decide

theorem cross_zero {K : Type*} [CommRing K] (xs : Fin 3 → K) :
    ∀ i, eval xs (crossTerm (numerators i) (denominators i) common (cleared i)) = 0 := by
  intro i
  fin_cases i
  · dsimp [crossTerm, numerators, denominators, cleared, common, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, eval]
    ring
  · dsimp [crossTerm, numerators, denominators, cleared, common, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, eval]
    ring
  · dsimp [crossTerm, numerators, denominators, cleared, common, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, eval]
    ring
  · dsimp [crossTerm, numerators, denominators, cleared, common, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, eval]
    ring
  · dsimp [crossTerm, numerators, denominators, cleared, common, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, eval]
    ring
  · dsimp [crossTerm, numerators, denominators, cleared, common, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, eval]
    ring
  · dsimp [crossTerm, numerators, denominators, cleared, common, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, eval]
    ring

theorem cleared_sum_zero {K : Type*} [CommRing K] (xs : Fin 3 → K) :
    ∑ i, eval xs (cleared i) = 0 := by
  have h := check_sound zeroCircuit 21 128 [128] 0 cleared_check xs
  simpa [zeroCircuit, cleared, Fin.sum_univ_succ, eval] using h

theorem algebra {K : Type*} [Field K] (xs : Fin 3 → K)
    (hden : ∀ i, eval xs (denominators i) ≠ 0)
    (hcommon : eval xs common ≠ 0) :
    ∑ i, eval xs (numerators i) / eval xs (denominators i) = 0 :=
  sum_eq_zero_of_cross xs numerators denominators cleared common hden hcommon
    (cross_zero xs) (cleared_sum_zero xs)

#print axioms algebra
end JonesRec.Ore.Check.A811ZeroOrbit.ZROW13
