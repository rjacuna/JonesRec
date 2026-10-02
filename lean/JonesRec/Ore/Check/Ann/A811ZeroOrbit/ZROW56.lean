import JonesRec.Recon.ClearedRationalIdentity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-! Exported scalar quotient algebra, ZROW5 coordinate 6.
Portable input SHA256: 2fd4418890949263fc7955ca9bec9d0cae5d1c1b2357bf24149dc142d8a55781
Formal variable order: .
No sequence annihilation or boundary assertion follows from this module. -/
namespace JonesRec.Ore.Check.A811ZeroOrbit.ZROW56
open Recon.PolynomialCircuit Recon.ClearedRationalIdentity
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000000

def p0 : Expr 0 := (.int 1)
def p1 : Expr 0 := (.int 0)

def numerators : Fin 7 → Expr 0 := ![p1, p1, p1, p1, p1, p1, p1]
def denominators : Fin 7 → Expr 0 := ![p0, p0, p0, p0, p0, p0, p0]
def cleared : Fin 7 → Expr 0 := ![p1, p1, p1, p1, p1, p1, p1]
def common : Expr 0 := p0
def zeroCircuit : Expr 0 := (.add p1 (.add p1 (.add p1 (.add p1 (.add p1 (.add p1 (.add p1 (.int 0))))))))

theorem cleared_check : check zeroCircuit 1 2 [2] 0 = true := by
  decide

theorem cross_zero {K : Type*} [CommRing K] (xs : Fin 0 → K) :
    ∀ i, eval xs (crossTerm (numerators i) (denominators i) common (cleared i)) = 0 := by
  intro i
  fin_cases i
  · dsimp [crossTerm, numerators, denominators, cleared, common, p0, p1, eval]
    ring
  · dsimp [crossTerm, numerators, denominators, cleared, common, p0, p1, eval]
    ring
  · dsimp [crossTerm, numerators, denominators, cleared, common, p0, p1, eval]
    ring
  · dsimp [crossTerm, numerators, denominators, cleared, common, p0, p1, eval]
    ring
  · dsimp [crossTerm, numerators, denominators, cleared, common, p0, p1, eval]
    ring
  · dsimp [crossTerm, numerators, denominators, cleared, common, p0, p1, eval]
    ring
  · dsimp [crossTerm, numerators, denominators, cleared, common, p0, p1, eval]
    ring

theorem cleared_sum_zero {K : Type*} [CommRing K] (xs : Fin 0 → K) :
    ∑ i, eval xs (cleared i) = 0 := by
  have h := check_sound zeroCircuit 1 2 [2] 0 cleared_check xs
  simpa [zeroCircuit, cleared, Fin.sum_univ_succ, eval] using h

theorem algebra {K : Type*} [Field K] (xs : Fin 0 → K)
    (hden : ∀ i, eval xs (denominators i) ≠ 0)
    (hcommon : eval xs common ≠ 0) :
    ∑ i, eval xs (numerators i) / eval xs (denominators i) = 0 :=
  sum_eq_zero_of_cross xs numerators denominators cleared common hden hcommon
    (cross_zero xs) (cleared_sum_zero xs)

#print axioms algebra
end JonesRec.Ore.Check.A811ZeroOrbit.ZROW56
