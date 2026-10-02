import JonesRec.Recon.ClearedRationalIdentity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases


/-! Exported scalar quotient algebra, C3ZROW10 coordinate 0.
Portable input SHA256: f09e081f77e57db3f019ca62cd5065a87b399d97e003f0eff7162876fe6c4876
Formal variable order: .
No sequence annihilation or boundary assertion follows from this module. -/
namespace JonesRec.Ore.Check.A811Component3Residual.C3ZROW10_C0
open Recon.PolynomialCircuit Recon.ClearedRationalIdentity
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000000

def p0 : Expr 0 := (.int 1)
def p1 : Expr 0 := (.int 0)

def numerators : Fin 6 → Expr 0 := ![p1, p1, p1, p1, p1, p1]
def denominators : Fin 6 → Expr 0 := ![p0, p0, p0, p0, p0, p0]
def cleared : Fin 6 → Expr 0 := ![p1, p1, p1, p1, p1, p1]
def common : Expr 0 := p0
def zeroCircuit : Expr 0 := (.add p1 (.add p1 (.add p1 (.add p1 (.add p1 (.add p1 (.int 0)))))))

theorem cleared_check : check zeroCircuit 1 2 [2] 0 = true := by
  decide

theorem cross_zero {K : Type*} [CommRing K] (xs : Fin 0 → K) :
    ∀ i, eval xs (crossTerm (numerators i) (denominators i) common (cleared i)) = 0 := by
  intro i
  fin_cases i
  · exact check_sound _ 1 2 [2] 0 (by decide) xs
  · exact check_sound _ 1 2 [2] 0 (by decide) xs
  · exact check_sound _ 1 2 [2] 0 (by decide) xs
  · exact check_sound _ 1 2 [2] 0 (by decide) xs
  · exact check_sound _ 1 2 [2] 0 (by decide) xs
  · exact check_sound _ 1 2 [2] 0 (by decide) xs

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
end JonesRec.Ore.Check.A811Component3Residual.C3ZROW10_C0


/-! Exported scalar quotient algebra, C3ZROW10 coordinate 1.
Portable input SHA256: f09e081f77e57db3f019ca62cd5065a87b399d97e003f0eff7162876fe6c4876
Formal variable order: .
No sequence annihilation or boundary assertion follows from this module. -/
namespace JonesRec.Ore.Check.A811Component3Residual.C3ZROW10_C1
open Recon.PolynomialCircuit Recon.ClearedRationalIdentity
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000000

def p0 : Expr 0 := (.int 1)
def p1 : Expr 0 := (.int 0)

def numerators : Fin 6 → Expr 0 := ![p1, p1, p1, p1, p1, p1]
def denominators : Fin 6 → Expr 0 := ![p0, p0, p0, p0, p0, p0]
def cleared : Fin 6 → Expr 0 := ![p1, p1, p1, p1, p1, p1]
def common : Expr 0 := p0
def zeroCircuit : Expr 0 := (.add p1 (.add p1 (.add p1 (.add p1 (.add p1 (.add p1 (.int 0)))))))

theorem cleared_check : check zeroCircuit 1 2 [2] 0 = true := by
  decide

theorem cross_zero {K : Type*} [CommRing K] (xs : Fin 0 → K) :
    ∀ i, eval xs (crossTerm (numerators i) (denominators i) common (cleared i)) = 0 := by
  intro i
  fin_cases i
  · exact check_sound _ 1 2 [2] 0 (by decide) xs
  · exact check_sound _ 1 2 [2] 0 (by decide) xs
  · exact check_sound _ 1 2 [2] 0 (by decide) xs
  · exact check_sound _ 1 2 [2] 0 (by decide) xs
  · exact check_sound _ 1 2 [2] 0 (by decide) xs
  · exact check_sound _ 1 2 [2] 0 (by decide) xs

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
end JonesRec.Ore.Check.A811Component3Residual.C3ZROW10_C1


/-! Exported scalar quotient algebra, C3ZROW10 coordinate 2.
Portable input SHA256: f09e081f77e57db3f019ca62cd5065a87b399d97e003f0eff7162876fe6c4876
Formal variable order: .
No sequence annihilation or boundary assertion follows from this module. -/
namespace JonesRec.Ore.Check.A811Component3Residual.C3ZROW10_C2
open Recon.PolynomialCircuit Recon.ClearedRationalIdentity
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000000

def p0 : Expr 0 := (.int 1)
def p1 : Expr 0 := (.int 0)

def numerators : Fin 6 → Expr 0 := ![p1, p1, p1, p1, p1, p1]
def denominators : Fin 6 → Expr 0 := ![p0, p0, p0, p0, p0, p0]
def cleared : Fin 6 → Expr 0 := ![p1, p1, p1, p1, p1, p1]
def common : Expr 0 := p0
def zeroCircuit : Expr 0 := (.add p1 (.add p1 (.add p1 (.add p1 (.add p1 (.add p1 (.int 0)))))))

theorem cleared_check : check zeroCircuit 1 2 [2] 0 = true := by
  decide

theorem cross_zero {K : Type*} [CommRing K] (xs : Fin 0 → K) :
    ∀ i, eval xs (crossTerm (numerators i) (denominators i) common (cleared i)) = 0 := by
  intro i
  fin_cases i
  · exact check_sound _ 1 2 [2] 0 (by decide) xs
  · exact check_sound _ 1 2 [2] 0 (by decide) xs
  · exact check_sound _ 1 2 [2] 0 (by decide) xs
  · exact check_sound _ 1 2 [2] 0 (by decide) xs
  · exact check_sound _ 1 2 [2] 0 (by decide) xs
  · exact check_sound _ 1 2 [2] 0 (by decide) xs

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
end JonesRec.Ore.Check.A811Component3Residual.C3ZROW10_C2


/-! Exported scalar quotient algebra, C3ZROW10 coordinate 3.
Portable input SHA256: f09e081f77e57db3f019ca62cd5065a87b399d97e003f0eff7162876fe6c4876
Formal variable order: .
No sequence annihilation or boundary assertion follows from this module. -/
namespace JonesRec.Ore.Check.A811Component3Residual.C3ZROW10_C3
open Recon.PolynomialCircuit Recon.ClearedRationalIdentity
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000000

def p0 : Expr 0 := (.int 1)
def p1 : Expr 0 := (.int 0)

def numerators : Fin 6 → Expr 0 := ![p1, p1, p1, p1, p1, p1]
def denominators : Fin 6 → Expr 0 := ![p0, p0, p0, p0, p0, p0]
def cleared : Fin 6 → Expr 0 := ![p1, p1, p1, p1, p1, p1]
def common : Expr 0 := p0
def zeroCircuit : Expr 0 := (.add p1 (.add p1 (.add p1 (.add p1 (.add p1 (.add p1 (.int 0)))))))

theorem cleared_check : check zeroCircuit 1 2 [2] 0 = true := by
  decide

theorem cross_zero {K : Type*} [CommRing K] (xs : Fin 0 → K) :
    ∀ i, eval xs (crossTerm (numerators i) (denominators i) common (cleared i)) = 0 := by
  intro i
  fin_cases i
  · exact check_sound _ 1 2 [2] 0 (by decide) xs
  · exact check_sound _ 1 2 [2] 0 (by decide) xs
  · exact check_sound _ 1 2 [2] 0 (by decide) xs
  · exact check_sound _ 1 2 [2] 0 (by decide) xs
  · exact check_sound _ 1 2 [2] 0 (by decide) xs
  · exact check_sound _ 1 2 [2] 0 (by decide) xs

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
end JonesRec.Ore.Check.A811Component3Residual.C3ZROW10_C3


/-! Exported scalar quotient algebra, C3ZROW10 coordinate 4.
Portable input SHA256: f09e081f77e57db3f019ca62cd5065a87b399d97e003f0eff7162876fe6c4876
Formal variable order: .
No sequence annihilation or boundary assertion follows from this module. -/
namespace JonesRec.Ore.Check.A811Component3Residual.C3ZROW10_C4
open Recon.PolynomialCircuit Recon.ClearedRationalIdentity
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000000

def p0 : Expr 0 := (.int 1)
def p1 : Expr 0 := (.int 0)

def numerators : Fin 6 → Expr 0 := ![p1, p1, p1, p1, p1, p1]
def denominators : Fin 6 → Expr 0 := ![p0, p0, p0, p0, p0, p0]
def cleared : Fin 6 → Expr 0 := ![p1, p1, p1, p1, p1, p1]
def common : Expr 0 := p0
def zeroCircuit : Expr 0 := (.add p1 (.add p1 (.add p1 (.add p1 (.add p1 (.add p1 (.int 0)))))))

theorem cleared_check : check zeroCircuit 1 2 [2] 0 = true := by
  decide

theorem cross_zero {K : Type*} [CommRing K] (xs : Fin 0 → K) :
    ∀ i, eval xs (crossTerm (numerators i) (denominators i) common (cleared i)) = 0 := by
  intro i
  fin_cases i
  · exact check_sound _ 1 2 [2] 0 (by decide) xs
  · exact check_sound _ 1 2 [2] 0 (by decide) xs
  · exact check_sound _ 1 2 [2] 0 (by decide) xs
  · exact check_sound _ 1 2 [2] 0 (by decide) xs
  · exact check_sound _ 1 2 [2] 0 (by decide) xs
  · exact check_sound _ 1 2 [2] 0 (by decide) xs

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
end JonesRec.Ore.Check.A811Component3Residual.C3ZROW10_C4


/-! Exported scalar quotient algebra, C3ZROW10 coordinate 5.
Portable input SHA256: f09e081f77e57db3f019ca62cd5065a87b399d97e003f0eff7162876fe6c4876
Formal variable order: .
No sequence annihilation or boundary assertion follows from this module. -/
namespace JonesRec.Ore.Check.A811Component3Residual.C3ZROW10_C5
open Recon.PolynomialCircuit Recon.ClearedRationalIdentity
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000000

def p0 : Expr 0 := (.int 1)
def p1 : Expr 0 := (.int 0)

def numerators : Fin 6 → Expr 0 := ![p1, p1, p1, p1, p1, p1]
def denominators : Fin 6 → Expr 0 := ![p0, p0, p0, p0, p0, p0]
def cleared : Fin 6 → Expr 0 := ![p1, p1, p1, p1, p1, p1]
def common : Expr 0 := p0
def zeroCircuit : Expr 0 := (.add p1 (.add p1 (.add p1 (.add p1 (.add p1 (.add p1 (.int 0)))))))

theorem cleared_check : check zeroCircuit 1 2 [2] 0 = true := by
  decide

theorem cross_zero {K : Type*} [CommRing K] (xs : Fin 0 → K) :
    ∀ i, eval xs (crossTerm (numerators i) (denominators i) common (cleared i)) = 0 := by
  intro i
  fin_cases i
  · exact check_sound _ 1 2 [2] 0 (by decide) xs
  · exact check_sound _ 1 2 [2] 0 (by decide) xs
  · exact check_sound _ 1 2 [2] 0 (by decide) xs
  · exact check_sound _ 1 2 [2] 0 (by decide) xs
  · exact check_sound _ 1 2 [2] 0 (by decide) xs
  · exact check_sound _ 1 2 [2] 0 (by decide) xs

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
end JonesRec.Ore.Check.A811Component3Residual.C3ZROW10_C5


/-! Exported scalar quotient algebra, C3ZROW10 coordinate 6.
Portable input SHA256: f09e081f77e57db3f019ca62cd5065a87b399d97e003f0eff7162876fe6c4876
Formal variable order: .
No sequence annihilation or boundary assertion follows from this module. -/
namespace JonesRec.Ore.Check.A811Component3Residual.C3ZROW10_C6
open Recon.PolynomialCircuit Recon.ClearedRationalIdentity
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000000

def p0 : Expr 0 := (.int 1)
def p1 : Expr 0 := (.int 0)

def numerators : Fin 6 → Expr 0 := ![p1, p1, p1, p1, p1, p1]
def denominators : Fin 6 → Expr 0 := ![p0, p0, p0, p0, p0, p0]
def cleared : Fin 6 → Expr 0 := ![p1, p1, p1, p1, p1, p1]
def common : Expr 0 := p0
def zeroCircuit : Expr 0 := (.add p1 (.add p1 (.add p1 (.add p1 (.add p1 (.add p1 (.int 0)))))))

theorem cleared_check : check zeroCircuit 1 2 [2] 0 = true := by
  decide

theorem cross_zero {K : Type*} [CommRing K] (xs : Fin 0 → K) :
    ∀ i, eval xs (crossTerm (numerators i) (denominators i) common (cleared i)) = 0 := by
  intro i
  fin_cases i
  · exact check_sound _ 1 2 [2] 0 (by decide) xs
  · exact check_sound _ 1 2 [2] 0 (by decide) xs
  · exact check_sound _ 1 2 [2] 0 (by decide) xs
  · exact check_sound _ 1 2 [2] 0 (by decide) xs
  · exact check_sound _ 1 2 [2] 0 (by decide) xs
  · exact check_sound _ 1 2 [2] 0 (by decide) xs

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
end JonesRec.Ore.Check.A811Component3Residual.C3ZROW10_C6


/-! Exported scalar quotient algebra, C3ZROW10 coordinate 7.
Portable input SHA256: f09e081f77e57db3f019ca62cd5065a87b399d97e003f0eff7162876fe6c4876
Formal variable order: .
No sequence annihilation or boundary assertion follows from this module. -/
namespace JonesRec.Ore.Check.A811Component3Residual.C3ZROW10_C7
open Recon.PolynomialCircuit Recon.ClearedRationalIdentity
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000000

def p0 : Expr 0 := (.int 1)
def p1 : Expr 0 := (.int 0)

def numerators : Fin 6 → Expr 0 := ![p1, p1, p1, p1, p1, p1]
def denominators : Fin 6 → Expr 0 := ![p0, p0, p0, p0, p0, p0]
def cleared : Fin 6 → Expr 0 := ![p1, p1, p1, p1, p1, p1]
def common : Expr 0 := p0
def zeroCircuit : Expr 0 := (.add p1 (.add p1 (.add p1 (.add p1 (.add p1 (.add p1 (.int 0)))))))

theorem cleared_check : check zeroCircuit 1 2 [2] 0 = true := by
  decide

theorem cross_zero {K : Type*} [CommRing K] (xs : Fin 0 → K) :
    ∀ i, eval xs (crossTerm (numerators i) (denominators i) common (cleared i)) = 0 := by
  intro i
  fin_cases i
  · exact check_sound _ 1 2 [2] 0 (by decide) xs
  · exact check_sound _ 1 2 [2] 0 (by decide) xs
  · exact check_sound _ 1 2 [2] 0 (by decide) xs
  · exact check_sound _ 1 2 [2] 0 (by decide) xs
  · exact check_sound _ 1 2 [2] 0 (by decide) xs
  · exact check_sound _ 1 2 [2] 0 (by decide) xs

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
end JonesRec.Ore.Check.A811Component3Residual.C3ZROW10_C7


/-! Exported scalar quotient algebra, C3ZROW10 coordinate 8.
Portable input SHA256: f09e081f77e57db3f019ca62cd5065a87b399d97e003f0eff7162876fe6c4876
Formal variable order: .
No sequence annihilation or boundary assertion follows from this module. -/
namespace JonesRec.Ore.Check.A811Component3Residual.C3ZROW10_C8
open Recon.PolynomialCircuit Recon.ClearedRationalIdentity
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000000

def p0 : Expr 0 := (.int 1)
def p1 : Expr 0 := (.int 0)

def numerators : Fin 6 → Expr 0 := ![p1, p1, p1, p1, p1, p1]
def denominators : Fin 6 → Expr 0 := ![p0, p0, p0, p0, p0, p0]
def cleared : Fin 6 → Expr 0 := ![p1, p1, p1, p1, p1, p1]
def common : Expr 0 := p0
def zeroCircuit : Expr 0 := (.add p1 (.add p1 (.add p1 (.add p1 (.add p1 (.add p1 (.int 0)))))))

theorem cleared_check : check zeroCircuit 1 2 [2] 0 = true := by
  decide

theorem cross_zero {K : Type*} [CommRing K] (xs : Fin 0 → K) :
    ∀ i, eval xs (crossTerm (numerators i) (denominators i) common (cleared i)) = 0 := by
  intro i
  fin_cases i
  · exact check_sound _ 1 2 [2] 0 (by decide) xs
  · exact check_sound _ 1 2 [2] 0 (by decide) xs
  · exact check_sound _ 1 2 [2] 0 (by decide) xs
  · exact check_sound _ 1 2 [2] 0 (by decide) xs
  · exact check_sound _ 1 2 [2] 0 (by decide) xs
  · exact check_sound _ 1 2 [2] 0 (by decide) xs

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
end JonesRec.Ore.Check.A811Component3Residual.C3ZROW10_C8


/-! Exported scalar quotient algebra, C3ZROW10 coordinate 9.
Portable input SHA256: f09e081f77e57db3f019ca62cd5065a87b399d97e003f0eff7162876fe6c4876
Formal variable order: .
No sequence annihilation or boundary assertion follows from this module. -/
namespace JonesRec.Ore.Check.A811Component3Residual.C3ZROW10_C9
open Recon.PolynomialCircuit Recon.ClearedRationalIdentity
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000000

def p0 : Expr 0 := (.int 1)
def p1 : Expr 0 := (.int 0)

def numerators : Fin 6 → Expr 0 := ![p1, p1, p1, p1, p1, p1]
def denominators : Fin 6 → Expr 0 := ![p0, p0, p0, p0, p0, p0]
def cleared : Fin 6 → Expr 0 := ![p1, p1, p1, p1, p1, p1]
def common : Expr 0 := p0
def zeroCircuit : Expr 0 := (.add p1 (.add p1 (.add p1 (.add p1 (.add p1 (.add p1 (.int 0)))))))

theorem cleared_check : check zeroCircuit 1 2 [2] 0 = true := by
  decide

theorem cross_zero {K : Type*} [CommRing K] (xs : Fin 0 → K) :
    ∀ i, eval xs (crossTerm (numerators i) (denominators i) common (cleared i)) = 0 := by
  intro i
  fin_cases i
  · exact check_sound _ 1 2 [2] 0 (by decide) xs
  · exact check_sound _ 1 2 [2] 0 (by decide) xs
  · exact check_sound _ 1 2 [2] 0 (by decide) xs
  · exact check_sound _ 1 2 [2] 0 (by decide) xs
  · exact check_sound _ 1 2 [2] 0 (by decide) xs
  · exact check_sound _ 1 2 [2] 0 (by decide) xs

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
end JonesRec.Ore.Check.A811Component3Residual.C3ZROW10_C9


/-! Exported scalar quotient algebra, C3ZROW10 coordinate 10.
Portable input SHA256: f09e081f77e57db3f019ca62cd5065a87b399d97e003f0eff7162876fe6c4876
Formal variable order: v, N, X3.
No sequence annihilation or boundary assertion follows from this module. -/
namespace JonesRec.Ore.Check.A811Component3Residual.C3ZROW10_C10
open Recon.PolynomialCircuit Recon.ClearedRationalIdentity
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000000

def p0 : Expr 3 := (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 3))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.var 2)))))
def p1 : Expr 3 := (.add (.add (.mul (.pow (.var 0) 8) (.mul (.pow (.var 1) 6) (.var 2))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))) (.mul (.pow (.var 0) 4) (.mul (.pow (.var 1) 2) (.pow (.var 2) 3))))) (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 4))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.var 2))) (.mul (.int (-1)) (.pow (.var 2) 2)))))
def p2 : Expr 3 := (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 2) (.pow (.var 1) 2))) (.var 2))
def p3 : Expr 3 := (.int 0)
def p4 : Expr 3 := (.add (.mul (.int (-1)) (.pow (.var 0) 2)) (.int 1))
def p5 : Expr 3 := (.add (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 8) (.pow (.var 1) 4))) (.mul (.int (2)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 4)))) (.add (.mul (.int (-2)) (.mul (.pow (.var 0) 2) (.pow (.var 1) 2))) (.int 1)))
def p6 : Expr 3 := (.add (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 10) (.pow (.var 1) 6))) (.add (.mul (.pow (.var 0) 8) (.pow (.var 1) 4)) (.mul (.int (2)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 4))))) (.add (.mul (.int (-2)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 2))) (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 2) (.pow (.var 1) 2))) (.int 1))))
def p7 : Expr 3 := (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 3))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 4) (.var 2)))))
def p8 : Expr 3 := (.mul (.pow (.var 0) 2) (.mul (.pow (.var 1) 2) (.var 2)))
def p9 : Expr 3 := (.int 1)
def p10 : Expr 3 := (.mul (.pow (.var 0) 4) (.pow (.var 1) 2))
def p11 : Expr 3 := (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 4) (.var 2))) (.mul (.pow (.var 0) 6) (.pow (.var 1) 4)))
def p12 : Expr 3 := (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 4) (.var 2))) (.mul (.int (-1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 4)))))
def p13 : Expr 3 := (.add (.add (.mul (.pow (.var 0) 10) (.mul (.pow (.var 1) 6) (.var 2))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))) (.mul (.pow (.var 0) 6) (.mul (.pow (.var 1) 2) (.pow (.var 2) 3))))) (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 4))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.var 2))) (.mul (.int (-1)) (.mul (.pow (.var 0) 2) (.pow (.var 2) 2))))))
def p14 : Expr 3 := (.add (.add (.mul (.pow (.var 0) 10) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 4) (.var 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 3))))) (.add (.mul (.pow (.var 0) 6) (.pow (.var 1) 4)) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.var 2))))))
def p15 : Expr 3 := (.add (.add (.mul (.pow (.var 0) 8) (.mul (.pow (.var 1) 2) (.pow (.var 2) 3))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 3))) (.mul (.mul (.int (-2)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2))))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2))) (.add (.mul (.pow (.var 0) 4) (.mul (.pow (.var 1) 2) (.var 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.var 2))))))
def p16 : Expr 3 := (.add (.add (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))) (.mul (.mul (.int (2)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2)))) (.add (.mul (.pow (.var 0) 8) (.mul (.pow (.var 1) 4) (.var 2))) (.mul (.mul (.int (-2)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.var 2))))) (.add (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2))) (.mul (.mul (.int (2)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.var 2)))) (.add (.mul (.pow (.var 0) 2) (.pow (.var 2) 2)) (.mul (.int (-1)) (.var 2)))))
def p17 : Expr 3 := (.add (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 6) (.var 2))) (.add (.mul (.pow (.var 0) 8) (.mul (.pow (.var 1) 4) (.var 2))) (.mul (.mul (.int (2)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.var 2))))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.var 2))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.var 2))) (.var 2))))

def numerators : Fin 6 → Expr 3 := ![p1, p2, p3, p4, p5, p6]
def denominators : Fin 6 → Expr 3 := ![p7, p8, p9, p10, p11, p12]
def cleared : Fin 6 → Expr 3 := ![p13, p14, p3, p15, p16, p17]
def common : Expr 3 := p0
def zeroCircuit : Expr 3 := (.add p13 (.add p14 (.add p3 (.add p15 (.add p16 (.add p17 (.int 0)))))))

theorem cleared_check : check zeroCircuit 11 64 [64] 0 = true := by
  decide

theorem cross_zero {K : Type*} [CommRing K] (xs : Fin 3 → K) :
    ∀ i, eval xs (crossTerm (numerators i) (denominators i) common (cleared i)) = 0 := by
  intro i
  fin_cases i
  · exact check_sound _ 19 128 [128] 0 (by decide) xs
  · exact check_sound _ 13 32 [32] 0 (by decide) xs
  · exact check_sound _ 11 2 [2] 0 (by decide) xs
  · exact check_sound _ 13 32 [32] 0 (by decide) xs
  · exact check_sound _ 19 64 [64] 0 (by decide) xs
  · exact check_sound _ 21 128 [128] 0 (by decide) xs

theorem cleared_sum_zero {K : Type*} [CommRing K] (xs : Fin 3 → K) :
    ∑ i, eval xs (cleared i) = 0 := by
  have h := check_sound zeroCircuit 11 64 [64] 0 cleared_check xs
  simpa [zeroCircuit, cleared, Fin.sum_univ_succ, eval] using h

theorem algebra {K : Type*} [Field K] (xs : Fin 3 → K)
    (hden : ∀ i, eval xs (denominators i) ≠ 0)
    (hcommon : eval xs common ≠ 0) :
    ∑ i, eval xs (numerators i) / eval xs (denominators i) = 0 :=
  sum_eq_zero_of_cross xs numerators denominators cleared common hden hcommon
    (cross_zero xs) (cleared_sum_zero xs)

#print axioms algebra
end JonesRec.Ore.Check.A811Component3Residual.C3ZROW10_C10


/-! Exported scalar quotient algebra, C3ZROW10 coordinate 11.
Portable input SHA256: f09e081f77e57db3f019ca62cd5065a87b399d97e003f0eff7162876fe6c4876
Formal variable order: .
No sequence annihilation or boundary assertion follows from this module. -/
namespace JonesRec.Ore.Check.A811Component3Residual.C3ZROW10_C11
open Recon.PolynomialCircuit Recon.ClearedRationalIdentity
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000000

def p0 : Expr 0 := (.int 1)
def p1 : Expr 0 := (.int 0)

def numerators : Fin 6 → Expr 0 := ![p1, p1, p1, p1, p1, p1]
def denominators : Fin 6 → Expr 0 := ![p0, p0, p0, p0, p0, p0]
def cleared : Fin 6 → Expr 0 := ![p1, p1, p1, p1, p1, p1]
def common : Expr 0 := p0
def zeroCircuit : Expr 0 := (.add p1 (.add p1 (.add p1 (.add p1 (.add p1 (.add p1 (.int 0)))))))

theorem cleared_check : check zeroCircuit 1 2 [2] 0 = true := by
  decide

theorem cross_zero {K : Type*} [CommRing K] (xs : Fin 0 → K) :
    ∀ i, eval xs (crossTerm (numerators i) (denominators i) common (cleared i)) = 0 := by
  intro i
  fin_cases i
  · exact check_sound _ 1 2 [2] 0 (by decide) xs
  · exact check_sound _ 1 2 [2] 0 (by decide) xs
  · exact check_sound _ 1 2 [2] 0 (by decide) xs
  · exact check_sound _ 1 2 [2] 0 (by decide) xs
  · exact check_sound _ 1 2 [2] 0 (by decide) xs
  · exact check_sound _ 1 2 [2] 0 (by decide) xs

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
end JonesRec.Ore.Check.A811Component3Residual.C3ZROW10_C11


/-! Exported scalar quotient algebra, C3ZROW10 coordinate 12.
Portable input SHA256: f09e081f77e57db3f019ca62cd5065a87b399d97e003f0eff7162876fe6c4876
Formal variable order: .
No sequence annihilation or boundary assertion follows from this module. -/
namespace JonesRec.Ore.Check.A811Component3Residual.C3ZROW10_C12
open Recon.PolynomialCircuit Recon.ClearedRationalIdentity
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000000

def p0 : Expr 0 := (.int 1)
def p1 : Expr 0 := (.int 0)

def numerators : Fin 6 → Expr 0 := ![p1, p1, p1, p1, p1, p1]
def denominators : Fin 6 → Expr 0 := ![p0, p0, p0, p0, p0, p0]
def cleared : Fin 6 → Expr 0 := ![p1, p1, p1, p1, p1, p1]
def common : Expr 0 := p0
def zeroCircuit : Expr 0 := (.add p1 (.add p1 (.add p1 (.add p1 (.add p1 (.add p1 (.int 0)))))))

theorem cleared_check : check zeroCircuit 1 2 [2] 0 = true := by
  decide

theorem cross_zero {K : Type*} [CommRing K] (xs : Fin 0 → K) :
    ∀ i, eval xs (crossTerm (numerators i) (denominators i) common (cleared i)) = 0 := by
  intro i
  fin_cases i
  · exact check_sound _ 1 2 [2] 0 (by decide) xs
  · exact check_sound _ 1 2 [2] 0 (by decide) xs
  · exact check_sound _ 1 2 [2] 0 (by decide) xs
  · exact check_sound _ 1 2 [2] 0 (by decide) xs
  · exact check_sound _ 1 2 [2] 0 (by decide) xs
  · exact check_sound _ 1 2 [2] 0 (by decide) xs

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
end JonesRec.Ore.Check.A811Component3Residual.C3ZROW10_C12


/-! Exported scalar quotient algebra, C3ZROW10 coordinate 13.
Portable input SHA256: f09e081f77e57db3f019ca62cd5065a87b399d97e003f0eff7162876fe6c4876
Formal variable order: .
No sequence annihilation or boundary assertion follows from this module. -/
namespace JonesRec.Ore.Check.A811Component3Residual.C3ZROW10_C13
open Recon.PolynomialCircuit Recon.ClearedRationalIdentity
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000000

def p0 : Expr 0 := (.int 1)
def p1 : Expr 0 := (.int 0)

def numerators : Fin 6 → Expr 0 := ![p1, p1, p1, p1, p1, p1]
def denominators : Fin 6 → Expr 0 := ![p0, p0, p0, p0, p0, p0]
def cleared : Fin 6 → Expr 0 := ![p1, p1, p1, p1, p1, p1]
def common : Expr 0 := p0
def zeroCircuit : Expr 0 := (.add p1 (.add p1 (.add p1 (.add p1 (.add p1 (.add p1 (.int 0)))))))

theorem cleared_check : check zeroCircuit 1 2 [2] 0 = true := by
  decide

theorem cross_zero {K : Type*} [CommRing K] (xs : Fin 0 → K) :
    ∀ i, eval xs (crossTerm (numerators i) (denominators i) common (cleared i)) = 0 := by
  intro i
  fin_cases i
  · exact check_sound _ 1 2 [2] 0 (by decide) xs
  · exact check_sound _ 1 2 [2] 0 (by decide) xs
  · exact check_sound _ 1 2 [2] 0 (by decide) xs
  · exact check_sound _ 1 2 [2] 0 (by decide) xs
  · exact check_sound _ 1 2 [2] 0 (by decide) xs
  · exact check_sound _ 1 2 [2] 0 (by decide) xs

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
end JonesRec.Ore.Check.A811Component3Residual.C3ZROW10_C13


/-! Exported scalar quotient algebra, C3ZROW10 coordinate 14.
Portable input SHA256: f09e081f77e57db3f019ca62cd5065a87b399d97e003f0eff7162876fe6c4876
Formal variable order: .
No sequence annihilation or boundary assertion follows from this module. -/
namespace JonesRec.Ore.Check.A811Component3Residual.C3ZROW10_C14
open Recon.PolynomialCircuit Recon.ClearedRationalIdentity
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000000

def p0 : Expr 0 := (.int 1)
def p1 : Expr 0 := (.int 0)

def numerators : Fin 6 → Expr 0 := ![p1, p1, p1, p1, p1, p1]
def denominators : Fin 6 → Expr 0 := ![p0, p0, p0, p0, p0, p0]
def cleared : Fin 6 → Expr 0 := ![p1, p1, p1, p1, p1, p1]
def common : Expr 0 := p0
def zeroCircuit : Expr 0 := (.add p1 (.add p1 (.add p1 (.add p1 (.add p1 (.add p1 (.int 0)))))))

theorem cleared_check : check zeroCircuit 1 2 [2] 0 = true := by
  decide

theorem cross_zero {K : Type*} [CommRing K] (xs : Fin 0 → K) :
    ∀ i, eval xs (crossTerm (numerators i) (denominators i) common (cleared i)) = 0 := by
  intro i
  fin_cases i
  · exact check_sound _ 1 2 [2] 0 (by decide) xs
  · exact check_sound _ 1 2 [2] 0 (by decide) xs
  · exact check_sound _ 1 2 [2] 0 (by decide) xs
  · exact check_sound _ 1 2 [2] 0 (by decide) xs
  · exact check_sound _ 1 2 [2] 0 (by decide) xs
  · exact check_sound _ 1 2 [2] 0 (by decide) xs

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
end JonesRec.Ore.Check.A811Component3Residual.C3ZROW10_C14


/-! Exported scalar quotient algebra, C3ZROW10 coordinate 15.
Portable input SHA256: f09e081f77e57db3f019ca62cd5065a87b399d97e003f0eff7162876fe6c4876
Formal variable order: .
No sequence annihilation or boundary assertion follows from this module. -/
namespace JonesRec.Ore.Check.A811Component3Residual.C3ZROW10_C15
open Recon.PolynomialCircuit Recon.ClearedRationalIdentity
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000000

def p0 : Expr 0 := (.int 1)
def p1 : Expr 0 := (.int 0)

def numerators : Fin 6 → Expr 0 := ![p1, p1, p1, p1, p1, p1]
def denominators : Fin 6 → Expr 0 := ![p0, p0, p0, p0, p0, p0]
def cleared : Fin 6 → Expr 0 := ![p1, p1, p1, p1, p1, p1]
def common : Expr 0 := p0
def zeroCircuit : Expr 0 := (.add p1 (.add p1 (.add p1 (.add p1 (.add p1 (.add p1 (.int 0)))))))

theorem cleared_check : check zeroCircuit 1 2 [2] 0 = true := by
  decide

theorem cross_zero {K : Type*} [CommRing K] (xs : Fin 0 → K) :
    ∀ i, eval xs (crossTerm (numerators i) (denominators i) common (cleared i)) = 0 := by
  intro i
  fin_cases i
  · exact check_sound _ 1 2 [2] 0 (by decide) xs
  · exact check_sound _ 1 2 [2] 0 (by decide) xs
  · exact check_sound _ 1 2 [2] 0 (by decide) xs
  · exact check_sound _ 1 2 [2] 0 (by decide) xs
  · exact check_sound _ 1 2 [2] 0 (by decide) xs
  · exact check_sound _ 1 2 [2] 0 (by decide) xs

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
end JonesRec.Ore.Check.A811Component3Residual.C3ZROW10_C15
