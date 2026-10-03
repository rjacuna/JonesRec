import JonesRec.Holonomic.TargetClosureBornDiagonalLinear811
import JonesRec.Holonomic.TargetClosureBornDiagonalZero811
import JonesRec.Holonomic.TargetClosureBornDense811.R0Assembly
import JonesRec.Holonomic.TargetClosureBornDense811.R1Assembly
import JonesRec.Holonomic.TargetClosureBornDense811.R4Assembly
import JonesRec.Holonomic.TargetClosureBornDense811.R5Assembly
import JonesRec.Holonomic.TargetClosureBornDense811.R6Assembly
import JonesRec.Holonomic.TargetClosureBornDense811.R11Assembly
import JonesRec.Holonomic.TargetClosureBornDense811.R12Assembly
import JonesRec.Holonomic.TargetClosureBornDense811.R15Assembly
import JonesRec.Holonomic.TargetClosureBornDense811.R16Assembly
import JonesRec.Holonomic.TargetClosureBornDense811.R17Assembly

/-! Concrete 22-row born source bank, in portable-bank row order. Each
row is bound to the defining finite source, with both faces retained. -/
namespace JonesRec.Holonomic.TargetClosureBornAllSources811
open ActualMomentSource811 TargetClosureBornSource811
open scoped Matrix
noncomputable section

def row (n : ℕ) : Fin 22 → Fin 1319 → Scalar :=
  ![sourceRow (TargetClosureBornDense811.R0Assembly.coefficients v (v^n)) (TargetClosureBornDense811.R0Assembly.primitive v (v^n) 1) (TargetClosureBornDense811.R0Assembly.upper v (v^n)),
    sourceRow (TargetClosureBornDense811.R1Assembly.coefficients v (v^n)) (TargetClosureBornDense811.R1Assembly.primitive v (v^n) 1) (TargetClosureBornDense811.R1Assembly.upper v (v^n)),
    sourceRow (TargetClosureBornDiagonalLinear811.coefficientRow v (v^n) 0) (TargetClosureBornDiagonalLinear811.primitiveRow v (v^n) 1 0) (TargetClosureBornDiagonalLinear811.terminalRow v (v^n) 0),
    sourceRow (TargetClosureBornDiagonalLinear811.coefficientRow v (v^n) 1) (TargetClosureBornDiagonalLinear811.primitiveRow v (v^n) 1 1) (TargetClosureBornDiagonalLinear811.terminalRow v (v^n) 1),
    sourceRow (TargetClosureBornDense811.R4Assembly.coefficients v (v^n)) (TargetClosureBornDense811.R4Assembly.primitive v (v^n) 1) (TargetClosureBornDense811.R4Assembly.upper v (v^n)),
    sourceRow (TargetClosureBornDense811.R5Assembly.coefficients v (v^n)) (TargetClosureBornDense811.R5Assembly.primitive v (v^n) 1) (TargetClosureBornDense811.R5Assembly.upper v (v^n)),
    sourceRow (TargetClosureBornDense811.R6Assembly.coefficients v (v^n)) (TargetClosureBornDense811.R6Assembly.primitive v (v^n) 1) (TargetClosureBornDense811.R6Assembly.upper v (v^n)),
    sourceRow (TargetClosureBornDiagonalLinear811.coefficientRow v (v^n) 2) (TargetClosureBornDiagonalLinear811.primitiveRow v (v^n) 1 2) (TargetClosureBornDiagonalLinear811.terminalRow v (v^n) 2),
    sourceRow (TargetClosureBornDiagonalLinear811.coefficientRow v (v^n) 3) (TargetClosureBornDiagonalLinear811.primitiveRow v (v^n) 1 3) (TargetClosureBornDiagonalLinear811.terminalRow v (v^n) 3),
    sourceRow (TargetClosureBornDiagonalLinear811.coefficientRow v (v^n) 4) (TargetClosureBornDiagonalLinear811.primitiveRow v (v^n) 1 4) (TargetClosureBornDiagonalLinear811.terminalRow v (v^n) 4),
    sourceRow (TargetClosureBornDiagonalLinear811.coefficientRow v (v^n) 5) (TargetClosureBornDiagonalLinear811.primitiveRow v (v^n) 1 5) (TargetClosureBornDiagonalLinear811.terminalRow v (v^n) 5),
    sourceRow (TargetClosureBornDense811.R11Assembly.coefficients v (v^n)) (TargetClosureBornDense811.R11Assembly.primitive v (v^n) 1) (TargetClosureBornDense811.R11Assembly.upper v (v^n)),
    sourceRow (TargetClosureBornDense811.R12Assembly.coefficients v (v^n)) (TargetClosureBornDense811.R12Assembly.primitive v (v^n) 1) (TargetClosureBornDense811.R12Assembly.upper v (v^n)),
    sourceRow (TargetClosureBornDiagonalZero811.coefficientRow v (v^n) 0) (TargetClosureBornDiagonalZero811.primitiveRow v (v^n) 1 0) (TargetClosureBornDiagonalZero811.terminalRow v (v^n) 0),
    sourceRow (TargetClosureBornDiagonalZero811.coefficientRow v (v^n) 1) (TargetClosureBornDiagonalZero811.primitiveRow v (v^n) 1 1) (TargetClosureBornDiagonalZero811.terminalRow v (v^n) 1),
    sourceRow (TargetClosureBornDense811.R15Assembly.coefficients v (v^n)) (TargetClosureBornDense811.R15Assembly.primitive v (v^n) 1) (TargetClosureBornDense811.R15Assembly.upper v (v^n)),
    sourceRow (TargetClosureBornDense811.R16Assembly.coefficients v (v^n)) (TargetClosureBornDense811.R16Assembly.primitive v (v^n) 1) (TargetClosureBornDense811.R16Assembly.upper v (v^n)),
    sourceRow (TargetClosureBornDense811.R17Assembly.coefficients v (v^n)) (TargetClosureBornDense811.R17Assembly.primitive v (v^n) 1) (TargetClosureBornDense811.R17Assembly.upper v (v^n)),
    sourceRow (TargetClosureBornDiagonalZero811.coefficientRow v (v^n) 2) (TargetClosureBornDiagonalZero811.primitiveRow v (v^n) 1 2) (TargetClosureBornDiagonalZero811.terminalRow v (v^n) 2),
    sourceRow (TargetClosureBornDiagonalZero811.coefficientRow v (v^n) 3) (TargetClosureBornDiagonalZero811.primitiveRow v (v^n) 1 3) (TargetClosureBornDiagonalZero811.terminalRow v (v^n) 3),
    sourceRow (TargetClosureBornDiagonalZero811.coefficientRow v (v^n) 4) (TargetClosureBornDiagonalZero811.primitiveRow v (v^n) 1 4) (TargetClosureBornDiagonalZero811.terminalRow v (v^n) 4),
    sourceRow (TargetClosureBornDiagonalZero811.coefficientRow v (v^n) 5) (TargetClosureBornDiagonalZero811.primitiveRow v (v^n) 1 5) (TargetClosureBornDiagonalZero811.terminalRow v (v^n) 5)]

theorem actual_all_rows (frame future : Profile) (n : ℕ) (r : Fin 22) :
    dotProduct (row n r) (source1319 frame future n)=0 := by
  fin_cases r
  · simpa [row] using (TargetClosureBornDense811.R0Assembly.actual_serialized_row frame future n)
  · simpa [row] using (TargetClosureBornDense811.R1Assembly.actual_serialized_row frame future n)
  · simpa [row] using (TargetClosureBornDiagonalLinear811.actual_serialized_row frame future n 0)
  · simpa [row] using (TargetClosureBornDiagonalLinear811.actual_serialized_row frame future n 1)
  · simpa [row] using (TargetClosureBornDense811.R4Assembly.actual_serialized_row frame future n)
  · simpa [row] using (TargetClosureBornDense811.R5Assembly.actual_serialized_row frame future n)
  · simpa [row] using (TargetClosureBornDense811.R6Assembly.actual_serialized_row frame future n)
  · simpa [row] using (TargetClosureBornDiagonalLinear811.actual_serialized_row frame future n 2)
  · simpa [row] using (TargetClosureBornDiagonalLinear811.actual_serialized_row frame future n 3)
  · simpa [row] using (TargetClosureBornDiagonalLinear811.actual_serialized_row frame future n 4)
  · simpa [row] using (TargetClosureBornDiagonalLinear811.actual_serialized_row frame future n 5)
  · simpa [row] using (TargetClosureBornDense811.R11Assembly.actual_serialized_row frame future n)
  · simpa [row] using (TargetClosureBornDense811.R12Assembly.actual_serialized_row frame future n)
  · simpa [row] using (TargetClosureBornDiagonalZero811.actual_serialized_row frame future n 0)
  · simpa [row] using (TargetClosureBornDiagonalZero811.actual_serialized_row frame future n 1)
  · simpa [row] using (TargetClosureBornDense811.R15Assembly.actual_serialized_row frame future n)
  · simpa [row] using (TargetClosureBornDense811.R16Assembly.actual_serialized_row frame future n)
  · simpa [row] using (TargetClosureBornDense811.R17Assembly.actual_serialized_row frame future n)
  · simpa [row] using (TargetClosureBornDiagonalZero811.actual_serialized_row frame future n 2)
  · simpa [row] using (TargetClosureBornDiagonalZero811.actual_serialized_row frame future n 3)
  · simpa [row] using (TargetClosureBornDiagonalZero811.actual_serialized_row frame future n 4)
  · simpa [row] using (TargetClosureBornDiagonalZero811.actual_serialized_row frame future n 5)

theorem actual_matrix_rows (frame future : Profile) (n : ℕ) :
    (row n) *ᵥ source1319 frame future n = 0 := by
  funext r
  exact actual_all_rows frame future n r

#print axioms actual_all_rows
#print axioms actual_matrix_rows
end
end JonesRec.Holonomic.TargetClosureBornAllSources811
