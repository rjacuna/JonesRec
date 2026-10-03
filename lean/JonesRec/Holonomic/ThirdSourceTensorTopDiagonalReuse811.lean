import JonesRec.Holonomic.ThirdSourceTensorCanonicalBinding811

/-! Six actual incident diagonals share the same top multiplier. This exact
structural identity reuses both primitive kinds and both leaf coordinates. -/
namespace JonesRec.Holonomic.ThirdSourceTensorTopDiagonalReuse811
open ThirdSourceTensorCanonicalBinding811
noncomputable section
variable {K : Type*} [Field K]

def diagonalNode : Fin 6 → Fin 11 := ![2,3,7,8,9,10]
def diagonalCore (family : Fin 6) (leaf : Fin 2) : Fin 22 :=
  finProdFinEquiv (diagonalNode family,leaf)

theorem actual_diagonal_weight (kind : Fin 2) (family : Fin 6) (leaf : Fin 2)
    (v N Y Z : K) :
    coreWeight kind v N Y Z (diagonalCore family leaf) (diagonalCore family leaf) =
      coreWeight kind v N Y Z (diagonalCore 0 leaf) (diagonalCore 0 leaf) := by
  fin_cases family <;> fin_cases leaf <;> rfl

#print axioms actual_diagonal_weight
end
end JonesRec.Holonomic.ThirdSourceTensorTopDiagonalReuse811
