import JonesRec.Recon.SparseBivariateCircuit
import Mathlib.Tactic.Ring

namespace JonesRec.Recon.SparseBivariateCircuitCheck
open PolynomialCircuit SparseBivariateCircuit

def data : Fin 4 → List (ℕ × List (ℕ × ℤ)) := ![
  [(1,[(0,1)]),(0,[(1,1)])],
  [(0,[(2,1)])], [(1,[(1,1)])], [(2,[(0,1)])]]

def circuit : Expr 4 := .add (.pow (.var 0) 2)
  (.add (.mul (.int (-1)) (.var 1))
    (.add (.mul (.int (-2)) (.var 2)) (.mul (.int (-1)) (.var 3))))

theorem checked_boxes : ∀ j, boxCheck 2 2 (data j) = true := by decide

theorem packed_zero :
    eval (fun j => SparseHornerPolynomial.nestedDenote 6 (data j)) circuit = 0 := by
  simp [circuit, data, eval, SparseHornerPolynomial.nestedDenote,
    SparseHornerPolynomial.denote, Polynomial.monomial_one_right_eq_X_pow]
  ring

theorem symbolic_zero : eval (fun j => denote (data j)) circuit = 0 := by
  apply zero_of_packed data circuit 5 (by decide) (fun _ _ => 2)
  · intro j i
    have h := degrees_of_boxCheck 2 2 (data j) (checked_boxes j)
    fin_cases i
    · exact h.1
    · exact h.2
  · decide
  · exact packed_zero

theorem any_ring_zero {R : Type*} [CommRing R] (W H : R) :
    eval (fun j => value W H (data j)) circuit = 0 :=
  value_zero_of_symbolic_zero data circuit symbolic_zero W H

/-- W^3-H aliases under W=T,H=T^3. The degree box is essential. -/
def aliasData : List (ℕ × List (ℕ × ℤ)) := [(1,[(0,-1)]),(0,[(3,1)])]

theorem alias_packed_zero : SparseHornerPolynomial.nestedDenote 3 aliasData = 0 := by
  simp [aliasData, SparseHornerPolynomial.nestedDenote, SparseHornerPolynomial.denote,
    Polynomial.monomial_one_right_eq_X_pow]

theorem alias_box_rejected : boxCheck 1 1 aliasData = false := by decide

theorem alias_symbolic_nonzero : denote aliasData ≠ 0 := by
  intro h
  have he := congrArg (MvPolynomial.eval₂Hom (Int.castRingHom ℤ) ![0,1]) h
  change MvPolynomial.eval₂ (Int.castRingHom ℤ) ![0,1] (denote aliasData) = 0 at he
  rw [SparseBivariateCircuit.eval_denote] at he
  norm_num [aliasData, value, innerValue] at he

#print axioms symbolic_zero
#print axioms any_ring_zero
#print axioms alias_symbolic_nonzero
end JonesRec.Recon.SparseBivariateCircuitCheck
