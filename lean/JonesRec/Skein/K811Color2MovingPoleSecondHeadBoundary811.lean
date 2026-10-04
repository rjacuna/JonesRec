import JonesRec.Skein.K811Color2MovingPoleSecondHead811
import JonesRec.Holonomic.PhysicalSecondPrimitiveTop811

/-! Finite head-supported rows have zero regularized future contraction by support.
Singular coefficient products still require cancellation before evaluation. -/
namespace JonesRec.Skein.K811Color2MovingPoleSecondHeadBoundary811
open Holonomic PhysicalSecondPrimitiveTop811 LowerSymmetryFutureSource811
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option autoImplicit false

theorem head_inactive (j : Fin 11) (d : Fin 4) (hd : d<2) : ¬ active (j,d) := by
  unfold active volumeActive
  fin_cases d <;> simp_all [Boundary13State811.tailBits]

/-- Every head column vanishes at the regularized future boundary, for all
third indices. This is actual source support, not a residue-zero assumption. -/
theorem actual_head_future_zero (v : K) [Ore.QGeneric v] (n k3 : ℕ)
    (j : Fin 11) (d : Fin 4) (hd : d<2) :
    regularizedSource44 v n (n+1) k3 (finProdFinEquiv (j,d)) = 0 := by
  have he : (finProdFinEquiv : Fin 11 × Fin 4 ≃ Fin 44).symm
      (finProdFinEquiv (j,d)) = (j,d) :=
    (finProdFinEquiv : Fin 11 × Fin 4 ≃ Fin 44).symm_apply_apply (j,d)
  rw [actual_regularized_future,he,if_neg (head_inactive j d hd)]

/-- Any retained row supported on the two head tails contributes zero at the
future boundary. Its coefficients need no specialization or nonzero guards. -/
theorem actual_head_future_contraction (v : K) [Ore.QGeneric v] (n k3 : ℕ)
    (a : Fin 11 → K) :
    (∑ j : Fin 11, ∑ d : Fin 4,
      (if d<2 then a j else 0) *
        regularizedSource44 v n (n+1) k3 (finProdFinEquiv (j,d))) = 0 := by
  apply Finset.sum_eq_zero
  intro j _
  apply Finset.sum_eq_zero
  intro d _
  by_cases hd : d<2
  · rw [if_pos hd,actual_head_future_zero v n k3 j d hd,mul_zero]
  · rw [if_neg hd,zero_mul]

#print axioms actual_head_future_contraction
end
end JonesRec.Skein.K811Color2MovingPoleSecondHeadBoundary811
