import JonesRec.Holonomic.FirstK2RemainingRows811
import JonesRec.Holonomic.FirstK2RemainingSource811

/-! The original stored eight remaining second-index rows act on the actual
finite first-axis source. Their literal coefficients are specialized only on
the strict second-index domain; the third index may equal the endpoint.
No source transition, window identity, or annihilation is assumed. -/
namespace JonesRec.Holonomic.FirstK2RemainingBinding811
open QSeries QSeries.RacahNewton ThirdEndpointSource811
open FirstK2RemainingRows811 FirstK2RemainingSource811
open FirstK2CoefficientRecipes811
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]

theorem original_remaining_matrix_at (v : K) [Ore.QGeneric v]
    (n k2 k3 : ℕ) (h2 : k2 < n) (r : Fin 2) (t : Fin 4) (c : Fin 44) :
    originalRemaining v (v^n) ((v^k2)^2) ((v^k3)^2) r t c =
      remainingMatrix v n k2 k3 (r,t) (finProdFinEquiv.symm c) := by
  have hv : v ≠ 0 := Ore.QGeneric.ne_zero
  have h : ThirdSourceIndex811.Regular v (v^n) 1 ((v^k2)^2) := by
    simpa only [pow_zero,one_pow] using ThirdSourceIndex811.regular_at v n 0 k2 h2
  have hZ : (v^k3)^2 ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hv)
  have hQ : v^2*(v^n)^2-1 ≠ 0 := by
    simpa only [pow_add,pow_mul] using power_minus_ne v (2+n*2) (by omega)
  have hT : v^4*(v^n)^2-1 ≠ 0 := by
    simpa only [pow_add,pow_mul] using power_minus_ne v (4+n*2) (by omega)
  simpa only [targetEntry,remainingMatrix,FirstK2Lower811.tailMatrix] using
    original_remaining_binding v (v^n) ((v^k2)^2) ((v^k3)^2) h hZ hQ hT r t c

theorem actual_original_rows (v : K) [Ore.QGeneric v]
    (n k2 k3 : ℕ) (h2 : k2 < n) (r : Fin 2) (t : Fin 4) :
    source44Volume v n (k2+1) k3 (selectedVolumeIncident r) t =
      ∑ c : Fin 44, originalRemaining v (v^n) ((v^k2)^2) ((v^k3)^2) r t c *
        serializedSource44 v n k2 k3 c := by
  have he := congrFun (actual_remaining_k2 v n k2 k3 h2) (r,t)
  simp only [Matrix.mulVec,dotProduct] at he
  rw [he]
  simp_rw [original_remaining_matrix_at v n k2 k3 h2 r t]
  simp only [serializedSource44]
  exact Fintype.sum_equiv (finProdFinEquiv : Fin 11 × Fin 4 ≃ Fin 44) _ _
    (by intro jd; simp)

#print axioms original_remaining_matrix_at
#print axioms actual_original_rows
end
end JonesRec.Holonomic.FirstK2RemainingBinding811
