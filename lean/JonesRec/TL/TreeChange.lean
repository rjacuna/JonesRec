import JonesRec.TL.TetMain
import JonesRec.Engine.SixJFacts
import JonesRec.Engine.SigmaPower

/-!
# Change of tree basis: a map diagonal on the e-trees acts by `SigmaPower.sigma` on the y-trees (plan §3.6, F6)

* `basis_change`: abstract linear algebra over any module. If `y = U e` (row convention) and the 6j inverse relation
  `Uᵀ D U G = 1` holds, a linear map diagonal on `e` with eigenvalues `t` has matrix
  `SigmaPower.sigma U D G t = U diag(t·G) Uᵀ diag(D)` on `y`, in row convention
  (`φ (y i) = ∑ i', σ i i' • y i'`).
* **`sigma_vY`**: the instance with `U = sixjRec`, `D = normD`, `G = normG`, `y = vY`, `e = vE` and
  `φ = T.compL C`, at every generic `A` (`recouple_of_TL_tet` + `sixjRec_eq_generic` + `sixj_inverse_generic`).

Independent of every crossing lemma.
-/

namespace JonesRec
namespace TLC

universe u

namespace TLCat

variable {K : Type*} [Field K] (T : TLCat.{u} K)

/-- Abstract change of basis (any module; no `T`). -/
theorem basis_change {M : Type*} [AddCommGroup M] [Module K M] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι K) (D G : ι → K) (hinv : U.transpose * Matrix.diagonal D * U * Matrix.diagonal G = 1)
    (y e : ι → M) (hy : ∀ i, y i = ∑ k, U i k • e k) (φ : M →ₗ[K] M) (t : ι → K)
    (hφ : ∀ k, φ (e k) = t k • e k) (i : ι) :
    φ (y i) = ∑ i', SigmaPower.sigma U D G t i i' • y i' := by
  -- the left inverse `W` of `U`
  set W : Matrix ι ι K := Matrix.diagonal G * U.transpose * Matrix.diagonal D with hW
  have hUW : U * W = 1 := by
    have h2 : (U.transpose * Matrix.diagonal D) * (U * Matrix.diagonal G) = 1 := by
      rw [← hinv]; simp only [Matrix.mul_assoc]
    have h3 := mul_eq_one_comm.1 h2
    rw [hW]; simpa only [Matrix.mul_assoc] using h3
  have hWU : W * U = 1 := mul_eq_one_comm.1 hUW
  -- the e-trees in terms of the y-trees
  have he : ∀ k, e k = ∑ i, W k i • y i := by
    intro k
    simp only [hy, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul]
    have hc : ∀ l, ∑ i, W k i * U i l = (1 : Matrix ι ι K) k l := fun l => by
      rw [← hWU, Matrix.mul_apply]
    simp only [hc, Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
      Finset.mem_univ, if_true]
  -- `σ = U diag(t) W`
  have hs : SigmaPower.sigma U D G t = U * Matrix.diagonal t * W := by
    unfold SigmaPower.sigma
    rw [hW, show (Matrix.diagonal fun e => t e * G e) = Matrix.diagonal t * Matrix.diagonal G from
      (Matrix.diagonal_mul_diagonal _ _).symm]
    simp only [Matrix.mul_assoc]
  rw [hy i, map_sum]
  simp only [map_smul, hφ]
  simp only [he, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i' _ => ?_
  rw [← Finset.sum_smul, hs, Matrix.mul_apply]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_diagonal]
  ring

variable [DecidableEq K]

/-- **A map diagonal on the e-trees `vE` acts on the y-trees `vY` by the engine's dense generator**
`SigmaPower.sigma (sixjRec) normD normG t`, in row convention, at every generic `A`. -/
theorem sigma_vY (D : Dagger T) (hδ0 : T.δ ≠ 0) (A : K) (hA : A ≠ 0)
    (h4 : A ^ (2 : ℤ) - A ^ (-2 : ℤ) ≠ 0) (hδA : T.δ = -(A ^ (2 : ℤ) + A ^ (-2 : ℤ))) {L : ℕ}
    (hg : QSeries.Generic (A ^ 2) L) (n j : ℕ) (hL : 6 * (2 * n + j) + 8 ≤ L) (hj : j ≤ 3 * n)
    (hΔ : ∀ k ≤ 3 * n, JW.Δ T.δ k ≠ 0) (C : T.End (n + n + n)) (t : Fin (Engine.dim n j) → K)
    (hC : ∀ k, T.comp C (T.vE hδ0 n n j ((Engine.channels n j).get k)) =
      t k • T.vE hδ0 n n j ((Engine.channels n j).get k)) (i : Fin (Engine.dim n j)) :
    T.comp C (T.vY n n j ((Engine.channels n j).get i)) =
      ∑ i', SigmaPower.sigma (Engine.sixjRec A n j) (Engine.normD A n j) (Engine.normG A n j) t i i' •
        T.vY n n j ((Engine.channels n j).get i') := by
  have hU := T.recouple_of_TL_tet D hδ0 A hA h4 hδA n j hj hΔ
  rw [← Table.sixjRec_eq_generic A hA hg n j hL] at hU
  exact basis_change _ _ _ (Table.sixj_inverse_generic A hA hg n j hL) _ _ hU (T.compL C) t hC i

end TLCat
end TLC
end JonesRec

#print axioms JonesRec.TLC.TLCat.basis_change
#print axioms JonesRec.TLC.TLCat.sigma_vY
