import JonesRec.TL.TetMain
import JonesRec.TL.Moves
import JonesRec.TL.TensorDagger
import JonesRec.TL.TensorGen
import JonesRec.TL.ThetaTensor

/-!
# The 6j table of the tensor model, unconditionally

The tensor model `Tensor.tensorCat A hA` (loop value `-(A² + A⁻²)`, `tensorCat_δ`) with its dagger
`Tensor.tensorDagger A hA`. With `tetNet_eq` (`TetMain.lean`) the tetrahedron hypothesis `hTet` of
`Moves.recouple_of_TL` is discharged, so the hypotheses are only genericity of `A`, stated in the engine's own
terms: `A ≠ 0`, the loop value `-(A² + A⁻²) ≠ 0`, and `[k] ≠ 0` for `1 ≤ k ≤ 3 n + 1` (that is,
`JW.Δ k = Engine.loop A k = (-1)^k [k + 1] ≠ 0` for `k ≤ 3 n`, by `Δ_eq_loop'`). The condition
`A² − A⁻² ≠ 0` that `Moves` asks for is not a separate hypothesis: it is implied by `[1] ≠ 0`
(`sub_ne_zero_of_qint_one`, since `Engine.qint A 1 = 0 / 0 = 0` when `A² = A⁻²`).

* `tetNet_tensor`: the tetrahedral net of the tensor model is `Engine.tet`;
* **`recouple_tensor`**: every y-tree of the tensor model is `Σ_k Engine.sixjDirect A n j i k • (e-tree k)`;
* `sixjDirect_tensor`: the engine's table is `KL.sixj` of the tensor model's `KL.Moves` instance.
-/

namespace JonesRec
namespace TLC

variable {K : Type*} [Field K]

theorem tensorCat_δ_ne (A : K) (hA : A ≠ 0) (hδ0 : -(A ^ (2 : ℤ) + A ^ (-2 : ℤ)) ≠ 0) :
    (Tensor.tensorCat A hA).δ ≠ 0 := by
  rw [Tensor.tensorCat_δ]; exact hδ0

/-- `[1] ≠ 0` forces `A² − A⁻² ≠ 0`: otherwise `[1] = (A² − A⁻²) / (A² − A⁻²) = 0 / 0 = 0`. -/
theorem sub_ne_zero_of_qint_one (A : K) (hq : Engine.qint A 1 ≠ 0) : A ^ (2 : ℤ) - A ^ (-2 : ℤ) ≠ 0 := by
  intro h; apply hq; unfold Engine.qint; rw [h]; simp

/-- `[k + 1] ≠ 0` for `k ≤ L` is `JW.Δ k ≠ 0` for `k ≤ L` in the tensor model. -/
theorem tensor_Δ_ne (A : K) (hA : A ≠ 0) (L : ℕ)
    (hq : ∀ k, 1 ≤ k → k ≤ L + 1 → Engine.qint A k ≠ 0) :
    ∀ k ≤ L, JW.Δ (Tensor.tensorCat A hA).δ k ≠ 0 := by
  intro k hk
  have h4 := sub_ne_zero_of_qint_one A (hq 1 le_rfl (by omega))
  rw [Δ_eq_loop' A hA h4 (Tensor.tensorCat_δ A hA) k, Engine.loop]
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (hq (k + 1) (by omega) (by omega))

/-- **The tetrahedral net of the tensor model is the engine's tetrahedron.** -/
theorem tetNet_tensor (A : K) (hA : A ≠ 0)
    (hδ0 : -(A ^ (2 : ℤ) + A ^ (-2 : ℤ)) ≠ 0) (a b e c d f : ℕ)
    (h1 : Engine.adm a d e = true) (h2 : Engine.adm b c e = true) (h3 : Engine.adm a b f = true)
    (h4' : Engine.adm c d f = true)
    (hq : ∀ k, 1 ≤ k → k ≤ max (max (a + d) (b + f + d)) (max (b + c) e) + 1 → Engine.qint A k ≠ 0) :
    (Tensor.tensorCat A hA).tetNet (tensorCat_δ_ne A hA hδ0) a b e c d f = Engine.tet A a b e c d f :=
  have h4 := sub_ne_zero_of_qint_one A (hq 1 le_rfl (by omega))
  (Tensor.tensorCat A hA).tetNet_eq A hA h4 (Tensor.tensorCat_δ A hA) _ a b e c d f h1 h2 h3 h4'
    (tensor_Δ_ne A hA _ hq)

/-- **The recoupling theorem of the tensor model, unconditionally**: for generic `A`, at the table's labels
(`x = n`, `z = j ≤ 3 n`), every y-tree is the combination of the e-trees with coefficients
`Engine.sixjDirect A n j`. -/
theorem recouple_tensor (A : K) (hA : A ≠ 0)
    (hδ0 : -(A ^ (2 : ℤ) + A ^ (-2 : ℤ)) ≠ 0) (n j : ℕ) (hj : j ≤ 3 * n)
    (hq : ∀ k, 1 ≤ k → k ≤ 3 * n + 1 → Engine.qint A k ≠ 0) (i : Fin (Engine.dim n j)) :
    (Tensor.tensorCat A hA).vY n n j ((Engine.channels n j).get i) =
      ∑ k, Engine.sixjDirect A n j i k •
        (Tensor.tensorCat A hA).vE (tensorCat_δ_ne A hA hδ0) n n j ((Engine.channels n j).get k) :=
  have h4 := sub_ne_zero_of_qint_one A (hq 1 le_rfl (by omega))
  (Tensor.tensorCat A hA).recouple_of_TL (Tensor.tensorDagger A hA) (tensorCat_δ_ne A hA hδ0) A hA h4
    (Tensor.tensorCat_δ A hA) n j hj (tensor_Δ_ne A hA _ hq)
    ((Tensor.tensorCat A hA).hTet_of_tetNet_eq (tensorCat_δ_ne A hA hδ0) A hA h4 (Tensor.tensorCat_δ A hA) n j
      (tensor_Δ_ne A hA _ hq)) i

/-- The engine's 6j table is `KL.sixj` of the tensor model's `KL.Moves` instance (no Tet hypothesis). -/
theorem sixjDirect_tensor (A : K) (hA : A ≠ 0)
    (hδ0 : -(A ^ (2 : ℤ) + A ^ (-2 : ℤ)) ≠ 0) (n j : ℕ) (hj : j ≤ 3 * n)
    (hq : ∀ k, 1 ≤ k → k ≤ 3 * n + 1 → Engine.qint A k ≠ 0) :
    Engine.sixjDirect A n j = Matrix.of (KL.sixj ((Tensor.tensorCat A hA).moves (Tensor.tensorDagger A hA)
      (tensorCat_δ_ne A hA hδ0) A hA (sub_ne_zero_of_qint_one A (hq 1 le_rfl (by omega)))
      (Tensor.tensorCat_δ A hA) n j hj (tensor_Δ_ne A hA _ hq)
      ((Tensor.tensorCat A hA).hTet_of_tetNet_eq (tensorCat_δ_ne A hA hδ0) A hA
        (sub_ne_zero_of_qint_one A (hq 1 le_rfl (by omega))) (Tensor.tensorCat_δ A hA) n j
        (tensor_Δ_ne A hA _ hq)))) :=
  (Tensor.tensorCat A hA).sixjDirect_of_TL (Tensor.tensorDagger A hA) (tensorCat_δ_ne A hA hδ0) A hA
    (sub_ne_zero_of_qint_one A (hq 1 le_rfl (by omega))) (Tensor.tensorCat_δ A hA) n j hj _ _

end TLC
end JonesRec

-- No `sorry`: each prints only Lean's standard axioms (or a subset).
#print axioms JonesRec.TLC.tetNet_tensor
#print axioms JonesRec.TLC.recouple_tensor
#print axioms JonesRec.TLC.sixjDirect_tensor
