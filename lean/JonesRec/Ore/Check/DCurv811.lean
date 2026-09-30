import JonesRec.Ore.Check.DCurv811Charpoly
import JonesRec.Ore.Check.DCurv811F5
import JonesRec.Ore.Check.DCurv811G5

/-!
# The d-curvature certificate for `R(8_11)` at `(p, x₀, d) = (89, 19, 11)`

`M` is the scaled d-curvature matrix `Φ₀(19) = C₀(19) C₀(2·19) ⋯ C₀(2^10·19)` of `R(8_11)` over `𝔽_89`
(`JonesRec/Ore/Check/DCurv811Data.lean`; that it is this product is not proved in Lean yet).  Its characteristic
polynomial is `(X + 47)² f₅ g₅` with `f₅`, `g₅` irreducible (`M_charpoly`, `f5_irreducible`, `g5_irreducible`), so
the degree of every divisor is a subset sum of `(1, 1, 5, 5)`: `0, 1, 2, 5, 6, 7, 10, 11, 12`.

**Headlines** (namespace `JonesRec.Ore.Check.DCurv811`).
* `no_divisor_of_degree`: no divisor of `charpoly M` has degree `3`, `4`, `8` or `9`.
* `no_divisor_of_not_mem`: the same for every `k` outside the subset sums, in the form of the certificate
  hypothesis `hcert` of `no_rightFactor_of_dcurv` (`JonesRec/Ore/DCurvGlue.lean`).  With the data layer
  (`R(8_11)` over `ℚ`, `M = ∏ C0L 89 r 12 (2ⁱ · 19)`), it excludes right factors of `R(8_11)` of orders `3`, `4`, `8`
  and `9`.
-/

namespace JonesRec.Ore.Check.DCurv811

open Polynomial JonesRec.Ore JonesRec.Ore.CertFp

/-- `charpoly M` as a product of irreducibles with multiplicities. -/
theorem M_charpoly_factored :
    M.charpoly = C 1 * ([(f1, 2), (f5, 1), (g5, 1)].map fun pm => pm.1 ^ pm.2).prod := by
  rw [M_charpoly]; simp [mul_assoc]

theorem factors_irreducible : ∀ pm ∈ [(f1, 2), (f5, 1), (g5, 1)], Irreducible pm.1 := by
  intro pm hpm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
  rcases hpm with rfl | rfl | rfl
  · unfold f1; exact irreducible_of_degree_eq_one (by rw [degree_X_add_C])
  · exact f5_irreducible
  · exact g5_irreducible

/-- **No divisor of `charpoly M` has a degree outside the subset sums of `(1, 1, 5, 5)`.** -/
theorem no_divisor_of_not_mem {k : ℕ} (hk : k ∉ subsetSums [(1, 2), (5, 1), (5, 1)]) :
    ∀ Dv : (ZMod 89)[X], Dv ∣ M.charpoly → Dv.natDegree ≠ k := by
  refine natDegree_ne_of_not_mem_subsetSums _ _ _ M_charpoly_factored factors_irreducible
    (Matrix.charpoly_monic M).ne_zero ?_
  simpa only [List.map, f1_deg, f5_deg, g5_deg] using hk

/-- **The exclusion at `(p, x₀) = (89, 19)`**: no divisor of `charpoly Φ₀(x₀)` has degree `3`, `4`, `8` or `9`. -/
theorem no_divisor_of_degree (Dv : (ZMod 89)[X]) (hD : Dv ∣ M.charpoly) :
    Dv.natDegree ≠ 3 ∧ Dv.natDegree ≠ 4 ∧ Dv.natDegree ≠ 8 ∧ Dv.natDegree ≠ 9 :=
  ⟨no_divisor_of_not_mem (by decide) Dv hD, no_divisor_of_not_mem (by decide) Dv hD,
    no_divisor_of_not_mem (by decide) Dv hD, no_divisor_of_not_mem (by decide) Dv hD⟩

end JonesRec.Ore.Check.DCurv811
