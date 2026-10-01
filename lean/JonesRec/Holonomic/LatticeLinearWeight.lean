import JonesRec.Holonomic.GeneratingSourceLift

namespace JonesRec.Holonomic
variable {r : ℕ}

def latticeBasis (i : Fin r) : Index r := Pi.single i 1

theorem lattice_sum_basis (n : Index r) :
    (∑ i, n i • latticeBasis i) = n := by
  classical
  funext j
  simp [latticeBasis, Finset.sum_apply, Pi.single_apply, Pi.smul_apply]

/-- Every additive integer-lattice weight is supplied by finitely many
integer coefficients, so it can be absorbed into the geometric source. -/
theorem latticeWeight_eq (ψ : Index r →+ ℤ) (n : Index r) :
    ψ n = ∑ i, ψ (latticeBasis i) * n i := by
  nth_rw 1 [← lattice_sum_basis n]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul, Int.zsmul_eq_mul, mul_comm]

end JonesRec.Holonomic

#print axioms JonesRec.Holonomic.latticeWeight_eq
