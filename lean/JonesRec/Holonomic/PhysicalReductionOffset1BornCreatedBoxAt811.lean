import JonesRec.Holonomic.PhysicalReductionOffset1BornCreatedBox811
import JonesRec.Holonomic.ThirdSourceGuard811

namespace JonesRec.Holonomic.PhysicalReductionOffset1BornCreatedBoxAt811
noncomputable section
variable {K : Type*} [Field K] [Algebra ℚ K]

theorem actual_created_box_product_at (v : K) (hv : Transcendental ℚ v)
    (n k : ℕ) (hk : k ≤ n) :
    Recon.RationalCircuit.eval
      (PhysicalReductionOffset1BornCreatedBox811.xs v (v^n) (v^(2*k)))
      PhysicalReductionOffset1BornInteriorCoordinate0.node13 =
      ThirdEndpointRational811.tailFraction v (v*(v^n)) (v^(2*k)) 0 *
        BornPhysicalLiteral811.original0 v (v^n) (v^(2*k)) := by
  have hp := ThirdSourceGuard811.projection_regular_at v hv n k
  have h2 : v^4*(v^n)^2-1 ≠ 0 := by
    simpa [sub_eq_add_neg] using ThirdSourceGuard811.monomial_add_ne v hv 4 2 0 (by decide) (-1) n k
  have h3 : v^6*(v^n)^4-1 ≠ 0 := by
    simpa [sub_eq_add_neg] using ThirdSourceGuard811.monomial_add_ne v hv 6 4 0 (by decide) (-1) n k
  have hplus : v^4*(v^n)^2+1 ≠ 0 := by
    simpa using ThirdSourceGuard811.monomial_add_ne v hv 4 2 0 (by decide) 1 n k
  have hnext : v^10*(v^n)^4-1 ≠ 0 := by
    simpa [sub_eq_add_neg] using ThirdSourceGuard811.monomial_add_ne v hv 10 4 0 (by decide) (-1) n k
  have hmixed : v^4*(v^n)^2*v^(2*k)-1 ≠ 0 := by
    simpa [pow_mul,Nat.mul_comm,sub_eq_add_neg] using
      ThirdSourceGuard811.monomial_add_ne v hv 4 2 2 (by decide) (-1) n k
  have he := (ThirdSourceGuard811.transport_regular_at v hv (n+2) k (by omega)).endpoint
  have hmove : v^4*(v^n)^2-v^(2*k) ≠ 0 := by
    have heq : v^(2*k)-(v^(n+2))^2 = -(v^4*(v^n)^2-v^(2*k)) := by
      rw [pow_add]
      ring
    rw [heq] at he
    exact neg_ne_zero.mp he
  exact PhysicalReductionOffset1BornCreatedBox811.actual_created_box_product
    v (v^n) (v^(2*k)) hp.v_ne hp.N_ne h2 h3 hplus hnext hmixed hmove

#print axioms actual_created_box_product_at
end
end JonesRec.Holonomic.PhysicalReductionOffset1BornCreatedBoxAt811
