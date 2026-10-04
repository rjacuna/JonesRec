import JonesRec.Skein.K811PhysicalTerminalActual12
import JonesRec.Holonomic.PhysicalCoupledRow174811
namespace JonesRec.Skein.K811PhysicalColorRowActual174
noncomputable section
variable {K : Type*} [Field K] [Algebra ℚ K]
set_option maxHeartbeats 0
/-- The immutable original first color row acts on actual finite coupled sources.
The actual interior and terminal coefficients are proved independently below their
finite box bounds; no source vanishing or annihilation premise is supplied. -/
theorem actual_literal_color_row (v : K) [Ore.QGeneric v]
    (hv : Transcendental ℚ v) (n k3 : ℕ) (h3 : k3≤n) :
    Holonomic.ThirdCoupledSource811.actualCoupled174 v (n+1) k3 0 =
      dotProduct
        (fun j => Recon.RationalCircuit.eval ![v,v^n,(v^k3)^2]
          (K811PhysicalOffset1Literals.originalInput j))
        (Holonomic.ThirdCoupledSource811.actualCoupled174 v n k3) := by
  have h := Holonomic.PhysicalCoupledRow174811.actual_color_row v hv n k3 h3
    (K811PhysicalColorRowLiterals.literalQuotient130 v (v^n) ((v^k3)^2))
    (fun k => Holonomic.PhysicalSecondPrimitiveData811.originalPrimitiveRow
      v (v^n) ((v^k)^2) ((v^k3)^2))
    (Holonomic.PhysicalSecondPrimitiveTopCoefficients811.canonicalTop12
      v (v^n) ((v^k3)^2))
    (K811PhysicalInteriorActual44.actual_interior44 v hv n k3)
    (K811PhysicalTerminalActual12.actual_terminal12 v hv n k3 h3)
  simp only [pow_zero,one_pow] at h
  rw [K811PhysicalColorRowLiterals.actual_color_row_literals v hv n k3 h3] at h
  exact h
#print axioms actual_literal_color_row
end
end JonesRec.Skein.K811PhysicalColorRowActual174
