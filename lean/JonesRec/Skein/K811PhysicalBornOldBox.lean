import JonesRec.Holonomic.BornPhysicalLiteral811
import JonesRec.Holonomic.PhysicalReductionOffset1BornCreatedBoxAt811

/-! The actual next-color Born readout, split into its complete old box and
the genuine newly created endpoint. The endpoint is retained explicitly;
no BornD transport or annihilation hypothesis is supplied. -/
namespace JonesRec.Skein.K811PhysicalBornOldBox
open Holonomic Holonomic.ThirdEndpointSource811
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K]

def oldBoxRow (v : K) (n k : ℕ) (i : Fin 11) : K :=
  ThirdEndpointRational811.tailFraction v (v * v^n) ((v^k)^2) 0 *
    BornPhysicalLiteral811.originalRow v (v^n) ((v^k)^2) i

def oldBoxContribution (v : K) (n : ℕ) : K :=
  ∑ k ∈ Finset.range (n+1), dotProduct (oldBoxRow v n k) (born3Source v n k)

def nextColorReadout (v : K) (n : ℕ) : K :=
  ∑ k ∈ Finset.range (n+2),
    ThirdEndpointRational811.tailFraction v (v * v^n) ((v^k)^2) 0 *
      born3Source v (n+1) k 0

def createdEndpoint (v : K) (n : ℕ) : K :=
  ThirdEndpointRational811.tailFraction v (v * v^n) ((v^(n+1))^2) 0 *
    born3Source v (n+1) (n+1) 0

theorem actual_old_box_term (v : K) [Ore.QGeneric v] (n k : ℕ) (hk : k ≤ n) :
    dotProduct (oldBoxRow v n k) (born3Source v n k) =
      ThirdEndpointRational811.tailFraction v (v * v^n) ((v^k)^2) 0 *
        born3Source v (n+1) k 0 := by
  rw [BornPhysicalLiteral811.actual_source_row v n k hk]
  simp only [dotProduct, oldBoxRow, mul_assoc, Finset.mul_sum]

theorem actual_next_color_box (v : K) [Ore.QGeneric v] (n : ℕ) :
    nextColorReadout v n = oldBoxContribution v n + createdEndpoint v n := by
  unfold nextColorReadout oldBoxContribution createdEndpoint
  rw [show n+2=(n+1)+1 by omega, Finset.sum_range_succ]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  exact (actual_old_box_term v n k (by simpa using hk)).symm

variable [Algebra ℚ K]

/-- The saved coefficient-zero input is the coefficient of the actual full
old-box row, on every old-box index including k=n. -/
theorem original_input13_binding_at (v : K) (hv : Transcendental ℚ v)
    (n k : ℕ) (hk : k ≤ n) :
    Recon.RationalCircuit.eval ![v, v^n, v^(2*k)]
      PhysicalReductionOffset1BornInteriorCoordinate0.node13 = oldBoxRow v n k 0 := by
  simpa [oldBoxRow, BornPhysicalLiteral811.originalRow,
    PhysicalReductionOffset1BornCreatedBox811.xs, ← pow_mul, Nat.mul_comm] using
    PhysicalReductionOffset1BornCreatedBoxAt811.actual_created_box_product_at v hv n k hk

#print axioms actual_old_box_term
#print axioms actual_next_color_box
#print axioms original_input13_binding_at
end
end JonesRec.Skein.K811PhysicalBornOldBox
