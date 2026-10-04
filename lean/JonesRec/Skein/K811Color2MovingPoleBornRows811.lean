import JonesRec.Skein.K811Color2MovingPoleBornCompression811
import JonesRec.Holonomic.BornColorCompact811

/-! Rational coefficient rows for the compressed moving-pole born face.
The old lower source remains explicit, avoiding nonrational source ratios. -/
namespace JonesRec.Skein.K811Color2MovingPoleBornRows811
open QSeries Holonomic Holonomic.ThirdEndpointSource811
open K811Color2MovingPoleBornCompression811 K811Color2MovingPoleRetained811
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option autoImplicit false
set_option maxHeartbeats 2000000

def common (v N V : K) : K :=
  ThirdEndpointRational811.tailFraction v (v*N) (V^2) 0 * BornColorCompact811.outside v N (V^2)
def childCoefficient (v N : K) : K :=
  (v^2*N^2*(v^2-1)/(v^6*N^4-1)) / ((v*N)^2-1/(v^6*N^2))
def retainedRow (v N V : K) : Fin 11 → K :=
  (common v N V*v) • retainedCoefficient v N (V^2) +
    Pi.single 10 (common v N V*childCoefficient v N)
def lowerRow (v N V : K) : Fin 2 → K :=
  (common v N V*v/ThirdEndpointRational811.outside v N) • retainedLowerCoefficient v N V

private theorem row_algebra (a v o t : K) (ho : o≠0)
    (c x : Fin 11 → K) (d y : Fin 2 → K) :
    a*(v*(o*dotProduct c x+dotProduct d y)/o+x 10*t) =
      dotProduct ((a*v) • c + Pi.single 10 (a*t)) x +
      dotProduct ((a*v/o) • d) y := by
  classical
  simp only [add_dotProduct,smul_dotProduct,single_dotProduct,smul_eq_mul]
  field_simp [ho]
  <;> ring

/-- The complete born-face readout uses literal rational coefficient rows
and the existing old-color retained and lower sources. -/
theorem actual_rows (v : K) [Ore.QGeneric v] (n k : ℕ) (hk : k≤n) :
    compressedBornReadout v n k =
      dotProduct (retainedRow v (v^n) (v^k)) (born3Source v n k) +
      dotProduct (lowerRow v (v^n) (v^k))
        (fun r => RankFourPrimitiveBinding811.solverReduced v n k n (r,Boundary13State811.tailBits 3)) := by
  have ho := Born3SecondSource811.outside_ne_zero v n
  have hi : (qn v (2*(n : ℤ)+3))⁻¹ = v^2*(v^n)^2*(v^2-1)/(v^6*(v^n)^4-1) := by
    simpa only [one_div] using BornColorCompact811.reciprocal_top v n
  have hc : common v (v^n) (v^k) =
      ThirdEndpointTail811.weightedTail v (n+1) k 0 * BornPhysicalColor811.outsideColorRatio v n k := by
    rw [BornColorCompact811.actual_outside_ratio v n k hk,
      ThirdEndpointRational811.original_tail_at]
    simp only [common,pow_succ']
  have ht : 1/(qn v (2*(n : ℤ)+3)*K811Color2MovingPoleBoundaryReduction811.poleDenominator v n (n+1)) =
      childCoefficient v (v^n) := by
    simp only [childCoefficient,K811Color2MovingPoleBoundaryReduction811.poleDenominator,
      pow_succ',one_div,mul_inv_rev,hi,div_eq_mul_inv]
    ring
  have h := row_algebra (common v (v^n) (v^k)) v
    (ThirdEndpointTail811.outsideRatio v n) (childCoefficient v (v^n)) ho
    (retainedCoefficient v (v^n) ((v^k)^2)) (born3Source v n k)
    (retainedLowerCoefficient v (v^n) (v^k))
    (fun r => RankFourPrimitiveBinding811.solverReduced v n k n (r,Boundary13State811.tailBits 3))
  rw [ThirdEndpointRational811.outside_at] at h
  change _ = dotProduct (retainedRow v (v^n) (v^k)) (born3Source v n k) +
      dotProduct (lowerRow v (v^n) (v^k)) _ at h
  rw [← h, ← ThirdEndpointRational811.outside_at, hc, ← ht]
  unfold compressedBornReadout dotProduct
  ring

/-- The complete old second-index born face is now two rational row sums,
ready for the corresponding retained and lower finite-moment reductions. -/
theorem actual_born_face (v : K) [Ore.QGeneric v] (n : ℕ) :
    (∑ k ∈ Finset.range (n+1), compressedBornReadout v n k) =
      (∑ k ∈ Finset.range (n+1),
        dotProduct (retainedRow v (v^n) (v^k)) (born3Source v n k)) +
      ∑ k ∈ Finset.range (n+1),
        dotProduct (lowerRow v (v^n) (v^k))
          (fun r => RankFourPrimitiveBinding811.solverReduced v n k n (r,Boundary13State811.tailBits 3)) := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  exact actual_rows v n k (by have h := Finset.mem_range.mp hk; omega)

#print axioms actual_born_face
#print axioms actual_rows
end
end JonesRec.Skein.K811Color2MovingPoleBornRows811
