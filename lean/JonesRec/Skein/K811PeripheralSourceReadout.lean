import JonesRec.Skein.K811PeripheralOrdering
import JonesRec.Skein.K811RaisingReadoutAll
import JonesRec.Holonomic.ThirdSourceReadout811

/-! Concrete actual peripheral coupon → selected physical source coordinate.
The actual all-color Jones/channel binding is already unconditional. Individual
source raising coefficients are not inferred from a scalar trace identity. -/
namespace JonesRec.Skein
open JonesRec.TLC
open scoped BigOperators
universe u

/-- The literal raising coupon binds to the actual 174-coordinate source,
at the next color and its complete finite box, including the bottom endpoint.
No source recurrence, row closure, certificate, or Ann premise is supplied. -/
theorem actual811_raising_physical_source (T : TLCat.{u} (RatFunc ℚ))
    (D : TLCat.Dagger T)
    (hδ : T.δ = -((RatFunc.X : RatFunc ℚ)^(2 : ℤ) +
      (RatFunc.X : RatFunc ℚ)^(-2 : ℤ))) (c : ℕ) :
    raisingFilteredReadout811 T RatFunc.X c =
      -((RatFunc.X : RatFunc ℚ)^(2 : ℤ)-(RatFunc.X : RatFunc ℚ)^(-2 : ℤ)) *
      ((RatFunc.X : RatFunc ℚ)^((2*c+2 : ℕ) : ℤ)-
        (RatFunc.X : RatFunc ℚ)^(-((2*c+2 : ℕ) : ℤ))) * JW.Δ T.δ (c+1) *
      (∑ k3 ∈ Finset.range (c+2),
        Holonomic.ThirdCoupledSource811.actualCoupled174 (RatFunc.X^2) (c+1) k3 0) := by
  rw [formal_actual811_raising_readout_all T D hδ c,
    Holonomic.ThirdSourceReadout811.jones_source_readout]

/-- The actual fundamental parallel has the two complete source-color
readouts. This is the concrete mixed-color representation at the readout. -/
theorem actual811_fundamental_physical_sources (T : TLCat.{u} (RatFunc ℚ))
    (D : TLCat.Dagger T)
    (hδ : T.δ = -((RatFunc.X : RatFunc ℚ)^(2 : ℤ) +
      (RatFunc.X : RatFunc ℚ)^(-2 : ℤ))) (n : ℕ) :
    zeroFramed811ParallelReadout T RatFunc.X (n+1) 1 =
      JW.Δ T.δ n * (∑ k3 ∈ Finset.range (n+1),
        Holonomic.ThirdCoupledSource811.actualCoupled174 (RatFunc.X^2) n k3 0) +
      JW.Δ T.δ (n+2) * (∑ k3 ∈ Finset.range (n+3),
        Holonomic.ThirdCoupledSource811.actualCoupled174 (RatFunc.X^2) (n+2) k3 0) := by
  rw [formal_actual811_fundamental_parallel T D hδ n]
  simp_rw [Holonomic.ThirdSourceReadout811.jones_source_readout]

/-- Ordered whole-bundle meridian/parallel readout on the literal source
coordinates; the coefficients retain their two distinct output colors. -/
theorem actual811_mixed_physical_sources (T : TLCat.{u} (RatFunc ℚ))
    (D : TLCat.Dagger T)
    (hδ : T.δ = -((RatFunc.X : RatFunc ℚ)^(2 : ℤ) +
      (RatFunc.X : RatFunc ℚ)^(-2 : ℤ))) (n : ℕ) :
    relativeMixedMeridianReadout811 T RatFunc.X n =
      -Engine.casimir RatFunc.X n * JW.Δ T.δ n *
        (∑ k3 ∈ Finset.range (n+1),
          Holonomic.ThirdCoupledSource811.actualCoupled174 (RatFunc.X^2) n k3 0) +
      -Engine.casimir RatFunc.X (n+2) * JW.Δ T.δ (n+2) *
        (∑ k3 ∈ Finset.range (n+3),
          Holonomic.ThirdCoupledSource811.actualCoupled174 (RatFunc.X^2) (n+2) k3 0) := by
  rw [formal_actual811_relative_mixed_jones T D hδ n]
  simp_rw [Holonomic.ThirdSourceReadout811.jones_source_readout]

#print axioms actual811_raising_physical_source
#print axioms actual811_fundamental_physical_sources
#print axioms actual811_mixed_physical_sources
end JonesRec.Skein
