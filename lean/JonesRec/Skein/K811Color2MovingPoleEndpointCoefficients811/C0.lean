import JonesRec.Skein.K811Color2MovingPoleEndpointCoefficients811.Core

namespace JonesRec.Skein.K811Color2MovingPoleEndpointCoefficients811
open K811Color2FirstAxisMovingPoleProducts811
open K811Color2FirstAxisMovingPoleRegularized811
open K811Color2FirstAxisSavedBasis811 K811Color2FirstAxisOriginalVector811
open K811Color2FirstAxisFactorDomain811
open Holonomic.Boundary13State811 (tailBits)
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 2000000

theorem coefficient0 (v N W : K)
    (hF : ∀ r, r ≠ 3 → factorValue v N (N^2) (W^2) r ≠ 0)
    (hq : v^2-1 ≠ 0) :
    K811Color2FirstAxisLiteral811.literal0 v N (N^2) (W^2) =
      -(∑ j : Fin 4, dividedFlux v N (N^2) (W^2) j * endpointIncident v N W j 0) -
      originalFlux v N (N^2) (W^2) (tailBits 0).1 (tailBits 0).2 +
      ∑ i : Fin 13, savedCoefficient v N (W^2) i * savedBasis v N (N^2) (W^2) i 0 := by
  have h0 := hF 0 (by decide)
  have h1 := hF 1 (by decide)
  have h2 := hF 2 (by decide)
  have h4 := hF 4 (by decide)
  have h5 := hF 5 (by decide)
  have h6 := hF 6 (by decide)
  have h7 := hF 7 (by decide)
  have h8 := hF 8 (by decide)
  have h9 := hF 9 (by decide)
  simp only [factorValue,Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.cons_val] at h0 h1 h2 h4 h5 h6 h7 h8 h9
  simp only [Fin.sum_univ_succ,divided_joint_top_zero]
  simp [endpointIncident,Holonomic.ChannelLocalRational811.leafKExpanded,
    Holonomic.ChannelLocalRational811.nodeKExpanded,Holonomic.ChannelState811.upper,
    tailBits,savedBasis,literal0,literal1,savedCoefficient,originalFlux,
    dividedFlux,regularizedShift]
  rw [coefficientDenominator0_factor v N (N^2) (W^2),
    coefficientDenominator1_factor v N (N^2) (W^2),
    shiftedDenominator0_factor v N (N^2) (W^2)]
  have hd : K811Color2FirstAxisLiteral811.denominator0 v N (N^2) (W^2) =
      (v^4*N^2*N^2-1)*(v^6*N^2*N^2-1) := by
    unfold K811Color2FirstAxisLiteral811.denominator0
    ring
  simp only [K811Color2FirstAxisLiteral811.literal0,hd,
    K811Color2FirstAxisLiteral811.numerator0,
    coefficientNumerator0,coefficientNumerator1,quotientNumerator0,
    divisionWeight,K811Color2FirstAxisMovingPole811.flux,
    literal2,factorValue,Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.cons_val]
  field_simp [h0,h1,h2,h4,h5,h6,h7,h8,h9,hq]
  ring_nf
  have hd0 : -1+v^4*N^4 ≠ 0 := by convert h0 using 1 <;> ring
  have hd0' : 1-v^4*N^4 ≠ 0 := by
    convert neg_ne_zero.mpr hd0 using 1 <;> ring
  have hd01 : 1-v^4*N^4-v^6*N^4+v^10*N^8 ≠ 0 := by
    convert mul_ne_zero h0 h1 using 1 <;> ring
  field_simp [hd0,hd0',hd01]
  ring

#print axioms coefficient0
end
end JonesRec.Skein.K811Color2MovingPoleEndpointCoefficients811
