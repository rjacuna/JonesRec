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
set_option maxRecDepth 100000

theorem coefficient3 (v N W : K)
    (hF : ∀ r, r ≠ 3 → factorValue v N (N^2) (W^2) r ≠ 0)
    (hq : v^2-1 ≠ 0) :
    K811Color2FirstAxisLiteral811.literal0 v N (N^2) (W^2) =
      -(∑ j : Fin 4, dividedFlux v N (N^2) (W^2) j * endpointIncident v N W j 3) -
      originalFlux v N (N^2) (W^2) (tailBits 3).1 (tailBits 3).2 +
      ∑ i : Fin 13, savedCoefficient v N (W^2) i * savedBasis v N (N^2) (W^2) i 3 := by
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
  have hp : v^6*N^4-1 ≠ 0 := by
    convert mul_ne_zero h5 h6 using 1 <;> ring
  have hpsq : 1-v^6*N^4*2+v^12*N^8 ≠ 0 := by
    convert pow_ne_zero 2 hp using 1 <;> ring
  have hOrig : originalFlux v N (N^2) (W^2) (tailBits 3).1 (tailBits 3).2 =
      Recon.PolynomialCircuit.eval ![v,N,N^2,W^2] K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p6 /
        K811Color2FirstAxisC3DenominatorGuards811.guardProduct v N (N^2) (W^2) 5 := by
    change Recon.PolynomialCircuit.eval ![v,N,N^2,W^2] (K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.originalNumeratorCircuits 5) /
      Recon.PolynomialCircuit.eval ![v,N,N^2,W^2] (K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.originalDenominatorCircuits 5) = _
    rw [K811Color2FirstAxisC3DenominatorGuards811.factorization]
    rfl
  rw [hOrig]
  simp only [Fin.sum_univ_succ,divided_joint_top_zero]
  simp [endpointIncident,Holonomic.ChannelLocalRational811.leafKExpanded,
    Holonomic.ChannelLocalRational811.nodeKExpanded,Holonomic.ChannelState811.upper,
    tailBits,savedBasis,literal0,literal1,savedCoefficient,
    dividedFlux,regularizedShift]
  rw [coefficientDenominator8_factor v N (N^2) (W^2),
    coefficientDenominator10_factor v N (N^2) (W^2),
    coefficientDenominator11_factor v N (N^2) (W^2),
    coefficientDenominator12_factor v N (N^2) (W^2),
    shiftedDenominator0_factor v N (N^2) (W^2),
    shiftedDenominator1_factor v N (N^2) (W^2),
    shiftedDenominator2_factor v N (N^2) (W^2)]
  have hd : K811Color2FirstAxisLiteral811.denominator0 v N (N^2) (W^2) =
      (v^4*N^2*N^2-1)*(v^6*N^2*N^2-1) := by
    unfold K811Color2FirstAxisLiteral811.denominator0
    ring
  simp only [K811Color2FirstAxisLiteral811.literal0,hd,
    K811Color2FirstAxisLiteral811.numerator0,
    K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p6,
    K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p6_chunk0,
    K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p6_chunk1,
    K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p6_chunk2,
    K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p6_chunk3,
    K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p6_chunk4,
    K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p6_chunk5,
    K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p6_chunk6,
    K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p6_chunk7,
    K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p6_chunk8,
    K811Color2FirstAxisC3DenominatorGuards811.guardProduct,
    Recon.PolynomialCircuit.eval,
    coefficientNumerator8,
    coefficientNumerator9,
    coefficientNumerator10,
    coefficientNumerator11,
    coefficientNumerator12,
    coefficientDenominator9,
    quotientNumerator0,
    quotientNumerator1,
    quotientNumerator2,
    quotientNumerator3,
    divisionWeight,
    literal2,literal4,literal5,factorValue,Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.cons_val]
  field_simp [h0,h1,h2,h4,h5,h6,h7,h8,h9,hq,hp,hpsq]
  ring_nf
  have hd0 : -1+v^4*N^4 ≠ 0 := by convert h0 using 1 <;> ring
  have hd0' : 1-v^4*N^4 ≠ 0 := by
    convert neg_ne_zero.mpr hd0 using 1 <;> ring
  have hd01 : 1-v^4*N^4-v^6*N^4+v^10*N^8 ≠ 0 := by
    convert mul_ne_zero h0 h1 using 1 <;> ring
  have hd4 : -1+v^2*N^2 ≠ 0 := by convert h4 using 1 <;> ring
  have hd4sq : 1-v^2*N^2*2+v^4*N^4 ≠ 0 := by
    convert pow_ne_zero 2 h4 using 1 <;> ring
  field_simp [hd0,hd0',hd01,hp,hpsq,hd4,hd4sq]
  ring

#print axioms coefficient3
end
end JonesRec.Skein.K811Color2MovingPoleEndpointCoefficients811
