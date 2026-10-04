import JonesRec.Skein.K811Color2MovingPoleBornFixedReadout811

/-! Exact lower-endpoint bindings of the three stored nontrivial flux entries. -/
namespace JonesRec.Skein.K811Color2MovingPoleLowerFactors811
open Holonomic Recon.PolynomialCircuit
noncomputable section
variable {K : Type*} [Field K]
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

def lowerNumerator0 (v N Y : K) : K := -N^4*v^10*(v^2*N^2-1)*(v^4*N^2-1)*(Y-v^2*N^2)*(v^4*N^2+1)
theorem lower_numerator0 (v N Y : K) :
    eval ![v,N,1,Y] (K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C1.originalNumeratorCircuits 5) = lowerNumerator0 v N Y := by
  simp [K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C1.originalNumeratorCircuits,
    K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C1.p5,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C1.p5_chunk0,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C1.p5_chunk1,eval,lowerNumerator0]
  <;> ring

def lowerDenominator0 (v N Y : K) : K := -(v^4*N^2-1)*(v^6*N^4-1)*(Y-v^4*N^2)
theorem lower_denominator0 (v N Y : K) :
    eval ![v,N,1,Y] (K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C1.originalDenominatorCircuits 5) = lowerDenominator0 v N Y := by
  simp [K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C1.originalDenominatorCircuits,
    K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C1.p11,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C1.p11_chunk0,eval,lowerDenominator0]
  <;> ring

def lowerNumerator1 (v N Y : K) : K := N^2*v^6*(v^2*N^2-1)*(v^4*N^2-1)*(v^6*N^4-v^4*N^2-1)
theorem lower_numerator1 (v N Y : K) :
    eval ![v,N,1,Y] (K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C2.originalNumeratorCircuits 5) = lowerNumerator1 v N Y := by
  simp [K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C2.originalNumeratorCircuits,
    K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C2.p5,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C2.p5_chunk0,eval,lowerNumerator1]
  <;> ring

def lowerDenominator1 (v N Y : K) : K := -(v^4*N^2-1)*(v^6*N^4-1)*(Y-v^4*N^2)
theorem lower_denominator1 (v N Y : K) :
    eval ![v,N,1,Y] (K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C2.originalDenominatorCircuits 5) = lowerDenominator1 v N Y := by
  simp [K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C2.originalDenominatorCircuits,
    K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C2.p12,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C2.p12_chunk0,eval,lowerDenominator1]
  <;> ring

def lowerNumerator2 (v N Y : K) : K := -N^6*v^14*(v^2*N^2-1)^2*(v^4*N^2-1)*(Y+1-v^6*N^4-v^2*N^2)*(v^6*N^4-v^4*N^2-1)
theorem lower_numerator2 (v N Y : K) :
    eval ![v,N,1,Y] (K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.originalNumeratorCircuits 5) = lowerNumerator2 v N Y := by
  simp [K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.originalNumeratorCircuits,
    K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p6,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p6_chunk0,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p6_chunk1,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p6_chunk2,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p6_chunk3,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p6_chunk4,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p6_chunk5,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p6_chunk6,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p6_chunk7,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p6_chunk8,eval,lowerNumerator2]
  <;> ring

def lowerDenominator2 (v N Y : K) : K := -(v^4*N^2-1)*(v^6*N^4-1)^3*(Y-v^4*N^2)*(v^4*N^2+1)
theorem lower_denominator2 (v N Y : K) :
    eval ![v,N,1,Y] (K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.originalDenominatorCircuits 5) = lowerDenominator2 v N Y := by
  simp [K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.originalDenominatorCircuits,
    K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p16,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p16_chunk0,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p16_chunk1,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p16_chunk2,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p16_chunk3,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p16_chunk4,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p16_chunk5,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p16_chunk6,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p16_chunk7,eval,lowerDenominator2]
  <;> ring

def compactFlux (v N Y : K) : Fin 2 → Fin 2 → K :=
  ![![K811Color2FirstAxisMovingPole811.flux v N 1 Y,
      lowerNumerator0 v N Y/lowerDenominator0 v N Y],
    ![lowerNumerator1 v N Y/lowerDenominator1 v N Y,
      lowerNumerator2 v N Y/lowerDenominator2 v N Y]]

theorem original_lower_flux (v N Y : K) (i j : Fin 2) :
    K811Color2FirstAxisOriginalVector811.originalFlux v N 1 Y i j=compactFlux v N Y i j := by
  fin_cases i <;> fin_cases j <;>
    simp [K811Color2FirstAxisOriginalVector811.originalFlux,compactFlux,
      lower_numerator0,lower_denominator0,lower_numerator1,lower_denominator1,
      lower_numerator2,lower_denominator2]

#print axioms original_lower_flux
end
end JonesRec.Skein.K811Color2MovingPoleLowerFactors811
