import JonesRec.Skein.K811Color2FirstAxisFactorAway811
import JonesRec.Skein.K811Color2FirstAxisC1OriginalGuards811
import JonesRec.Skein.K811Color2FirstAxisC1DenominatorGuards811
import JonesRec.Skein.K811Color2FirstAxisC2OriginalGuards811
import JonesRec.Skein.K811Color2FirstAxisC2DenominatorGuards811
import JonesRec.Skein.K811Color2FirstAxisC3OriginalGuards811
import JonesRec.Skein.K811Color2FirstAxisC3DenominatorGuards811
namespace JonesRec.Skein.K811Color2FirstAxisUpper811
open Recon.PolynomialCircuit K811Color2FirstAxisFactorAway811
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 2000000
set_option maxRecDepth 100000
theorem numerator1_upper_zero (v N Y : K) :
    eval ![v,N,v^2*N^2,Y] (K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C1.originalNumeratorCircuits 5)=0 := by
  change eval ![v,N,v^2*N^2,Y] K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C1.p5=0
  simp [K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C1.p5,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C1.p5_chunk0,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C1.p5_chunk1,eval]
  all_goals ring
theorem actual_upper_denominator1_nonzero (v : K) [Ore.QGeneric v] (n k2 : ℕ)
    (h2 : k2≤n) :
    eval ![v,v^n,(v^(n+1))^2,(v^k2)^2] (K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C1.originalDenominatorCircuits 5)≠0 :=
  K811Color2FirstAxisC1DenominatorGuards811.original_nonzero _ _ _ _
    (actual_factor_nonzero_away v n (n+1) k2 (by omega) h2) 5
theorem actual_upper_preproduct1_nonzero (v : K) [Ore.QGeneric v] (n k2 : ℕ)
    (h2 : k2≤n) (r : Fin 21) :
    eval ![v,v^n,(v^(n+1))^2,(v^k2)^2] (K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C1.originalSourceFactorGuards r)≠0 :=
  K811Color2FirstAxisC1OriginalGuards811.original_nonzero _ _ _ _
    (actual_factor_nonzero_away v n (n+1) k2 (by omega) h2) r
theorem numerator2_upper_zero (v N Y : K) :
    eval ![v,N,v^2*N^2,Y] (K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C2.originalNumeratorCircuits 5)=0 := by
  change eval ![v,N,v^2*N^2,Y] K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C2.p5=0
  simp [K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C2.p5,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C2.p5_chunk0,eval]
  all_goals ring
theorem actual_upper_denominator2_nonzero (v : K) [Ore.QGeneric v] (n k2 : ℕ)
    (h2 : k2≤n) :
    eval ![v,v^n,(v^(n+1))^2,(v^k2)^2] (K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C2.originalDenominatorCircuits 5)≠0 :=
  K811Color2FirstAxisC2DenominatorGuards811.original_nonzero _ _ _ _
    (actual_factor_nonzero_away v n (n+1) k2 (by omega) h2) 5
theorem actual_upper_preproduct2_nonzero (v : K) [Ore.QGeneric v] (n k2 : ℕ)
    (h2 : k2≤n) (r : Fin 21) :
    eval ![v,v^n,(v^(n+1))^2,(v^k2)^2] (K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C2.originalSourceFactorGuards r)≠0 :=
  K811Color2FirstAxisC2OriginalGuards811.original_nonzero _ _ _ _
    (actual_factor_nonzero_away v n (n+1) k2 (by omega) h2) r
theorem numerator3_upper_zero (v N Y : K) :
    eval ![v,N,v^2*N^2,Y] (K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.originalNumeratorCircuits 5)=0 := by
  change eval ![v,N,v^2*N^2,Y] K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p6=0
  simp [K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p6,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p6_chunk0,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p6_chunk1,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p6_chunk2,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p6_chunk3,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p6_chunk4,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p6_chunk5,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p6_chunk6,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p6_chunk7,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p6_chunk8,eval]
  all_goals ring
theorem actual_upper_denominator3_nonzero (v : K) [Ore.QGeneric v] (n k2 : ℕ)
    (h2 : k2≤n) :
    eval ![v,v^n,(v^(n+1))^2,(v^k2)^2] (K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.originalDenominatorCircuits 5)≠0 :=
  K811Color2FirstAxisC3DenominatorGuards811.original_nonzero _ _ _ _
    (actual_factor_nonzero_away v n (n+1) k2 (by omega) h2) 5
theorem actual_upper_preproduct3_nonzero (v : K) [Ore.QGeneric v] (n k2 : ℕ)
    (h2 : k2≤n) (r : Fin 25) :
    eval ![v,v^n,(v^(n+1))^2,(v^k2)^2] (K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.originalSourceFactorGuards r)≠0 :=
  K811Color2FirstAxisC3OriginalGuards811.original_nonzero _ _ _ _
    (actual_factor_nonzero_away v n (n+1) k2 (by omega) h2) r
#print axioms numerator1_upper_zero
#print axioms actual_upper_denominator1_nonzero
#print axioms actual_upper_preproduct1_nonzero
#print axioms numerator2_upper_zero
#print axioms actual_upper_denominator2_nonzero
#print axioms actual_upper_preproduct2_nonzero
#print axioms numerator3_upper_zero
#print axioms actual_upper_denominator3_nonzero
#print axioms actual_upper_preproduct3_nonzero
end
end JonesRec.Skein.K811Color2FirstAxisUpper811
