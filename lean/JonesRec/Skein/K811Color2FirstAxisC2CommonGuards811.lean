import JonesRec.Skein.K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C2
import JonesRec.Skein.K811Color2FirstAxisFactorDomain811
namespace JonesRec.Skein.K811Color2FirstAxisC2CommonGuards811
open K811Color2FirstAxisFactorDomain811 Recon.PolynomialCircuit
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 2000000
set_option maxRecDepth 100000
def guardProduct (v N X Y : K) : Fin 1 → K := ![(1 : K) * (factorValue v N X Y 4)^1 * (factorValue v N X Y 5)^1 * (factorValue v N X Y 6)^1 * (factorValue v N X Y 2)^1 * (factorValue v N X Y 0)^1 * (factorValue v N X Y 1)^1]
theorem factorization (v N X Y : K) (r : Fin 1) :
    eval ![v,N,X,Y] K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C2.originalCommon = guardProduct v N X Y r := by
  fin_cases r
  · change eval ![v,N,X,Y] K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C2.p0 = (1 : K) * (factorValue v N X Y 4)^1 * (factorValue v N X Y 5)^1 * (factorValue v N X Y 6)^1 * (factorValue v N X Y 2)^1 * (factorValue v N X Y 0)^1 * (factorValue v N X Y 1)^1
    simp [K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C2.p0,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C2.p0_chunk0,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C2.p0_chunk1,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C2.p0_chunk2,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C2.p0_chunk3,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C2.p0_chunk4,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C2.p0_chunk5,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C2.p0_chunk6,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C2.p0_chunk7,eval,factorValue]
    all_goals ring
theorem original_nonzero (v N X Y : K)
    (hF : ∀ i, factorValue v N X Y i≠0) (r : Fin 1) :
    eval ![v,N,X,Y] K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C2.originalCommon≠0 := by
  rw [factorization v N X Y r]
  fin_cases r
  · change (1 : K) * (factorValue v N X Y 4)^1 * (factorValue v N X Y 5)^1 * (factorValue v N X Y 6)^1 * (factorValue v N X Y 2)^1 * (factorValue v N X Y 0)^1 * (factorValue v N X Y 1)^1≠0
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K)≠0) (pow_ne_zero 1 (hF 4))) (pow_ne_zero 1 (hF 5))) (pow_ne_zero 1 (hF 6))) (pow_ne_zero 1 (hF 2))) (pow_ne_zero 1 (hF 0))) (pow_ne_zero 1 (hF 1)))
theorem actual_nonzero (v : K) [Ore.QGeneric v] (n k1 k2 : ℕ)
    (h1 : k1<n) (h2 : k2≤n) (r : Fin 1) :
    eval ![v,v^n,(v^k1)^2,(v^k2)^2] K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C2.originalCommon≠0 :=
  original_nonzero _ _ _ _ (actual_factor_nonzero v n k1 k2 h1 h2) r
#print axioms factorization
#print axioms original_nonzero
#print axioms actual_nonzero
end
end JonesRec.Skein.K811Color2FirstAxisC2CommonGuards811
