import JonesRec.Skein.K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C1
import JonesRec.Skein.K811Color2FirstAxisFactorDomain811
namespace JonesRec.Skein.K811Color2FirstAxisC1OriginalGuards811
open K811Color2FirstAxisFactorDomain811 Recon.PolynomialCircuit
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 2000000
set_option maxRecDepth 100000
def guardProduct (v N X Y : K) : Fin 21 → K := ![(1 : K) * (factorValue v N X Y 0)^1 * (factorValue v N X Y 1)^1, (-1 : K) * (factorValue v N X Y 2)^1 * (factorValue v N X Y 1)^1, (-1 : K) * (factorValue v N X Y 3)^1 * (factorValue v N X Y 4)^1 * (factorValue v N X Y 5)^1 * (factorValue v N X Y 6)^1 * (factorValue v N X Y 0)^1, (-1 : K) * (factorValue v N X Y 5)^1 * (factorValue v N X Y 6)^1 * (factorValue v N X Y 2)^1 * (factorValue v N X Y 1)^1, (-1 : K) * (factorValue v N X Y 3)^1 * (factorValue v N X Y 4)^1, (-1 : K) * (factorValue v N X Y 5)^1 * (factorValue v N X Y 6)^1 * (factorValue v N X Y 2)^1 * (factorValue v N X Y 1)^1, (-1 : K) * (factorValue v N X Y 5)^3 * (factorValue v N X Y 6)^3 * (factorValue v N X Y 2)^1 * (factorValue v N X Y 7)^1 * (factorValue v N X Y 1)^1, (-1 : K) * (factorValue v N X Y 2)^1, (-1 : K) * (factorValue v N X Y 8)^2 * (factorValue v N X Y 9)^2 * (factorValue v N X Y 2)^1, (-1 : K) * (factorValue v N X Y 5)^1 * (factorValue v N X Y 6)^1 * (factorValue v N X Y 2)^1, (1 : K), (1 : K), (1 : K) * (factorValue v N X Y 8)^2 * (factorValue v N X Y 9)^2 * (factorValue v N X Y 2)^1, (1 : K) * (factorValue v N X Y 0)^1, (-1 : K) * (factorValue v N X Y 5)^1 * (factorValue v N X Y 6)^1 * (factorValue v N X Y 2)^1, (1 : K) * (factorValue v N X Y 8)^2 * (factorValue v N X Y 9)^2 * (factorValue v N X Y 2)^1, (-1 : K) * (factorValue v N X Y 5)^1 * (factorValue v N X Y 6)^1 * (factorValue v N X Y 2)^1, (1 : K) * (factorValue v N X Y 5)^3 * (factorValue v N X Y 6)^3 * (factorValue v N X Y 2)^1 * (factorValue v N X Y 7)^1, (1 : K) * (factorValue v N X Y 8)^2 * (factorValue v N X Y 9)^2 * (factorValue v N X Y 5)^1 * (factorValue v N X Y 6)^1 * (factorValue v N X Y 2)^1 * (factorValue v N X Y 7)^1, (1 : K) * (factorValue v N X Y 5)^3 * (factorValue v N X Y 6)^3 * (factorValue v N X Y 2)^1 * (factorValue v N X Y 7)^1, (1 : K) * (factorValue v N X Y 5)^3 * (factorValue v N X Y 6)^3 * (factorValue v N X Y 2)^1 * (factorValue v N X Y 7)^1]
theorem factorization (v N X Y : K) (r : Fin 21) :
    eval ![v,N,X,Y] (K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C1.originalSourceFactorGuards r) = guardProduct v N X Y r := by
  fin_cases r
  · change eval ![v,N,X,Y] K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C1.p7 = (1 : K) * (factorValue v N X Y 0)^1 * (factorValue v N X Y 1)^1
    simp [K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C1.p7,eval,factorValue]
    all_goals ring
  · change eval ![v,N,X,Y] K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C1.p20 = (-1 : K) * (factorValue v N X Y 2)^1 * (factorValue v N X Y 1)^1
    simp [K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C1.p20,eval,factorValue]
    all_goals ring
  · change eval ![v,N,X,Y] K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C1.p21 = (-1 : K) * (factorValue v N X Y 3)^1 * (factorValue v N X Y 4)^1 * (factorValue v N X Y 5)^1 * (factorValue v N X Y 6)^1 * (factorValue v N X Y 0)^1
    simp [K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C1.p21,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C1.p21_chunk0,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C1.p21_chunk1,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C1.p21_chunk2,eval,factorValue]
    all_goals ring
  · change eval ![v,N,X,Y] K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C1.p22 = (-1 : K) * (factorValue v N X Y 5)^1 * (factorValue v N X Y 6)^1 * (factorValue v N X Y 2)^1 * (factorValue v N X Y 1)^1
    simp [K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C1.p22,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C1.p22_chunk0,eval,factorValue]
    all_goals ring
  · change eval ![v,N,X,Y] K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C1.p23 = (-1 : K) * (factorValue v N X Y 3)^1 * (factorValue v N X Y 4)^1
    simp [K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C1.p23,eval,factorValue]
    all_goals ring
  · change eval ![v,N,X,Y] K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C1.p22 = (-1 : K) * (factorValue v N X Y 5)^1 * (factorValue v N X Y 6)^1 * (factorValue v N X Y 2)^1 * (factorValue v N X Y 1)^1
    simp [K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C1.p22,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C1.p22_chunk0,eval,factorValue]
    all_goals ring
  · change eval ![v,N,X,Y] K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C1.p24 = (-1 : K) * (factorValue v N X Y 5)^3 * (factorValue v N X Y 6)^3 * (factorValue v N X Y 2)^1 * (factorValue v N X Y 7)^1 * (factorValue v N X Y 1)^1
    simp [K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C1.p24,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C1.p24_chunk0,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C1.p24_chunk1,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C1.p24_chunk2,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C1.p24_chunk3,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C1.p24_chunk4,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C1.p24_chunk5,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C1.p24_chunk6,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C1.p24_chunk7,eval,factorValue]
    all_goals ring
  · change eval ![v,N,X,Y] K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C1.p25 = (-1 : K) * (factorValue v N X Y 2)^1
    simp [K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C1.p25,eval,factorValue]
    all_goals ring
  · change eval ![v,N,X,Y] K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C1.p26 = (-1 : K) * (factorValue v N X Y 8)^2 * (factorValue v N X Y 9)^2 * (factorValue v N X Y 2)^1
    simp [K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C1.p26,eval,factorValue]
    all_goals ring
  · change eval ![v,N,X,Y] K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C1.p12 = (-1 : K) * (factorValue v N X Y 5)^1 * (factorValue v N X Y 6)^1 * (factorValue v N X Y 2)^1
    simp [K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C1.p12,eval,factorValue]
    all_goals ring
  · change eval ![v,N,X,Y] K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C1.p10 = (1 : K)
    simp [K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C1.p10,eval,factorValue]
    all_goals ring
  · change eval ![v,N,X,Y] K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C1.p10 = (1 : K)
    simp [K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C1.p10,eval,factorValue]
    all_goals ring
  · change eval ![v,N,X,Y] K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C1.p27 = (1 : K) * (factorValue v N X Y 8)^2 * (factorValue v N X Y 9)^2 * (factorValue v N X Y 2)^1
    simp [K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C1.p27,eval,factorValue]
    all_goals ring
  · change eval ![v,N,X,Y] K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C1.p28 = (1 : K) * (factorValue v N X Y 0)^1
    simp [K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C1.p28,eval,factorValue]
    all_goals ring
  · change eval ![v,N,X,Y] K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C1.p12 = (-1 : K) * (factorValue v N X Y 5)^1 * (factorValue v N X Y 6)^1 * (factorValue v N X Y 2)^1
    simp [K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C1.p12,eval,factorValue]
    all_goals ring
  · change eval ![v,N,X,Y] K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C1.p27 = (1 : K) * (factorValue v N X Y 8)^2 * (factorValue v N X Y 9)^2 * (factorValue v N X Y 2)^1
    simp [K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C1.p27,eval,factorValue]
    all_goals ring
  · change eval ![v,N,X,Y] K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C1.p12 = (-1 : K) * (factorValue v N X Y 5)^1 * (factorValue v N X Y 6)^1 * (factorValue v N X Y 2)^1
    simp [K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C1.p12,eval,factorValue]
    all_goals ring
  · change eval ![v,N,X,Y] K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C1.p29 = (1 : K) * (factorValue v N X Y 5)^3 * (factorValue v N X Y 6)^3 * (factorValue v N X Y 2)^1 * (factorValue v N X Y 7)^1
    simp [K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C1.p29,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C1.p29_chunk0,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C1.p29_chunk1,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C1.p29_chunk2,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C1.p29_chunk3,eval,factorValue]
    all_goals ring
  · change eval ![v,N,X,Y] K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C1.p30 = (1 : K) * (factorValue v N X Y 8)^2 * (factorValue v N X Y 9)^2 * (factorValue v N X Y 5)^1 * (factorValue v N X Y 6)^1 * (factorValue v N X Y 2)^1 * (factorValue v N X Y 7)^1
    simp [K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C1.p30,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C1.p30_chunk0,eval,factorValue]
    all_goals ring
  · change eval ![v,N,X,Y] K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C1.p29 = (1 : K) * (factorValue v N X Y 5)^3 * (factorValue v N X Y 6)^3 * (factorValue v N X Y 2)^1 * (factorValue v N X Y 7)^1
    simp [K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C1.p29,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C1.p29_chunk0,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C1.p29_chunk1,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C1.p29_chunk2,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C1.p29_chunk3,eval,factorValue]
    all_goals ring
  · change eval ![v,N,X,Y] K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C1.p29 = (1 : K) * (factorValue v N X Y 5)^3 * (factorValue v N X Y 6)^3 * (factorValue v N X Y 2)^1 * (factorValue v N X Y 7)^1
    simp [K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C1.p29,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C1.p29_chunk0,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C1.p29_chunk1,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C1.p29_chunk2,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C1.p29_chunk3,eval,factorValue]
    all_goals ring
theorem original_nonzero (v N X Y : K)
    (hF : ∀ i, factorValue v N X Y i≠0) (r : Fin 21) :
    eval ![v,N,X,Y] (K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C1.originalSourceFactorGuards r)≠0 := by
  rw [factorization]
  fin_cases r
  · change (1 : K) * (factorValue v N X Y 0)^1 * (factorValue v N X Y 1)^1≠0
    exact (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K)≠0) (pow_ne_zero 1 (hF 0))) (pow_ne_zero 1 (hF 1)))
  · change (-1 : K) * (factorValue v N X Y 2)^1 * (factorValue v N X Y 1)^1≠0
    exact (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K)≠0) (pow_ne_zero 1 (hF 2))) (pow_ne_zero 1 (hF 1)))
  · change (-1 : K) * (factorValue v N X Y 3)^1 * (factorValue v N X Y 4)^1 * (factorValue v N X Y 5)^1 * (factorValue v N X Y 6)^1 * (factorValue v N X Y 0)^1≠0
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K)≠0) (pow_ne_zero 1 (hF 3))) (pow_ne_zero 1 (hF 4))) (pow_ne_zero 1 (hF 5))) (pow_ne_zero 1 (hF 6))) (pow_ne_zero 1 (hF 0)))
  · change (-1 : K) * (factorValue v N X Y 5)^1 * (factorValue v N X Y 6)^1 * (factorValue v N X Y 2)^1 * (factorValue v N X Y 1)^1≠0
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K)≠0) (pow_ne_zero 1 (hF 5))) (pow_ne_zero 1 (hF 6))) (pow_ne_zero 1 (hF 2))) (pow_ne_zero 1 (hF 1)))
  · change (-1 : K) * (factorValue v N X Y 3)^1 * (factorValue v N X Y 4)^1≠0
    exact (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K)≠0) (pow_ne_zero 1 (hF 3))) (pow_ne_zero 1 (hF 4)))
  · change (-1 : K) * (factorValue v N X Y 5)^1 * (factorValue v N X Y 6)^1 * (factorValue v N X Y 2)^1 * (factorValue v N X Y 1)^1≠0
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K)≠0) (pow_ne_zero 1 (hF 5))) (pow_ne_zero 1 (hF 6))) (pow_ne_zero 1 (hF 2))) (pow_ne_zero 1 (hF 1)))
  · change (-1 : K) * (factorValue v N X Y 5)^3 * (factorValue v N X Y 6)^3 * (factorValue v N X Y 2)^1 * (factorValue v N X Y 7)^1 * (factorValue v N X Y 1)^1≠0
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K)≠0) (pow_ne_zero 3 (hF 5))) (pow_ne_zero 3 (hF 6))) (pow_ne_zero 1 (hF 2))) (pow_ne_zero 1 (hF 7))) (pow_ne_zero 1 (hF 1)))
  · change (-1 : K) * (factorValue v N X Y 2)^1≠0
    exact (mul_ne_zero (by norm_num : (-1 : K)≠0) (pow_ne_zero 1 (hF 2)))
  · change (-1 : K) * (factorValue v N X Y 8)^2 * (factorValue v N X Y 9)^2 * (factorValue v N X Y 2)^1≠0
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K)≠0) (pow_ne_zero 2 (hF 8))) (pow_ne_zero 2 (hF 9))) (pow_ne_zero 1 (hF 2)))
  · change (-1 : K) * (factorValue v N X Y 5)^1 * (factorValue v N X Y 6)^1 * (factorValue v N X Y 2)^1≠0
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K)≠0) (pow_ne_zero 1 (hF 5))) (pow_ne_zero 1 (hF 6))) (pow_ne_zero 1 (hF 2)))
  · change (1 : K)≠0
    exact (by norm_num : (1 : K)≠0)
  · change (1 : K)≠0
    exact (by norm_num : (1 : K)≠0)
  · change (1 : K) * (factorValue v N X Y 8)^2 * (factorValue v N X Y 9)^2 * (factorValue v N X Y 2)^1≠0
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K)≠0) (pow_ne_zero 2 (hF 8))) (pow_ne_zero 2 (hF 9))) (pow_ne_zero 1 (hF 2)))
  · change (1 : K) * (factorValue v N X Y 0)^1≠0
    exact (mul_ne_zero (by norm_num : (1 : K)≠0) (pow_ne_zero 1 (hF 0)))
  · change (-1 : K) * (factorValue v N X Y 5)^1 * (factorValue v N X Y 6)^1 * (factorValue v N X Y 2)^1≠0
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K)≠0) (pow_ne_zero 1 (hF 5))) (pow_ne_zero 1 (hF 6))) (pow_ne_zero 1 (hF 2)))
  · change (1 : K) * (factorValue v N X Y 8)^2 * (factorValue v N X Y 9)^2 * (factorValue v N X Y 2)^1≠0
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K)≠0) (pow_ne_zero 2 (hF 8))) (pow_ne_zero 2 (hF 9))) (pow_ne_zero 1 (hF 2)))
  · change (-1 : K) * (factorValue v N X Y 5)^1 * (factorValue v N X Y 6)^1 * (factorValue v N X Y 2)^1≠0
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K)≠0) (pow_ne_zero 1 (hF 5))) (pow_ne_zero 1 (hF 6))) (pow_ne_zero 1 (hF 2)))
  · change (1 : K) * (factorValue v N X Y 5)^3 * (factorValue v N X Y 6)^3 * (factorValue v N X Y 2)^1 * (factorValue v N X Y 7)^1≠0
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K)≠0) (pow_ne_zero 3 (hF 5))) (pow_ne_zero 3 (hF 6))) (pow_ne_zero 1 (hF 2))) (pow_ne_zero 1 (hF 7)))
  · change (1 : K) * (factorValue v N X Y 8)^2 * (factorValue v N X Y 9)^2 * (factorValue v N X Y 5)^1 * (factorValue v N X Y 6)^1 * (factorValue v N X Y 2)^1 * (factorValue v N X Y 7)^1≠0
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K)≠0) (pow_ne_zero 2 (hF 8))) (pow_ne_zero 2 (hF 9))) (pow_ne_zero 1 (hF 5))) (pow_ne_zero 1 (hF 6))) (pow_ne_zero 1 (hF 2))) (pow_ne_zero 1 (hF 7)))
  · change (1 : K) * (factorValue v N X Y 5)^3 * (factorValue v N X Y 6)^3 * (factorValue v N X Y 2)^1 * (factorValue v N X Y 7)^1≠0
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K)≠0) (pow_ne_zero 3 (hF 5))) (pow_ne_zero 3 (hF 6))) (pow_ne_zero 1 (hF 2))) (pow_ne_zero 1 (hF 7)))
  · change (1 : K) * (factorValue v N X Y 5)^3 * (factorValue v N X Y 6)^3 * (factorValue v N X Y 2)^1 * (factorValue v N X Y 7)^1≠0
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K)≠0) (pow_ne_zero 3 (hF 5))) (pow_ne_zero 3 (hF 6))) (pow_ne_zero 1 (hF 2))) (pow_ne_zero 1 (hF 7)))
theorem actual_nonzero (v : K) [Ore.QGeneric v] (n k1 k2 : ℕ)
    (h1 : k1<n) (h2 : k2≤n) (r : Fin 21) :
    eval ![v,v^n,(v^k1)^2,(v^k2)^2] (K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C1.originalSourceFactorGuards r)≠0 :=
  original_nonzero _ _ _ _ (actual_factor_nonzero v n k1 k2 h1 h2) r
#print axioms factorization
#print axioms original_nonzero
#print axioms actual_nonzero
end
end JonesRec.Skein.K811Color2FirstAxisC1OriginalGuards811
