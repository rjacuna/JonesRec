import JonesRec.Skein.K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.Data
import JonesRec.Skein.K811Color2FirstAxisFactorDomain811
namespace JonesRec.Skein.K811Color2FirstAxisC3DenominatorGuards811
open K811Color2FirstAxisFactorDomain811 Recon.PolynomialCircuit
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 2000000
set_option maxRecDepth 100000
def guardProduct (v N X Y : K) : Fin 19 → K := ![(1 : K) * (factorValue v N X Y 0)^1 * (factorValue v N X Y 1)^1, (-1 : K) * (factorValue v N X Y 4)^2 * (factorValue v N X Y 5)^2 * (factorValue v N X Y 6)^2 * (factorValue v N X Y 2)^1 * (factorValue v N X Y 0)^1 * (factorValue v N X Y 1)^1, (1 : K) * (factorValue v N X Y 4)^2 * (factorValue v N X Y 5)^2 * (factorValue v N X Y 6)^2 * (factorValue v N X Y 2)^1 * (factorValue v N X Y 1)^1, (1 : K) * (factorValue v N X Y 4)^2 * (factorValue v N X Y 5)^2 * (factorValue v N X Y 6)^2 * (factorValue v N X Y 2)^1 * (factorValue v N X Y 1)^1, (-1 : K) * (factorValue v N X Y 4)^2 * (factorValue v N X Y 5)^3 * (factorValue v N X Y 6)^3 * (factorValue v N X Y 2)^1 * (factorValue v N X Y 7)^1 * (factorValue v N X Y 1)^1, (-1 : K) * (factorValue v N X Y 5)^3 * (factorValue v N X Y 6)^3 * (factorValue v N X Y 2)^1 * (factorValue v N X Y 7)^1 * (factorValue v N X Y 0)^1, (1 : K), (1 : K), (1 : K), (1 : K), (1 : K), (1 : K), (1 : K), (1 : K), (1 : K) * (factorValue v N X Y 5)^3 * (factorValue v N X Y 6)^3 * (factorValue v N X Y 2)^1 * (factorValue v N X Y 7)^1, (1 : K), (1 : K) * (factorValue v N X Y 5)^1 * (factorValue v N X Y 6)^1 * (factorValue v N X Y 2)^1 * (factorValue v N X Y 7)^1 * (factorValue v N X Y 0)^1, (1 : K) * (factorValue v N X Y 4)^1 * (factorValue v N X Y 5)^3 * (factorValue v N X Y 6)^3 * (factorValue v N X Y 2)^1 * (factorValue v N X Y 7)^1, (1 : K) * (factorValue v N X Y 4)^2 * (factorValue v N X Y 5)^3 * (factorValue v N X Y 6)^3 * (factorValue v N X Y 2)^1 * (factorValue v N X Y 7)^1]
theorem factorization (v N X Y : K) (r : Fin 19) :
    eval ![v,N,X,Y] (K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.originalDenominatorCircuits r) = guardProduct v N X Y r := by
  fin_cases r
  · change eval ![v,N,X,Y] K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p12 = (1 : K) * (factorValue v N X Y 0)^1 * (factorValue v N X Y 1)^1
    simp [K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p12,eval,factorValue]
    all_goals ring
  · change eval ![v,N,X,Y] K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p13 = (-1 : K) * (factorValue v N X Y 4)^2 * (factorValue v N X Y 5)^2 * (factorValue v N X Y 6)^2 * (factorValue v N X Y 2)^1 * (factorValue v N X Y 0)^1 * (factorValue v N X Y 1)^1
    simp [K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p13,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p13_chunk0,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p13_chunk1,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p13_chunk10,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p13_chunk11,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p13_chunk12,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p13_chunk13,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p13_chunk14,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p13_chunk15,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p13_chunk16,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p13_chunk2,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p13_chunk3,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p13_chunk4,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p13_chunk5,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p13_chunk6,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p13_chunk7,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p13_chunk8,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p13_chunk9,eval,factorValue]
    all_goals ring
  · change eval ![v,N,X,Y] K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p14 = (1 : K) * (factorValue v N X Y 4)^2 * (factorValue v N X Y 5)^2 * (factorValue v N X Y 6)^2 * (factorValue v N X Y 2)^1 * (factorValue v N X Y 1)^1
    simp [K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p14,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p14_chunk0,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p14_chunk1,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p14_chunk2,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p14_chunk3,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p14_chunk4,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p14_chunk5,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p14_chunk6,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p14_chunk7,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p14_chunk8,eval,factorValue]
    all_goals ring
  · change eval ![v,N,X,Y] K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p14 = (1 : K) * (factorValue v N X Y 4)^2 * (factorValue v N X Y 5)^2 * (factorValue v N X Y 6)^2 * (factorValue v N X Y 2)^1 * (factorValue v N X Y 1)^1
    simp [K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p14,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p14_chunk0,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p14_chunk1,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p14_chunk2,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p14_chunk3,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p14_chunk4,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p14_chunk5,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p14_chunk6,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p14_chunk7,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p14_chunk8,eval,factorValue]
    all_goals ring
  · change eval ![v,N,X,Y] K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p15 = (-1 : K) * (factorValue v N X Y 4)^2 * (factorValue v N X Y 5)^3 * (factorValue v N X Y 6)^3 * (factorValue v N X Y 2)^1 * (factorValue v N X Y 7)^1 * (factorValue v N X Y 1)^1
    simp [K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p15,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p15_chunk0,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p15_chunk1,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p15_chunk10,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p15_chunk11,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p15_chunk12,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p15_chunk13,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p15_chunk14,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p15_chunk15,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p15_chunk16,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p15_chunk17,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p15_chunk18,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p15_chunk2,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p15_chunk3,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p15_chunk4,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p15_chunk5,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p15_chunk6,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p15_chunk7,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p15_chunk8,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p15_chunk9,eval,factorValue]
    all_goals ring
  · change eval ![v,N,X,Y] K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p16 = (-1 : K) * (factorValue v N X Y 5)^3 * (factorValue v N X Y 6)^3 * (factorValue v N X Y 2)^1 * (factorValue v N X Y 7)^1 * (factorValue v N X Y 0)^1
    simp [K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p16,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p16_chunk0,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p16_chunk1,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p16_chunk2,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p16_chunk3,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p16_chunk4,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p16_chunk5,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p16_chunk6,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p16_chunk7,eval,factorValue]
    all_goals ring
  · change eval ![v,N,X,Y] K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p17 = (1 : K)
    simp [K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p17,eval,factorValue]
    all_goals ring
  · change eval ![v,N,X,Y] K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p17 = (1 : K)
    simp [K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p17,eval,factorValue]
    all_goals ring
  · change eval ![v,N,X,Y] K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p17 = (1 : K)
    simp [K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p17,eval,factorValue]
    all_goals ring
  · change eval ![v,N,X,Y] K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p17 = (1 : K)
    simp [K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p17,eval,factorValue]
    all_goals ring
  · change eval ![v,N,X,Y] K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p17 = (1 : K)
    simp [K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p17,eval,factorValue]
    all_goals ring
  · change eval ![v,N,X,Y] K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p17 = (1 : K)
    simp [K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p17,eval,factorValue]
    all_goals ring
  · change eval ![v,N,X,Y] K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p17 = (1 : K)
    simp [K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p17,eval,factorValue]
    all_goals ring
  · change eval ![v,N,X,Y] K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p17 = (1 : K)
    simp [K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p17,eval,factorValue]
    all_goals ring
  · change eval ![v,N,X,Y] K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p18 = (1 : K) * (factorValue v N X Y 5)^3 * (factorValue v N X Y 6)^3 * (factorValue v N X Y 2)^1 * (factorValue v N X Y 7)^1
    simp [K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p18,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p18_chunk0,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p18_chunk1,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p18_chunk2,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p18_chunk3,eval,factorValue]
    all_goals ring
  · change eval ![v,N,X,Y] K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p17 = (1 : K)
    simp [K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p17,eval,factorValue]
    all_goals ring
  · change eval ![v,N,X,Y] K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p19 = (1 : K) * (factorValue v N X Y 5)^1 * (factorValue v N X Y 6)^1 * (factorValue v N X Y 2)^1 * (factorValue v N X Y 7)^1 * (factorValue v N X Y 0)^1
    simp [K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p19,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p19_chunk0,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p19_chunk1,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p19_chunk2,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p19_chunk3,eval,factorValue]
    all_goals ring
  · change eval ![v,N,X,Y] K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p20 = (1 : K) * (factorValue v N X Y 4)^1 * (factorValue v N X Y 5)^3 * (factorValue v N X Y 6)^3 * (factorValue v N X Y 2)^1 * (factorValue v N X Y 7)^1
    simp [K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p20,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p20_chunk0,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p20_chunk1,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p20_chunk2,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p20_chunk3,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p20_chunk4,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p20_chunk5,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p20_chunk6,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p20_chunk7,eval,factorValue]
    all_goals ring
  · change eval ![v,N,X,Y] K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p21 = (1 : K) * (factorValue v N X Y 4)^2 * (factorValue v N X Y 5)^3 * (factorValue v N X Y 6)^3 * (factorValue v N X Y 2)^1 * (factorValue v N X Y 7)^1
    simp [K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p21,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p21_chunk0,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p21_chunk1,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p21_chunk2,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p21_chunk3,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p21_chunk4,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p21_chunk5,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p21_chunk6,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p21_chunk7,eval,factorValue]
    all_goals ring
theorem original_nonzero (v N X Y : K)
    (hF : ∀ i, factorValue v N X Y i≠0) (r : Fin 19) :
    eval ![v,N,X,Y] (K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.originalDenominatorCircuits r)≠0 := by
  rw [factorization]
  fin_cases r
  · change (1 : K) * (factorValue v N X Y 0)^1 * (factorValue v N X Y 1)^1≠0
    exact (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K)≠0) (pow_ne_zero 1 (hF 0))) (pow_ne_zero 1 (hF 1)))
  · change (-1 : K) * (factorValue v N X Y 4)^2 * (factorValue v N X Y 5)^2 * (factorValue v N X Y 6)^2 * (factorValue v N X Y 2)^1 * (factorValue v N X Y 0)^1 * (factorValue v N X Y 1)^1≠0
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K)≠0) (pow_ne_zero 2 (hF 4))) (pow_ne_zero 2 (hF 5))) (pow_ne_zero 2 (hF 6))) (pow_ne_zero 1 (hF 2))) (pow_ne_zero 1 (hF 0))) (pow_ne_zero 1 (hF 1)))
  · change (1 : K) * (factorValue v N X Y 4)^2 * (factorValue v N X Y 5)^2 * (factorValue v N X Y 6)^2 * (factorValue v N X Y 2)^1 * (factorValue v N X Y 1)^1≠0
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K)≠0) (pow_ne_zero 2 (hF 4))) (pow_ne_zero 2 (hF 5))) (pow_ne_zero 2 (hF 6))) (pow_ne_zero 1 (hF 2))) (pow_ne_zero 1 (hF 1)))
  · change (1 : K) * (factorValue v N X Y 4)^2 * (factorValue v N X Y 5)^2 * (factorValue v N X Y 6)^2 * (factorValue v N X Y 2)^1 * (factorValue v N X Y 1)^1≠0
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K)≠0) (pow_ne_zero 2 (hF 4))) (pow_ne_zero 2 (hF 5))) (pow_ne_zero 2 (hF 6))) (pow_ne_zero 1 (hF 2))) (pow_ne_zero 1 (hF 1)))
  · change (-1 : K) * (factorValue v N X Y 4)^2 * (factorValue v N X Y 5)^3 * (factorValue v N X Y 6)^3 * (factorValue v N X Y 2)^1 * (factorValue v N X Y 7)^1 * (factorValue v N X Y 1)^1≠0
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K)≠0) (pow_ne_zero 2 (hF 4))) (pow_ne_zero 3 (hF 5))) (pow_ne_zero 3 (hF 6))) (pow_ne_zero 1 (hF 2))) (pow_ne_zero 1 (hF 7))) (pow_ne_zero 1 (hF 1)))
  · change (-1 : K) * (factorValue v N X Y 5)^3 * (factorValue v N X Y 6)^3 * (factorValue v N X Y 2)^1 * (factorValue v N X Y 7)^1 * (factorValue v N X Y 0)^1≠0
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K)≠0) (pow_ne_zero 3 (hF 5))) (pow_ne_zero 3 (hF 6))) (pow_ne_zero 1 (hF 2))) (pow_ne_zero 1 (hF 7))) (pow_ne_zero 1 (hF 0)))
  · change (1 : K)≠0
    exact (by norm_num : (1 : K)≠0)
  · change (1 : K)≠0
    exact (by norm_num : (1 : K)≠0)
  · change (1 : K)≠0
    exact (by norm_num : (1 : K)≠0)
  · change (1 : K)≠0
    exact (by norm_num : (1 : K)≠0)
  · change (1 : K)≠0
    exact (by norm_num : (1 : K)≠0)
  · change (1 : K)≠0
    exact (by norm_num : (1 : K)≠0)
  · change (1 : K)≠0
    exact (by norm_num : (1 : K)≠0)
  · change (1 : K)≠0
    exact (by norm_num : (1 : K)≠0)
  · change (1 : K) * (factorValue v N X Y 5)^3 * (factorValue v N X Y 6)^3 * (factorValue v N X Y 2)^1 * (factorValue v N X Y 7)^1≠0
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K)≠0) (pow_ne_zero 3 (hF 5))) (pow_ne_zero 3 (hF 6))) (pow_ne_zero 1 (hF 2))) (pow_ne_zero 1 (hF 7)))
  · change (1 : K)≠0
    exact (by norm_num : (1 : K)≠0)
  · change (1 : K) * (factorValue v N X Y 5)^1 * (factorValue v N X Y 6)^1 * (factorValue v N X Y 2)^1 * (factorValue v N X Y 7)^1 * (factorValue v N X Y 0)^1≠0
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K)≠0) (pow_ne_zero 1 (hF 5))) (pow_ne_zero 1 (hF 6))) (pow_ne_zero 1 (hF 2))) (pow_ne_zero 1 (hF 7))) (pow_ne_zero 1 (hF 0)))
  · change (1 : K) * (factorValue v N X Y 4)^1 * (factorValue v N X Y 5)^3 * (factorValue v N X Y 6)^3 * (factorValue v N X Y 2)^1 * (factorValue v N X Y 7)^1≠0
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K)≠0) (pow_ne_zero 1 (hF 4))) (pow_ne_zero 3 (hF 5))) (pow_ne_zero 3 (hF 6))) (pow_ne_zero 1 (hF 2))) (pow_ne_zero 1 (hF 7)))
  · change (1 : K) * (factorValue v N X Y 4)^2 * (factorValue v N X Y 5)^3 * (factorValue v N X Y 6)^3 * (factorValue v N X Y 2)^1 * (factorValue v N X Y 7)^1≠0
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K)≠0) (pow_ne_zero 2 (hF 4))) (pow_ne_zero 3 (hF 5))) (pow_ne_zero 3 (hF 6))) (pow_ne_zero 1 (hF 2))) (pow_ne_zero 1 (hF 7)))
theorem actual_nonzero (v : K) [Ore.QGeneric v] (n k1 k2 : ℕ)
    (h1 : k1<n) (h2 : k2≤n) (r : Fin 19) :
    eval ![v,v^n,(v^k1)^2,(v^k2)^2] (K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.originalDenominatorCircuits r)≠0 :=
  original_nonzero _ _ _ _ (actual_factor_nonzero v n k1 k2 h1 h2) r
#print axioms factorization
#print axioms original_nonzero
#print axioms actual_nonzero
end
end JonesRec.Skein.K811Color2FirstAxisC3DenominatorGuards811
