import JonesRec.Skein.K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.Data
import JonesRec.Skein.K811Color2FirstAxisFactorDomain811
namespace JonesRec.Skein.K811Color2FirstAxisC3OriginalGuards811
open K811Color2FirstAxisFactorDomain811 Recon.PolynomialCircuit
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 2000000
set_option maxRecDepth 100000
def guardProduct (v N X Y : K) : Fin 25 → K := ![(1 : K) * (factorValue v N X Y 0)^1 * (factorValue v N X Y 1)^1, (-1 : K) * (factorValue v N X Y 2)^1 * (factorValue v N X Y 1)^1, (-1 : K) * (factorValue v N X Y 3)^1 * (factorValue v N X Y 4)^2 * (factorValue v N X Y 5)^2 * (factorValue v N X Y 6)^2 * (factorValue v N X Y 0)^1, (-1 : K) * (factorValue v N X Y 5)^1 * (factorValue v N X Y 6)^1 * (factorValue v N X Y 2)^1 * (factorValue v N X Y 1)^1, (1 : K) * (factorValue v N X Y 8)^2 * (factorValue v N X Y 9)^2 * (factorValue v N X Y 3)^1 * (factorValue v N X Y 4)^2 * (factorValue v N X Y 5)^1 * (factorValue v N X Y 6)^1, (-1 : K) * (factorValue v N X Y 5)^1 * (factorValue v N X Y 6)^1 * (factorValue v N X Y 2)^1 * (factorValue v N X Y 1)^1, (1 : K) * (factorValue v N X Y 3)^1 * (factorValue v N X Y 4)^2 * (factorValue v N X Y 5)^1 * (factorValue v N X Y 6)^1, (-1 : K) * (factorValue v N X Y 5)^3 * (factorValue v N X Y 6)^3 * (factorValue v N X Y 2)^1 * (factorValue v N X Y 7)^1 * (factorValue v N X Y 1)^1, (-1 : K) * (factorValue v N X Y 8)^2 * (factorValue v N X Y 9)^2 * (factorValue v N X Y 3)^1 * (factorValue v N X Y 4)^2, (-1 : K) * (factorValue v N X Y 2)^1, (-1 : K) * (factorValue v N X Y 8)^2 * (factorValue v N X Y 9)^2 * (factorValue v N X Y 2)^1, (-1 : K) * (factorValue v N X Y 5)^1 * (factorValue v N X Y 6)^1 * (factorValue v N X Y 2)^1, (1 : K) * (factorValue v N X Y 8)^2 * (factorValue v N X Y 9)^2 * (factorValue v N X Y 2)^1, (-1 : K) * (factorValue v N X Y 5)^1 * (factorValue v N X Y 6)^1 * (factorValue v N X Y 2)^1, (1 : K) * (factorValue v N X Y 8)^2 * (factorValue v N X Y 9)^2 * (factorValue v N X Y 2)^1, (-1 : K) * (factorValue v N X Y 5)^1 * (factorValue v N X Y 6)^1 * (factorValue v N X Y 2)^1, (1 : K) * (factorValue v N X Y 5)^3 * (factorValue v N X Y 6)^3 * (factorValue v N X Y 2)^1 * (factorValue v N X Y 7)^1, (1 : K), (1 : K), (1 : K) * (factorValue v N X Y 8)^2 * (factorValue v N X Y 9)^2 * (factorValue v N X Y 5)^1 * (factorValue v N X Y 6)^1 * (factorValue v N X Y 2)^1 * (factorValue v N X Y 7)^1, (1 : K) * (factorValue v N X Y 0)^1, (1 : K) * (factorValue v N X Y 5)^3 * (factorValue v N X Y 6)^3 * (factorValue v N X Y 2)^1 * (factorValue v N X Y 7)^1, (1 : K) * (factorValue v N X Y 4)^1, (1 : K) * (factorValue v N X Y 5)^3 * (factorValue v N X Y 6)^3 * (factorValue v N X Y 2)^1 * (factorValue v N X Y 7)^1, (1 : K) * (factorValue v N X Y 4)^2]
theorem factorization (v N X Y : K) (r : Fin 25) :
    eval ![v,N,X,Y] (K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.originalSourceFactorGuards r) = guardProduct v N X Y r := by
  fin_cases r
  · change eval ![v,N,X,Y] K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p12 = (1 : K) * (factorValue v N X Y 0)^1 * (factorValue v N X Y 1)^1
    simp [K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p12,eval,factorValue]
    all_goals ring
  · change eval ![v,N,X,Y] K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p32 = (-1 : K) * (factorValue v N X Y 2)^1 * (factorValue v N X Y 1)^1
    simp [K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p32,eval,factorValue]
    all_goals ring
  · change eval ![v,N,X,Y] K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p33 = (-1 : K) * (factorValue v N X Y 3)^1 * (factorValue v N X Y 4)^2 * (factorValue v N X Y 5)^2 * (factorValue v N X Y 6)^2 * (factorValue v N X Y 0)^1
    simp [K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p33,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p33_chunk0,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p33_chunk1,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p33_chunk2,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p33_chunk3,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p33_chunk4,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p33_chunk5,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p33_chunk6,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p33_chunk7,eval,factorValue]
    all_goals ring
  · change eval ![v,N,X,Y] K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p34 = (-1 : K) * (factorValue v N X Y 5)^1 * (factorValue v N X Y 6)^1 * (factorValue v N X Y 2)^1 * (factorValue v N X Y 1)^1
    simp [K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p34,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p34_chunk0,eval,factorValue]
    all_goals ring
  · change eval ![v,N,X,Y] K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p35 = (1 : K) * (factorValue v N X Y 8)^2 * (factorValue v N X Y 9)^2 * (factorValue v N X Y 3)^1 * (factorValue v N X Y 4)^2 * (factorValue v N X Y 5)^1 * (factorValue v N X Y 6)^1
    simp [K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p35,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p35_chunk0,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p35_chunk1,eval,factorValue]
    all_goals ring
  · change eval ![v,N,X,Y] K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p34 = (-1 : K) * (factorValue v N X Y 5)^1 * (factorValue v N X Y 6)^1 * (factorValue v N X Y 2)^1 * (factorValue v N X Y 1)^1
    simp [K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p34,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p34_chunk0,eval,factorValue]
    all_goals ring
  · change eval ![v,N,X,Y] K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p36 = (1 : K) * (factorValue v N X Y 3)^1 * (factorValue v N X Y 4)^2 * (factorValue v N X Y 5)^1 * (factorValue v N X Y 6)^1
    simp [K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p36,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p36_chunk0,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p36_chunk1,eval,factorValue]
    all_goals ring
  · change eval ![v,N,X,Y] K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p37 = (-1 : K) * (factorValue v N X Y 5)^3 * (factorValue v N X Y 6)^3 * (factorValue v N X Y 2)^1 * (factorValue v N X Y 7)^1 * (factorValue v N X Y 1)^1
    simp [K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p37,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p37_chunk0,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p37_chunk1,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p37_chunk2,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p37_chunk3,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p37_chunk4,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p37_chunk5,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p37_chunk6,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p37_chunk7,eval,factorValue]
    all_goals ring
  · change eval ![v,N,X,Y] K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p38 = (-1 : K) * (factorValue v N X Y 8)^2 * (factorValue v N X Y 9)^2 * (factorValue v N X Y 3)^1 * (factorValue v N X Y 4)^2
    simp [K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p38,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p38_chunk0,eval,factorValue]
    all_goals ring
  · change eval ![v,N,X,Y] K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p39 = (-1 : K) * (factorValue v N X Y 2)^1
    simp [K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p39,eval,factorValue]
    all_goals ring
  · change eval ![v,N,X,Y] K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p40 = (-1 : K) * (factorValue v N X Y 8)^2 * (factorValue v N X Y 9)^2 * (factorValue v N X Y 2)^1
    simp [K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p40,eval,factorValue]
    all_goals ring
  · change eval ![v,N,X,Y] K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p41 = (-1 : K) * (factorValue v N X Y 5)^1 * (factorValue v N X Y 6)^1 * (factorValue v N X Y 2)^1
    simp [K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p41,eval,factorValue]
    all_goals ring
  · change eval ![v,N,X,Y] K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p42 = (1 : K) * (factorValue v N X Y 8)^2 * (factorValue v N X Y 9)^2 * (factorValue v N X Y 2)^1
    simp [K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p42,eval,factorValue]
    all_goals ring
  · change eval ![v,N,X,Y] K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p41 = (-1 : K) * (factorValue v N X Y 5)^1 * (factorValue v N X Y 6)^1 * (factorValue v N X Y 2)^1
    simp [K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p41,eval,factorValue]
    all_goals ring
  · change eval ![v,N,X,Y] K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p42 = (1 : K) * (factorValue v N X Y 8)^2 * (factorValue v N X Y 9)^2 * (factorValue v N X Y 2)^1
    simp [K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p42,eval,factorValue]
    all_goals ring
  · change eval ![v,N,X,Y] K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p41 = (-1 : K) * (factorValue v N X Y 5)^1 * (factorValue v N X Y 6)^1 * (factorValue v N X Y 2)^1
    simp [K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p41,eval,factorValue]
    all_goals ring
  · change eval ![v,N,X,Y] K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p18 = (1 : K) * (factorValue v N X Y 5)^3 * (factorValue v N X Y 6)^3 * (factorValue v N X Y 2)^1 * (factorValue v N X Y 7)^1
    simp [K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p18,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p18_chunk0,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p18_chunk1,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p18_chunk2,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p18_chunk3,eval,factorValue]
    all_goals ring
  · change eval ![v,N,X,Y] K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p17 = (1 : K)
    simp [K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p17,eval,factorValue]
    all_goals ring
  · change eval ![v,N,X,Y] K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p17 = (1 : K)
    simp [K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p17,eval,factorValue]
    all_goals ring
  · change eval ![v,N,X,Y] K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p43 = (1 : K) * (factorValue v N X Y 8)^2 * (factorValue v N X Y 9)^2 * (factorValue v N X Y 5)^1 * (factorValue v N X Y 6)^1 * (factorValue v N X Y 2)^1 * (factorValue v N X Y 7)^1
    simp [K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p43,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p43_chunk0,eval,factorValue]
    all_goals ring
  · change eval ![v,N,X,Y] K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p44 = (1 : K) * (factorValue v N X Y 0)^1
    simp [K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p44,eval,factorValue]
    all_goals ring
  · change eval ![v,N,X,Y] K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p18 = (1 : K) * (factorValue v N X Y 5)^3 * (factorValue v N X Y 6)^3 * (factorValue v N X Y 2)^1 * (factorValue v N X Y 7)^1
    simp [K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p18,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p18_chunk0,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p18_chunk1,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p18_chunk2,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p18_chunk3,eval,factorValue]
    all_goals ring
  · change eval ![v,N,X,Y] K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p45 = (1 : K) * (factorValue v N X Y 4)^1
    simp [K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p45,eval,factorValue]
    all_goals ring
  · change eval ![v,N,X,Y] K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p18 = (1 : K) * (factorValue v N X Y 5)^3 * (factorValue v N X Y 6)^3 * (factorValue v N X Y 2)^1 * (factorValue v N X Y 7)^1
    simp [K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p18,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p18_chunk0,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p18_chunk1,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p18_chunk2,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p18_chunk3,eval,factorValue]
    all_goals ring
  · change eval ![v,N,X,Y] K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p46 = (1 : K) * (factorValue v N X Y 4)^2
    simp [K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p46,eval,factorValue]
    all_goals ring
theorem original_nonzero (v N X Y : K)
    (hF : ∀ i, factorValue v N X Y i≠0) (r : Fin 25) :
    eval ![v,N,X,Y] (K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.originalSourceFactorGuards r)≠0 := by
  rw [factorization]
  fin_cases r
  · change (1 : K) * (factorValue v N X Y 0)^1 * (factorValue v N X Y 1)^1≠0
    exact (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K)≠0) (pow_ne_zero 1 (hF 0))) (pow_ne_zero 1 (hF 1)))
  · change (-1 : K) * (factorValue v N X Y 2)^1 * (factorValue v N X Y 1)^1≠0
    exact (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K)≠0) (pow_ne_zero 1 (hF 2))) (pow_ne_zero 1 (hF 1)))
  · change (-1 : K) * (factorValue v N X Y 3)^1 * (factorValue v N X Y 4)^2 * (factorValue v N X Y 5)^2 * (factorValue v N X Y 6)^2 * (factorValue v N X Y 0)^1≠0
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K)≠0) (pow_ne_zero 1 (hF 3))) (pow_ne_zero 2 (hF 4))) (pow_ne_zero 2 (hF 5))) (pow_ne_zero 2 (hF 6))) (pow_ne_zero 1 (hF 0)))
  · change (-1 : K) * (factorValue v N X Y 5)^1 * (factorValue v N X Y 6)^1 * (factorValue v N X Y 2)^1 * (factorValue v N X Y 1)^1≠0
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K)≠0) (pow_ne_zero 1 (hF 5))) (pow_ne_zero 1 (hF 6))) (pow_ne_zero 1 (hF 2))) (pow_ne_zero 1 (hF 1)))
  · change (1 : K) * (factorValue v N X Y 8)^2 * (factorValue v N X Y 9)^2 * (factorValue v N X Y 3)^1 * (factorValue v N X Y 4)^2 * (factorValue v N X Y 5)^1 * (factorValue v N X Y 6)^1≠0
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K)≠0) (pow_ne_zero 2 (hF 8))) (pow_ne_zero 2 (hF 9))) (pow_ne_zero 1 (hF 3))) (pow_ne_zero 2 (hF 4))) (pow_ne_zero 1 (hF 5))) (pow_ne_zero 1 (hF 6)))
  · change (-1 : K) * (factorValue v N X Y 5)^1 * (factorValue v N X Y 6)^1 * (factorValue v N X Y 2)^1 * (factorValue v N X Y 1)^1≠0
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K)≠0) (pow_ne_zero 1 (hF 5))) (pow_ne_zero 1 (hF 6))) (pow_ne_zero 1 (hF 2))) (pow_ne_zero 1 (hF 1)))
  · change (1 : K) * (factorValue v N X Y 3)^1 * (factorValue v N X Y 4)^2 * (factorValue v N X Y 5)^1 * (factorValue v N X Y 6)^1≠0
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K)≠0) (pow_ne_zero 1 (hF 3))) (pow_ne_zero 2 (hF 4))) (pow_ne_zero 1 (hF 5))) (pow_ne_zero 1 (hF 6)))
  · change (-1 : K) * (factorValue v N X Y 5)^3 * (factorValue v N X Y 6)^3 * (factorValue v N X Y 2)^1 * (factorValue v N X Y 7)^1 * (factorValue v N X Y 1)^1≠0
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K)≠0) (pow_ne_zero 3 (hF 5))) (pow_ne_zero 3 (hF 6))) (pow_ne_zero 1 (hF 2))) (pow_ne_zero 1 (hF 7))) (pow_ne_zero 1 (hF 1)))
  · change (-1 : K) * (factorValue v N X Y 8)^2 * (factorValue v N X Y 9)^2 * (factorValue v N X Y 3)^1 * (factorValue v N X Y 4)^2≠0
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K)≠0) (pow_ne_zero 2 (hF 8))) (pow_ne_zero 2 (hF 9))) (pow_ne_zero 1 (hF 3))) (pow_ne_zero 2 (hF 4)))
  · change (-1 : K) * (factorValue v N X Y 2)^1≠0
    exact (mul_ne_zero (by norm_num : (-1 : K)≠0) (pow_ne_zero 1 (hF 2)))
  · change (-1 : K) * (factorValue v N X Y 8)^2 * (factorValue v N X Y 9)^2 * (factorValue v N X Y 2)^1≠0
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K)≠0) (pow_ne_zero 2 (hF 8))) (pow_ne_zero 2 (hF 9))) (pow_ne_zero 1 (hF 2)))
  · change (-1 : K) * (factorValue v N X Y 5)^1 * (factorValue v N X Y 6)^1 * (factorValue v N X Y 2)^1≠0
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K)≠0) (pow_ne_zero 1 (hF 5))) (pow_ne_zero 1 (hF 6))) (pow_ne_zero 1 (hF 2)))
  · change (1 : K) * (factorValue v N X Y 8)^2 * (factorValue v N X Y 9)^2 * (factorValue v N X Y 2)^1≠0
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K)≠0) (pow_ne_zero 2 (hF 8))) (pow_ne_zero 2 (hF 9))) (pow_ne_zero 1 (hF 2)))
  · change (-1 : K) * (factorValue v N X Y 5)^1 * (factorValue v N X Y 6)^1 * (factorValue v N X Y 2)^1≠0
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K)≠0) (pow_ne_zero 1 (hF 5))) (pow_ne_zero 1 (hF 6))) (pow_ne_zero 1 (hF 2)))
  · change (1 : K) * (factorValue v N X Y 8)^2 * (factorValue v N X Y 9)^2 * (factorValue v N X Y 2)^1≠0
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K)≠0) (pow_ne_zero 2 (hF 8))) (pow_ne_zero 2 (hF 9))) (pow_ne_zero 1 (hF 2)))
  · change (-1 : K) * (factorValue v N X Y 5)^1 * (factorValue v N X Y 6)^1 * (factorValue v N X Y 2)^1≠0
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K)≠0) (pow_ne_zero 1 (hF 5))) (pow_ne_zero 1 (hF 6))) (pow_ne_zero 1 (hF 2)))
  · change (1 : K) * (factorValue v N X Y 5)^3 * (factorValue v N X Y 6)^3 * (factorValue v N X Y 2)^1 * (factorValue v N X Y 7)^1≠0
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K)≠0) (pow_ne_zero 3 (hF 5))) (pow_ne_zero 3 (hF 6))) (pow_ne_zero 1 (hF 2))) (pow_ne_zero 1 (hF 7)))
  · change (1 : K)≠0
    exact (by norm_num : (1 : K)≠0)
  · change (1 : K)≠0
    exact (by norm_num : (1 : K)≠0)
  · change (1 : K) * (factorValue v N X Y 8)^2 * (factorValue v N X Y 9)^2 * (factorValue v N X Y 5)^1 * (factorValue v N X Y 6)^1 * (factorValue v N X Y 2)^1 * (factorValue v N X Y 7)^1≠0
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K)≠0) (pow_ne_zero 2 (hF 8))) (pow_ne_zero 2 (hF 9))) (pow_ne_zero 1 (hF 5))) (pow_ne_zero 1 (hF 6))) (pow_ne_zero 1 (hF 2))) (pow_ne_zero 1 (hF 7)))
  · change (1 : K) * (factorValue v N X Y 0)^1≠0
    exact (mul_ne_zero (by norm_num : (1 : K)≠0) (pow_ne_zero 1 (hF 0)))
  · change (1 : K) * (factorValue v N X Y 5)^3 * (factorValue v N X Y 6)^3 * (factorValue v N X Y 2)^1 * (factorValue v N X Y 7)^1≠0
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K)≠0) (pow_ne_zero 3 (hF 5))) (pow_ne_zero 3 (hF 6))) (pow_ne_zero 1 (hF 2))) (pow_ne_zero 1 (hF 7)))
  · change (1 : K) * (factorValue v N X Y 4)^1≠0
    exact (mul_ne_zero (by norm_num : (1 : K)≠0) (pow_ne_zero 1 (hF 4)))
  · change (1 : K) * (factorValue v N X Y 5)^3 * (factorValue v N X Y 6)^3 * (factorValue v N X Y 2)^1 * (factorValue v N X Y 7)^1≠0
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K)≠0) (pow_ne_zero 3 (hF 5))) (pow_ne_zero 3 (hF 6))) (pow_ne_zero 1 (hF 2))) (pow_ne_zero 1 (hF 7)))
  · change (1 : K) * (factorValue v N X Y 4)^2≠0
    exact (mul_ne_zero (by norm_num : (1 : K)≠0) (pow_ne_zero 2 (hF 4)))
theorem actual_nonzero (v : K) [Ore.QGeneric v] (n k1 k2 : ℕ)
    (h1 : k1<n) (h2 : k2≤n) (r : Fin 25) :
    eval ![v,v^n,(v^k1)^2,(v^k2)^2] (K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.originalSourceFactorGuards r)≠0 :=
  original_nonzero _ _ _ _ (actual_factor_nonzero v n k1 k2 h1 h2) r
#print axioms factorization
#print axioms original_nonzero
#print axioms actual_nonzero
end
end JonesRec.Skein.K811Color2FirstAxisC3OriginalGuards811
