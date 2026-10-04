import JonesRec.Skein.K811Color2FirstAxisOriginalActual811

/-! The normalized original balances have no interior factor X-N² in
their denominators. Reuse the accepted packed identities on the genuine
old endpoint; this does not extend the singular weighted transport. -/
namespace JonesRec.Skein.K811Color2FirstAxisNormalizedEndpoint811
open K811Color2FirstAxisFactorDomain811 Recon.PolynomialCircuit
open QSeries.RacahNewton (power_minus_ne power_plus_ne power_difference_ne)
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 2000000

theorem actual_regular_factors (v : K) [Ore.QGeneric v] (n k1 k2 : ℕ)
    (h2 : k2 ≤ n) (r : Fin 10) (hr : r ≠ 3) :
    factorValue v (v^n) ((v^k1)^2) ((v^k2)^2) r ≠ 0 := by
  fin_cases r
  · change v^4*(v^n)^2*(v^k1)^2-1 ≠ 0
    rw [← pow_mul,← pow_mul,← pow_add,← pow_add]
    exact power_minus_ne v _ (by omega)
  · change v^6*(v^n)^2*(v^k1)^2-1 ≠ 0
    rw [← pow_mul,← pow_mul,← pow_add,← pow_add]
    exact power_minus_ne v _ (by omega)
  · change (v^k2)^2-v^4*(v^n)^2 ≠ 0
    rw [← pow_mul,← pow_mul,← pow_add]
    exact power_difference_ne v _ _ (by omega)
  · exact (hr rfl).elim
  · change v^2*(v^k1)^2-1 ≠ 0
    rw [← pow_mul,← pow_add]
    exact power_minus_ne v _ (by omega)
  · change v^3*(v^n)^2-1 ≠ 0
    rw [← pow_mul,← pow_add]
    exact power_minus_ne v _ (by omega)
  · change v^3*(v^n)^2+1 ≠ 0
    rw [← pow_mul,← pow_add]
    exact power_plus_ne v _ (by omega)
  · change v^4*(v^n)^2+1 ≠ 0
    rw [← pow_mul,← pow_add]
    exact power_plus_ne v _ (by omega)
  · exact pow_ne_zero _ Ore.QGeneric.ne_zero
  · change v ≠ 0
    exact Ore.QGeneric.ne_zero

theorem denominator_nonzero1 (v N X Y : K)
    (hF : ∀ i, i ≠ 3 → factorValue v N X Y i≠0) (r : Fin 19) :
    eval ![v,N,X,Y] (K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C1.originalDenominatorCircuits r)≠0 := by
  rw [K811Color2FirstAxisC1DenominatorGuards811.factorization]
  fin_cases r
  · change (1 : K) * (factorValue v N X Y 0)^1 * (factorValue v N X Y 1)^1≠0
    exact (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K)≠0) (pow_ne_zero 1 (hF 0 (by decide)))) (pow_ne_zero 1 (hF 1 (by decide))))
  · change (-1 : K) * (factorValue v N X Y 4)^1 * (factorValue v N X Y 5)^1 * (factorValue v N X Y 6)^1 * (factorValue v N X Y 2)^1 * (factorValue v N X Y 0)^1 * (factorValue v N X Y 1)^1≠0
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K)≠0) (pow_ne_zero 1 (hF 4 (by decide)))) (pow_ne_zero 1 (hF 5 (by decide)))) (pow_ne_zero 1 (hF 6 (by decide)))) (pow_ne_zero 1 (hF 2 (by decide)))) (pow_ne_zero 1 (hF 0 (by decide)))) (pow_ne_zero 1 (hF 1 (by decide))))
  · change (-1 : K) * (factorValue v N X Y 4)^1 * (factorValue v N X Y 5)^1 * (factorValue v N X Y 6)^1 * (factorValue v N X Y 2)^1 * (factorValue v N X Y 1)^1≠0
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K)≠0) (pow_ne_zero 1 (hF 4 (by decide)))) (pow_ne_zero 1 (hF 5 (by decide)))) (pow_ne_zero 1 (hF 6 (by decide)))) (pow_ne_zero 1 (hF 2 (by decide)))) (pow_ne_zero 1 (hF 1 (by decide))))
  · change (1 : K)≠0
    exact (by norm_num : (1 : K)≠0)
  · change (1 : K)≠0
    exact (by norm_num : (1 : K)≠0)
  · change (-1 : K) * (factorValue v N X Y 5)^1 * (factorValue v N X Y 6)^1 * (factorValue v N X Y 2)^1 * (factorValue v N X Y 0)^1≠0
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K)≠0) (pow_ne_zero 1 (hF 5 (by decide)))) (pow_ne_zero 1 (hF 6 (by decide)))) (pow_ne_zero 1 (hF 2 (by decide)))) (pow_ne_zero 1 (hF 0 (by decide))))
  · change (1 : K)≠0
    exact (by norm_num : (1 : K)≠0)
  · change (1 : K)≠0
    exact (by norm_num : (1 : K)≠0)
  · change (-1 : K) * (factorValue v N X Y 5)^1 * (factorValue v N X Y 6)^1 * (factorValue v N X Y 2)^1≠0
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K)≠0) (pow_ne_zero 1 (hF 5 (by decide)))) (pow_ne_zero 1 (hF 6 (by decide)))) (pow_ne_zero 1 (hF 2 (by decide))))
  · change (1 : K)≠0
    exact (by norm_num : (1 : K)≠0)
  · change (1 : K) * (factorValue v N X Y 2)^1 * (factorValue v N X Y 0)^1≠0
    exact (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K)≠0) (pow_ne_zero 1 (hF 2 (by decide)))) (pow_ne_zero 1 (hF 0 (by decide))))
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

theorem common_nonzero1 (v N X Y : K)
    (hF : ∀ i, i ≠ 3 → factorValue v N X Y i≠0) (r : Fin 1) :
    eval ![v,N,X,Y] K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C1.originalCommon≠0 := by
  rw [K811Color2FirstAxisC1CommonGuards811.factorization v N X Y r]
  fin_cases r
  · change (1 : K) * (factorValue v N X Y 4)^1 * (factorValue v N X Y 5)^1 * (factorValue v N X Y 6)^1 * (factorValue v N X Y 2)^1 * (factorValue v N X Y 0)^1 * (factorValue v N X Y 1)^1≠0
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K)≠0) (pow_ne_zero 1 (hF 4 (by decide)))) (pow_ne_zero 1 (hF 5 (by decide)))) (pow_ne_zero 1 (hF 6 (by decide)))) (pow_ne_zero 1 (hF 2 (by decide)))) (pow_ne_zero 1 (hF 0 (by decide)))) (pow_ne_zero 1 (hF 1 (by decide))))

/-- Original coefficient1 balance, valid at the old upper endpoint k1=n. -/
theorem actual_normalized_balance1 (v : K) [Ore.QGeneric v] (n k1 k2 : ℕ)
    (h2 : k2 ≤ n) :
    (∑ i : Fin 19, eval ![v,v^n,(v^k1)^2,(v^k2)^2] (K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C1.originalNumeratorCircuits i) /
      eval ![v,v^n,(v^k1)^2,(v^k2)^2] (K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C1.originalDenominatorCircuits i))=0 :=
  K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C1.original_rational_algebra _
    (fun i => denominator_nonzero1 _ _ _ _ (actual_regular_factors v n k1 k2 h2) i)
    (common_nonzero1 _ _ _ _ (actual_regular_factors v n k1 k2 h2) 0)

theorem denominator_nonzero2 (v N X Y : K)
    (hF : ∀ i, i ≠ 3 → factorValue v N X Y i≠0) (r : Fin 19) :
    eval ![v,N,X,Y] (K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C2.originalDenominatorCircuits r)≠0 := by
  rw [K811Color2FirstAxisC2DenominatorGuards811.factorization]
  fin_cases r
  · change (1 : K) * (factorValue v N X Y 0)^1 * (factorValue v N X Y 1)^1≠0
    exact (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K)≠0) (pow_ne_zero 1 (hF 0 (by decide)))) (pow_ne_zero 1 (hF 1 (by decide))))
  · change (1 : K) * (factorValue v N X Y 4)^1 * (factorValue v N X Y 5)^1 * (factorValue v N X Y 6)^1 * (factorValue v N X Y 2)^1 * (factorValue v N X Y 0)^1 * (factorValue v N X Y 1)^1≠0
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K)≠0) (pow_ne_zero 1 (hF 4 (by decide)))) (pow_ne_zero 1 (hF 5 (by decide)))) (pow_ne_zero 1 (hF 6 (by decide)))) (pow_ne_zero 1 (hF 2 (by decide)))) (pow_ne_zero 1 (hF 0 (by decide)))) (pow_ne_zero 1 (hF 1 (by decide))))
  · change (1 : K)≠0
    exact (by norm_num : (1 : K)≠0)
  · change (1 : K) * (factorValue v N X Y 4)^1 * (factorValue v N X Y 5)^1 * (factorValue v N X Y 6)^1 * (factorValue v N X Y 2)^1 * (factorValue v N X Y 1)^1≠0
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K)≠0) (pow_ne_zero 1 (hF 4 (by decide)))) (pow_ne_zero 1 (hF 5 (by decide)))) (pow_ne_zero 1 (hF 6 (by decide)))) (pow_ne_zero 1 (hF 2 (by decide)))) (pow_ne_zero 1 (hF 1 (by decide))))
  · change (1 : K)≠0
    exact (by norm_num : (1 : K)≠0)
  · change (-1 : K) * (factorValue v N X Y 5)^1 * (factorValue v N X Y 6)^1 * (factorValue v N X Y 2)^1 * (factorValue v N X Y 0)^1≠0
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K)≠0) (pow_ne_zero 1 (hF 5 (by decide)))) (pow_ne_zero 1 (hF 6 (by decide)))) (pow_ne_zero 1 (hF 2 (by decide)))) (pow_ne_zero 1 (hF 0 (by decide))))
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
  · change (-1 : K) * (factorValue v N X Y 5)^1 * (factorValue v N X Y 6)^1 * (factorValue v N X Y 2)^1≠0
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K)≠0) (pow_ne_zero 1 (hF 5 (by decide)))) (pow_ne_zero 1 (hF 6 (by decide)))) (pow_ne_zero 1 (hF 2 (by decide))))
  · change (1 : K) * (factorValue v N X Y 2)^1 * (factorValue v N X Y 0)^1≠0
    exact (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K)≠0) (pow_ne_zero 1 (hF 2 (by decide)))) (pow_ne_zero 1 (hF 0 (by decide))))
  · change (-1 : K) * (factorValue v N X Y 4)^1 * (factorValue v N X Y 5)^1 * (factorValue v N X Y 6)^1 * (factorValue v N X Y 2)^1≠0
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K)≠0) (pow_ne_zero 1 (hF 4 (by decide)))) (pow_ne_zero 1 (hF 5 (by decide)))) (pow_ne_zero 1 (hF 6 (by decide)))) (pow_ne_zero 1 (hF 2 (by decide))))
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

theorem common_nonzero2 (v N X Y : K)
    (hF : ∀ i, i ≠ 3 → factorValue v N X Y i≠0) (r : Fin 1) :
    eval ![v,N,X,Y] K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C2.originalCommon≠0 := by
  rw [K811Color2FirstAxisC2CommonGuards811.factorization v N X Y r]
  fin_cases r
  · change (1 : K) * (factorValue v N X Y 4)^1 * (factorValue v N X Y 5)^1 * (factorValue v N X Y 6)^1 * (factorValue v N X Y 2)^1 * (factorValue v N X Y 0)^1 * (factorValue v N X Y 1)^1≠0
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K)≠0) (pow_ne_zero 1 (hF 4 (by decide)))) (pow_ne_zero 1 (hF 5 (by decide)))) (pow_ne_zero 1 (hF 6 (by decide)))) (pow_ne_zero 1 (hF 2 (by decide)))) (pow_ne_zero 1 (hF 0 (by decide)))) (pow_ne_zero 1 (hF 1 (by decide))))

/-- Original coefficient2 balance, valid at the old upper endpoint k1=n. -/
theorem actual_normalized_balance2 (v : K) [Ore.QGeneric v] (n k1 k2 : ℕ)
    (h2 : k2 ≤ n) :
    (∑ i : Fin 19, eval ![v,v^n,(v^k1)^2,(v^k2)^2] (K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C2.originalNumeratorCircuits i) /
      eval ![v,v^n,(v^k1)^2,(v^k2)^2] (K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C2.originalDenominatorCircuits i))=0 :=
  K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C2.original_rational_algebra _
    (fun i => denominator_nonzero2 _ _ _ _ (actual_regular_factors v n k1 k2 h2) i)
    (common_nonzero2 _ _ _ _ (actual_regular_factors v n k1 k2 h2) 0)

theorem denominator_nonzero3 (v N X Y : K)
    (hF : ∀ i, i ≠ 3 → factorValue v N X Y i≠0) (r : Fin 19) :
    eval ![v,N,X,Y] (K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.originalDenominatorCircuits r)≠0 := by
  rw [K811Color2FirstAxisC3DenominatorGuards811.factorization]
  fin_cases r
  · change (1 : K) * (factorValue v N X Y 0)^1 * (factorValue v N X Y 1)^1≠0
    exact (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K)≠0) (pow_ne_zero 1 (hF 0 (by decide)))) (pow_ne_zero 1 (hF 1 (by decide))))
  · change (-1 : K) * (factorValue v N X Y 4)^2 * (factorValue v N X Y 5)^2 * (factorValue v N X Y 6)^2 * (factorValue v N X Y 2)^1 * (factorValue v N X Y 0)^1 * (factorValue v N X Y 1)^1≠0
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K)≠0) (pow_ne_zero 2 (hF 4 (by decide)))) (pow_ne_zero 2 (hF 5 (by decide)))) (pow_ne_zero 2 (hF 6 (by decide)))) (pow_ne_zero 1 (hF 2 (by decide)))) (pow_ne_zero 1 (hF 0 (by decide)))) (pow_ne_zero 1 (hF 1 (by decide))))
  · change (1 : K) * (factorValue v N X Y 4)^2 * (factorValue v N X Y 5)^2 * (factorValue v N X Y 6)^2 * (factorValue v N X Y 2)^1 * (factorValue v N X Y 1)^1≠0
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K)≠0) (pow_ne_zero 2 (hF 4 (by decide)))) (pow_ne_zero 2 (hF 5 (by decide)))) (pow_ne_zero 2 (hF 6 (by decide)))) (pow_ne_zero 1 (hF 2 (by decide)))) (pow_ne_zero 1 (hF 1 (by decide))))
  · change (1 : K) * (factorValue v N X Y 4)^2 * (factorValue v N X Y 5)^2 * (factorValue v N X Y 6)^2 * (factorValue v N X Y 2)^1 * (factorValue v N X Y 1)^1≠0
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K)≠0) (pow_ne_zero 2 (hF 4 (by decide)))) (pow_ne_zero 2 (hF 5 (by decide)))) (pow_ne_zero 2 (hF 6 (by decide)))) (pow_ne_zero 1 (hF 2 (by decide)))) (pow_ne_zero 1 (hF 1 (by decide))))
  · change (-1 : K) * (factorValue v N X Y 4)^2 * (factorValue v N X Y 5)^3 * (factorValue v N X Y 6)^3 * (factorValue v N X Y 2)^1 * (factorValue v N X Y 7)^1 * (factorValue v N X Y 1)^1≠0
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K)≠0) (pow_ne_zero 2 (hF 4 (by decide)))) (pow_ne_zero 3 (hF 5 (by decide)))) (pow_ne_zero 3 (hF 6 (by decide)))) (pow_ne_zero 1 (hF 2 (by decide)))) (pow_ne_zero 1 (hF 7 (by decide)))) (pow_ne_zero 1 (hF 1 (by decide))))
  · change (-1 : K) * (factorValue v N X Y 5)^3 * (factorValue v N X Y 6)^3 * (factorValue v N X Y 2)^1 * (factorValue v N X Y 7)^1 * (factorValue v N X Y 0)^1≠0
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K)≠0) (pow_ne_zero 3 (hF 5 (by decide)))) (pow_ne_zero 3 (hF 6 (by decide)))) (pow_ne_zero 1 (hF 2 (by decide)))) (pow_ne_zero 1 (hF 7 (by decide)))) (pow_ne_zero 1 (hF 0 (by decide))))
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
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K)≠0) (pow_ne_zero 3 (hF 5 (by decide)))) (pow_ne_zero 3 (hF 6 (by decide)))) (pow_ne_zero 1 (hF 2 (by decide)))) (pow_ne_zero 1 (hF 7 (by decide))))
  · change (1 : K)≠0
    exact (by norm_num : (1 : K)≠0)
  · change (1 : K) * (factorValue v N X Y 5)^1 * (factorValue v N X Y 6)^1 * (factorValue v N X Y 2)^1 * (factorValue v N X Y 7)^1 * (factorValue v N X Y 0)^1≠0
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K)≠0) (pow_ne_zero 1 (hF 5 (by decide)))) (pow_ne_zero 1 (hF 6 (by decide)))) (pow_ne_zero 1 (hF 2 (by decide)))) (pow_ne_zero 1 (hF 7 (by decide)))) (pow_ne_zero 1 (hF 0 (by decide))))
  · change (1 : K) * (factorValue v N X Y 4)^1 * (factorValue v N X Y 5)^3 * (factorValue v N X Y 6)^3 * (factorValue v N X Y 2)^1 * (factorValue v N X Y 7)^1≠0
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K)≠0) (pow_ne_zero 1 (hF 4 (by decide)))) (pow_ne_zero 3 (hF 5 (by decide)))) (pow_ne_zero 3 (hF 6 (by decide)))) (pow_ne_zero 1 (hF 2 (by decide)))) (pow_ne_zero 1 (hF 7 (by decide))))
  · change (1 : K) * (factorValue v N X Y 4)^2 * (factorValue v N X Y 5)^3 * (factorValue v N X Y 6)^3 * (factorValue v N X Y 2)^1 * (factorValue v N X Y 7)^1≠0
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K)≠0) (pow_ne_zero 2 (hF 4 (by decide)))) (pow_ne_zero 3 (hF 5 (by decide)))) (pow_ne_zero 3 (hF 6 (by decide)))) (pow_ne_zero 1 (hF 2 (by decide)))) (pow_ne_zero 1 (hF 7 (by decide))))

theorem common_nonzero3 (v N X Y : K)
    (hF : ∀ i, i ≠ 3 → factorValue v N X Y i≠0) (r : Fin 1) :
    eval ![v,N,X,Y] K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.originalCommon≠0 := by
  rw [K811Color2FirstAxisC3CommonGuards811.factorization v N X Y r]
  fin_cases r
  · change (-1 : K) * (factorValue v N X Y 4)^2 * (factorValue v N X Y 5)^3 * (factorValue v N X Y 6)^3 * (factorValue v N X Y 2)^1 * (factorValue v N X Y 7)^1 * (factorValue v N X Y 0)^1 * (factorValue v N X Y 1)^1≠0
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K)≠0) (pow_ne_zero 2 (hF 4 (by decide)))) (pow_ne_zero 3 (hF 5 (by decide)))) (pow_ne_zero 3 (hF 6 (by decide)))) (pow_ne_zero 1 (hF 2 (by decide)))) (pow_ne_zero 1 (hF 7 (by decide)))) (pow_ne_zero 1 (hF 0 (by decide)))) (pow_ne_zero 1 (hF 1 (by decide))))

/-- Original coefficient3 balance, valid at the old upper endpoint k1=n. -/
theorem actual_normalized_balance3 (v : K) [Ore.QGeneric v] (n k1 k2 : ℕ)
    (h2 : k2 ≤ n) :
    (∑ i : Fin 19, eval ![v,v^n,(v^k1)^2,(v^k2)^2] (K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.originalNumeratorCircuits i) /
      eval ![v,v^n,(v^k1)^2,(v^k2)^2] (K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.originalDenominatorCircuits i))=0 :=
  K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.original_rational_algebra _
    (fun i => denominator_nonzero3 _ _ _ _ (actual_regular_factors v n k1 k2 h2) i)
    (common_nonzero3 _ _ _ _ (actual_regular_factors v n k1 k2 h2) 0)

#print axioms actual_regular_factors
#print axioms actual_normalized_balance1
#print axioms actual_normalized_balance2
#print axioms actual_normalized_balance3
end
end JonesRec.Skein.K811Color2FirstAxisNormalizedEndpoint811
