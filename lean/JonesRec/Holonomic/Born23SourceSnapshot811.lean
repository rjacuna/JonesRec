import JonesRec.Holonomic.Born23SourceFactors811
import JonesRec.Ore.Check.Ann.A811Born23Scalar.FULLINCIDENT_N_2_C3
import JonesRec.Ore.Check.Ann.A811Born23Scalar.FULLINCIDENT_N_8_C3
import JonesRec.Ore.Check.Ann.A811Born23Scalar.FULLINCIDENT_N_11_C3

/-! Literal original source fractions, specialized only at the actual X2=1.
The compact source transport is connected to the immutable scalar snapshot;
no divided endpoint or finite recurrence is inferred here. -/
namespace JonesRec.Holonomic.Born23SourceSnapshot811
open Born23Incident811 Born23IncidentRational811 Born23SourceFactors811
open Recon.PolynomialCircuit JonesRec.Ore.Check.A811Born23Scalar
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 2000000

def literalNumeratorZero (v N X : K) : K :=
  eval (FULLINCIDENT_N_2_C3.atOne ![v,N,X]) (FULLINCIDENT_N_2_C3.originalNumeratorCircuits 0)

theorem literal_numerator_zero (v N X : K) :
    literalNumeratorZero v N X=originalNumeratorZero v N X := by
  change eval (![v,N,X,1] : Fin 4 → K) FULLINCIDENT_N_2_C3.p1 = _
  simp [FULLINCIDENT_N_2_C3.p1_chunk0, FULLINCIDENT_N_2_C3.p1,eval,originalNumeratorZero]
  ring

def literalDenominatorZero (v N X : K) : K :=
  eval (FULLINCIDENT_N_2_C3.atOne ![v,N,X]) (FULLINCIDENT_N_2_C3.originalDenominatorCircuits 0)

theorem literal_denominator_zero (v N X : K) :
    literalDenominatorZero v N X=originalDenominatorZero v N X := by
  change eval (![v,N,X,1] : Fin 4 → K) FULLINCIDENT_N_2_C3.p9 = _
  simp [FULLINCIDENT_N_2_C3.p9_chunk0, FULLINCIDENT_N_2_C3.p9,eval,originalDenominatorZero]
  ring

theorem literal_zero_fraction (v N X : K) (h : Regular v N X) :
    literalNumeratorZero v N X/literalDenominatorZero v N X=scalarZero v N X := by
  rw [literal_numerator_zero,literal_denominator_zero,original_zero_fraction v N X h]

def literalNumeratorOne (v N X : K) : K :=
  eval (FULLINCIDENT_N_8_C3.atOne ![v,N,X]) (FULLINCIDENT_N_8_C3.originalNumeratorCircuits 0)

theorem literal_numerator_one (v N X : K) :
    literalNumeratorOne v N X=originalNumeratorOne v N X := by
  change eval (![v,N,X,1] : Fin 4 → K) FULLINCIDENT_N_8_C3.p1 = _
  simp [FULLINCIDENT_N_8_C3.p1_chunk0, FULLINCIDENT_N_8_C3.p1_chunk1, FULLINCIDENT_N_8_C3.p1_chunk2, FULLINCIDENT_N_8_C3.p1_chunk3, FULLINCIDENT_N_8_C3.p1,eval,originalNumeratorOne]
  ring

def literalDenominatorOne (v N X : K) : K :=
  eval (FULLINCIDENT_N_8_C3.atOne ![v,N,X]) (FULLINCIDENT_N_8_C3.originalDenominatorCircuits 0)

theorem literal_denominator_one (v N X : K) :
    literalDenominatorOne v N X=originalDenominatorOne v N X := by
  change eval (![v,N,X,1] : Fin 4 → K) FULLINCIDENT_N_8_C3.p8 = _
  simp [FULLINCIDENT_N_8_C3.p8_chunk0, FULLINCIDENT_N_8_C3.p8_chunk1, FULLINCIDENT_N_8_C3.p8_chunk2, FULLINCIDENT_N_8_C3.p8_chunk3, FULLINCIDENT_N_8_C3.p8,eval,originalDenominatorOne]
  ring

theorem literal_one_fraction (v N X : K) (h : Regular v N X) :
    literalNumeratorOne v N X/literalDenominatorOne v N X=scalarOne v N X := by
  rw [literal_numerator_one,literal_denominator_one,original_one_fraction v N X h]

def literalNumeratorTwo (v N X : K) : K :=
  eval (FULLINCIDENT_N_11_C3.atOne ![v,N,X]) (FULLINCIDENT_N_11_C3.originalNumeratorCircuits 0)

theorem literal_numerator_two (v N X : K) :
    literalNumeratorTwo v N X=originalNumeratorTwo v N X := by
  change eval (![v,N,X,1] : Fin 4 → K) FULLINCIDENT_N_11_C3.p1 = _
  simp [FULLINCIDENT_N_11_C3.p1_chunk0, FULLINCIDENT_N_11_C3.p1_chunk1, FULLINCIDENT_N_11_C3.p1_chunk2, FULLINCIDENT_N_11_C3.p1_chunk3, FULLINCIDENT_N_11_C3.p1,eval,originalNumeratorTwo, originalNumeratorOne]
  ring

def literalDenominatorTwo (v N X : K) : K :=
  eval (FULLINCIDENT_N_11_C3.atOne ![v,N,X]) (FULLINCIDENT_N_11_C3.originalDenominatorCircuits 0)

theorem literal_denominator_two (v N X : K) :
    literalDenominatorTwo v N X=originalDenominatorTwo v N X := by
  change eval (![v,N,X,1] : Fin 4 → K) FULLINCIDENT_N_11_C3.p8 = _
  simp [FULLINCIDENT_N_11_C3.p8_chunk0, FULLINCIDENT_N_11_C3.p8_chunk1, FULLINCIDENT_N_11_C3.p8_chunk2, FULLINCIDENT_N_11_C3.p8_chunk3, FULLINCIDENT_N_11_C3.p8_chunk4, FULLINCIDENT_N_11_C3.p8_chunk5, FULLINCIDENT_N_11_C3.p8_chunk6, FULLINCIDENT_N_11_C3.p8_chunk7, FULLINCIDENT_N_11_C3.p8_chunk8, FULLINCIDENT_N_11_C3.p8,eval,originalDenominatorTwo, originalDenominatorOne]
  ring

theorem literal_two_fraction (v N X : K) (h : Regular v N X) :
    literalNumeratorTwo v N X/literalDenominatorTwo v N X=scalarTwo v N X := by
  rw [literal_numerator_two,literal_denominator_two,original_two_fraction v N X h]

theorem literal_zero_source (v N V : K) (h : Regular v N (V^2)) (hV : V ≠ 0)
    (c : Fin 2) :
    literalNumeratorZero v N (V^2)/literalDenominatorZero v N (V^2)=
      originalSourceZero v N V c := by
  rw [literal_zero_fraction v N (V^2) h,source_zero_factor v N V h hV]

theorem literal_one_source (v N V : K) (h : Regular v N (V^2)) (hV : V ≠ 0) :
    literalNumeratorOne v N (V^2)/literalDenominatorOne v N (V^2)=
      originalSourceOne v N V 1 := by
  rw [literal_one_fraction v N (V^2) h,source_one_factor v N V h hV]

theorem literal_two_source (v N V : K) (h : Regular v N (V^2)) (hV : V ≠ 0) :
    literalNumeratorTwo v N (V^2)/literalDenominatorTwo v N (V^2)=
      originalSourceTwo v N V 1 := by
  rw [literal_two_fraction v N (V^2) h,source_two_factor v N V h hV]

theorem actual_source_denominators (v : K) [Ore.QGeneric v] (n k : ℕ)
    (hk : k ≤ n+1) :
    literalDenominatorZero v (v^n) ((v^k)^2) ≠ 0 ∧
      literalDenominatorOne v (v^n) ((v^k)^2) ≠ 0 ∧
      literalDenominatorTwo v (v^n) ((v^k)^2) ≠ 0 := by
  rw [literal_denominator_zero,literal_denominator_one,literal_denominator_two]
  exact original_denominators_ne _ _ _ (regular_at v n k hk)

/-- Actual color transport with the literal immutable source fraction.
Only source denominator genericity is discharged, including the last old index. -/
theorem actual_source_zero (v : K) [Ore.QGeneric v] (n k : ℕ) (hk : k ≤ n) :
    weighted v (n+1) k 0=
      originalOutsideColorFactor v (v^n)*
        (literalNumeratorZero v (v^n) ((v^k)^2)/literalDenominatorZero v (v^n) ((v^k)^2))*
        (weighted v n k 0+weighted v n k 1) := by
  rw [original_source_zero v n k hk]
  have hv : v^k ≠ 0 := pow_ne_zero _ Ore.QGeneric.ne_zero
  have h := regular_at v n k (by omega : k ≤ n+1)
  simp only [dotProduct,Fin.sum_univ_two,
    ← literal_zero_source v (v^n) (v^k) h hv 0,
    ← literal_zero_source v (v^n) (v^k) h hv 1]
  ring

theorem actual_source_one (v : K) [Ore.QGeneric v] (n k : ℕ) (hk : k ≤ n) :
    weighted v (n+1) k 1=
      originalOutsideColorFactor v (v^n)*
        (literalNumeratorOne v (v^n) ((v^k)^2)/literalDenominatorOne v (v^n) ((v^k)^2))*
        weighted v n k 1 := by
  rw [original_source_one v n k hk]
  have h := literal_one_source v (v^n) (v^k) (regular_at v n k (by omega))
    (pow_ne_zero _ Ore.QGeneric.ne_zero)
  simp only [dotProduct,Fin.sum_univ_two,originalSourceOne,
    Matrix.cons_val_zero,Matrix.cons_val_one,zero_mul,zero_add] at h ⊢
  rw [← h]
  ring

theorem actual_source_two (v : K) [Ore.QGeneric v] (n k : ℕ) (hk : k ≤ n) :
    weighted v (n+1) k 1/((v^k)^2-v^(-2:ℤ))=
      originalOutsideColorFactor v (v^n)*
        (literalNumeratorTwo v (v^n) ((v^k)^2)/literalDenominatorTwo v (v^n) ((v^k)^2))*
        weighted v n k 1 := by
  rw [original_source_two v n k hk]
  have h := literal_two_source v (v^n) (v^k) (regular_at v n k (by omega))
    (pow_ne_zero _ Ore.QGeneric.ne_zero)
  simp only [dotProduct,Fin.sum_univ_two,originalSourceTwo,
    Matrix.cons_val_zero,Matrix.cons_val_one,zero_mul,zero_add] at h ⊢
  rw [← h]
  ring

/-- The original source fractions now integrate against the actual finite
state. The outside gauge is independent of the first index, and the created
last index is the retained child rather than a regularity assumption. -/
theorem finite_literal_zero (v : K) [Ore.QGeneric v] (n : ℕ) :
    Born23State811.source v (n+1) 0=
      originalOutsideColorFactor v (v^n)*
        (∑ k ∈ Finset.range (n+1),
          (literalNumeratorZero v (v^n) ((v^k)^2)/literalDenominatorZero v (v^n) ((v^k)^2))*
          (weighted v n k 0+weighted v n k 1))+
        createdCoefficientZero v n*Born23State811.source v n 3 := by
  rw [source_zero,Finset.sum_range_succ,created_zero,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  simpa only [mul_assoc] using
    actual_source_zero v n k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))

theorem finite_literal_one (v : K) [Ore.QGeneric v] (n : ℕ) :
    Born23State811.source v (n+1) 1=
      originalOutsideColorFactor v (v^n)*
        (∑ k ∈ Finset.range (n+1),
          (literalNumeratorOne v (v^n) ((v^k)^2)/literalDenominatorOne v (v^n) ((v^k)^2))*
          weighted v n k 1)+
        createdCoefficientOne v n*Born23State811.source v n 3 := by
  rw [source_one,Finset.sum_range_succ,created_one,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  simpa only [mul_assoc] using
    actual_source_one v n k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))

theorem finite_literal_two (v : K) [Ore.QGeneric v] (n : ℕ) :
    Born23State811.source v (n+1) 2=
      originalOutsideColorFactor v (v^n)*
        (∑ k ∈ Finset.range (n+1),
          (literalNumeratorTwo v (v^n) ((v^k)^2)/literalDenominatorTwo v (v^n) ((v^k)^2))*
          weighted v n k 1)+
        (createdCoefficientOne v n*Born23State811.source v n 3)/((v^(n+1))^2-v^(-2:ℤ)) := by
  rw [source_two,Finset.sum_range_succ,created_one,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  simpa only [mul_assoc] using
    actual_source_two v n k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))

#print axioms literal_numerator_zero
#print axioms literal_denominator_zero
#print axioms literal_numerator_one
#print axioms literal_denominator_one
#print axioms literal_numerator_two
#print axioms literal_denominator_two
#print axioms literal_zero_source
#print axioms literal_one_source
#print axioms literal_two_source
#print axioms actual_source_denominators
#print axioms actual_source_zero
#print axioms actual_source_one
#print axioms actual_source_two
#print axioms finite_literal_zero
#print axioms finite_literal_one
#print axioms finite_literal_two
end
end JonesRec.Holonomic.Born23SourceSnapshot811
