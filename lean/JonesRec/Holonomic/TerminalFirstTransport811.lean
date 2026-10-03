import JonesRec.Holonomic.TerminalFirstFinite811

/-! The actual cleared first transport, including its scalar endpoint defect.
The unweighted pair is regular at the endpoint. Its surviving correction is
the genuine joint-top first child, rather than an independently zero row. -/
namespace JonesRec.Holonomic.TerminalFirstTransport811
open QSeries QSeries.RacahNewton TerminalFirstState811 TerminalFirstEndpoint811
open FirstK2PairAction811 ChannelFluxFace811
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 2000000

def expandedMatrix4 (v N V : K) : Matrix (Fin 4) (Fin 4) K := fun c d =>
  ChannelLocalRational811.leafKExpanded true v N V (pairBits c).1 (pairBits d).1*
    ChannelLocalRational811.nodeKExpanded false v N V N (pairBits c).2 (pairBits d).2

theorem actual_unweighted_at (v : K) [Ore.QGeneric v] (n k : ℕ) :
    unweightedMatrix4 v n k=expandedMatrix4 v (v^n) (v^k) := by
  unfold unweightedMatrix4 expandedMatrix4
  rw [ChannelLocalRational811.leafK_at,ChannelLocalRational811.nodeK_at]

theorem actual_expanded_pair_k1 (v : K) [Ore.QGeneric v] (n k : ℕ) :
    actualPair v n (k+1) n=(expandedMatrix4 v (v^n) (v^k)).mulVec
      (actualPair v n k n) := by
  rw [← actual_unweighted_at]
  exact actual_pair_k1 v n k

private theorem denominator_ne (v : K) [Ore.QGeneric v] (n k : ℕ) (hk : k<n) :
    indexDenominator v n k≠0 := by
  have hq (m : ℤ) (hm : 0 < m) : qn v m ≠ 0 := by
    have h := quantum_generic v m.toNat m.toNat (by omega) le_rfl
    simpa only [Int.toNat_of_nonneg (by omega : 0 ≤ m)] using h
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (hq _ (by omega)))
    (hq _ (by omega))) (hq _ (by omega))

theorem actual_edge_defect (v : K) [Ore.QGeneric v] (n k : ℕ) (hk : k≤n) :
    indexDenominator v n k*NewtonSource811.edgeWeight v n (k+1)+
      NewtonSource811.edgeWeight v n k=
      if k=n then NewtonSource811.edgeWeight v n n else 0 := by
  by_cases he : k=n
  · subst k
    simp [indexDenominator_face]
  · have hi : k<n := by omega
    rw [if_neg he,ChannelNetwork811.edge_index_interior v n k hi]
    change indexDenominator v n k*(-NewtonSource811.edgeWeight v n k/indexDenominator v n k)+
      NewtonSource811.edgeWeight v n k=0
    field_simp [denominator_ne v n k hi]
    ring

theorem actual_cleared_pair_correction (v : K) [Ore.QGeneric v] (n k : ℕ)
    (hk : k≤n) (c : Fin 4) :
    indexDenominator v n k*NewtonSource811.edgeWeight v n (k+1)*
        actualPair v n (k+1) n c+
      NewtonSource811.edgeWeight v n k*
        (unweightedMatrix4 v n k).mulVec (actualPair v n k n) c=
      if k=n then NewtonSource811.edgeWeight v n n*actualPair v n (n+1) n c else 0 := by
  rw [← actual_pair_k1]
  calc
    _=(indexDenominator v n k*NewtonSource811.edgeWeight v n (k+1)+
        NewtonSource811.edgeWeight v n k)*actualPair v n (k+1) n c := by ring
    _=_ := by
      rw [actual_edge_defect v n k hk]
      split_ifs with he
      · subst k
        rfl
      · exact zero_mul _

theorem actual_contracted_correction (v : K) [Ore.QGeneric v] (n k : ℕ)
    (hk : k≤n) (c : Fin 4 → K) :
    (indexDenominator v n k*NewtonSource811.edgeWeight v n (k+1)+
        NewtonSource811.edgeWeight v n k)*dotProduct c (actualPair v n (k+1) n)=
      if k=n then -c 3*qn v ((n:ℤ)+1)^2*qn v (2*(n:ℤ)+2)*firstChild v n else 0 := by
  rw [actual_edge_defect v n k hk]
  split_ifs with he
  · subst k
    exact actual_upper_contraction v n c
  · exact zero_mul _

theorem actual_finite_correction (v : K) [Ore.QGeneric v] (n : ℕ) (c : ℕ → Fin 4 → K) :
    (∑ k ∈ Finset.range (n+1),
      (indexDenominator v n k*NewtonSource811.edgeWeight v n (k+1)+
        NewtonSource811.edgeWeight v n k)*dotProduct (c k) (actualPair v n (k+1) n))=
      -(c n) 3*qn v ((n:ℤ)+1)^2*qn v (2*(n:ℤ)+2)*firstChild v n := by
  calc
    _=∑ k ∈ Finset.range (n+1),
        if k=n then -(c k) 3*qn v ((n:ℤ)+1)^2*qn v (2*(n:ℤ)+2)*firstChild v n else 0 := by
      apply Finset.sum_congr rfl
      intro k hk
      exact actual_contracted_correction v n k (by have h := Finset.mem_range.mp hk; omega) (c k)
    _=_ := by simp

#print axioms actual_unweighted_at
#print axioms actual_expanded_pair_k1
#print axioms actual_edge_defect
#print axioms actual_cleared_pair_correction
#print axioms actual_contracted_correction
#print axioms actual_finite_correction
end
end JonesRec.Holonomic.TerminalFirstTransport811
