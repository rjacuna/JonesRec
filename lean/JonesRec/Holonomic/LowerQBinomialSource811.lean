import JonesRec.Holonomic.LowerQBinomial811
import JonesRec.Holonomic.ChannelWeights811
import JonesRec.Holonomic.ChannelBoundary811

/-! The actual lower-face readout transform. Finite summation and support
justify the triangle interchange; no sequence annihilation is assumed. -/
namespace JonesRec.Holonomic.LowerQBinomialSource811
open QSeries QSeries.RacahNewton
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 2000000

def coefficient (v : K) (k : ℕ) : K := (-1)^k*v^k*(rf v (k:ℤ))^2
def prefactor (v : K) (n : ℕ) : K := (-1)^n*v^(-((n:ℤ)^2)-2*n)

private theorem term_sum_extend (v : K) (n j : ℕ) (hj : j ≤ n) :
    (∑ k ∈ Finset.range (n+1), LowerQBinomial811.term v j k)=LowerQBinomial811.sum v j := by
  symm
  apply Finset.sum_subset (Finset.range_mono (by omega))
  intro k hk hnot
  exact LowerQBinomial811.term_support v j k (by simp only [Finset.mem_range] at hk hnot; omega)

private theorem cubic_weight (v : K) (j : ℕ) :
    TwistedChannel.weight true v j*((-1)^j*v^(j*(j+1)))=TwistedSource811.vertexWeight v 3 j := by
  rw [← ChannelWeights811.vertexWeight_two]
  have hb : (-1:K)^j*v^(j*(j+1))=TwistedSource811.basicWeight v j := by
    unfold TwistedSource811.basicWeight
    rw [← zpow_natCast v (j*(j+1))]
    push_cast
    rfl
  rw [hb]
  unfold TwistedSource811.vertexWeight
  simp only [zpow_ofNat]
  ring

theorem positive_transform (v : K) [Ore.QGeneric v] (n : ℕ) :
    (∑ k ∈ Finset.range (n+1), coefficient v k*TwistedChannel.source true v n k)=
      ChannelWeights811.vertexOne v 3 n 0 := by
  unfold TwistedChannel.source ChannelWeights811.vertexOne
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  have hs : (∑ k ∈ Finset.range (n+1), coefficient v k*TwistedChannel.term true v k j)=
      (TwistedChannel.weight true v j*qn v (2*(j:ℤ)+1))*LowerQBinomial811.sum v j := by
    rw [← term_sum_extend v n j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    unfold coefficient TwistedChannel.term LowerQBinomial811.term
    ring
  rw [hs,LowerQBinomial811.closed_sum]
  have hf : NewtonSource811.labelFactor v j 0=1 := by
    simpa [NewtonSource811.labelFactor] using ChannelBoundary811.factorial_reciprocal v j
  rw [hf,mul_one]
  linear_combination qn v (2*(j:ℤ)+1)*(cubic_weight v j)

theorem negative_weight (v : K) [Ore.QGeneric v] (n k : ℕ) (hk : k ≤ n) :
    NewtonSource811.edgeWeight v n k*TwoIndexChannel.source false v n k 0=
      prefactor v n*coefficient v k := by
  have hv : v ≠ 0 := Ore.QGeneric.ne_zero
  have hf (m : ℕ) : qfac v m ≠ 0 := qfac_ne_zero (quantum_generic v m) m le_rfl
  have hr : rf v ((n:ℤ)-k)=(qfac v (n-k))⁻¹ := by
    rw [rf_of_nonneg v (by omega),show ((n:ℤ)-k).toNat=n-k by omega]
  rw [NegativeFace811.source_closed]
  unfold NewtonSource811.edgeWeight prefactor coefficient
  rw [hr,rf_of_nonneg v (by omega : (0:ℤ) ≤ k),Int.toNat_natCast,
    show (k:ℤ)+1-((n:ℤ)+1)^2=(-((n:ℤ)^2)-2*n)+(k:ℤ) by ring,zpow_add₀ hv,zpow_natCast]
  field_simp [hf k,hf (n-k),hf (n+k+1)]

/-- The original lower first-axis readout, for every natural color. -/
theorem actual_lower_transform (v : K) [Ore.QGeneric v] (n : ℕ) :
    (∑ k ∈ Finset.range (n+1), NewtonSource811.edgeWeight v n k*
      TwistedChannel.source true v n k*TwoIndexChannel.source false v n k 0)=
      prefactor v n*ChannelWeights811.vertexOne v 3 n 0 := by
  rw [← positive_transform,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hn := negative_weight v n k (by have := Finset.mem_range.mp hk; omega)
  linear_combination TwistedChannel.source true v n k*hn

/-- The actual first-axis contraction on the lower second-axis face. The
remaining edge and channels keep their defining all-index support. -/
theorem actual_lower_readout (v : K) [Ore.QGeneric v] (n k3 : ℕ) :
    (∑ k ∈ Finset.range (n+1), TwistedSource811.scale v n*
      ChannelNetwork811.term v n k 0 k3)=
      TwistedSource811.scale v n*NewtonSource811.edgeWeight v n 0*
        NewtonSource811.edgeWeight v n k3*prefactor v n*
        ChannelWeights811.vertexOne v 3 n 0*
        TwistedChannel.source true v n k3*TwistedChannel.source false v n k3 := by
  have hm : TwoIndexChannel.source true v n 0 k3=TwistedChannel.source true v n k3 := by
    rw [TwoIndexChannel.source_symm,ChannelBoundary811.positive_source_face]
  calc
    _ = (TwistedSource811.scale v n*NewtonSource811.edgeWeight v n 0*
          NewtonSource811.edgeWeight v n k3*TwistedChannel.source true v n k3*
          TwistedChannel.source false v n k3)*
        (∑ k ∈ Finset.range (n+1), NewtonSource811.edgeWeight v n k*
          TwistedChannel.source true v n k*TwoIndexChannel.source false v n k 0) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      unfold ChannelNetwork811.term
      rw [hm]
      ring
    _ = _ := by
      rw [actual_lower_transform]
      ring

#print axioms positive_transform
#print axioms negative_weight
#print axioms actual_lower_transform
#print axioms actual_lower_readout
end
end JonesRec.Holonomic.LowerQBinomialSource811
