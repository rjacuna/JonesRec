import JonesRec.Holonomic.BornPhysicalColor811
import JonesRec.Holonomic.TerminalFirstState811

/-! Genuine first prefix on the new second-index face. The new negative
middle channel is forced to its top summand; it is not an old-color source
or a same-color terminal quotient. Both first-index endpoints are retained. -/
namespace JonesRec.Holonomic.PhysicalSecondCreatedPrefix811
open QSeries QSeries.RacahNewton ThirdEndpointTail811 SecondSourceTerminalPoint811
open TerminalFirstState811 ThirdEndpointSource811 BirthStratumPrimitive811
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 2000000

private theorem quantum_den (v : K) [Ore.QGeneric v] : v-v⁻¹≠0 := by
  intro hz
  have hq := quantum_generic v 1 1 (by omega) le_rfl
  simp [qn,hz] at hq

theorem negative_old_top_removed (v : K) [Ore.QGeneric v] (n k : ℕ) :
    TwoIndexChannel.term false v k n (n+1)=
      qfac v (2*n+1)*NegativeFace811.leafTerm v k (n+1) := by
  unfold TwoIndexChannel.term TwoIndexChannel.weight NegativeFace811.leafTerm
  simp only [Bool.false_eq_true,↓reduceIte,one_mul]
  rw [show n+1+n=2*n+1 by omega,
    show ((n+1 : ℕ) : ℤ)-n=1 by push_cast; ring,rf_one (quantum_den v)]
  simp only [mul_one]
  ring

theorem negative_old_leaf_removed (v : K) [Ore.QGeneric v] (n : ℕ) :
    NegativeFace811.leafTerm v n (n+1)=
      qfac v (2*n+1)*NegativeFace811.leafTerm v 0 (n+1) := by
  rw [← NegativeFace811.term_face,← TwoIndexChannel.term_symm false v 0 n]
  exact negative_old_top_removed v n 0

def constantCoefficient (v N : K) : K := -(v^6*N^4-1)/(v^5*N^4*(v^2-1))
def mixedCoefficient (v N : K) : K := (v^6*N^4-1)/(v^9*N^6)

theorem actual_prefix_coefficients (v : K) [Ore.QGeneric v] (n k : ℕ) (hk : k≤n) :
    WeightedChannelState811.edgeColorRatio v n k*negativeRatio v (v^n) ((v^k)^2)=
      constantCoefficient v (v^n)+mixedCoefficient v (v^n)*
        originalShape v (v^n) ((v^k)^2) 1 := by
  rw [BornPhysicalColor811.edge_color_profile]
  have h := RankFourPrimitive811.regular_lattice v n k
  unfold constantCoefficient mixedCoefficient negativeRatio ChannelState811Rational.colorEdge
  simp only [originalShape,Matrix.cons_val_one,Matrix.cons_val_zero]
  have hf := RankFourPrimitiveBinding811.lower_pole_ne v n k hk
  field_simp [h.v_ne,h.N_ne,h.quantum,h.mixed,hf]
  ring

def prefixSummand (v : K) (n k : ℕ) : K :=
  NewtonSource811.edgeWeight v (n+1) k*TwistedChannel.source true v (n+1) k*
    NegativeFace811.leafTerm v k (n+1)

theorem actual_old_prefix_point (v : K) [Ore.QGeneric v] (n k : ℕ) (hk : k≤n) :
    qfac v (2*n+1)*prefixSummand v n k=
      (constantCoefficient v (v^n)+mixedCoefficient v (v^n)*
        originalShape v (v^n) ((v^k)^2) 1)*
      NewtonSource811.edgeWeight v n k*
      (TwistedChannel.source true v n k+TwistedChannel.term true v k (n+1))*
      TwoIndexChannel.source false v n k n := by
  have ht := congrFun (actual_negative_terminal v n k hk) 1
  simp only [ChannelState811.vec,TwoIndexChannel.state,Matrix.cons_val_one,
    Matrix.cons_val_zero] at ht
  rw [negative_old_top_removed] at ht
  unfold prefixSummand
  rw [ChannelNetwork811.edge_color v n k hk,TwistedChannel.source_n_succ]
  change qfac v (2*n+1)*((WeightedChannelState811.edgeColorRatio v n k*
    NewtonSource811.edgeWeight v n k)*
    (TwistedChannel.source true v n k+TwistedChannel.term true v k (n+1))*
    NegativeFace811.leafTerm v k (n+1))=_
  calc
    _ = WeightedChannelState811.edgeColorRatio v n k*NewtonSource811.edgeWeight v n k*
      (TwistedChannel.source true v n k+TwistedChannel.term true v k (n+1))*
      (qfac v (2*n+1)*NegativeFace811.leafTerm v k (n+1)) := by ring
    _ = _ := by
      rw [ht]
      linear_combination (NewtonSource811.edgeWeight v n k*
        (TwistedChannel.source true v n k+TwistedChannel.term true v k (n+1))*
        TwoIndexChannel.source false v n k n)*actual_prefix_coefficients v n k hk

theorem actual_old_prefix (v : K) [Ore.QGeneric v] (n : ℕ) :
    qfac v (2*n+1)*(∑ k ∈ Finset.range (n+1),prefixSummand v n k)=
      constantCoefficient v (v^n)*(firstVolume v n 0+firstVolume v n 3)+
      mixedCoefficient v (v^n)*(firstVolume v n 1+firstVolume v n 4) := by
  rw [Finset.mul_sum]
  simp only [firstVolume,TerminalFirstState811.retainedVolume,Matrix.cons_val_zero,
    Matrix.cons_val_succ,SecondSourceDirectVolume811.actualIncident,
    SecondSourceDirectVolume811.incidentValues]
  simp [ThirdEndpointSource811.originalShape,ThirdEndpointSource811.originalIncident,
    Boundary13State811.incident,ChannelState811.vec,TwistedChannel.state,TwoIndexChannel.state,
    FirstK2PairAction811.actualPair,FirstK2PairAction811.pairVector,
    Finset.mul_sum,Finset.sum_add_distrib,mul_add,add_mul]
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  rw [actual_old_prefix_point v n k (by have hh:=Finset.mem_range.mp hk;omega)]
  simp only [originalShape,Matrix.cons_val_one,Matrix.cons_val_zero]
  ring

theorem actual_created_first (v : K) [Ore.QGeneric v] (n : ℕ) :
    qfac v (2*n+1)*prefixSummand v n (n+1)=
      firstChild v n/qn v (2*(n : ℤ)+3) := by
  have hn : TwoIndexChannel.source false v (n+1) (n+1) 0=
      NegativeFace811.leafTerm v (n+1) (n+1) := by
    rw [TwoIndexChannel.source_symm,node_single_term,TwoIndexChannel.term_symm,NegativeFace811.term_face]
  have hp := PhysicalFirstBorn811.actual_created_prefix v n 0
  rw [hn] at hp
  unfold prefixSummand
  rw [hp]
  unfold firstChild child
  rw [negative_old_leaf_removed]
  ring

def prefixRow (v : K) (n : ℕ) : Fin 8 → K := ![
  constantCoefficient v (v^n),mixedCoefficient v (v^n),0,
  constantCoefficient v (v^n),mixedCoefficient v (v^n),0,0,
  1/qn v (2*(n : ℤ)+3)]

theorem prefix_row_readout (v : K) (n : ℕ) :
    dotProduct (prefixRow v n) (firstSource8 v n)=
      constantCoefficient v (v^n)*(firstVolume v n 0+firstVolume v n 3)+
      mixedCoefficient v (v^n)*(firstVolume v n 1+firstVolume v n 4)+
      firstChild v n/qn v (2*(n : ℤ)+3) := by
  simp [dotProduct,prefixRow,firstSource8,Fin.sum_univ_succ,div_eq_mul_inv]
  ring

/-- The complete new first box is bound to independently defined old terminal
first-source coordinates, with its genuine created child coefficient. -/
theorem actual_complete_prefix (v : K) [Ore.QGeneric v] (n : ℕ) :
    qfac v (2*n+1)*(∑ k ∈ Finset.range (n+2),prefixSummand v n k)=
      dotProduct (prefixRow v n) (firstSource8 v n) := by
  rw [show n+2=(n+1)+1 by omega,Finset.sum_range_succ,mul_add,
    actual_old_prefix,actual_created_first,prefix_row_readout]

#print axioms negative_old_top_removed
#print axioms negative_old_leaf_removed
#print axioms actual_prefix_coefficients
#print axioms actual_old_prefix_point
#print axioms actual_old_prefix
#print axioms actual_created_first
#print axioms prefix_row_readout
#print axioms actual_complete_prefix
end
end JonesRec.Holonomic.PhysicalSecondCreatedPrefix811
