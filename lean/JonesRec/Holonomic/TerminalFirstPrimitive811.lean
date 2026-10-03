import JonesRec.Holonomic.TerminalFirstGuards811
import JonesRec.Holonomic.TerminalFirstTransport811
import JonesRec.Holonomic.TerminalFirstBindings811
import JonesRec.Holonomic.TerminalFirstChildBinding811
import JonesRec.Holonomic.TerminalFirstLowerBinding811
import JonesRec.Holonomic.TerminalFirstPreproduct811
import JonesRec.Holonomic.TerminalFirstDeltaBinding811
import JonesRec.Holonomic.TerminalFirstVolumeBinding811
import JonesRec.Holonomic.TerminalFirstActualBinding811

/-! The two literal terminal primitives acting on actual first-axis states.
Their finite source includes the real lower and the genuine joint-top child.
This module supplies actual contractions; the original polynomial coefficient
comparisons are kept in their separate checked modules. -/
namespace JonesRec.Holonomic.TerminalFirstPrimitive811
open QSeries TerminalFirstState811 TerminalFirstEndpoint811 TerminalFirstFinite811
open TerminalFirstTransport811 TerminalFirstRecipes811 FirstK2PairAction811
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 2000000

def actualFlux (v : K) (n k : ℕ) (r : Fin 2) : K :=
  dotProduct (physicalFlux4 v (v^n) ((v^k)^2) r)
    (fun c => NewtonSource811.edgeWeight v n k*actualPair v n k n c)

def actualDifference4 (v : K) (n k : ℕ) (r : Fin 2) : Fin 4 → K :=
  (-dividedFlux4 v (v^n) ((v^k)^2) r) ᵥ* unweightedMatrix4 v n k-
    physicalFlux4 v (v^n) ((v^k)^2) r

def actualDifference2 (v : K) (n k : ℕ) (r : Fin 2) : Fin 2 → K :=
  actualDifference4 v n k r ᵥ* negativeEmbedding v (v^n) ((v^k)^2)

def actualDifference (v : K) (n k : ℕ) (r : Fin 2) : K :=
  dotProduct (actualDifference4 v n k r)
    (fun c => NewtonSource811.edgeWeight v n k*actualPair v n k n c)

theorem actual_quantum_child_factor (v : K) [Ore.QGeneric v] (n : ℕ) :
    QSeries.Q v (v*(v^n))^2*
      QSeries.Q v (v^2*(v^n)^2)=
      qn v ((n:ℤ)+1)^2*qn v (2*(n:ℤ)+2) := by
  have h1 : QSeries.Q v (v*(v^n))=qn v ((n:ℤ)+1) := by
    have h := TwistedChannel.qn_sum_nat v Ore.QGeneric.ne_zero n 0 1
    simpa only [Nat.cast_zero,add_zero,zpow_one,pow_zero,mul_one] using h.symm
  have h2 : QSeries.Q v (v^2*(v^n)^2)=qn v (2*(n:ℤ)+2) := by
    rw [show 2*(n:ℤ)+2=(n:ℤ)+n+2 by ring,
      TwistedChannel.qn_sum_nat v Ore.QGeneric.ne_zero n n 2]
    simp only [zpow_ofNat]
    congr 1
    ring
  rw [h1,h2]

theorem actual_child_coefficient (v : K) [Ore.QGeneric v] [Algebra ℚ K]
    (hv : Transcendental ℚ v) (n : ℕ) (r : Fin 2) :
    scalarConstraint2x8 v (v^n) r 7=
      -dividedFlux4 v (v^n) ((v^n)^2) r 3*qn v ((n:ℤ)+1)^2*qn v (2*(n:ℤ)+2) := by
  rw [TerminalFirstChildBinding811.child_binding v (v^n)
    (TerminalFirstGuards811.first_endpoint_guard v hv n) r]
  simpa only [mul_assoc] using congrArg
    (fun z => -dividedFlux4 v (v^n) ((v^n)^2) r 3*z) (actual_quantum_child_factor v n)

theorem actual_difference_embedded (v : K) [Ore.QGeneric v] (n k : ℕ)
    (hk : k≤n) (r : Fin 2) :
    actualDifference v n k r=dotProduct (actualDifference2 v n k r) (firstState2 v n k) := by
  unfold actualDifference actualDifference2
  rw [actual_negative_embedding v n k hk]
  exact Matrix.dotProduct_mulVec _ _ _

theorem actual_expanded_difference (v : K) [Ore.QGeneric v] (n k : ℕ) (r : Fin 2) :
    actualDifference4 v n k r=
      (-dividedFlux4 v (v^n) ((v^k)^2) r) ᵥ* expandedMatrix4 v (v^n) (v^k)-
        physicalFlux4 v (v^n) ((v^k)^2) r := by
  unfold actualDifference4
  rw [actual_unweighted_at]

theorem actual_original_difference (v : K) [Ore.QGeneric v] [Algebra ℚ K]
    (hv : Transcendental ℚ v) (n k : ℕ) (hk : k≤n) (r : Fin 2) :
    actualDifference v n k r=
      dotProduct (((-dividedFlux4 v (v^n) ((v^k)^2) r) ᵥ*
        unweightedPair4 v (v^n) ((v^k)^2)-physicalFlux4 v (v^n) ((v^k)^2) r) ᵥ*
        negativeEmbedding4 v (v^n) ((v^k)^2)) (firstState2 v n k) := by
  rw [actual_difference_embedded v n k hk r]
  unfold actualDifference2 actualDifference4
  have h := TerminalFirstGuards811.actual_guard v hv n k hk
  rw [TerminalFirstBindings811.unweighted_pair_binding v (v^n) (v^k) h,
    TerminalFirstBindings811.negative_embedding_binding v (v^n) ((v^k)^2) h,
    ← actual_unweighted_at v n k]

theorem actual_lower_contraction (v : K) [Ore.QGeneric v] (n : ℕ) (r : Fin 2) :
    actualFlux v n 0 r=NewtonSource811.edgeWeight v n 0*
      dotProduct (physicalFlux4 v (v^n) 1 r ᵥ* lowerMatrix4 v (v^n)) (lowerSource2 v n) := by
  unfold actualFlux
  simp only [pow_zero,one_pow]
  have hs : dotProduct (physicalFlux4 v (v^n) 1 r)
      (fun c => NewtonSource811.edgeWeight v n 0*actualPair v n 0 n c)=
      NewtonSource811.edgeWeight v n 0*
        dotProduct (physicalFlux4 v (v^n) 1 r) (actualPair v n 0 n) := by
    simp only [dotProduct,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c _
    ring
  rw [hs,actual_pair_lower,Matrix.dotProduct_mulVec]

theorem actual_lower_zero (v : K) [Ore.QGeneric v] [Algebra ℚ K]
    (hv : Transcendental ℚ v) (n : ℕ) (r : Fin 2) : actualFlux v n 0 r=0 := by
  rw [actual_lower_contraction,TerminalFirstLowerBinding811.lower_binding v (v^n)
    (TerminalFirstGuards811.first_lower_guard v hv n) r]
  simp

theorem actual_divided_finite_correction (v : K) [Ore.QGeneric v] (n : ℕ) (r : Fin 2) :
    (∑ k ∈ Finset.range (n+1),
      (ChannelFluxFace811.indexDenominator v n k*NewtonSource811.edgeWeight v n (k+1)+
        NewtonSource811.edgeWeight v n k)*
        dotProduct (dividedFlux4 v (v^n) ((v^k)^2) r) (actualPair v n (k+1) n))=
      -dividedFlux4 v (v^n) ((v^n)^2) r 3*qn v ((n:ℤ)+1)^2*
        qn v (2*(n:ℤ)+2)*firstChild v n :=
  actual_finite_correction v n (fun k => dividedFlux4 v (v^n) ((v^k)^2) r)

/- The coefficient factor is a local polynomial comparison, not a source
vanishing assertion. The public finite constraints will supply its checked
literal proof; these private assembly steps retain both actual faces. -/
private theorem actual_flux_point_of_factor (v : K) [Ore.QGeneric v] (n k : ℕ) (r : Fin 2)
    (hfactor : physicalFlux4 v (v^n) ((v^(k+1))^2) r=
      fun c => ChannelFluxFace811.indexDenominator v n k*
        dividedFlux4 v (v^n) ((v^k)^2) r c) :
    actualFlux v n (k+1) r-actualFlux v n k r=
      actualDifference v n k r+
        (ChannelFluxFace811.indexDenominator v n k*NewtonSource811.edgeWeight v n (k+1)+
          NewtonSource811.edgeWeight v n k)*
          dotProduct (dividedFlux4 v (v^n) ((v^k)^2) r) (actualPair v n (k+1) n) := by
  exact ChannelFluxFace811.cleared_row_defect
    (unweightedMatrix4 v n k) (actualPair v n k n) (actualPair v n (k+1) n)
    (physicalFlux4 v (v^n) ((v^k)^2) r) (physicalFlux4 v (v^n) ((v^(k+1))^2) r)
    (dividedFlux4 v (v^n) ((v^k)^2) r) (ChannelFluxFace811.indexDenominator v n k)
    (NewtonSource811.edgeWeight v n k) (NewtonSource811.edgeWeight v n (k+1))
    (actual_pair_k1 v n k) hfactor

private theorem actual_flux_finite_of_factor (v : K) [Ore.QGeneric v] (n : ℕ) (r : Fin 2)
    (hfactor : ∀ k : ℕ, k≤n → physicalFlux4 v (v^n) ((v^(k+1))^2) r=
      fun c => ChannelFluxFace811.indexDenominator v n k*
        dividedFlux4 v (v^n) ((v^k)^2) r c) :
    (∑ k ∈ Finset.range (n+1), actualDifference v n k r)=
      actualFlux v n (n+1) r-actualFlux v n 0 r+
        dividedFlux4 v (v^n) ((v^n)^2) r 3*qn v ((n:ℤ)+1)^2*
          qn v (2*(n:ℤ)+2)*firstChild v n := by
  calc
    _=(∑ k ∈ Finset.range (n+1),
        ((actualFlux v n (k+1) r-actualFlux v n k r)-
          (ChannelFluxFace811.indexDenominator v n k*NewtonSource811.edgeWeight v n (k+1)+
            NewtonSource811.edgeWeight v n k)*
            dotProduct (dividedFlux4 v (v^n) ((v^k)^2) r) (actualPair v n (k+1) n))) := by
      apply Finset.sum_congr rfl
      intro k hk
      have h := actual_flux_point_of_factor v n k r
        (hfactor k (by have h := Finset.mem_range.mp hk; omega))
      linear_combination -h
    _=_ := by
      rw [Finset.sum_sub_distrib,
        Finset.sum_range_sub (fun k => actualFlux v n k r) (n+1),
        actual_divided_finite_correction v n r]
      ring

private theorem actual_flux_upper_of_factor (v : K) [Ore.QGeneric v] (n : ℕ) (r : Fin 2)
    (hfactor : physicalFlux4 v (v^n) ((v^(n+1))^2) r=
      fun c => ChannelFluxFace811.indexDenominator v n n*
        dividedFlux4 v (v^n) ((v^n)^2) r c) :
    actualFlux v n (n+1) r=0 := by
  unfold actualFlux
  rw [hfactor,ChannelFluxFace811.indexDenominator_face]
  simp

theorem actual_shift_factor (v : K) [Ore.QGeneric v] [Algebra ℚ K]
    (hv : Transcendental ℚ v) (n k : ℕ) (hk : k≤n) (r : Fin 2) :
    physicalFlux4 v (v^n) ((v^(k+1))^2) r=
      fun c => ChannelFluxFace811.indexDenominator v n k*
        dividedFlux4 v (v^n) ((v^k)^2) r c := by
  rw [show (v^(k+1))^2=v^2*(v^k)^2 by rw [pow_succ]; ring,
    TerminalFirstShiftBinding811.original_shift_factor v (v^n) ((v^k)^2)
      (TerminalFirstGuards811.actual_guard v hv n k hk) r,
    TerminalFirstPreproduct811.actual_binding v n k]

theorem actual_upper_zero (v : K) [Ore.QGeneric v] [Algebra ℚ K]
    (hv : Transcendental ℚ v) (n : ℕ) (r : Fin 2) :
    actualFlux v n (n+1) r=0 :=
  actual_flux_upper_of_factor v n r (actual_shift_factor v hv n n le_rfl r)

theorem actual_finite_flux (v : K) [Ore.QGeneric v] [Algebra ℚ K]
    (hv : Transcendental ℚ v) (n : ℕ) (r : Fin 2) :
    (∑ k ∈ Finset.range (n+1), actualDifference v n k r)=
      dividedFlux4 v (v^n) ((v^n)^2) r 3*qn v ((n:ℤ)+1)^2*
        qn v (2*(n:ℤ)+2)*firstChild v n := by
  rw [actual_flux_finite_of_factor v n r (fun k hk => actual_shift_factor v hv n k hk r),
    actual_upper_zero v hv n r,actual_lower_zero v hv n r]
  ring

theorem actual_volume_difference (v : K) [Ore.QGeneric v] [Algebra ℚ K]
    (hv : Transcendental ℚ v) (n k : ℕ) (hk : k≤n) (r : Fin 2) :
    actualDifference v n k r=
      dotProduct (volumeRow2 v (v^n) ((v^k)^2)
        (fun i : Fin 7 => scalarConstraint2x8 v (v^n) r i.castSucc))
        (firstState2 v n k) := by
  have h := TerminalFirstGuards811.actual_guard v hv n k hk
  rw [actual_original_difference v hv n k hk r,
    TerminalFirstDeltaBinding811.local_delta v (v^n) ((v^k)^2) h r,
    TerminalFirstVolumeBinding811.volume_binding v (v^n) ((v^k)^2) h r]

/-- Both original scalar constraints are derived from their actual finite
first-axis sources, including the genuine joint-top child. -/
theorem actual_first_source_constraint (v : K) [Ore.QGeneric v] [Algebra ℚ K]
    (hv : Transcendental ℚ v) (n : ℕ) (r : Fin 2) :
    dotProduct (scalarConstraint2x8 v (v^n) r) (firstSource8 v n)=0 := by
  rw [actual_first_source_embedded]
  have hsum : (∑ k ∈ Finset.range (n+1),
      dotProduct (volumeRow2 v (v^n) ((v^k)^2)
        (fun i : Fin 7 => scalarConstraint2x8 v (v^n) r i.castSucc))
        (firstState2 v n k))=
      ∑ k ∈ Finset.range (n+1), actualDifference v n k r := by
    apply Finset.sum_congr rfl
    intro k hk
    have hkn : k≤n := by have h := Finset.mem_range.mp hk; omega
    exact (actual_volume_difference v hv n k hkn r).symm
  rw [hsum,actual_finite_flux v hv n r,actual_child_coefficient v hv n r]
  ring

/-- The immutable Hgen rows vanish on the true sixteen-coordinate terminal
source, for every natural third index. -/
theorem actual_terminal_constraint (v : K) [Ore.QGeneric v] [Algebra ℚ K]
    (hv : Transcendental ℚ v) (n k3 : ℕ) (r : Fin 4) :
    dotProduct (originalHgen4x16 v (v^n) r)
      (SecondSourceTerminalSource811.serializedTerminalSource16 v n k3)=0 := by
  rw [TerminalFirstActualBinding811.actual_original_hgen_contraction,
    actual_first_source_constraint v hv n]
  simp

theorem actual_terminal_constraints (v : K) [Ore.QGeneric v] [Algebra ℚ K]
    (hv : Transcendental ℚ v) (n k3 : ℕ) :
    (originalHgen4x16 v (v^n)).mulVec
      (SecondSourceTerminalSource811.serializedTerminalSource16 v n k3)=0 := by
  funext r
  exact actual_terminal_constraint v hv n k3 r

theorem actual_terminal_contraction (v : K) [Ore.QGeneric v] [Algebra ℚ K]
    (hv : Transcendental ℚ v) (n k3 : ℕ) (a : Fin 4 → K) :
    dotProduct (a ᵥ* originalHgen4x16 v (v^n))
      (SecondSourceTerminalSource811.serializedTerminalSource16 v n k3)=0 := by
  rw [← Matrix.dotProduct_mulVec,actual_terminal_constraints v hv n k3]
  simp

#print axioms actual_difference_embedded
#print axioms actual_expanded_difference
#print axioms actual_original_difference
#print axioms actual_lower_contraction
#print axioms actual_divided_finite_correction
#print axioms actual_quantum_child_factor
#print axioms actual_child_coefficient
#print axioms actual_lower_zero
#print axioms actual_shift_factor
#print axioms actual_upper_zero
#print axioms actual_finite_flux
#print axioms actual_volume_difference
#print axioms actual_first_source_constraint
#print axioms actual_terminal_constraint
#print axioms actual_terminal_constraints
#print axioms actual_terminal_contraction
end
end JonesRec.Holonomic.TerminalFirstPrimitive811
