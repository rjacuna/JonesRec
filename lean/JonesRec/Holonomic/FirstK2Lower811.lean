import JonesRec.Holonomic.FirstK2TensorFlux811
import JonesRec.Holonomic.FirstK2CoefficientRecipes811

/-! True first-lower contraction for original K2 incident0/5.
The first row has zero lower flux. The second row's genuine lower term
cancels exactly the lower coefficient in the actual rank-four relation. -/
namespace JonesRec.Holonomic.FirstK2Lower811
open QSeries QSeries.RacahNewton FirstK2Flux811 FirstK2TensorFlux811
open FirstK2CoefficientRecipes811 RankFourPrimitiveBinding811
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 3000000

def negativeRatio (v N Y : K) : K := -(v^6*N^4-1)/(v^4*N^2*(v^2*N^2-Y))
def positiveTop (v N : K) : K := v^2*(v^6*N^4-1)/(v^2-1)

theorem negative_ratio_binding (v N V : K) (hv : v ≠ 0) (hN : N ≠ 0)
    (hV : V ≠ 0) (hS : v^2-1 ≠ 0) (hA : v^2*N^2-V^2 ≠ 0) :
    LowerFaceState811.negativeRatio v N V=negativeRatio v N (V^2) := by
  unfold LowerFaceState811.negativeRatio negativeRatio Q
  simp only [zpow_neg,zpow_ofNat]
  have hd : v-v⁻¹ ≠ 0 := by
    intro hz
    apply hS
    have he : v*(v-v⁻¹)=v^2-1 := by field_simp [hv]
    rw [← he,hz,mul_zero]
  field_simp [hv,hN,hV,hS,hA,hd] <;> ring

theorem positive_top_binding (v : K) [Ore.QGeneric v] (n : ℕ) :
    TwistedChannel.term true v 0 (n+1)=positiveTop v (v^n)*T v n := by
  have hv : v ≠ 0 := Ore.QGeneric.ne_zero
  rw [LowerFaceState811.positive_top,zeta_eq v hv n]
  unfold positiveTop
  field_simp [hv] <;> ring

theorem lower_zero_scalar (v N Y : K) (hA : v^2*N^2-Y ≠ 0)
    (hv : v ≠ 0) (hN : N ≠ 0) (hC : v^6*N^4-1 ≠ 0) :
    dotProduct (nodeFlux v N 1 Y 0) (![1,negativeRatio v N Y] : Fin 2 → K)=0 := by
  simp [nodeFlux,dotProduct,Fin.sum_univ_two,negativeRatio,nodeRatio]
  field_simp [hA,hv,hN,hC]
  ring

theorem lower_square_scalar (v N Y : K) (h : ThirdSourceIndex811.Regular v N 1 Y)
    (hT : v^4*N^2-1 ≠ 0) (hA : v^2*N^2-Y ≠ 0) :
    -(beta v N Y*(1-v^2*N^2))*positiveTop v N=
      coefficientMatrix v N Y 1 12*literalLower v N Y := by
  change _=coefficient14 v N Y*literalLower v N Y
  unfold coefficient14
  unfold literalLower
  rw [FirstK2CoefficientRecipes811.denominator_binding14,lower_den_factor]
  dsimp only [numerator14,FirstK2CoefficientRecipes811.factorDenominator14,
    beta,positiveTop]
  have hi : Y-N^2 ≠ 0 := by convert neg_ne_zero.mpr h.interior using 1 <;> ring
  field_simp [h.v_ne,h.N_ne,h.x3_ne,h.quantum,h.color3,h.self,h.mixed,h.interior,hi,hT,hA]
  ring

def tailMatrix (v : K) (n k2 k3 : ℕ) : Matrix (Fin 4) (Fin 4) K :=
  SecondSourceDirectVolume811.tailNodeMatrix
    (ThirdSourceIndex811.nodeFlat v (v^n) ((v^k3)^2) ((v^k2)^2))

theorem lower_tail_action (v : K) (n k2 k3 : ℕ) (t : Fin 4) :
    dotProduct (ThirdSourceIndex811.nodeFlat v (v^n) ((v^k3)^2) ((v^k2)^2)
      (Boundary13State811.tailBits t).1)
      (ChannelState811.vec (TwoIndexChannel.state true v n k2 k3))*
      ChannelState811.vec (TwistedChannel.state false v n k3) (Boundary13State811.tailBits t).2=
    ∑ d : Fin 4, tailMatrix v n k2 k3 t d*
      LowerFaceState811.tail v n k2 k3 (Boundary13State811.tailBits d) := by
  fin_cases t <;>
    simp [tailMatrix,SecondSourceDirectVolume811.tailNodeMatrix,Boundary13State811.tailBits,
      LowerFaceState811.tail,dotProduct,Fin.sum_univ_succ] <;> ring

theorem actual_lower_zero (v : K) [Ore.QGeneric v] (n k2 k3 : ℕ) (h2 : k2 ≤ n)
    (t : Fin 4) : actualFlux v n 0 k2 k3 0 t=0 := by
  have h := RankFourPrimitive811.regular_lattice v n k2
  have hA := lower_pole_ne v n k2 h2
  rw [actual_flux_factor,LowerFaceState811.negative_state v n k2 h2]
  have hr := negative_ratio_binding v (v^n) (v^k2) h.v_ne h.N_ne
    (pow_ne_zero _ h.v_ne) h.quantum hA
  have hz := lower_zero_scalar v (v^n) ((v^k2)^2) hA h.v_ne h.N_ne
    (by simpa only [pow_add,pow_mul] using power_minus_ne v (6+n*4) (by omega))
  simp only [pow_zero,one_pow]
  rw [hr]
  have hd : dotProduct (nodeFlux v (v^n) 1 ((v^k2)^2) 0)
      (fun i => LowerFaceState811.negativeClosed v n k2*
        (![1,negativeRatio v (v^n) ((v^k2)^2)] : Fin 2 → K) i)=
      LowerFaceState811.negativeClosed v n k2*
        dotProduct (nodeFlux v (v^n) 1 ((v^k2)^2) 0)
          (![1,negativeRatio v (v^n) ((v^k2)^2)] : Fin 2 → K) := by
    simp only [dotProduct,Fin.sum_univ_two]
    ring
  rw [hd,hz]
  simp

theorem actual_lower_square (v : K) [Ore.QGeneric v] (n k2 k3 : ℕ) (h2 : k2 < n)
    (t : Fin 4) :
    -actualFlux v n 0 k2 k3 1 t=
      coefficientMatrix v (v^n) ((v^k2)^2) 1 12*literalLower v (v^n) ((v^k2)^2)*
        (∑ d : Fin 4, tailMatrix v n k2 k3 t d*solverReduced v n k2 k3
          (1,Boundary13State811.tailBits d)) := by
  have h := RankFourPrimitive811.regular_lattice v n k2
  have hh : ThirdSourceIndex811.Regular v (v^n) 1 ((v^k2)^2) := by
    simpa only [pow_zero,one_pow] using ThirdSourceIndex811.regular_at v n 0 k2 h2
  have hc := lower_square_scalar v (v^n) ((v^k2)^2) hh h.color2
    (lower_pole_ne v n k2 (by omega))
  rw [actual_flux_factor,LowerFaceState811.negative_state v n k2 (by omega)]
  simp only [pow_zero,one_pow]
  have hd : dotProduct (nodeFlux v (v^n) 1 ((v^k2)^2) 1)
      (fun i => LowerFaceState811.negativeClosed v n k2*
        (![1,LowerFaceState811.negativeRatio v (v^n) (v^k2)] : Fin 2 → K) i)=
      beta v (v^n) ((v^k2)^2)*(1-v^2*(v^n)^2)*
        LowerFaceState811.negativeClosed v n k2 := by
    simp [nodeFlux,dotProduct,Fin.sum_univ_two]
  rw [hd]
  change -(WeightedChannelState811.scalar v n 0 k2 k3*TwistedChannel.term true v 0 (n+1)*
    (beta v (v^n) ((v^k2)^2)*(1-v^2*(v^n)^2)*LowerFaceState811.negativeClosed v n k2)*_
    *ChannelState811.vec (TwistedChannel.state false v n k3) (Boundary13State811.tailBits t).2) = _
  rw [positive_top_binding]
  have hs : (∑ d : Fin 4, tailMatrix v n k2 k3 t d*solverReduced v n k2 k3
      (1,Boundary13State811.tailBits d))=
      WeightedChannelState811.scalar v n 0 k2 k3*LowerFaceState811.negativeClosed v n k2*T v n*
        (∑ d : Fin 4, tailMatrix v n k2 k3 t d*
          LowerFaceState811.tail v n k2 k3 (Boundary13State811.tailBits d)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d _
    simp only [solverReduced,solverBasis,Matrix.cons_val_one,Matrix.cons_val_fin_one]
    ring
  rw [hs,← lower_tail_action]
  linear_combination (WeightedChannelState811.scalar v n 0 k2 k3*
    LowerFaceState811.negativeClosed v n k2*T v n*
    dotProduct (ThirdSourceIndex811.nodeFlat v (v^n) ((v^k3)^2) ((v^k2)^2)
      (Boundary13State811.tailBits t).1)
      (ChannelState811.vec (TwoIndexChannel.state true v n k2 k3))*
    ChannelState811.vec (TwistedChannel.state false v n k3) (Boundary13State811.tailBits t).2)*hc

#print axioms negative_ratio_binding
#print axioms positive_top_binding
#print axioms lower_zero_scalar
#print axioms lower_square_scalar
#print axioms lower_tail_action
#print axioms actual_lower_zero
#print axioms actual_lower_square
end
end JonesRec.Holonomic.FirstK2Lower811
