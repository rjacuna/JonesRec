import JonesRec.Holonomic.FirstK2IncidentActual811

/-! The remaining original source44 rows0..3 and16..19 transport in the
strict second index by the true finite first-axis primitive and rank-four
source relation. No source equation enters as a premise. -/
namespace JonesRec.Holonomic.FirstK2RemainingSource811
open QSeries FirstK2IncidentActual811 FirstK2IncidentModel811 FirstK2SourceAction811
open FirstK2PairAction811 FirstK2CoefficientRecipes811 FirstK2Flux811 FirstK2Lower811
open FirstK2RankFour811 ThirdEndpointSource811
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 3000000

theorem actual_integrand_point (v : K) [Ore.QGeneric v] (n k1 k2 k3 : ℕ)
    (h2 : k2 < n) (r : Fin 2) (t : Fin 4) :
    WeightedChannelState811.state v n k1 (k2+1) k3
      (Boundary13State811.coordinate (selectedOriginalIncident r) t)=
    (∑ i : Fin 13, coefficientMatrix v (v^n) ((v^k2)^2) r i*
      ∑ d : Fin 4, tailMatrix v n k2 k3 t d*
        (shape13 v (v^n) ((v^k1)^2) i*
          WeightedChannelState811.state v n k1 k2 k3 (Boundary13State811.coordinate i d)))+
      dotProduct (actualDifferenceRow v n k1 k2 k3 r t) (WeightedChannelState811.state v n k1 k2 k3) := by
  rw [actual_source_integrand v n k1 k2 k3 h2,actual_difference_pair]
  simp_rw [← basis_integrand_contraction]
  rw [actual_prefix_point v n k1 k2 h2]
  simp only [mul_sub,Finset.mul_sum,Finset.sum_mul]
  ring_nf
  simp only [Finset.mul_sum,Finset.sum_mul,mul_assoc,mul_left_comm,mul_comm]

theorem finite_basis (v : K) (n k2 k3 : ℕ) (r : Fin 2) (t : Fin 4) :
    (∑ k1 ∈ Finset.range (n+1), ∑ i : Fin 13, coefficientMatrix v (v^n) ((v^k2)^2) r i*
      ∑ d : Fin 4, tailMatrix v n k2 k3 t d*
        (shape13 v (v^n) ((v^k1)^2) i*
          WeightedChannelState811.state v n k1 k2 k3 (Boundary13State811.coordinate i d)))=
    ∑ i : Fin 13, coefficientMatrix v (v^n) ((v^k2)^2) r i*
      ∑ d : Fin 4, tailMatrix v n k2 k3 t d*fullVolume v n k2 k3 i d := by
  unfold fullVolume
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.mul_sum,Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro d _
  rw [Finset.mul_sum]

theorem actual_integrand_finite (v : K) [Ore.QGeneric v] (n k2 k3 : ℕ)
    (h2 : k2 < n) (r : Fin 2) (t : Fin 4) :
    source44Volume v n (k2+1) k3 (selectedVolumeIncident r) t=
      (∑ i : Fin 13, coefficientMatrix v (v^n) ((v^k2)^2) r i*
        ∑ d : Fin 4, tailMatrix v n k2 k3 t d*fullVolume v n k2 k3 i d)-
        actualFlux v n 0 k2 k3 r t := by
  have hi : originalIncident (selectedVolumeIncident r)=selectedOriginalIncident r := by fin_cases r <;> rfl
  have hs (k1 : ℕ) : originalShape v (v^n) ((v^k1)^2) (selectedVolumeIncident r)=1 := by fin_cases r <;> rfl
  simp only [source44Volume,hi,hs,one_mul]
  simp_rw [actual_integrand_point v n _ k2 k3 h2 r t]
  rw [Finset.sum_add_distrib,actual_first_flux_finite,finite_basis,sub_eq_add_neg]

theorem actual_remaining_volume (v : K) [Ore.QGeneric v] (n k2 k3 : ℕ)
    (h2 : k2 < n) (r : Fin 2) (t : Fin 4) :
    source44Volume v n (k2+1) k3 (selectedVolumeIncident r) t=
      ∑ j : Fin 11, reducedCoefficients v (v^n) ((v^k2)^2) r j*
        ∑ d : Fin 4, tailMatrix v n k2 k3 t d*source44 v n k2 k3 (j,d) := by
  rw [actual_integrand_finite v n k2 k3 h2 r t,
    actual_contracted_elimination v n k2 k3 h2 r t]

def remainingMatrix (v : K) (n k2 k3 : ℕ) : Matrix (Fin 2 × Fin 4) (Fin 11 × Fin 4) K :=
  fun rt jd => reducedCoefficients v (v^n) ((v^k2)^2) rt.1 jd.1*tailMatrix v n k2 k3 rt.2 jd.2

theorem actual_remaining_k2 (v : K) [Ore.QGeneric v] (n k2 k3 : ℕ) (h2 : k2 < n) :
    (fun rt : Fin 2 × Fin 4 => source44Volume v n (k2+1) k3 (selectedVolumeIncident rt.1) rt.2)=
      (remainingMatrix v n k2 k3).mulVec (source44 v n k2 k3) := by
  funext rt
  rw [actual_remaining_volume v n k2 k3 h2 rt.1 rt.2]
  simp only [remainingMatrix,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Finset.mul_sum,mul_assoc]

#print axioms actual_integrand_point
#print axioms finite_basis
#print axioms actual_integrand_finite
#print axioms actual_remaining_volume
#print axioms actual_remaining_k2
end
end JonesRec.Holonomic.FirstK2RemainingSource811
