import JonesRec.Holonomic.LowerSymmetryFutureSource811
import JonesRec.Holonomic.SecondSourceDirectVolume811

/-! Endpoint-safe second-index transport for the actual eight direct first
volume groups. The factorial numerator is qfac(n+1-k), so the shift at k=n
uses the nonzero quantum integer qn(1). This is the regularized actual source,
not the singular interior weighted connection evaluated at its old top. -/
namespace JonesRec.Holonomic.LowerSymmetryFutureTransport811
open QSeries QSeries.RacahNewton
open LowerSymmetryFutureSource811 SecondSourceDirectVolume811 ThirdEndpointSource811
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 2000000

def regularizedIndexRatio (v : K) (n k : ℕ) : K :=
  -v/(qn v ((k : ℤ)+1)^2*qn v ((n : ℤ)+1-k)*qn v ((n : ℤ)+k+2))

theorem future_edge_shift (v : K) [Ore.QGeneric v] (n k : ℕ) (hk : k ≤ n) :
    futureEdgeWeight v n (k+1)=
      -futureEdgeWeight v n k/
        (qn v ((k : ℤ)+1)^2*qn v ((n : ℤ)+1-k)*qn v ((n : ℤ)+k+2)) := by
  have hf (m : ℕ) : qfac v m ≠ 0 :=
    qfac_ne_zero (quantum_generic v m) m le_rfl
  have hk1 : qn v ((k : ℤ)+1) ≠ 0 := by
    simpa only [Nat.cast_add,Nat.cast_one] using
      quantum_generic v (k+1) (k+1) (by omega) le_rfl
  have hn1 : qn v ((n : ℤ)+1-k) ≠ 0 := by
    rw [show (n : ℤ)+1-k=((n+1-k : ℕ) : ℤ) by omega]
    exact quantum_generic v (n+1-k) (n+1-k) (by omega) le_rfl
  have hnk : qn v ((n : ℤ)+k+2) ≠ 0 := by
    simpa only [Nat.cast_add,Nat.cast_ofNat] using
      quantum_generic v (n+k+2) (n+k+2) (by omega) le_rfl
  unfold futureEdgeWeight
  conv_rhs => rw [show n+1-k=(n+1-(k+1))+1 by omega,qfac_succ]
  rw [pow_succ,qfac_succ,show n+(k+1)+1=(n+k+1)+1 by omega,qfac_succ]
  have hz : ((n+1-(k+1) : ℕ) : ℤ)+1=(n : ℤ)+1-k := by omega
  simp only [Nat.cast_add,Nat.cast_one,hz]
  rw [show (n : ℤ)+k+1+1=(n : ℤ)+k+2 by ring]
  field_simp [hf k,hf (n+k+1),hk1,hn1,hnk]

theorem regularized_gauge_shift (v : K) (n k : ℕ) :
    regularizedGauge v n (k+1)=v*regularizedGauge v n k := by
  unfold regularizedGauge
  rw [show n+(k+1)+1=(n+k+1)+1 by omega,pow_succ]
  ring

theorem actual_regularized_scalar_shift (v : K) [Ore.QGeneric v]
    (n k : ℕ) (hk : k ≤ n) :
    regularizedGauge v n (k+1)*futureEdgeWeight v n (k+1)=
      regularizedIndexRatio v n k*(regularizedGauge v n k*futureEdgeWeight v n k) := by
  rw [regularized_gauge_shift,future_edge_shift v n k hk]
  unfold regularizedIndexRatio
  simp only [div_eq_mul_inv]
  ring

def edgeFreeWeight (v : K) (n k1 k3 : ℕ) : K :=
  TwistedSource811.scale v n*NewtonSource811.edgeWeight v n k1*
    NewtonSource811.edgeWeight v n k3

theorem actual_edge_free_integrand (v : K) (n k1 k2 k3 : ℕ) (i : Fin 10) (t : Fin 4) :
    originalShape v (v^n) ((v^k1)^2) i*edgeFreeState v n k1 k2 k3
      (Boundary13State811.coordinate (originalIncident i) t)=
      edgeFreeWeight v n k1 k3*actualIncident v n k1 k2 i*
        LowerFaceState811.tail v n k2 k3 (Boundary13State811.tailBits t) := by
  unfold edgeFreeState edgeFreeWeight ChannelState811.tensor ChannelTensorState.tensorState
    ChannelState811.vertices Boundary13State811.coordinate actualIncident incidentValues
    LowerFaceState811.tail
  simp [Fin.prod_univ_succ]
  ring

def unweightedDirectMatrix (v : K) (n k2 k3 : ℕ) :
    Matrix (Fin 8 × Fin 4) (Fin 10 × Fin 4) K :=
  fun r c => incidentMatrix v (v^n) ((v^k2)^2) r.1 c.1*
    tailNodeMatrix (ChannelLocalRational811.nodeKExpanded true v (v^n) (v^k2) (v^k3)) r.2 c.2

theorem actual_edge_free_integrand_shift (v : K) [Ore.QGeneric v]
    (n k1 k2 k3 : ℕ) (i : Fin 8) (t : Fin 4) :
    originalShape v (v^n) ((v^k1)^2) (directIncident i)*edgeFreeState v n k1 (k2+1) k3
      (Boundary13State811.coordinate (originalIncident (directIncident i)) t)=
      ∑ c : Fin 10 × Fin 4, unweightedDirectMatrix v n k2 k3 (i,t) c*
        (originalShape v (v^n) ((v^k1)^2) c.1*edgeFreeState v n k1 k2 k3
          (Boundary13State811.coordinate (originalIncident c.1) c.2)) := by
  rw [actual_edge_free_integrand,actual_incident_k2,actual_tail_k2]
  simp_rw [actual_edge_free_integrand]
  simp only [unweightedDirectMatrix,Fintype.sum_prod_type,Matrix.mulVec,dotProduct,
    Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem actual_edge_free_volume_shift (v : K) [Ore.QGeneric v]
    (n k2 k3 : ℕ) (i : Fin 8) (t : Fin 4) :
    edgeFreeVolume v n (k2+1) k3 (directIncident i) t=
      ∑ c : Fin 10 × Fin 4, unweightedDirectMatrix v n k2 k3 (i,t) c*
        edgeFreeVolume v n k2 k3 c.1 c.2 := by
  unfold edgeFreeVolume
  simp_rw [actual_edge_free_integrand_shift v n _ k2 k3 i t]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  rw [Finset.mul_sum]

def regularizedVolume (v : K) (n k2 k3 : ℕ) (i : Fin 10) (t : Fin 4) : K :=
  regularizedGauge v n k2*futureEdgeWeight v n k2*edgeFreeVolume v n k2 k3 i t

def safeDirectMatrix (v : K) (n k2 k3 : ℕ) :
    Matrix (Fin 8 × Fin 4) (Fin 10 × Fin 4) K :=
  fun r c => regularizedIndexRatio v n k2*unweightedDirectMatrix v n k2 k3 r c

theorem actual_regularized_volume_shift (v : K) [Ore.QGeneric v]
    (n k2 k3 : ℕ) (hk : k2 ≤ n) (i : Fin 8) (t : Fin 4) :
    regularizedVolume v n (k2+1) k3 (directIncident i) t=
      ∑ c : Fin 10 × Fin 4, safeDirectMatrix v n k2 k3 (i,t) c*
        regularizedVolume v n k2 k3 c.1 c.2 := by
  unfold regularizedVolume
  rw [actual_regularized_scalar_shift v n k2 hk,actual_edge_free_volume_shift]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  unfold safeDirectMatrix
  ring

#print axioms future_edge_shift
#print axioms regularized_gauge_shift
#print axioms actual_regularized_scalar_shift
#print axioms actual_edge_free_integrand
#print axioms actual_edge_free_integrand_shift
#print axioms actual_edge_free_volume_shift
#print axioms actual_regularized_volume_shift
end
end JonesRec.Holonomic.LowerSymmetryFutureTransport811
