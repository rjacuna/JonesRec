import JonesRec.Holonomic.SecondSourceAssembly811
import JonesRec.Holonomic.ThirdCoupledSource811

/-! The genuine second-lower face has a pointwise channel image before
any finite first-index summation. The mixed and self pole volume relations
are proved with the actual lower negative-node state, including its top. -/
namespace JonesRec.Holonomic.SecondSourceLower811
open QSeries QSeries.RacahNewton FirstK2FluxBinding811 ThirdEndpointSource811 SecondSourceDirectVolume811 FirstK2Lower811
open FirstK2Flux811 RankFourPrimitive811 RankFourPrimitiveBinding811 ThirdEndpointBinding811 ThirdCoupledSource811
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 3000000

def mixedDropped : Fin 2 → Fin 10 := ![3,8]
def mixedClosed : Fin 2 → Fin 10 := ![1,5]
def mixedTop : Fin 2 → Fin 10 := ![2,7]
def mixedFactor (v N : K) : K := v^4*N^2/(v^6*N^4-1)
def selfClosedFactor (v N : K) : K := -(v^6*N^4-1)/(v^2*N^2*(v^4*N^2-1))
def selfTopFactor (v N : K) : K := v^2/(v^4*N^2-1)

def negativeIncident (v N X : K) (x : Fin 2 → K) (w : K) (i : Fin 10) : K :=
  incidentValues v N X x (fun d => w*(![1,negativeRatio v N X] : Fin 2 → K) d) i

theorem mixed_incident (v N X : K) (x : Fin 2 → K) (w : K)
    (hv : v≠0) (hN : N≠0) (hC : v^6*N^4-1≠0)
    (hH : v^4*N^2*X-1≠0) (hA : v^2*N^2-X≠0) (r : Fin 2) :
    negativeIncident v N X x w (mixedDropped r)=
      -negativeIncident v N X x w (mixedClosed r)+
        mixedFactor v N*negativeIncident v N X x w (mixedTop r) := by
  fin_cases r <;>
    simp [negativeIncident,incidentValues,originalShape,originalIncident,
      mixedDropped,mixedClosed,mixedTop,Boundary13State811.incident,negativeRatio,mixedFactor] <;>
    field_simp [hv,hN,hC,hH,hA] <;> ring

theorem self_incident (v N X : K) (x : Fin 2 → K) (w : K)
    (hv : v≠0) (hN : N≠0) (hT : v^4*N^2-1≠0)
    (hR : v^2*X-1≠0) (hA : v^2*N^2-X≠0) :
    negativeIncident v N X x w 9=
      selfClosedFactor v N*negativeIncident v N X x w 6+
        selfTopFactor v N*negativeIncident v N X x w 7 := by
  simp [negativeIncident,incidentValues,originalShape,originalIncident,
    Boundary13State811.incident,negativeRatio,selfClosedFactor,selfTopFactor]
  field_simp [hv,hN,hT,hR,hA]
  ring

theorem actual_negative_lower (v : K) [Ore.QGeneric v] (n k : ℕ) (hk : k≤n) :
    ChannelState811.vec (TwoIndexChannel.state false v n k 0)=
      fun d => LowerFaceState811.negativeClosed v n k*
        (![1,negativeRatio v (v^n) ((v^k)^2)] : Fin 2 → K) d := by
  have he : TwoIndexChannel.state false v n k 0=TwoIndexChannel.state false v n 0 k := by
    unfold TwoIndexChannel.state
    rw [TwoIndexChannel.source_symm false v n k 0,TwoIndexChannel.term_symm false v k 0]
  rw [he,LowerFaceState811.negative_state v n k hk]
  have h := regular_lattice v n k
  rw [negative_ratio_binding v (v^n) (v^k) h.v_ne h.N_ne
    (pow_ne_zero _ h.v_ne) h.quantum (lower_pole_ne v n k hk)]

theorem actual_incident_lower (v : K) [Ore.QGeneric v] (n k : ℕ) (hk : k≤n) (i : Fin 10) :
    actualIncident v n k 0 i=negativeIncident v (v^n) ((v^k)^2)
      (ChannelState811.vec (TwistedChannel.state true v n k))
      (LowerFaceState811.negativeClosed v n k) i := by
  unfold actualIncident negativeIncident
  rw [actual_negative_lower v n k hk]

theorem actual_mixed_point (v : K) [Ore.QGeneric v] (n k k3 : ℕ) (hk : k≤n)
    (r : Fin 2) (t : Fin 4) :
    originalShape v (v^n) ((v^k)^2) (mixedDropped r)*
      WeightedChannelState811.state v n k 0 k3 (Boundary13State811.coordinate (originalIncident (mixedDropped r)) t)=
    -(originalShape v (v^n) ((v^k)^2) (mixedClosed r)*
      WeightedChannelState811.state v n k 0 k3 (Boundary13State811.coordinate (originalIncident (mixedClosed r)) t))+
    mixedFactor v (v^n)*(originalShape v (v^n) ((v^k)^2) (mixedTop r)*
      WeightedChannelState811.state v n k 0 k3 (Boundary13State811.coordinate (originalIncident (mixedTop r)) t)) := by
  have h := regular_lattice v n k
  have hc : v^6*(v^n)^4-1≠0 := by
    simpa only [pow_add,pow_mul] using power_minus_ne v (6+n*4) (by omega)
  simp_rw [actual_integrand,actual_incident_lower v n k hk]
  rw [mixed_incident _ _ _ _ _ h.v_ne h.N_ne hc h.mixed (lower_pole_ne v n k hk)]
  ring

theorem actual_self_point (v : K) [Ore.QGeneric v] (n k k3 : ℕ) (hk : k≤n) (t : Fin 4) :
    originalShape v (v^n) ((v^k)^2) 9*
      WeightedChannelState811.state v n k 0 k3 (Boundary13State811.coordinate (originalIncident 9) t)=
    selfClosedFactor v (v^n)*(originalShape v (v^n) ((v^k)^2) 6*
      WeightedChannelState811.state v n k 0 k3 (Boundary13State811.coordinate (originalIncident 6) t))+
    selfTopFactor v (v^n)*(originalShape v (v^n) ((v^k)^2) 7*
      WeightedChannelState811.state v n k 0 k3 (Boundary13State811.coordinate (originalIncident 7) t)) := by
  have h := regular_lattice v n k
  simp_rw [actual_integrand,actual_incident_lower v n k hk]
  rw [self_incident _ _ _ _ _ h.v_ne h.N_ne h.color2 h.self (lower_pole_ne v n k hk)]
  ring

theorem actual_mixed_volume (v : K) [Ore.QGeneric v] (n k3 : ℕ) (r : Fin 2) (t : Fin 4) :
    source44Volume v n 0 k3 (mixedDropped r) t=
      -source44Volume v n 0 k3 (mixedClosed r) t+
        mixedFactor v (v^n)*source44Volume v n 0 k3 (mixedTop r) t := by
  unfold source44Volume
  rw [← Finset.sum_neg_distrib,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  exact actual_mixed_point v n k k3 (by have h:=Finset.mem_range.mp hk; omega) r t

theorem actual_self_volume (v : K) [Ore.QGeneric v] (n k3 : ℕ) (t : Fin 4) :
    source44Volume v n 0 k3 9 t=
      selfClosedFactor v (v^n)*source44Volume v n 0 k3 6 t+
        selfTopFactor v (v^n)*source44Volume v n 0 k3 7 t := by
  unfold source44Volume
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  exact actual_self_point v n k k3 (by have h:=Finset.mem_range.mp hk; omega) t

def lowerIncidentMatrix (v N : K) : Matrix (Fin 11) (Fin 8) K :=
  ![![1,0,0,0,0,0,0,0],![0,1,0,0,0,0,0,0],![0,0,1,0,0,0,0,0],
    ![0,-1,mixedFactor v N,0,0,0,0,0],![0,0,0,1,0,0,0,0],
    ![0,0,0,0,1,0,0,0],![0,0,0,0,0,1,0,0],![0,0,0,0,0,0,1,0],
    ![0,0,0,0,-1,0,mixedFactor v N,0],
    ![0,0,0,0,0,selfClosedFactor v N,selfTopFactor v N,0],![0,0,0,0,0,0,0,1]]

def lowerMatrix (v N : K) : Matrix (Fin 11 × Fin 4) (Fin 8 × Fin 4) K :=
  fun it ad => lowerIncidentMatrix v N it.1 ad.1*(if it.2=ad.2 then 1 else 0)
def lowerSource32 (v : K) (n k3 : ℕ) (ad : Fin 8 × Fin 4) : K :=
  source44 v n 0 k3 (originalLowerGroups ad.1,ad.2)

theorem lower_action (v : K) (n k3 : ℕ) (i : Fin 11) (t : Fin 4) :
    (lowerMatrix v (v^n)).mulVec (lowerSource32 v n k3) (i,t)=
      ∑ a : Fin 8, lowerIncidentMatrix v (v^n) i a*
        source44 v n 0 k3 (originalLowerGroups a,t) := by
  simp [lowerMatrix,lowerSource32,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,mul_ite,ite_mul]

theorem actual_lower_source (v : K) [Ore.QGeneric v] (n k3 : ℕ) :
    source44 v n 0 k3=(lowerMatrix v (v^n)).mulVec (lowerSource32 v n k3) := by
  funext it
  rcases it with ⟨i,t⟩
  rw [lower_action]
  fin_cases i
  · simp [lowerIncidentMatrix,originalLowerGroups,Fin.sum_univ_succ]
  · simp [lowerIncidentMatrix,originalLowerGroups,Fin.sum_univ_succ]
  · simp [lowerIncidentMatrix,originalLowerGroups,Fin.sum_univ_succ]
  · simpa [lowerIncidentMatrix,originalLowerGroups,source44,Fin.sum_univ_succ,
      mixedDropped,mixedClosed,mixedTop] using actual_mixed_volume v n k3 0 t
  · simp [lowerIncidentMatrix,originalLowerGroups,Fin.sum_univ_succ]
  · simp [lowerIncidentMatrix,originalLowerGroups,Fin.sum_univ_succ]
  · simp [lowerIncidentMatrix,originalLowerGroups,Fin.sum_univ_succ]
  · simp [lowerIncidentMatrix,originalLowerGroups,Fin.sum_univ_succ]
  · simpa [lowerIncidentMatrix,originalLowerGroups,source44,Fin.sum_univ_succ,
      mixedDropped,mixedClosed,mixedTop] using actual_mixed_volume v n k3 1 t
  · simpa [lowerIncidentMatrix,originalLowerGroups,source44,Fin.sum_univ_succ] using
      actual_self_volume v n k3 t
  · simp [lowerIncidentMatrix,originalLowerGroups,Fin.sum_univ_succ]

def serializedLowerMatrix (v N : K) : Matrix (Fin 44) (Fin 32) K :=
  fun i a => lowerMatrix v N
    ((finProdFinEquiv : Fin 11 × Fin 4 ≃ Fin 44).symm i)
    ((finProdFinEquiv : Fin 8 × Fin 4 ≃ Fin 32).symm a)

theorem actual_lower_family (v : K) [Ore.QGeneric v] (n k3 : ℕ) :
    serializedSource44 v n 0 k3=
      (serializedLowerMatrix v (v^n)).mulVec (actualLowerFamily32 v n k3) := by
  funext i
  have hs := congrFun (actual_lower_source v n k3)
    ((finProdFinEquiv : Fin 11 × Fin 4 ≃ Fin 44).symm i)
  rw [serializedSource44,hs]
  simp only [serializedLowerMatrix,Matrix.mulVec,dotProduct]
  apply Fintype.sum_equiv (finProdFinEquiv : Fin 8 × Fin 4 ≃ Fin 32)
  intro a
  simp [actualLowerFamily32,originalLowerRow,serializedSource44,lowerSource32]

#print axioms lower_action
#print axioms actual_lower_source
#print axioms actual_lower_family

#print axioms mixed_incident
#print axioms self_incident
#print axioms actual_negative_lower
#print axioms actual_incident_lower
#print axioms actual_mixed_point
#print axioms actual_self_point
#print axioms actual_mixed_volume
#print axioms actual_self_volume
end
end JonesRec.Holonomic.SecondSourceLower811
