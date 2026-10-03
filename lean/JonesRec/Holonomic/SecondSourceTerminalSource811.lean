import JonesRec.Holonomic.SecondSourceTerminalPoint811

/-! Actual finite source44 at the second endpoint, before the additional
finite first-index constraints reduce its pointwise sixteen-state image. -/
namespace JonesRec.Holonomic.SecondSourceTerminalSource811
open QSeries QSeries.RacahNewton ThirdEndpointSource811 ThirdEndpointTail811
open SecondSourceDirectVolume811 SecondSourceTerminalPoint811 FirstK2Flux811
open RankFourPrimitive811 RankFourPrimitiveBinding811 BirthStratumPrimitive811
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 3000000

def mixedClosedFactor (v : K) : K := -v^2/(v^2-1)
def mixedPoleFactor (v N : K) : K := 1/(v^2*N^2)
def mixedTopFactor (v N : K) : K := v^4*N^2/(v^6*N^4-1)
def selfClosedFactor (v N : K) : K := -(v^6*N^4-1)/(N^2*(v^2-1)*(v^4*N^2-1))
def selfPoleFactor (v N : K) : K :=
  (v^6*N^4-1)*(1-N^2)/(v^2*N^4*(v^2-1)*(v^4*N^2-1))
def selfTopFactor (v N : K) : K := v^2/(v^4*N^2-1)

def terminalIncident (v N X : K) (x : Fin 2 → K) (w : K) (i : Fin 10) : K :=
  incidentValues v N X x (fun d => w*(![1,negativeRatio v N X] : Fin 2 → K) d) i

theorem mixed_incident (v N X : K) (x : Fin 2 → K) (w : K)
    (hv : v≠0) (hN : N≠0) (hS : v^2-1≠0) (hC : v^6*N^4-1≠0)
    (hH : v^4*N^2*X-1≠0) (hA : v^2*N^2-X≠0) (r : Fin 2) :
    terminalIncident v N X x w (SecondSourceLower811.mixedDropped r)=
      mixedClosedFactor v*terminalIncident v N X x w (if r=0 then 0 else 4)+
      mixedPoleFactor v N*terminalIncident v N X x w (SecondSourceLower811.mixedClosed r)+
      mixedTopFactor v N*terminalIncident v N X x w (SecondSourceLower811.mixedTop r) := by
  fin_cases r <;>
    simp [terminalIncident,incidentValues,originalShape,originalIncident,
      SecondSourceLower811.mixedDropped,SecondSourceLower811.mixedClosed,
      SecondSourceLower811.mixedTop,Boundary13State811.incident,negativeRatio,
      mixedClosedFactor,mixedPoleFactor,mixedTopFactor] <;>
    field_simp [hv,hN,hS,hC,hH,hA] <;> ring

theorem self_incident (v N X : K) (x : Fin 2 → K) (w : K)
    (hv : v≠0) (hN : N≠0) (hS : v^2-1≠0) (hT : v^4*N^2-1≠0)
    (hR : v^2*X-1≠0) (hA : v^2*N^2-X≠0) :
    terminalIncident v N X x w 9=
      selfClosedFactor v N*terminalIncident v N X x w 4+
      selfPoleFactor v N*terminalIncident v N X x w 6+
      selfTopFactor v N*terminalIncident v N X x w 7 := by
  simp [terminalIncident,incidentValues,originalShape,originalIncident,
    Boundary13State811.incident,negativeRatio,selfClosedFactor,selfPoleFactor,selfTopFactor]
  field_simp [hv,hN,hS,hT,hR,hA]
  ring

theorem actual_incident_terminal (v : K) [Ore.QGeneric v] (n k : ℕ) (hk : k≤n) (i : Fin 10) :
    actualIncident v n k n i=terminalIncident v (v^n) ((v^k)^2)
      (ChannelState811.vec (TwistedChannel.state true v n k))
      (TwoIndexChannel.source false v n k n) i := by
  unfold actualIncident terminalIncident
  rw [actual_negative_terminal v n k hk]

theorem actual_mixed_point (v : K) [Ore.QGeneric v] (n k k3 : ℕ) (hk : k≤n)
    (r : Fin 2) (t : Fin 4) :
    originalShape v (v^n) ((v^k)^2) (SecondSourceLower811.mixedDropped r)*
      WeightedChannelState811.state v n k n k3
        (Boundary13State811.coordinate (originalIncident (SecondSourceLower811.mixedDropped r)) t)=
    mixedClosedFactor v*(originalShape v (v^n) ((v^k)^2) (if r=0 then 0 else 4)*
      WeightedChannelState811.state v n k n k3
        (Boundary13State811.coordinate (originalIncident (if r=0 then 0 else 4)) t))+
    mixedPoleFactor v (v^n)*(originalShape v (v^n) ((v^k)^2) (SecondSourceLower811.mixedClosed r)*
      WeightedChannelState811.state v n k n k3
        (Boundary13State811.coordinate (originalIncident (SecondSourceLower811.mixedClosed r)) t))+
    mixedTopFactor v (v^n)*(originalShape v (v^n) ((v^k)^2) (SecondSourceLower811.mixedTop r)*
      WeightedChannelState811.state v n k n k3
        (Boundary13State811.coordinate (originalIncident (SecondSourceLower811.mixedTop r)) t)) := by
  have h := regular_lattice v n k
  have hc : v^6*(v^n)^4-1≠0 := by
    simpa only [pow_add,pow_mul] using power_minus_ne v (6+n*4) (by omega)
  simp_rw [actual_integrand,actual_incident_terminal v n k hk]
  rw [mixed_incident _ _ _ _ _ h.v_ne h.N_ne h.quantum hc h.mixed (lower_pole_ne v n k hk)]
  ring

theorem actual_self_point (v : K) [Ore.QGeneric v] (n k k3 : ℕ) (hk : k≤n) (t : Fin 4) :
    originalShape v (v^n) ((v^k)^2) 9*
      WeightedChannelState811.state v n k n k3 (Boundary13State811.coordinate (originalIncident 9) t)=
    selfClosedFactor v (v^n)*(originalShape v (v^n) ((v^k)^2) 4*
      WeightedChannelState811.state v n k n k3 (Boundary13State811.coordinate (originalIncident 4) t))+
    selfPoleFactor v (v^n)*(originalShape v (v^n) ((v^k)^2) 6*
      WeightedChannelState811.state v n k n k3 (Boundary13State811.coordinate (originalIncident 6) t))+
    selfTopFactor v (v^n)*(originalShape v (v^n) ((v^k)^2) 7*
      WeightedChannelState811.state v n k n k3 (Boundary13State811.coordinate (originalIncident 7) t)) := by
  have h := regular_lattice v n k
  simp_rw [actual_integrand,actual_incident_terminal v n k hk]
  rw [self_incident _ _ _ _ _ h.v_ne h.N_ne h.quantum h.color2 h.self (lower_pole_ne v n k hk)]
  ring

theorem actual_mixed_volume (v : K) [Ore.QGeneric v] (n k3 : ℕ) (r : Fin 2) (t : Fin 4) :
    source44Volume v n n k3 (SecondSourceLower811.mixedDropped r) t=
      mixedClosedFactor v*source44Volume v n n k3 (if r=0 then 0 else 4) t+
      mixedPoleFactor v (v^n)*source44Volume v n n k3 (SecondSourceLower811.mixedClosed r) t+
      mixedTopFactor v (v^n)*source44Volume v n n k3 (SecondSourceLower811.mixedTop r) t := by
  unfold source44Volume
  rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  exact actual_mixed_point v n k k3 (by have h:=Finset.mem_range.mp hk; omega) r t

theorem actual_self_volume (v : K) [Ore.QGeneric v] (n k3 : ℕ) (t : Fin 4) :
    source44Volume v n n k3 9 t=
      selfClosedFactor v (v^n)*source44Volume v n n k3 4 t+
      selfPoleFactor v (v^n)*source44Volume v n n k3 6 t+
      selfTopFactor v (v^n)*source44Volume v n n k3 7 t := by
  unfold source44Volume
  rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  exact actual_self_point v n k k3 (by have h:=Finset.mem_range.mp hk; omega) t

def terminalIncidentMatrix (v N : K) : Matrix (Fin 11) (Fin 8) K :=
  ![![1,0,0,0,0,0,0,0],![0,1,0,0,0,0,0,0],![0,0,1,0,0,0,0,0],
    ![mixedClosedFactor v,mixedPoleFactor v N,mixedTopFactor v N,0,0,0,0,0],
    ![0,0,0,1,0,0,0,0],![0,0,0,0,1,0,0,0],![0,0,0,0,0,1,0,0],![0,0,0,0,0,0,1,0],
    ![0,0,0,mixedClosedFactor v,mixedPoleFactor v N,0,mixedTopFactor v N,0],
    ![0,0,0,selfClosedFactor v N,0,selfPoleFactor v N,selfTopFactor v N,0],
    ![0,0,0,0,0,0,0,1]]
def keptIncident : Fin 8 → Fin 11 := ![0,1,2,4,5,6,7,10]

theorem incident_source (v : K) [Ore.QGeneric v] (n k3 : ℕ) (i : Fin 11) (t : Fin 4) :
    source44 v n n k3 (i,t)=
      ∑ a : Fin 8, terminalIncidentMatrix v (v^n) i a*source44 v n n k3 (keptIncident a,t) := by
  fin_cases i
  · simp [terminalIncidentMatrix,keptIncident,Fin.sum_univ_succ]
  · simp [terminalIncidentMatrix,keptIncident,Fin.sum_univ_succ]
  · simp [terminalIncidentMatrix,keptIncident,Fin.sum_univ_succ]
  · simpa [terminalIncidentMatrix,keptIncident,source44,Fin.sum_univ_succ,
      SecondSourceLower811.mixedDropped,SecondSourceLower811.mixedClosed,
      SecondSourceLower811.mixedTop,add_assoc] using actual_mixed_volume v n k3 0 t
  · simp [terminalIncidentMatrix,keptIncident,Fin.sum_univ_succ]
  · simp [terminalIncidentMatrix,keptIncident,Fin.sum_univ_succ]
  · simp [terminalIncidentMatrix,keptIncident,Fin.sum_univ_succ]
  · simp [terminalIncidentMatrix,keptIncident,Fin.sum_univ_succ]
  · simpa [terminalIncidentMatrix,keptIncident,source44,Fin.sum_univ_succ,
      SecondSourceLower811.mixedDropped,SecondSourceLower811.mixedClosed,
      SecondSourceLower811.mixedTop,add_assoc] using actual_mixed_volume v n k3 1 t
  · simpa [terminalIncidentMatrix,keptIncident,source44,Fin.sum_univ_succ,add_assoc] using actual_self_volume v n k3 t
  · simp [terminalIncidentMatrix,keptIncident,Fin.sum_univ_succ]

def tailFactor (v N Z : K) (t : Fin 4) : K :=
  (![1,1,positiveRatio v N Z,positiveRatio v N Z] : Fin 4 → K) t
def closedTail (d : Fin 2) : Fin 4 := ![0,1] d

theorem actual_terminal_tail (v : K) [Ore.QGeneric v] (n k3 : ℕ) (hk : k3≤n) (t : Fin 4) :
    LowerFaceState811.tail v n n k3 (Boundary13State811.tailBits t)=
      tailFactor v (v^n) ((v^k3)^2) t*
        LowerFaceState811.tail v n n k3 (Boundary13State811.tailBits (closedTail (Boundary13State811.tailBits t).2)) := by
  unfold LowerFaceState811.tail
  rw [actual_positive_terminal v n k3 hk]
  fin_cases t <;> simp [Boundary13State811.tailBits,tailFactor,closedTail] <;> ring

theorem actual_volume_tail (v : K) [Ore.QGeneric v] (n k3 : ℕ) (hk : k3≤n) (i : Fin 10) (t : Fin 4) :
    source44Volume v n n k3 i t=tailFactor v (v^n) ((v^k3)^2) t*
      source44Volume v n n k3 i (closedTail (Boundary13State811.tailBits t).2) := by
  unfold source44Volume
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [actual_integrand,actual_integrand,actual_terminal_tail v n k3 hk t]
  ring

theorem actual_child_tail (v : K) [Ore.QGeneric v] (n k3 : ℕ) (hk : k3≤n) (t : Fin 4) :
    birth1 v n n k3 (Boundary13State811.tailBits t)=
      tailFactor v (v^n) ((v^k3)^2) t*
        birth1 v n n k3 (Boundary13State811.tailBits (closedTail (Boundary13State811.tailBits t).2)) := by
  have ht := actual_terminal_tail v n k3 hk t
  unfold birth1
  linear_combination (TwistedSource811.scale v n*bornWeight v n*
    NewtonSource811.edgeWeight v n n*NewtonSource811.edgeWeight v n k3*
    TwistedChannel.term true v 0 (n+1)*NegativeFace811.leafTerm v n (n+1))*ht

theorem actual_source_tail (v : K) [Ore.QGeneric v] (n k3 : ℕ) (hk : k3≤n) (i : Fin 11) (t : Fin 4) :
    source44 v n n k3 (i,t)=tailFactor v (v^n) ((v^k3)^2) t*
      source44 v n n k3 (i,closedTail (Boundary13State811.tailBits t).2) := by
  unfold source44
  split_ifs with hi
  · exact actual_volume_tail v n k3 hk _ t
  · exact actual_child_tail v n k3 hk t

def terminalMatrix (v N Z : K) : Matrix (Fin 11 × Fin 4) (Fin 8 × Fin 2) K := fun it ad =>
  terminalIncidentMatrix v N it.1 ad.1*tailFactor v N Z it.2*
    (if (Boundary13State811.tailBits it.2).2=ad.2 then 1 else 0)
def terminalSource16 (v : K) (n k3 : ℕ) (ad : Fin 8 × Fin 2) : K :=
  source44 v n n k3 (keptIncident ad.1,closedTail ad.2)

theorem terminal_action (v : K) (n k3 : ℕ) (i : Fin 11) (t : Fin 4) :
    (terminalMatrix v (v^n) ((v^k3)^2)).mulVec (terminalSource16 v n k3) (i,t)=
      ∑ a : Fin 8, terminalIncidentMatrix v (v^n) i a*tailFactor v (v^n) ((v^k3)^2) t*
        source44 v n n k3 (keptIncident a,closedTail (Boundary13State811.tailBits t).2) := by
  simp [terminalMatrix,terminalSource16,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,mul_ite,ite_mul]

theorem actual_terminal_source (v : K) [Ore.QGeneric v] (n k3 : ℕ) (hk : k3≤n) :
    source44 v n n k3=(terminalMatrix v (v^n) ((v^k3)^2)).mulVec (terminalSource16 v n k3) := by
  funext it
  rcases it with ⟨i,t⟩
  rw [incident_source v n k3 i t,terminal_action]
  apply Finset.sum_congr rfl
  intro a _
  rw [actual_source_tail v n k3 hk (keptIncident a) t]
  ring

def serializedTerminalMatrix (v N Z : K) : Matrix (Fin 44) (Fin 16) K := fun i a =>
  terminalMatrix v N Z (finProdFinEquiv.symm i) (finProdFinEquiv.symm a)
def serializedTerminalSource16 (v : K) (n k3 : ℕ) (a : Fin 16) : K :=
  terminalSource16 v n k3 (finProdFinEquiv.symm a)

theorem actual_serialized_terminal (v : K) [Ore.QGeneric v] (n k3 : ℕ) (hk : k3≤n) :
    serializedSource44 v n n k3=(serializedTerminalMatrix v (v^n) ((v^k3)^2)).mulVec
      (serializedTerminalSource16 v n k3) := by
  funext i
  have hh := congrFun (actual_terminal_source v n k3 hk) (finProdFinEquiv.symm i)
  simpa [serializedSource44,serializedTerminalMatrix,serializedTerminalSource16,
    Matrix.mulVec,dotProduct,← Equiv.sum_comp (finProdFinEquiv : Fin 8 × Fin 2 ≃ Fin 16)] using hh

#print axioms mixed_incident
#print axioms self_incident
#print axioms actual_incident_terminal
#print axioms actual_mixed_point
#print axioms actual_self_point
#print axioms actual_mixed_volume
#print axioms actual_self_volume
#print axioms incident_source
#print axioms actual_terminal_tail
#print axioms actual_volume_tail
#print axioms actual_child_tail
#print axioms actual_source_tail
#print axioms terminal_action
#print axioms actual_terminal_source
#print axioms actual_serialized_terminal
end
end JonesRec.Holonomic.SecondSourceTerminalSource811
