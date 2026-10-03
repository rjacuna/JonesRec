import JonesRec.Holonomic.SecondSourceChild811

/-! The eight retained incident groups with zero first-axis flux have direct
second-index laws. Their shapes remain the literal original source fractions.
The other two groups, original incidents 0 and 5, require a finite first-axis
primitive and are not covered by these direct laws. -/
namespace JonesRec.Holonomic.SecondSourceDirectVolume811
open QSeries QSeries.RacahNewton RankFourPrimitive811 ThirdEndpointSource811
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 2000000

def directIncident : Fin 8 → Fin 10 := ![1,2,3,5,6,7,8,9]
def constantCoefficient (v Y : K) : K := -v^3*(v^2*Y-1)/(v^2-1)^2
def mixedCoefficient (v N Y : K) : K :=
  -v*(v^2*Y-1)*(v^2*Y-v^4*N^2)/(Y*(v^2-1)^2*(v^4*N^2))
def selfCoefficient (v Y : K) : K :=
  -v*(v^2*Y-1)*(Y-1)/(Y*(v^2-1)^2)
def topCoefficient (v N Y : K) : K :=
  -v^5*(v^2*N^2-1)*(v^2*N^2-Y)/((v^2-1)^2*(v^6*N^4-1))

def incidentMatrix (v N Y : K) : Matrix (Fin 8) (Fin 10) K :=
  ![![constantCoefficient v Y,mixedCoefficient v N Y,-topCoefficient v N Y,
      topCoefficient v N Y*(v^2*N^2-1/(v^4*N^2)),0,0,0,0,0,0],
    ![0,0,topMultiplier v N Y,0,0,0,0,0,0,0],
    ![0,0,0,topMultiplier v N Y,0,0,0,0,0,0],
    ![0,0,0,0,constantCoefficient v Y,mixedCoefficient v N Y,0,
      -topCoefficient v N Y,topCoefficient v N Y*(v^2*N^2-1/(v^4*N^2)),0],
    ![0,0,0,0,constantCoefficient v Y,0,selfCoefficient v Y,
      -topCoefficient v N Y,0,topCoefficient v N Y*(v^2*N^2-1/v^2)],
    ![0,0,0,0,0,0,0,topMultiplier v N Y,0,0],
    ![0,0,0,0,0,0,0,0,topMultiplier v N Y,0],
    ![0,0,0,0,0,0,0,0,0,topMultiplier v N Y]]

def negativeNode (v N X Y : K) : Matrix (Fin 2) (Fin 2) K :=
  ChannelState811.upper
    (-v*(v^2*Y-1)*(v^2*Y*X-1)/(Y*(v^2-1)^2))
    (topCoefficient v N Y*(v^2*N^2-X)) (topMultiplier v N Y)

def incidentValues (v N X : K) (x y : Fin 2 → K) (i : Fin 10) : K :=
  originalShape v N X i*x (Boundary13State811.incident (originalIncident i)).1*
    y (Boundary13State811.incident (originalIncident i)).2

theorem incident_local (v N X Y : K) (x y : Fin 2 → K)
    (hv : v ≠ 0) (hN : N ≠ 0) (hY : Y ≠ 0) (hS : v^2-1 ≠ 0)
    (hC : v^6*N^4-1 ≠ 0) (hM : v^4*N^2*X-1 ≠ 0) (hR : v^2*X-1 ≠ 0)
    (i : Fin 8) :
    incidentValues v N X x ((negativeNode v N X Y).mulVec y) (directIncident i)=
      (incidentMatrix v N Y).mulVec (incidentValues v N X x y) i := by
  fin_cases i <;>
    simp [incidentValues,directIncident,originalShape,originalIncident,
      Boundary13State811.incident,incidentMatrix,negativeNode,ChannelState811.upper,
      Matrix.mulVec,dotProduct,Fin.sum_univ_succ,constantCoefficient,mixedCoefficient,
      selfCoefficient,topCoefficient,topMultiplier] <;>
    field_simp [hv,hN,hY,hS,hC,hM,hR] <;> ring

theorem negative_node_at (v : K) [Ore.QGeneric v] (n k1 k2 : ℕ) :
    ChannelState811.vec (TwoIndexChannel.state false v n k1 (k2+1))=
      (negativeNode v (v^n) ((v^k1)^2) ((v^k2)^2)).mulVec
        (ChannelState811.vec (TwoIndexChannel.state false v n k1 k2)) := by
  have hm : ChannelLocalRational811.nodeKExpanded false v (v^n) (v^k2) (v^k1)=
      negativeNode v (v^n) ((v^k1)^2) ((v^k2)^2) := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [ChannelLocalRational811.nodeKExpanded,negativeNode,ChannelState811.upper,
        topCoefficient,topMultiplier] <;> ring
  rw [← hm,← ChannelLocalRational811.nodeK_at false v n k2 k1,TwoIndexChannel.state_l]
  ext i
  fin_cases i <;> simp [ChannelState811.vec,ChannelState811.nodeK,
    ChannelState811.upper,Matrix.mulVec]

def actualIncident (v : K) (n k1 k2 : ℕ) : Fin 10 → K :=
  incidentValues v (v^n) ((v^k1)^2)
    (ChannelState811.vec (TwistedChannel.state true v n k1))
    (ChannelState811.vec (TwoIndexChannel.state false v n k1 k2))

theorem actual_incident_k2 (v : K) [Ore.QGeneric v] (n k1 k2 : ℕ) (i : Fin 8) :
    actualIncident v n k1 (k2+1) (directIncident i)=
      (incidentMatrix v (v^n) ((v^k2)^2)).mulVec (actualIncident v n k1 k2) i := by
  have hv : v ≠ 0 := Ore.QGeneric.ne_zero
  have hd := original_shape_denominators v n k1
  have hc : v^6*(v^n)^4-1 ≠ 0 := by
    simpa only [pow_add,pow_mul] using power_minus_ne v (6+n*4) (by omega)
  unfold actualIncident
  rw [negative_node_at]
  exact incident_local v (v^n) ((v^k1)^2) ((v^k2)^2) _ _ hv
    (pow_ne_zero _ hv) (pow_ne_zero _ (pow_ne_zero _ hv))
    (power_minus_ne v 2 (by omega)) hc hd.1 hd.2 i

def tailNodeMatrix (B : Matrix (Fin 2) (Fin 2) K) : Matrix (Fin 4) (Fin 4) K :=
  fun t d => B (Boundary13State811.tailBits t).1 (Boundary13State811.tailBits d).1*
    (if (Boundary13State811.tailBits t).2=(Boundary13State811.tailBits d).2 then 1 else 0)

private theorem tail_action (B : Matrix (Fin 2) (Fin 2) K) (y z : Fin 2 → K) (t : Fin 4) :
    B.mulVec y (Boundary13State811.tailBits t).1*z (Boundary13State811.tailBits t).2=
      ∑ d : Fin 4, tailNodeMatrix B t d*
        (y (Boundary13State811.tailBits d).1*z (Boundary13State811.tailBits d).2) := by
  fin_cases t <;>
    simp [tailNodeMatrix,Boundary13State811.tailBits,Matrix.mulVec,dotProduct,
      Fin.sum_univ_succ] <;> ring

theorem actual_tail_k2 (v : K) [Ore.QGeneric v] (n k2 k3 : ℕ) (t : Fin 4) :
    LowerFaceState811.tail v n (k2+1) k3 (Boundary13State811.tailBits t)=
      ∑ d : Fin 4,
        tailNodeMatrix (ChannelLocalRational811.nodeKExpanded true v (v^n) (v^k2) (v^k3)) t d*
          LowerFaceState811.tail v n k2 k3 (Boundary13State811.tailBits d) := by
  unfold LowerFaceState811.tail
  rw [SecondSourceChild811.node_vec_k2]
  exact tail_action _ _ _ t

def actualWeight (v : K) (n k1 k2 k3 : ℕ) : K :=
  TwistedSource811.scale v n*NewtonSource811.edgeWeight v n k1*
    NewtonSource811.edgeWeight v n k2*NewtonSource811.edgeWeight v n k3

theorem actual_integrand (v : K) (n k1 k2 k3 : ℕ) (i : Fin 10) (t : Fin 4) :
    originalShape v (v^n) ((v^k1)^2) i*
      WeightedChannelState811.state v n k1 k2 k3
        (Boundary13State811.coordinate (originalIncident i) t)=
      actualWeight v n k1 k2 k3*actualIncident v n k1 k2 i*
        LowerFaceState811.tail v n k2 k3 (Boundary13State811.tailBits t) := by
  unfold WeightedChannelState811.state WeightedChannelState811.scalar
    ChannelState811.tensor ChannelTensorState.tensorState ChannelState811.vertices
    Boundary13State811.coordinate actualWeight actualIncident incidentValues LowerFaceState811.tail
  simp [Fin.prod_univ_succ]
  ring

def directMatrix (v N V2 V3 : K) : Matrix (Fin 8 × Fin 4) (Fin 10 × Fin 4) K :=
  fun r c => WeightedChannelRational811.indexRatio v N V2*incidentMatrix v N (V2^2) r.1 c.1*
    tailNodeMatrix (ChannelLocalRational811.nodeKExpanded true v N V2 V3) r.2 c.2

theorem actual_direct_integrand_k2 (v : K) [Ore.QGeneric v] (n k1 k2 k3 : ℕ)
    (hk : k2 < n) (i : Fin 8) (t : Fin 4) :
    originalShape v (v^n) ((v^k1)^2) (directIncident i)*
      WeightedChannelState811.state v n k1 (k2+1) k3
        (Boundary13State811.coordinate (originalIncident (directIncident i)) t)=
      ∑ c : Fin 10 × Fin 4, directMatrix v (v^n) (v^k2) (v^k3) (i,t) c*
        (originalShape v (v^n) ((v^k1)^2) c.1*
          WeightedChannelState811.state v n k1 k2 k3
            (Boundary13State811.coordinate (originalIncident c.1) c.2)) := by
  have hw : actualWeight v n k1 (k2+1) k3=
      WeightedChannelRational811.indexRatio v (v^n) (v^k2)*actualWeight v n k1 k2 k3 := by
    unfold actualWeight
    rw [ChannelNetwork811.edge_index_interior v n k2 hk,
      ← WeightedChannelRational811.indexRatio_at]
    unfold WeightedChannelState811.indexRatio
    ring
  rw [actual_integrand,hw,actual_incident_k2,actual_tail_k2]
  simp_rw [actual_integrand]
  simp only [directMatrix,Fintype.sum_prod_type,Matrix.mulVec,dotProduct,
    Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem actual_direct_volume_k2 (v : K) [Ore.QGeneric v] (n k2 k3 : ℕ)
    (hk : k2 < n) (i : Fin 8) (t : Fin 4) :
    source44Volume v n (k2+1) k3 (directIncident i) t=
      ∑ c : Fin 10 × Fin 4, directMatrix v (v^n) (v^k2) (v^k3) (i,t) c*
        source44Volume v n k2 k3 c.1 c.2 := by
  unfold source44Volume
  simp_rw [actual_direct_integrand_k2 v n _ k2 k3 hk i t]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  rw [Finset.mul_sum]

#print axioms incident_local
#print axioms negative_node_at
#print axioms actual_incident_k2
#print axioms actual_tail_k2
#print axioms actual_integrand
#print axioms actual_direct_integrand_k2
#print axioms actual_direct_volume_k2
end
end JonesRec.Holonomic.SecondSourceDirectVolume811
