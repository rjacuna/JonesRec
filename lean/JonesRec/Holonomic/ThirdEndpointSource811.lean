import JonesRec.Holonomic.ThirdEndpointTail811

/-! Source44 at k3=n is the original born3 invariant11. The ten retained
incident rows and the genuine first-created child are defined from actual
finite channel sums. The endpoint changes the source stratum and preserves
its separate k2 box.

Original source recipe: actual_integrated_third_endpoint_provenance.json,
SHA256 a53cee1d10bcdcafff885c76139e2ea7b1b8ffaa8c63e382ec6de6dab8a8e73c.
The original affine born3 coordinates are [0,1,2,4,5,6,7,8,10,11,15]. -/
namespace JonesRec.Holonomic.ThirdEndpointSource811
open QSeries RankFourPrimitive811 BirthStratumPrimitive811 ThirdEndpointTail811
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 2000000

def originalIncident : Fin 10 → Fin 13 := ![0,1,2,4,5,6,7,8,10,11]

/-- Literal nonzero fractions in the retained original physical first basis.
The original denominator factors remain visible. -/
def originalShape (v N X : K) : Fin 10 → K :=
  ![1,v^4*N^2/(v^4*N^2*X-1),1,v^4*N^2/(v^4*N^2*X-1),
    1,v^4*N^2/(v^4*N^2*X-1),v^2/(v^2*X-1),
    1,v^4*N^2/(v^4*N^2*X-1),v^2/(v^2*X-1)]

theorem original_shape_denominators (v : K) [Ore.QGeneric v] (n k1 : ℕ) :
    v^4*(v^n)^2*(v^k1)^2-1 ≠ 0 ∧ v^2*(v^k1)^2-1 ≠ 0 :=
  ⟨(regular_lattice v n k1).mixed,(regular_lattice v n k1).self⟩

theorem original_shape_binding (v : K) [Ore.QGeneric v] (n k1 : ℕ) (i : Fin 10) :
    originalShape v (v^n) ((v^k1)^2) i=
      Boundary13State811.shape v (v^n) ((v^k1)^2) (originalIncident i) := by
  have hv : v ≠ 0 := Ore.QGeneric.ne_zero
  have hn : v^n ≠ 0 := pow_ne_zero _ hv
  have hd := original_shape_denominators v n k1
  have hp := Boundary13State811.shape_regular v n k1
  fin_cases i <;> simp [originalShape,originalIncident,Boundary13State811.shape] <;>
    field_simp [hv,hn,hd.1,hd.2,hp.1,hp.2] <;> ring

def born3Atom (v : K) (n k1 k2 : ℕ) (i j : Fin 2) : K :=
  born3Outside v n k2*NewtonSource811.edgeWeight v n k1*
    ChannelState811.vec (TwistedChannel.state true v n k1) i*
    ChannelState811.vec (TwoIndexChannel.state false v n k1 k2) j

def source44Volume (v : K) (n k2 k3 : ℕ) (i : Fin 10) (t : Fin 4) : K :=
  ∑ k1 ∈ Finset.range (n+1), originalShape v (v^n) ((v^k1)^2) i*
    WeightedChannelState811.state v n k1 k2 k3
      (Boundary13State811.coordinate (originalIncident i) t)

def born3Volume (v : K) (n k2 : ℕ) (i : Fin 10) : K :=
  ∑ k1 ∈ Finset.range (n+1), originalShape v (v^n) ((v^k1)^2) i*
    born3Atom v n k1 k2 (Boundary13State811.incident (originalIncident i)).1
      (Boundary13State811.incident (originalIncident i)).2

/-- Forty genuine volume coordinates followed by the four born{1} children.
The serialized row is 4*i+t. -/
def source44 (v : K) (n k2 k3 : ℕ) (it : Fin 11 × Fin 4) : K :=
  if h : it.1.val < 10 then source44Volume v n k2 k3 ⟨it.1.val,h⟩ it.2
  else birth1 v n k2 k3 (Boundary13State811.tailBits it.2)

/-- The original selected born3 affine coordinates, including created15. -/
def born3Source (v : K) (n k2 : ℕ) (i : Fin 11) : K :=
  if h : i.val < 10 then born3Volume v n k2 ⟨i.val,h⟩
  else child v (born3Outside v n k2) n k2

theorem actual_atom (v : K) [Ore.QGeneric v] (n k1 k2 : ℕ) (h2 : k2 ≤ n)
    (i j : Fin 2) (t : Fin 4) :
    WeightedChannelState811.state v n k1 k2 n
      ![i,j,(Boundary13State811.tailBits t).1,(Boundary13State811.tailBits t).2]=
      weightedTail v n k2 t*born3Atom v n k1 k2 i j := by
  have ht := actual_weighted_tail v n k2 h2 t
  unfold WeightedChannelState811.state WeightedChannelState811.scalar
    ChannelState811.tensor ChannelTensorState.tensorState ChannelState811.vertices
    born3Atom born3Outside
  simp only [Fin.prod_univ_succ,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_succ,Fin.prod_univ_zero,mul_one]
  unfold LowerFaceState811.tail at ht
  linear_combination (TwistedSource811.scale v n*NewtonSource811.edgeWeight v n k1*
    NewtonSource811.edgeWeight v n k2*ChannelState811.vec (TwistedChannel.state true v n k1) i*
    ChannelState811.vec (TwoIndexChannel.state false v n k1 k2) j)*ht

theorem actual_child (v : K) [Ore.QGeneric v] (n k2 : ℕ) (h2 : k2 ≤ n) (t : Fin 4) :
    birth1 v n k2 n (Boundary13State811.tailBits t)=
      weightedTail v n k2 t*child v (born3Outside v n k2) n k2 := by
  have ht := actual_weighted_tail v n k2 h2 t
  unfold birth1 child born3Outside
  linear_combination (TwistedSource811.scale v n*bornWeight v n*
    NewtonSource811.edgeWeight v n k2*TwistedChannel.term true v 0 (n+1)*
    NegativeFace811.leafTerm v k2 (n+1))*ht

theorem actual_volume (v : K) [Ore.QGeneric v] (n k2 : ℕ) (h2 : k2 ≤ n)
    (i : Fin 10) (t : Fin 4) :
    source44Volume v n k2 n i t=weightedTail v n k2 t*born3Volume v n k2 i := by
  unfold source44Volume born3Volume
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k1 _
  unfold Boundary13State811.coordinate
  rw [actual_atom v n k1 k2 h2]
  ring

theorem actual_source_component (v : K) [Ore.QGeneric v] (n k2 : ℕ) (h2 : k2 ≤ n)
    (it : Fin 11 × Fin 4) :
    source44 v n k2 n it=weightedTail v n k2 it.2*born3Source v n k2 it.1 := by
  unfold source44 born3Source
  split_ifs with hi
  · exact actual_volume v n k2 h2 _ _
  · exact actual_child v n k2 h2 _

def endpointMatrix (v : K) (n k2 : ℕ) : Matrix (Fin 11 × Fin 4) (Fin 11) K :=
  fun it j => if j=it.1 then weightedTail v n k2 it.2 else 0

theorem actual_source (v : K) [Ore.QGeneric v] (n k2 : ℕ) (h2 : k2 ≤ n) :
    source44 v n k2 n=(endpointMatrix v n k2).mulVec (born3Source v n k2) := by
  classical
  ext it
  rw [actual_source_component v n k2 h2 it]
  simp [endpointMatrix,Matrix.mulVec,dotProduct,ite_mul]

def serializedSource44 (v : K) (n k2 k3 : ℕ) (r : Fin 44) : K :=
  source44 v n k2 k3 (finProdFinEquiv.symm r)

def serializedEndpointMatrix (v : K) (n k2 : ℕ) : Matrix (Fin 44) (Fin 11) K :=
  fun r j => endpointMatrix v n k2 (finProdFinEquiv.symm r) j

theorem actual_serialized_source (v : K) [Ore.QGeneric v] (n k2 : ℕ) (h2 : k2 ≤ n) :
    serializedSource44 v n k2 n=
      (serializedEndpointMatrix v n k2).mulVec (born3Source v n k2) := by
  funext r
  exact congrFun (actual_source v n k2 h2) (finProdFinEquiv.symm r)

/-- Any retained source row, including a quotient projection, keeps the real
finite k2 box after the endpoint changes it to the born3 source. -/
theorem finite_endpoint {m : ℕ} (v : K) [Ore.QGeneric v] (n : ℕ)
    (A : ℕ → Matrix (Fin m) (Fin 44) K) :
    (∑ k2 ∈ Finset.range (n+1), (A k2).mulVec (serializedSource44 v n k2 n))=
      ∑ k2 ∈ Finset.range (n+1),
        (A k2*serializedEndpointMatrix v n k2).mulVec (born3Source v n k2) := by
  apply Finset.sum_congr rfl
  intro k2 hk2
  rw [actual_serialized_source v n k2 (by have h := Finset.mem_range.mp hk2; omega),
    Matrix.mulVec_mulVec]

#print axioms actual_atom
#print axioms original_shape_denominators
#print axioms original_shape_binding
#print axioms actual_child
#print axioms actual_volume
#print axioms actual_source_component
#print axioms actual_source
#print axioms actual_serialized_source
#print axioms finite_endpoint
end
end JonesRec.Holonomic.ThirdEndpointSource811
