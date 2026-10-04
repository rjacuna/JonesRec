import JonesRec.Skein.K811Color2FirstAxisVectorTransport811
import JonesRec.Holonomic.FirstK2SourceAction811

namespace JonesRec.Skein.K811Color2FirstAxisIncidentFlat811
open Holonomic K811Color2FirstAxisVectorTransport811
noncomputable section
variable {K : Type*} [Field K]

/-- Squared-index first incident matrices, with the original positive leaf
and negative node conventions. These are not third-index tail matrices. -/
def leaf (v N X : K) : Matrix (Fin 2) (Fin 2) K :=
  ChannelState811.upper
    (-v*(v^2*X-1)/(v^2-1)^2)
    ((v^2*N^2-1)*(v^2*N^2-X)/(N^2*X*v*(v^2-1)^2*(v^6*N^4-1)))
    ((v^2*N^2-X)*(v^4*N^2*X-1)/(N^2*X*v*(v^2-1)^2))
def node (v N X Y : K) : Matrix (Fin 2) (Fin 2) K :=
  ChannelState811.upper
    (-v*(v^2*X-1)*(v^2*X*Y-1)/(X*(v^2-1)^2))
    (-v^5*(v^2*N^2-1)*(v^2*N^2-X)*(v^2*N^2-Y)/((v^2-1)^2*(v^6*N^4-1)))
    ((v^2*N^2-X)*(v^4*N^2*X-1)/(N^2*X*v*(v^2-1)^2))
def firstMatrix (v N X Y : K) (i j p q : Fin 2) : K :=
  ThirdSourceIndex811.indexFactor v N X *leaf v N X i p*node v N X Y j q

theorem leaf_at (v N V : K) :
    leaf v N (V^2)=ChannelLocalRational811.leafKExpanded true v N V := rfl

theorem node_at (v N V W : K) :
    node v N (V^2) (W^2)=ChannelLocalRational811.nodeKExpanded false v N V W := rfl

/-- The squared-index first matrix is the complete actual first-axis action,
not just its diagonal rho1. All four first-pair coordinates are retained. -/
theorem actual_first_matrix (v : K) [Ore.QGeneric v] (n k1 k2 : ℕ)
    (h1 : k1<n) :
    firstMatrix v (v^n) ((v^k1)^2) ((v^k2)^2)=
      incident v (v^n) (v^k1) (v^k2) := by
  funext i j p q
  unfold firstMatrix incident
  rw [leaf_at,node_at]
  rw [← WeightedChannelRational811.indexRatio_at,
    FirstK2SourceAction811.index_at v n k1 h1]

/-- Contraction now uses precisely the squared-index first-incident action
appearing in the immutable fullincident moving-pole bundle. -/
theorem actual_flat_flux_transport (v : K) [Ore.QGeneric v]
    (n k1 k2 k3 : ℕ) (h1 : k1<n) (a b : Fin 2)
    (f : Fin 2 → Fin 2 → K) :
    fluxState v n (k1+1) k2 k3 a b f =
      fluxState v n k1 k2 k3 a b
        (fun p q => ∑ i, ∑ j, f i j *
          firstMatrix v (v^n) ((v^k1)^2) ((v^k2)^2) i j p q) := by
  rw [actual_first_matrix v n k1 k2 h1]
  exact actual_flux_transport v n k1 k2 k3 h1 a b f

#print axioms leaf_at
#print axioms node_at
#print axioms actual_first_matrix
#print axioms actual_flat_flux_transport
end
end JonesRec.Skein.K811Color2FirstAxisIncidentFlat811
