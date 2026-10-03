import JonesRec.Holonomic.FirstK2Flux811

/-! Actual tensor meaning of the first-K2 flux rows. The two first-incident
supports have one fixed leaf bit; the remaining three factors are the
actual negative node, positive second-index node and untouched leaf. -/
namespace JonesRec.Holonomic.FirstK2TensorFlux811
open FirstK2Flux811 QSeries
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 2000000

abbrev Coordinate := WeightedChannelState811.Coordinate

def pairedRow (r : Fin 2) (a : Fin 2 → K) (B : Matrix (Fin 2) (Fin 2) K)
    (t : Fin 4) (c : Coordinate) : K :=
  if c 0=r then a (c 1)*B (Boundary13State811.tailBits t).1 (c 2)*
    (if (Boundary13State811.tailBits t).2=c 3 then 1 else 0) else 0

def factors (r : Fin 2) (a : Fin 2 → K) (B : Matrix (Fin 2) (Fin 2) K) (t : Fin 4) :
    Fin 4 → Fin 2 → K :=
  ![(fun j => if j=r then 1 else 0),a,B (Boundary13State811.tailBits t).1,
    (fun j => if (Boundary13State811.tailBits t).2=j then 1 else 0)]

theorem paired_tensor (r : Fin 2) (a : Fin 2 → K) (B : Matrix (Fin 2) (Fin 2) K)
    (t : Fin 4) (c : Coordinate) :
    pairedRow r a B t c=ChannelTensorState.tensorState (factors r a B t) c := by
  by_cases h0 : c 0=r <;> by_cases h3 : (Boundary13State811.tailBits t).2=c 3 <;>
    simp [pairedRow,factors,ChannelTensorState.tensorState,Fin.prod_univ_succ,h0,h3]

theorem paired_dot_factor (x y z e : Fin 2 → K) (w : K) (r : Fin 2)
    (a : Fin 2 → K) (B : Matrix (Fin 2) (Fin 2) K) (t : Fin 4) :
    dotProduct (pairedRow r a B t)
      (fun c => w*ChannelTensorState.tensorState ![x,y,z,e] c)=
      w*x r*dotProduct a y*dotProduct (B (Boundary13State811.tailBits t).1) z*
        e (Boundary13State811.tailBits t).2 := by
  classical
  have hp := Finset.prod_univ_sum (fun _ : Fin 4 => (Finset.univ : Finset (Fin 2)))
    (fun i j => factors r a B t i j * (![x,y,z,e] : Fin 4 → Fin 2 → K) i j)
  simp only [Fintype.piFinset_univ] at hp
  calc
    _ = w * ∑ c : Coordinate, ∏ i : Fin 4,
        factors r a B t i (c i)*(![x,y,z,e] : Fin 4 → Fin 2 → K) i (c i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro c _
      rw [paired_tensor]
      simp only [ChannelTensorState.tensorState,Finset.prod_mul_distrib]
      ring
    _ = w * ∏ i : Fin 4, ∑ j : Fin 2,
        factors r a B t i j*(![x,y,z,e] : Fin 4 → Fin 2 → K) i j := congrArg (fun q => w*q) hp.symm
    _ = _ := by
      generalize ht : (Boundary13State811.tailBits t).2=bb
      fin_cases r <;> fin_cases bb <;>
        simp [factors,Fin.prod_univ_succ,dotProduct,ite_mul,mul_assoc,ht]

def nodeFlux (v N X Y : K) (r : Fin 2) : Fin 2 → K :=
  ![beta v N Y*(X-v^2*N^2),if r=0 then beta v N Y*nodeRatio v N Y*(X-v^2*N^2) else 0]
def nodeDividedFlux (v N X Y : K) (r : Fin 2) : Fin 2 → K :=
  ![gamma v N X (beta v N Y),if r=0 then gamma v N X (beta v N Y*nodeRatio v N Y) else 0]

theorem flux_paired (v N X Y Z : K) (r : Fin 2) (t : Fin 4) :
    physicalFlux v N X Y Z r t=
      pairedRow r (nodeFlux v N X Y r) (ThirdSourceIndex811.nodeFlat v N Z Y) t := by
  funext c
  fin_cases r
  all_goals
    generalize h0 : c 0=aa
    generalize h1 : c 1=bb
    fin_cases aa <;> fin_cases bb <;>
      simp [physicalFlux,pairedRow,nodeFlux,incidentFlux,h0,h1,finProdFinEquiv]

theorem divided_paired (v N X Y Z : K) (r : Fin 2) (t : Fin 4) :
    physicalDividedFlux v N X Y Z r t=
      pairedRow r (nodeDividedFlux v N X Y r) (ThirdSourceIndex811.nodeFlat v N Z Y) t := by
  funext c
  fin_cases r
  all_goals
    generalize h0 : c 0=aa
    generalize h1 : c 1=bb
    fin_cases aa <;> fin_cases bb <;>
      simp [physicalDividedFlux,pairedRow,nodeDividedFlux,incidentDividedFlux,h0,h1,finProdFinEquiv]

theorem actual_flux_factor (v : K) (n k1 k2 k3 : ℕ) (r : Fin 2) (t : Fin 4) :
    actualFlux v n k1 k2 k3 r t=
      WeightedChannelState811.scalar v n k1 k2 k3 *
        ChannelState811.vec (TwistedChannel.state true v n k1) r *
        dotProduct (nodeFlux v (v^n) ((v^k1)^2) ((v^k2)^2) r)
          (ChannelState811.vec (TwoIndexChannel.state false v n k1 k2)) *
        dotProduct (ThirdSourceIndex811.nodeFlat v (v^n) ((v^k3)^2) ((v^k2)^2)
          (Boundary13State811.tailBits t).1)
          (ChannelState811.vec (TwoIndexChannel.state true v n k2 k3)) *
        ChannelState811.vec (TwistedChannel.state false v n k3) (Boundary13State811.tailBits t).2 := by
  unfold actualFlux
  rw [flux_paired]
  exact paired_dot_factor _ _ _ _ _ _ _ _ _

#print axioms paired_tensor
#print axioms paired_dot_factor
#print axioms flux_paired
#print axioms divided_paired
#print axioms actual_flux_factor
end
end JonesRec.Holonomic.FirstK2TensorFlux811
