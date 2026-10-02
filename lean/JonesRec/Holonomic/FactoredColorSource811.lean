import JonesRec.Holonomic.ChannelTensorProduct
import JonesRec.Holonomic.OrderedColorSource811

/-! Actual color transport as four ordered local products and a common scalar.
Every new local matrix multiplies on the left, in the same order as the actual
column-state transition. No sixteen-state expansion or source identity is assumed. -/
namespace JonesRec.Holonomic.FactoredColorSource811
open ChannelTensorState ChannelTensorProduct ChannelLocalRational811
open scoped Matrix
noncomputable section
variable {K : Type*} [Field K]

def localMatrices (v N V1 V2 V3 : K) : Fin 4 → Matrix (Fin 2) (Fin 2) K :=
  ![leafNExpanded true v N V1,nodeNExpanded false v N V1 V2,
    nodeNExpanded true v N V2 V3,leafNExpanded false v N V3]

def localTransport (v N V1 V2 V3 : K) : ℕ → Fin 4 → Matrix (Fin 2) (Fin 2) K
  | 0 => fun _ => 1
  | r+1 => fun i => localMatrices v (v^r*N) V1 V2 V3 i *localTransport v N V1 V2 V3 r i

def weight (v N V1 V2 V3 : K) (r : ℕ) :=
  ∏ j ∈ Finset.range r, WeightedChannelRational811.colorRatio v (v^j*N) V1 V2 V3

theorem localTransport_eq_ordered (v N V1 V2 V3 : K) (r : ℕ) (i : Fin 4) :
    localTransport v N V1 V2 V3 r i =
      (((List.range r).reverse).map (fun j => localMatrices v (v^j*N) V1 V2 V3 i)).prod := by
  induction r with
  | zero => simp [localTransport]
  | succ r ih => simp [localTransport,ih,List.range_succ,List.reverse_append]

/-- Factorization of the actual matrix definition, before any iteration. -/
theorem matrixN_factor (v N V1 V2 V3 : K) :
    WeightedChannelRational811.matrixN v N V1 V2 V3 =
      WeightedChannelRational811.colorRatio v N V1 V2 V3 •
        tensorMatrix (localMatrices v N V1 V2 V3) := rfl

theorem transport_factor (v N V1 V2 V3 : K) (r : ℕ) :
    ChannelColorTarget811.transport v N V1 V2 V3 r =
      weight v N V1 V2 V3 r • tensorMatrix (localTransport v N V1 V2 V3 r) := by
  induction r with
  | zero => simp [ChannelColorTarget811.transport,localTransport,weight,ChannelTensorProduct.tensor_one]
  | succ r ih =>
    rw [ChannelColorTarget811.transport,ih,matrixN_factor,Matrix.smul_mul,
      Matrix.mul_smul,smul_smul,← ChannelTensorProduct.tensor_mul]
    simp only [localTransport,weight,Finset.prod_range_succ]
    rw [mul_comm (WeightedChannelRational811.colorRatio v (v^r*N) V1 V2 V3)]

/-- Each target-row coordinate is one scalar times four local readout entries. -/
theorem readout_factor (v N V1 V2 V3 : K) (r : ℕ)
    (c : ChannelColorTarget811.Coordinate) :
    ChannelColorTarget811.colorRow v N V1 V2 V3 r c =
      weight v N V1 V2 V3 r *∏ i, localTransport v N V1 V2 V3 r i 0 (c i) := by
  unfold ChannelColorTarget811.colorRow
  rw [transport_factor]
  rfl

/-- The source itself is evaluated through these local readouts on its original
common box. Birth shells outside that box remain separate. -/
theorem actual_source_readout (v : K) [Ore.QGeneric v] (n k1 k2 k3 r : ℕ)
    (h1 : k1 ≤ n) (h2 : k2 ≤ n) (h3 : k3 ≤ n) :
    TwistedSource811.scale v (n+r)*ChannelNetwork811.term v (n+r) k1 k2 k3 =
      weight v (v^n) (v^k1) (v^k2) (v^k3) r *
      ∑ c : Fin 4 → Fin 2, (∏ i, localTransport v (v^n) (v^k1) (v^k2) (v^k3) r i 0 (c i))*
        WeightedChannelState811.state v n k1 k2 k3 c := by
  rw [ChannelColorTarget811.shifted_term v n k1 k2 k3 r h1 h2 h3]
  simp only [dotProduct,readout_factor,Finset.mul_sum,mul_assoc]
/-- Four local two-coordinate readouts suffice to evaluate the actual source;
there is no sum over sixteen coordinates left in this formula. -/
theorem actual_source_four_readouts (v : K) [Ore.QGeneric v] (n k1 k2 k3 r : ℕ)
    (h1 : k1 ≤ n) (h2 : k2 ≤ n) (h3 : k3 ≤ n) :
    TwistedSource811.scale v (n+r)*ChannelNetwork811.term v (n+r) k1 k2 k3 =
      (weight v (v^n) (v^k1) (v^k2) (v^k3) r *
        WeightedChannelState811.scalar v n k1 k2 k3) *
      ∏ i, ∑ d : Fin 2, localTransport v (v^n) (v^k1) (v^k2) (v^k3) r i 0 d *
        ChannelState811.vertices v n k1 k2 k3 i d := by
  rw [actual_source_readout v n k1 k2 k3 r h1 h2 h3]
  have ht := Finset.prod_univ_sum (fun _ : Fin 4 => (Finset.univ : Finset (Fin 2)))
    (fun i d => localTransport v (v^n) (v^k1) (v^k2) (v^k3) r i 0 d *
      ChannelState811.vertices v n k1 k2 k3 i d)
  simp only [Fintype.piFinset_univ,Finset.prod_mul_distrib] at ht
  rw [ht]
  simp only [WeightedChannelState811.state,ChannelState811.tensor,tensorState,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  ring

end
end JonesRec.Holonomic.FactoredColorSource811
