import JonesRec.Holonomic.ChannelColorTarget811

/-! Exporter reference for ordered color products. Column states are advanced by
left multiplication, so offset r-1 is the leftmost factor. Multiplying a previous
readout row on the right by the newest matrix generally gives a different result. -/
namespace JonesRec.Holonomic.OrderedColorSource811
open scoped Matrix
noncomputable section
variable {K : Type*} [Field K]
abbrev Coordinate := ChannelColorTarget811.Coordinate

def matrices (v N V1 V2 V3 : K) (r : ℕ) : List (Matrix Coordinate Coordinate K) :=
  ((List.range r).reverse).map (fun j =>
    WeightedChannelRational811.matrixN v (v^j*N) V1 V2 V3)

def orderedProduct (v N V1 V2 V3 : K) (r : ℕ) : Matrix Coordinate Coordinate K :=
  (matrices v N V1 V2 V3 r).prod

/-- Explicit order C(N*v^(r-1))*...*C(N). No commutativity is used. -/
theorem product_succ (v N V1 V2 V3 : K) (r : ℕ) :
    orderedProduct v N V1 V2 V3 (r+1) =
      WeightedChannelRational811.matrixN v (v^r*N) V1 V2 V3 *
        orderedProduct v N V1 V2 V3 r := by
  simp [orderedProduct,matrices,List.range_succ,List.reverse_append]

theorem product_eq_transport (v N V1 V2 V3 : K) (r : ℕ) :
    orderedProduct v N V1 V2 V3 r = ChannelColorTarget811.transport v N V1 V2 V3 r := by
  induction r with
  | zero => simp [orderedProduct,matrices,ChannelColorTarget811.transport]
  | succ r ih => rw [product_succ,ChannelColorTarget811.transport,ih]

/-- Actual source state at every offset, with the source support premise retained. -/
theorem actual_ordered_state (v : K) [Ore.QGeneric v] (n k1 k2 k3 r : ℕ)
    (h1 : k1 ≤ n) (h2 : k2 ≤ n) (h3 : k3 ≤ n) :
    WeightedChannelState811.state v (n+r) k1 k2 k3 =
      (orderedProduct v (v^n) (v^k1) (v^k2) (v^k3) r).mulVec
        (WeightedChannelState811.state v n k1 k2 k3) := by
  rw [product_eq_transport]
  exact ChannelColorTarget811.transport_state v n k1 k2 k3 r h1 h2 h3

def readout (v N V1 V2 V3 : K) (r : ℕ) : Coordinate → K :=
  orderedProduct v N V1 V2 V3 r (fun _ => 0)

/-- A readout at r+1 uses the newest matrix's row against the entire prior
product. It is not the previous readout multiplied by the newest matrix. -/
theorem readout_succ (v N V1 V2 V3 : K) (r : ℕ) :
    readout v N V1 V2 V3 (r+1) =
      Matrix.vecMul (WeightedChannelRational811.matrixN v (v^r*N) V1 V2 V3 (fun _ => 0))
        (orderedProduct v N V1 V2 V3 r) := by
  unfold readout
  rw [product_succ]
  rfl

theorem actual_ordered_readout (v : K) [Ore.QGeneric v] (n k1 k2 k3 r : ℕ)
    (h1 : k1 ≤ n) (h2 : k2 ≤ n) (h3 : k3 ≤ n) :
    TwistedSource811.scale v (n+r)*ChannelNetwork811.term v (n+r) k1 k2 k3 =
      dotProduct (readout v (v^n) (v^k1) (v^k2) (v^k3) r)
        (WeightedChannelState811.state v n k1 k2 k3) := by
  simpa [readout,product_eq_transport,ChannelColorTarget811.colorRow] using
    ChannelColorTarget811.shifted_term v n k1 k2 k3 r h1 h2 h3

def targetRow (v N V1 V2 V3 : K) (order : ℕ) (a : Fin (order+1) → K) : Coordinate → K :=
  ∑ r, a r • readout v N V1 V2 V3 r.val

theorem targetRow_eq (v N V1 V2 V3 : K) (order : ℕ) (a : Fin (order+1) → K) :
    targetRow v N V1 V2 V3 order a = ChannelColorTarget811.targetRow v N V1 V2 V3 order a := by
  simp [targetRow,readout,product_eq_transport,ChannelColorTarget811.targetRow,
    ChannelColorTarget811.colorRow]

theorem actual_target_terms (v : K) [Ore.QGeneric v] (n k1 k2 k3 order : ℕ)
    (a : Fin (order+1) → K) (h1 : k1 ≤ n) (h2 : k2 ≤ n) (h3 : k3 ≤ n) :
    (∑ r : Fin (order+1), a r*(TwistedSource811.scale v (n+r.val)*
      ChannelNetwork811.term v (n+r.val) k1 k2 k3)) =
      dotProduct (targetRow v (v^n) (v^k1) (v^k2) (v^k3) order a)
        (WeightedChannelState811.state v n k1 k2 k3) := by
  rw [targetRow_eq]
  exact ChannelColorTarget811.target_terms v n k1 k2 k3 order a h1 h2 h3

private def demo0 : Matrix (Fin 2) (Fin 2) ℚ := ChannelState811.upper 1 1 2
private def demo1 : Matrix (Fin 2) (Fin 2) ℚ := ChannelState811.upper 1 1 3

/-- Upper charts already fail to commute: correct last-left readout is 1+2,
whereas the reversed product reads 1+3. -/
theorem wrong_order_changes_readout :
    (demo1*demo0) 0 1 = 3 ∧ (demo0*demo1) 0 1 = 4 ∧
    (demo1*demo0) 0 1 ≠ (demo0*demo1) 0 1 := by
  norm_num [demo0,demo1,ChannelState811.upper,Matrix.mul_apply,Fin.sum_univ_two]
end
end JonesRec.Holonomic.OrderedColorSource811
