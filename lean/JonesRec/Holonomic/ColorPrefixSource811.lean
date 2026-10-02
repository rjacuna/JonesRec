import JonesRec.Holonomic.FactoredColorSource811
import JonesRec.Holonomic.Component3LeafColor811

/-! Prefix readouts for latest-matrix-left color products. The upper-left
entry is 1, lower-right entry is d_i, and the cross entry is b_i. -/
namespace JonesRec.Holonomic.ColorPrefixSource811
open scoped Matrix
noncomputable section
variable {K : Type*} [Field K]
def upperProduct (b d : ℕ → K) : ℕ → Matrix (Fin 2) (Fin 2) K
  | 0 => 1
  | r+1 => ChannelState811.upper 1 (b r) (d r)*upperProduct b d r

def diagonalProduct (d : ℕ → K) (r : ℕ) := ∏ j ∈ Finset.range r, d j
def crossPrefix (b d : ℕ → K) (r : ℕ) :=
  ∑ i ∈ Finset.range r, b i*diagonalProduct d i

theorem upperProduct_formula (b d : ℕ → K) (r : ℕ) :
    upperProduct b d r = ChannelState811.upper 1 (crossPrefix b d r) (diagonalProduct d r) := by
  induction r with
  | zero => ext i j; fin_cases i <;> fin_cases j <;>
      simp [upperProduct,crossPrefix,diagonalProduct,ChannelState811.upper]
  | succ r ih =>
    rw [upperProduct,ih]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [crossPrefix,diagonalProduct,Finset.sum_range_succ,Finset.prod_range_succ,
        ChannelState811.upper,Matrix.mul_apply,Fin.sum_univ_two] <;> ring

open FactoredColorSource811

def localDiagonal (v N V1 V2 V3 : K) (i : Fin 4) (j : ℕ) :=
  localMatrices v (v^j*N) V1 V2 V3 i 1 1

def localPrefix (v N V1 V2 V3 : K) (r : ℕ) (i : Fin 4) :=
  crossPrefix (fun _ => 1) (localDiagonal v N V1 V2 V3 i) r

private theorem local_form (v N V1 V2 V3 : K) (i : Fin 4) :
    localMatrices v N V1 V2 V3 i =
      ChannelState811.upper 1 1 (localMatrices v N V1 V2 V3 i 1 1) := by
  fin_cases i <;> rfl

theorem localTransport_upperProduct (v N V1 V2 V3 : K) (r : ℕ) (i : Fin 4) :
    localTransport v N V1 V2 V3 r i =
      upperProduct (fun _ => 1) (localDiagonal v N V1 V2 V3 i) r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [localTransport]
    rw [ih,upperProduct,local_form]
    rfl

theorem local_readout_prefix (v N V1 V2 V3 : K) (r : ℕ) (i : Fin 4) (s : Fin 2 → K) :
    (localTransport v N V1 V2 V3 r i).mulVec s 0 =
      s 0+localPrefix v N V1 V2 V3 r i*s 1 := by
  rw [localTransport_upperProduct,upperProduct_formula]
  simp [Matrix.mulVec,ChannelState811.upper,localPrefix,Matrix.vecHead,Matrix.vecTail]

/-- All offsets of the actual negative-leaf producer use the verified step;
no finite list of sampled colors is involved. -/
theorem last_localDiagonal (v N V1 V2 V3 : K) (j : ℕ) :
    localDiagonal v N V1 V2 V3 3 j =
      Component3LeafColor811.step v N (v^j) (V3^2) := by
  unfold localDiagonal localMatrices
  change ChannelLocalRational811.leafNExpanded false v (v^j*N) V3 1 1 = _
  rw [mul_comm (v^j) N]
  exact Component3LeafColor811.formal_top_diagonal v N (v^j) V3

/-- Exact producer last-leaf diagonal and off-diagonal prefix recipe, for all r. -/
theorem last_localTransport (v N V1 V2 V3 : K) (r : ℕ) :
    localTransport v N V1 V2 V3 r 3 = ChannelState811.upper 1
      (∑ i ∈ Finset.range r, ∏ j ∈ Finset.range i,
        Component3LeafColor811.step v N (v^j) (V3^2))
      (∏ j ∈ Finset.range r, Component3LeafColor811.step v N (v^j) (V3^2)) := by
  rw [localTransport_upperProduct,upperProduct_formula]
  simp only [crossPrefix,diagonalProduct,one_mul,last_localDiagonal]

/-- Actual source evaluated by four explicit crossPrefix readouts, with the full
common scalar retained and original common-box hypotheses unchanged. -/
theorem actual_source_prefix (v : K) [Ore.QGeneric v] (n k1 k2 k3 r : ℕ)
    (h1 : k1 ≤ n) (h2 : k2 ≤ n) (h3 : k3 ≤ n) :
    TwistedSource811.scale v (n+r)*ChannelNetwork811.term v (n+r) k1 k2 k3 =
      (weight v (v^n) (v^k1) (v^k2) (v^k3) r *
        WeightedChannelState811.scalar v n k1 k2 k3)*
      ∏ i, (ChannelState811.vertices v n k1 k2 k3 i 0+
        localPrefix v (v^n) (v^k1) (v^k2) (v^k3) r i*
          ChannelState811.vertices v n k1 k2 k3 i 1) := by
  rw [actual_source_four_readouts v n k1 k2 k3 r h1 h2 h3]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  exact local_readout_prefix _ _ _ _ _ _ _ _
end
end JonesRec.Holonomic.ColorPrefixSource811
