import JonesRec.Holonomic.ChannelLocalRational811

/-! Full formal weighted sixteen-state matrices, identified with the actual
source transports. Coordinates retain the vertex-function convention. -/
namespace JonesRec.Holonomic.WeightedChannelRational811
open QSeries QSeries.RacahNewton ChannelLocalRational811
open scoped Matrix
noncomputable section
variable {K : Type*} [Field K]
abbrev Coordinate := Fin 4 → Fin 2

def indexRatio (v N V : K) : K :=
  -1/(Q v (v*V)^2*Q v (N/V)*Q v (v^2*N*V))
def colorRatio (v N V1 V2 V3 : K) : K :=
  ChannelState811Rational.rhoN v N (V1^2) (V2^2) (V3^2)

theorem indexRatio_at (v : K) [Ore.QGeneric v] (n k : ℕ) :
    WeightedChannelState811.indexRatio v n k = indexRatio v (v^n) (v^k) := by
  have hv := Ore.QGeneric.ne_zero (q := v)
  have h1 : qn v ((k : ℤ)+1)=Q v (v*v^k) := by
    simpa using TwistedChannel.qn_sum_nat v hv k 0 1
  have hm : qn v ((n : ℤ)-k)=Q v (v^n/v^k) := by
    simpa using TwistedChannel.qn_difference_nat v hv n k 0
  have hp : qn v ((n : ℤ)+k+2)=Q v (v^2*v^n*v^k) := by
    simpa only [zpow_ofNat] using TwistedChannel.qn_sum_nat v hv n k 2
  simp only [WeightedChannelState811.indexRatio,indexRatio,h1,hm,hp]

theorem colorRatio_at (v : K) [Ore.QGeneric v] (n k1 k2 k3 : ℕ) :
    WeightedChannelState811.colorRatio v n k1 k2 k3 =
      colorRatio v (v^n) (v^k1) (v^k2) (v^k3) := by
  have h := ChannelState811Rational.matrixN_zero v n k1 k2 k3
  simpa [WeightedChannelState811.matrixN,ChannelTensorState.tensorMatrix,
    ChannelState811.matricesN,Fin.prod_univ_succ,ChannelState811.leafN,
    ChannelState811.nodeN,ChannelState811.upper,colorRatio] using h
def matrixK1 (v N V1 V2 V3 : K) : Matrix Coordinate Coordinate K :=
  fun c d => indexRatio v N V1*ChannelTensorState.tensorMatrix
    ![leafKExpanded true v N V1,nodeKExpanded false v N V1 V2,1,1] c d
theorem matrixK1_at (v : K) [Ore.QGeneric v] (n k1 k2 k3 : ℕ) (hk : k1 < n) :
    WeightedChannelState811.matrixK1 v n k1 k2 k3 =
      matrixK1 v (v^n) (v^k1) (v^k2) (v^k3) := by
  funext c d
  simp only [WeightedChannelState811.matrixK1,matrixK1,ChannelState811.matricesK1,
    indexRatio_at,colorRatio_at,leafK_at,nodeK_at]
theorem state_k1 (v : K) [Ore.QGeneric v] (n k1 k2 k3 : ℕ) (hk : k1 < n) :
    WeightedChannelState811.state v n (k1+1) k2 k3 =
      (matrixK1 v (v^n) (v^k1) (v^k2) (v^k3)).mulVec
        (WeightedChannelState811.state v n k1 k2 k3) := by
  rw [← matrixK1_at v n k1 k2 k3 hk]
  exact WeightedChannelState811.state_k1 v n k1 k2 k3 hk
def matrixK2 (v N V1 V2 V3 : K) : Matrix Coordinate Coordinate K :=
  fun c d => indexRatio v N V2*ChannelTensorState.tensorMatrix
    ![1,nodeKExpanded false v N V2 V1,nodeKExpanded true v N V2 V3,1] c d
theorem matrixK2_at (v : K) [Ore.QGeneric v] (n k1 k2 k3 : ℕ) (hk : k2 < n) :
    WeightedChannelState811.matrixK2 v n k1 k2 k3 =
      matrixK2 v (v^n) (v^k1) (v^k2) (v^k3) := by
  funext c d
  simp only [WeightedChannelState811.matrixK2,matrixK2,ChannelState811.matricesK2,
    indexRatio_at,colorRatio_at,leafK_at,nodeK_at]
theorem state_k2 (v : K) [Ore.QGeneric v] (n k1 k2 k3 : ℕ) (hk : k2 < n) :
    WeightedChannelState811.state v n k1 (k2+1) k3 =
      (matrixK2 v (v^n) (v^k1) (v^k2) (v^k3)).mulVec
        (WeightedChannelState811.state v n k1 k2 k3) := by
  rw [← matrixK2_at v n k1 k2 k3 hk]
  exact WeightedChannelState811.state_k2 v n k1 k2 k3 hk
def matrixK3 (v N V1 V2 V3 : K) : Matrix Coordinate Coordinate K :=
  fun c d => indexRatio v N V3*ChannelTensorState.tensorMatrix
    ![1,1,nodeKExpanded true v N V3 V2,leafKExpanded false v N V3] c d
theorem matrixK3_at (v : K) [Ore.QGeneric v] (n k1 k2 k3 : ℕ) (hk : k3 < n) :
    WeightedChannelState811.matrixK3 v n k1 k2 k3 =
      matrixK3 v (v^n) (v^k1) (v^k2) (v^k3) := by
  funext c d
  simp only [WeightedChannelState811.matrixK3,matrixK3,ChannelState811.matricesK3,
    indexRatio_at,colorRatio_at,leafK_at,nodeK_at]
theorem state_k3 (v : K) [Ore.QGeneric v] (n k1 k2 k3 : ℕ) (hk : k3 < n) :
    WeightedChannelState811.state v n k1 k2 (k3+1) =
      (matrixK3 v (v^n) (v^k1) (v^k2) (v^k3)).mulVec
        (WeightedChannelState811.state v n k1 k2 k3) := by
  rw [← matrixK3_at v n k1 k2 k3 hk]
  exact WeightedChannelState811.state_k3 v n k1 k2 k3 hk
def matrixN (v N V1 V2 V3 : K) : Matrix Coordinate Coordinate K :=
  fun c d => colorRatio v N V1 V2 V3*ChannelTensorState.tensorMatrix
    ![leafNExpanded true v N V1,nodeNExpanded false v N V1 V2,nodeNExpanded true v N V2 V3,leafNExpanded false v N V3] c d
theorem matrixN_at (v : K) [Ore.QGeneric v] (n k1 k2 k3 : ℕ) (h1 : k1 ≤ n) (h2 : k2 ≤ n) (h3 : k3 ≤ n) :
    WeightedChannelState811.matrixN v n k1 k2 k3 =
      matrixN v (v^n) (v^k1) (v^k2) (v^k3) := by
  have h1' : k1 ≤ n+1 := by omega
  have h2' : k2 ≤ n+1 := by omega
  have h3' : k3 ≤ n+1 := by omega
  funext c d
  simp only [WeightedChannelState811.matrixN,matrixN,ChannelState811.matricesN,
    indexRatio_at,colorRatio_at,leafN_at _ _ _ _ h1',leafN_at _ _ _ _ h3',nodeN_at _ _ _ _ _ h1' h2',nodeN_at _ _ _ _ _ h2' h3']
theorem state_n (v : K) [Ore.QGeneric v] (n k1 k2 k3 : ℕ) (h1 : k1 ≤ n) (h2 : k2 ≤ n) (h3 : k3 ≤ n) :
    WeightedChannelState811.state v (n+1) k1 k2 k3 =
      (matrixN v (v^n) (v^k1) (v^k2) (v^k3)).mulVec
        (WeightedChannelState811.state v n k1 k2 k3) := by
  rw [← matrixN_at v n k1 k2 k3 h1 h2 h3]
  exact WeightedChannelState811.state_n v n k1 k2 k3 h1 h2 h3

end
end JonesRec.Holonomic.WeightedChannelRational811
