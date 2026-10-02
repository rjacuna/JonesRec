import JonesRec.Holonomic.WeightedChannelRational811

/-! Evaluation of full sixteen-component flux rows on the actual source.
All matrix coefficients are used. These are local divergence identities with
explicit interior domains; finite boundary cancellation is a separate step. -/
namespace JonesRec.Holonomic.ChannelFlux811
open scoped Matrix
variable {K : Type*} [Field K]
abbrev Coordinate := WeightedChannelRational811.Coordinate
abbrev Row (K : Type*) := Coordinate → K
abbrev RowFamily (K : Type*) := ℕ → ℕ → ℕ → ℕ → Row K
noncomputable section

def flux (v : K) (b : RowFamily K) (n k1 k2 k3 : ℕ) : K :=
  dotProduct (b n k1 k2 k3) (WeightedChannelState811.state v n k1 k2 k3)
/-- Full row difference for the k1 forward transport. -/
def differenceK1 (v : K) (b : RowFamily K) (n k1 k2 k3 : ℕ) : Row K :=
  Matrix.vecMul (b n (k1+1) k2 k3)
    (WeightedChannelRational811.matrixK1 v (v^n) (v^k1) (v^k2) (v^k3)) - b n k1 k2 k3

theorem flux_k1 (v : K) [Ore.QGeneric v] (b : RowFamily K) (n k1 k2 k3 : ℕ)
    (hk : k1 < n) :
    flux v b n (k1+1) k2 k3 - flux v b n k1 k2 k3 =
      dotProduct (differenceK1 v b n k1 k2 k3)
        (WeightedChannelState811.state v n k1 k2 k3) := by
  unfold flux differenceK1
  rw [WeightedChannelRational811.state_k1 v n k1 k2 k3 hk,
    Matrix.dotProduct_mulVec,sub_dotProduct]
/-- Full row difference for the k2 forward transport. -/
def differenceK2 (v : K) (b : RowFamily K) (n k1 k2 k3 : ℕ) : Row K :=
  Matrix.vecMul (b n k1 (k2+1) k3)
    (WeightedChannelRational811.matrixK2 v (v^n) (v^k1) (v^k2) (v^k3)) - b n k1 k2 k3

theorem flux_k2 (v : K) [Ore.QGeneric v] (b : RowFamily K) (n k1 k2 k3 : ℕ)
    (hk : k2 < n) :
    flux v b n k1 (k2+1) k3 - flux v b n k1 k2 k3 =
      dotProduct (differenceK2 v b n k1 k2 k3)
        (WeightedChannelState811.state v n k1 k2 k3) := by
  unfold flux differenceK2
  rw [WeightedChannelRational811.state_k2 v n k1 k2 k3 hk,
    Matrix.dotProduct_mulVec,sub_dotProduct]
/-- Full row difference for the k3 forward transport. -/
def differenceK3 (v : K) (b : RowFamily K) (n k1 k2 k3 : ℕ) : Row K :=
  Matrix.vecMul (b n k1 k2 (k3+1))
    (WeightedChannelRational811.matrixK3 v (v^n) (v^k1) (v^k2) (v^k3)) - b n k1 k2 k3

theorem flux_k3 (v : K) [Ore.QGeneric v] (b : RowFamily K) (n k1 k2 k3 : ℕ)
    (hk : k3 < n) :
    flux v b n k1 k2 (k3+1) - flux v b n k1 k2 k3 =
      dotProduct (differenceK3 v b n k1 k2 k3)
        (WeightedChannelState811.state v n k1 k2 k3) := by
  unfold flux differenceK3
  rw [WeightedChannelRational811.state_k3 v n k1 k2 k3 hk,
    Matrix.dotProduct_mulVec,sub_dotProduct]
/-- An explicit full-row certificate evaluates to the actual finite divergence.
This theorem does not assert that the divergence sums to zero. -/
theorem residual_eq_divergence (v : K) [Ore.QGeneric v]
    (b1 b2 b3 : RowFamily K) (residual : Row K) (n k1 k2 k3 : ℕ)
    (h1 : k1 < n) (h2 : k2 < n) (h3 : k3 < n)
    (hrow : residual = differenceK1 v b1 n k1 k2 k3 +
      differenceK2 v b2 n k1 k2 k3 + differenceK3 v b3 n k1 k2 k3) :
    dotProduct residual (WeightedChannelState811.state v n k1 k2 k3) =
      (flux v b1 n (k1+1) k2 k3-flux v b1 n k1 k2 k3) +
      (flux v b2 n k1 (k2+1) k3-flux v b2 n k1 k2 k3) +
      (flux v b3 n k1 k2 (k3+1)-flux v b3 n k1 k2 k3) := by
  rw [hrow,add_dotProduct,add_dotProduct,
    ← flux_k1 v b1 n k1 k2 k3 h1,← flux_k2 v b2 n k1 k2 k3 h2,
    ← flux_k3 v b3 n k1 k2 k3 h3]

/-- Coefficient-by-coefficient certificates are accepted without an assumed
scalar residual equation. Every one of the sixteen entries is accounted for. -/
theorem residual_eq_divergence_of_coefficients (v : K) [Ore.QGeneric v]
    (b1 b2 b3 : RowFamily K) (residual : Row K) (n k1 k2 k3 : ℕ)
    (h1 : k1 < n) (h2 : k2 < n) (h3 : k3 < n)
    (hrow : ∀ c, residual c = differenceK1 v b1 n k1 k2 k3 c +
      differenceK2 v b2 n k1 k2 k3 c + differenceK3 v b3 n k1 k2 k3 c) :
    dotProduct residual (WeightedChannelState811.state v n k1 k2 k3) =
      (flux v b1 n (k1+1) k2 k3-flux v b1 n k1 k2 k3) +
      (flux v b2 n k1 (k2+1) k3-flux v b2 n k1 k2 k3) +
      (flux v b3 n k1 k2 (k3+1)-flux v b3 n k1 k2 k3) :=
  residual_eq_divergence v b1 b2 b3 residual n k1 k2 k3 h1 h2 h3 (funext hrow)

end
end JonesRec.Holonomic.ChannelFlux811
