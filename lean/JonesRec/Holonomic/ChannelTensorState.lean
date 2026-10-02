import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! A finite family of actual channel states transports by the tensor matrix.
Only the stated local transport equations enter; no recurrence or annihilation
hypothesis is involved. Coordinates are functions on the finite vertex set,
so four two-coordinate vertices give sixteen coordinates without reassociation. -/
namespace JonesRec.Holonomic.ChannelTensorState
noncomputable section
open scoped BigOperators Classical
variable {K ι κ : Type*} [CommSemiring K] [Fintype ι] [Fintype κ]

/-- Product coordinate of a family of vertex states. -/
def tensorState (s : ι → κ → K) (c : ι → κ) : K := ∏ i, s i (c i)

/-- The finite tensor matrix, using function-indexed coordinates. -/
def tensorMatrix (M : ι → Matrix κ κ K) : Matrix (ι → κ) (ι → κ) K :=
  fun c d => ∏ i, M i (c i) (d i)

/-- Distribution over the finite coordinate choices is the tensor action law. -/
theorem tensor_mulVec (M : ι → Matrix κ κ K) (s : ι → κ → K) :
    tensorState (fun i => (M i).mulVec (s i)) =
      (tensorMatrix M).mulVec (tensorState s) := by
  classical
  funext c
  change (∏ i, ∑ d, M i (c i) d*s i d) =
    ∑ d : ι → κ, (∏ i, M i (c i) (d i))*(∏ i, s i (d i))
  have h := Finset.prod_univ_sum (fun _ : ι => (Finset.univ : Finset κ))
    (fun i d => M i (c i) d*s i d)
  simpa only [Fintype.piFinset_univ,Finset.prod_mul_distrib] using h

/-- Actual target/source state equations combine into one tensor transport. -/
theorem transport (M : ι → Matrix κ κ K) (s t : ι → κ → K)
    (h : ∀ i, t i = (M i).mulVec (s i)) :
    tensorState t = (tensorMatrix M).mulVec (tensorState s) := by
  rw [show t=(fun i => (M i).mulVec (s i)) from funext h]
  exact tensor_mulVec M s

/-- Pointwise form accepts local source theorems without matrix-vector wrappers. -/
theorem transport_of_coordinates (M : ι → Matrix κ κ K) (s t : ι → κ → K)
    (h : ∀ i c, t i c = ∑ d, M i c d*s i d) (c : ι → κ) :
    tensorState t c = ∑ d, tensorMatrix M c d*tensorState s d := by
  have ht := transport M s t (fun i => funext (h i))
  exact congrFun ht c

/-- Specialization to the sixteen-coordinate 8_11 vertex state. -/
theorem four_binary_transport (M : Fin 4 → Matrix (Fin 2) (Fin 2) K)
    (s t : Fin 4 → Fin 2 → K)
    (h : ∀ i c, t i c = ∑ d, M i c d*s i d) (c : Fin 4 → Fin 2) :
    tensorState t c = ∑ d, tensorMatrix M c d*tensorState s d :=
by
  convert transport_of_coordinates M s t h c using 1 <;> congr 1
  all_goals ext d; simp

end
end JonesRec.Holonomic.ChannelTensorState
