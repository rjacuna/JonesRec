import JonesRec.Holonomic.ChannelFlux811

/-! A cancelled rational pullback and the actual flux can differ at a scalar
transport pole. Keep that correction explicit; source masks can kill it. -/
namespace JonesRec.Holonomic.ChannelFluxFace811
open scoped Matrix
open QSeries
variable {K : Type*} [Field K]
noncomputable section
abbrev Coordinate := Fin 4 → Fin 2

/-- This identity needs only actual unweighted transport, even at D=0.
The cancelled row is -c M - b; its missing face term is displayed. -/
theorem cleared_row_defect {ι : Type*} [Fintype ι]
    (M : Matrix ι ι K) (s t b bs c : ι → K) (D w w' : K)
    (ht : t = M.mulVec s) (hfactor : bs = fun i => D*c i) :
    dotProduct bs (fun i => w'*t i) - dotProduct b (fun i => w*s i) =
      dotProduct ((-c) ᵥ* M - b) (fun i => w*s i) +
        (D*w'+w)*dotProduct c t := by
  rw [hfactor, sub_dotProduct, ← Matrix.dotProduct_mulVec]
  have hm : M.mulVec (fun i => w*s i) = fun i => w*t i := by
    rw [ht]
    funext i
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hm]
  simp only [dotProduct, Pi.neg_apply]
  have h1 : (∑ i, D*c i*(w'*t i)) = (D*w')*∑ i, c i*t i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have h2 : (∑ i, -c i*(w*t i)) = -w*∑ i, c i*t i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [h1,h2]
  ring

theorem cleared_row_face {ι : Type*} [Fintype ι]
    (M : Matrix ι ι K) (s t b bs c : ι → K) (D w w' : K)
    (ht : t = M.mulVec s) (hfactor : bs = fun i => D*c i) (hD : D=0) :
    dotProduct bs (fun i => w'*t i) - dotProduct b (fun i => w*s i) =
      dotProduct ((-c) ᵥ* M - b) (fun i => w*s i) + w*dotProduct c t := by
  simpa [hD] using cleared_row_defect M s t b bs c D w w' ht hfactor

def indexDenominator (v : K) (n k : ℕ) : K :=
  qn v ((k : ℤ)+1)^2*qn v ((n : ℤ)-k)*qn v ((n : ℤ)+k+2)

theorem indexDenominator_face (v : K) (n : ℕ) : indexDenominator v n n = 0 := by
  simp [indexDenominator, qn_zero]

theorem tensor_k1_upper_zero (v : K) (n k2 k3 : ℕ) (c : Coordinate)
    (hc : c 0 = 0 ∨ c 1 = 0) : ChannelState811.tensor v n (n+1) k2 k3 c = 0 := by
  unfold ChannelState811.tensor ChannelTensorState.tensorState
  rcases hc with hc | hc
  · apply Finset.prod_eq_zero (i := (0 : Fin 4)) (Finset.mem_univ _)
    simp [ChannelState811.vertices, ChannelState811.vec, hc, TwistedChannel.state,
      TwistedChannel.source_support _ _ _ _ (Nat.lt_succ_self n)]
  · apply Finset.prod_eq_zero (i := (1 : Fin 4)) (Finset.mem_univ _)
    simp [ChannelState811.vertices, ChannelState811.vec, hc, TwoIndexChannel.state,
      TwoIndexChannel.source_support _ _ _ _ _ (Nat.lt_succ_self n)]

theorem tensor_k2_upper_zero (v : K) (n k1 k3 : ℕ) (c : Coordinate)
    (hc : c 1 = 0 ∨ c 2 = 0) : ChannelState811.tensor v n k1 (n+1) k3 c = 0 := by
  unfold ChannelState811.tensor ChannelTensorState.tensorState
  rcases hc with hc | hc
  · apply Finset.prod_eq_zero (i := (1 : Fin 4)) (Finset.mem_univ _)
    simp [ChannelState811.vertices, ChannelState811.vec, hc, TwoIndexChannel.state,
      TwoIndexChannel.source_support_right _ _ _ _ _ (Nat.lt_succ_self n)]
  · apply Finset.prod_eq_zero (i := (2 : Fin 4)) (Finset.mem_univ _)
    simp [ChannelState811.vertices, ChannelState811.vec, hc, TwoIndexChannel.state,
      TwoIndexChannel.source_support _ _ _ _ _ (Nat.lt_succ_self n)]

theorem tensor_k3_upper_zero (v : K) (n k1 k2 : ℕ) (c : Coordinate)
    (hc : c 2 = 0 ∨ c 3 = 0) : ChannelState811.tensor v n k1 k2 (n+1) c = 0 := by
  unfold ChannelState811.tensor ChannelTensorState.tensorState
  rcases hc with hc | hc
  · apply Finset.prod_eq_zero (i := (2 : Fin 4)) (Finset.mem_univ _)
    simp [ChannelState811.vertices, ChannelState811.vec, hc, TwoIndexChannel.state,
      TwoIndexChannel.source_support_right _ _ _ _ _ (Nat.lt_succ_self n)]
  · apply Finset.prod_eq_zero (i := (3 : Fin 4)) (Finset.mem_univ _)
    simp [ChannelState811.vertices, ChannelState811.vec, hc, TwistedChannel.state,
      TwistedChannel.source_support _ _ _ _ (Nat.lt_succ_self n)]

private theorem dot_zero_of_mask {ι : Type*} [Fintype ι] (a t : ι → K)
    (h : ∀ i, a i ≠ 0 → t i = 0) : dotProduct a t = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : a i = 0
  · simp [hi]
  · simp [h i hi]

theorem correction_k1_zero (v : K) (n k2 k3 : ℕ) (a : Coordinate → K)
    (h : ∀ c, a c ≠ 0 → c 0 = 0 ∨ c 1 = 0) :
    dotProduct a (ChannelState811.tensor v n (n+1) k2 k3) = 0 :=
  dot_zero_of_mask _ _ (fun c hc => tensor_k1_upper_zero v n k2 k3 c (h c hc))

theorem correction_k2_zero (v : K) (n k1 k3 : ℕ) (a : Coordinate → K)
    (h : ∀ c, a c ≠ 0 → c 1 = 0 ∨ c 2 = 0) :
    dotProduct a (ChannelState811.tensor v n k1 (n+1) k3) = 0 :=
  dot_zero_of_mask _ _ (fun c hc => tensor_k2_upper_zero v n k1 k3 c (h c hc))

theorem correction_k3_zero (v : K) (n k1 k2 : ℕ) (a : Coordinate → K)
    (h : ∀ c, a c ≠ 0 → c 2 = 0 ∨ c 3 = 0) :
    dotProduct a (ChannelState811.tensor v n k1 k2 (n+1)) = 0 :=
  dot_zero_of_mask _ _ (fun c hc => tensor_k3_upper_zero v n k1 k2 c (h c hc))
/-- Actual weighted source identity through the singular k1=n edge. -/
theorem actual_k1_face (v : K) [Ore.QGeneric v] (n k2 k3 : ℕ)
    (b bs c : Coordinate → K)
    (hfactor : bs = fun i => indexDenominator v n n*c i) :
    dotProduct bs (WeightedChannelState811.state v n (n+1) k2 k3) -
      dotProduct b (WeightedChannelState811.state v n n k2 k3) =
    dotProduct ((-c) ᵥ* ChannelTensorState.tensorMatrix
      (ChannelState811.matricesK1 v n n k2 k3) - b)
      (WeightedChannelState811.state v n n k2 k3) +
    WeightedChannelState811.scalar v n n k2 k3 *
      dotProduct c (ChannelState811.tensor v n (n+1) k2 k3) := by
  exact cleared_row_face _ _ _ b bs c (indexDenominator v n n)
    (WeightedChannelState811.scalar v n n k2 k3)
    (WeightedChannelState811.scalar v n (n+1) k2 k3)
    (ChannelState811.tensor_k1 v n n k2 k3) hfactor (indexDenominator_face v n)

/-- Actual weighted source identity through the singular k2=n edge. -/
theorem actual_k2_face (v : K) [Ore.QGeneric v] (n k1 k3 : ℕ)
    (b bs c : Coordinate → K)
    (hfactor : bs = fun i => indexDenominator v n n*c i) :
    dotProduct bs (WeightedChannelState811.state v n k1 (n+1) k3) -
      dotProduct b (WeightedChannelState811.state v n k1 n k3) =
    dotProduct ((-c) ᵥ* ChannelTensorState.tensorMatrix
      (ChannelState811.matricesK2 v n k1 n k3) - b)
      (WeightedChannelState811.state v n k1 n k3) +
    WeightedChannelState811.scalar v n k1 n k3 *
      dotProduct c (ChannelState811.tensor v n k1 (n+1) k3) := by
  exact cleared_row_face _ _ _ b bs c (indexDenominator v n n)
    (WeightedChannelState811.scalar v n k1 n k3)
    (WeightedChannelState811.scalar v n k1 (n+1) k3)
    (ChannelState811.tensor_k2 v n k1 n k3) hfactor (indexDenominator_face v n)

/-- Actual weighted source identity through the singular k3=n edge. -/
theorem actual_k3_face (v : K) [Ore.QGeneric v] (n k1 k2 : ℕ)
    (b bs c : Coordinate → K)
    (hfactor : bs = fun i => indexDenominator v n n*c i) :
    dotProduct bs (WeightedChannelState811.state v n k1 k2 (n+1)) -
      dotProduct b (WeightedChannelState811.state v n k1 k2 n) =
    dotProduct ((-c) ᵥ* ChannelTensorState.tensorMatrix
      (ChannelState811.matricesK3 v n k1 k2 n) - b)
      (WeightedChannelState811.state v n k1 k2 n) +
    WeightedChannelState811.scalar v n k1 k2 n *
      dotProduct c (ChannelState811.tensor v n k1 k2 (n+1)) := by
  exact cleared_row_face _ _ _ b bs c (indexDenominator v n n)
    (WeightedChannelState811.scalar v n k1 k2 n)
    (WeightedChannelState811.scalar v n k1 k2 (n+1))
    (ChannelState811.tensor_k3 v n k1 k2 n) hfactor (indexDenominator_face v n)

/-- Solver convention: binary weight 8*c0+4*c1+2*c2+c3. -/
def coordinate0 : Coordinate := ![0,0,0,0]
def coordinate1 : Coordinate := ![0,0,0,1]
def coordinate2 : Coordinate := ![0,0,1,0]

theorem supported012_masks (a : Coordinate → K)
    (h : ∀ c, a c ≠ 0 → c=coordinate0 ∨ c=coordinate1 ∨ c=coordinate2) :
    ∀ c, a c ≠ 0 → (c 0=0 ∨ c 1=0) ∧ (c 1=0 ∨ c 2=0) ∧ (c 2=0 ∨ c 3=0) := by
  intro c hc
  rcases h c hc with rfl | rfl | rfl <;> decide

theorem supported012_k1_correction_zero (v : K) (n k2 k3 : ℕ) (a : Coordinate → K)
    (h : ∀ c, a c ≠ 0 → c=coordinate0 ∨ c=coordinate1 ∨ c=coordinate2) :
    dotProduct a (ChannelState811.tensor v n (n+1) k2 k3) = 0 :=
  correction_k1_zero v n k2 k3 a (fun c hc => (supported012_masks a h c hc).1)

theorem supported012_k2_correction_zero (v : K) (n k1 k3 : ℕ) (a : Coordinate → K)
    (h : ∀ c, a c ≠ 0 → c=coordinate0 ∨ c=coordinate1 ∨ c=coordinate2) :
    dotProduct a (ChannelState811.tensor v n k1 (n+1) k3) = 0 :=
  correction_k2_zero v n k1 k3 a (fun c hc => (supported012_masks a h c hc).2.1)

theorem supported012_k3_correction_zero (v : K) (n k1 k2 : ℕ) (a : Coordinate → K)
    (h : ∀ c, a c ≠ 0 → c=coordinate0 ∨ c=coordinate1 ∨ c=coordinate2) :
    dotProduct a (ChannelState811.tensor v n k1 k2 (n+1)) = 0 :=
  correction_k3_zero v n k1 k2 a (fun c hc => (supported012_masks a h c hc).2.2)

theorem actual_k1_face_supported012 (v : K) [Ore.QGeneric v] (n k2 k3 : ℕ)
    (b bs c : Coordinate → K)
    (hfactor : bs = fun i => indexDenominator v n n*c i)
    (hmask : ∀ i, c i ≠ 0 → i=coordinate0 ∨ i=coordinate1 ∨ i=coordinate2) :
    dotProduct bs (WeightedChannelState811.state v n (n+1) k2 k3) -
      dotProduct b (WeightedChannelState811.state v n n k2 k3) =
    dotProduct ((-c) ᵥ* ChannelTensorState.tensorMatrix
      (ChannelState811.matricesK1 v n n k2 k3) - b)
      (WeightedChannelState811.state v n n k2 k3) := by
  rw [actual_k1_face v n k2 k3 b bs c hfactor,
    supported012_k1_correction_zero v n k2 k3 c hmask, mul_zero, add_zero]

theorem actual_k2_face_supported012 (v : K) [Ore.QGeneric v] (n k1 k3 : ℕ)
    (b bs c : Coordinate → K)
    (hfactor : bs = fun i => indexDenominator v n n*c i)
    (hmask : ∀ i, c i ≠ 0 → i=coordinate0 ∨ i=coordinate1 ∨ i=coordinate2) :
    dotProduct bs (WeightedChannelState811.state v n k1 (n+1) k3) -
      dotProduct b (WeightedChannelState811.state v n k1 n k3) =
    dotProduct ((-c) ᵥ* ChannelTensorState.tensorMatrix
      (ChannelState811.matricesK2 v n k1 n k3) - b)
      (WeightedChannelState811.state v n k1 n k3) := by
  rw [actual_k2_face v n k1 k3 b bs c hfactor,
    supported012_k2_correction_zero v n k1 k3 c hmask, mul_zero, add_zero]

theorem actual_k3_face_supported012 (v : K) [Ore.QGeneric v] (n k1 k2 : ℕ)
    (b bs c : Coordinate → K)
    (hfactor : bs = fun i => indexDenominator v n n*c i)
    (hmask : ∀ i, c i ≠ 0 → i=coordinate0 ∨ i=coordinate1 ∨ i=coordinate2) :
    dotProduct bs (WeightedChannelState811.state v n k1 k2 (n+1)) -
      dotProduct b (WeightedChannelState811.state v n k1 k2 n) =
    dotProduct ((-c) ᵥ* ChannelTensorState.tensorMatrix
      (ChannelState811.matricesK3 v n k1 k2 n) - b)
      (WeightedChannelState811.state v n k1 k2 n) := by
  rw [actual_k3_face v n k1 k2 b bs c hfactor,
    supported012_k3_correction_zero v n k1 k2 c hmask, mul_zero, add_zero]

end
end JonesRec.Holonomic.ChannelFluxFace811
