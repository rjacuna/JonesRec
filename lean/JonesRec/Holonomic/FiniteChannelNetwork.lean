import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Ring

/-!
Finite channel contraction over a commutative semiring. The identity only
uses finite sums and distributivity; it has no sequence or recurrence premise.
-/
namespace JonesRec.Holonomic.FiniteChannelNetwork
open scoped BigOperators
variable {R L I : Type*} [CommSemiring R]

private theorem sum3_reverse (s : Finset I) (h : I → I → I → R) :
    (∑ a ∈ s, ∑ b ∈ s, ∑ c ∈ s, h a b c) =
      ∑ c ∈ s, ∑ b ∈ s, ∑ a ∈ s, h a b c := by
  calc
    _ = ∑ b ∈ s, ∑ a ∈ s, ∑ c ∈ s, h a b c := by rw [Finset.sum_comm]
    _ = ∑ b ∈ s, ∑ c ∈ s, ∑ a ∈ s, h a b c := by
      apply Finset.sum_congr rfl
      intro b hb
      rw [Finset.sum_comm]
    _ = _ := by rw [Finset.sum_comm]

private theorem sum4_reverse (t : Finset L) (h : L → L → L → L → R) :
    (∑ a ∈ t, ∑ b ∈ t, ∑ c ∈ t, ∑ d ∈ t, h a b c d) =
      ∑ d ∈ t, ∑ c ∈ t, ∑ b ∈ t, ∑ a ∈ t, h a b c d := by
  calc
    _ = ∑ c ∈ t, ∑ d ∈ t, ∑ a ∈ t, ∑ b ∈ t, h a b c d := by
      simpa only [Finset.sum_product] using
        (Finset.sum_comm (s := t ×ˢ t) (t := t ×ˢ t)
          (f := fun a b => h a.1 a.2 b.1 b.2))
    _ = ∑ d ∈ t, ∑ c ∈ t, ∑ a ∈ t, ∑ b ∈ t, h a b c d := by
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro d hd
      apply Finset.sum_congr rfl
      intro c hc
      rw [Finset.sum_comm]

theorem sum4_sum3 (t : Finset L) (s : Finset I)
    (h : L → L → L → L → I → I → I → R) :
    (∑ y ∈ t, ∑ c ∈ t, ∑ e ∈ t, ∑ f ∈ t,
      ∑ k1 ∈ s, ∑ k2 ∈ s, ∑ k3 ∈ s, h y c e f k1 k2 k3) =
    ∑ k1 ∈ s, ∑ k2 ∈ s, ∑ k3 ∈ s,
      ∑ y ∈ t, ∑ c ∈ t, ∑ e ∈ t, ∑ f ∈ t, h y c e f k1 k2 k3 := by
  simpa only [Finset.sum_product] using
    (Finset.sum_comm (s := (t ×ˢ t) ×ˢ (t ×ˢ t)) (t := (s ×ˢ s) ×ˢ s)
      (f := fun a b => h a.1.1 a.1.2 a.2.1 a.2.2 b.1.1 b.1.2 b.2))

/-- A three-edge path contracts to its four vertex sums. Labels and edge
indices can belong to any types, and the weights are arbitrary. -/
theorem path_three_contract (t : Finset L) (s : Finset I)
    (h : I → R) (phi : L → I → R) (w0 w1 w2 w3 : L → R) :
    (∑ y ∈ t, ∑ c ∈ t, ∑ e ∈ t, ∑ f ∈ t,
      (∑ k1 ∈ s, h k1 * phi c k1 * phi e k1) *
      (∑ k2 ∈ s, h k2 * phi c k2 * phi f k2) *
      (∑ k3 ∈ s, h k3 * phi y k3 * phi f k3) *
      w0 e * w1 c * w2 f * w3 y) =
    ∑ k1 ∈ s, ∑ k2 ∈ s, ∑ k3 ∈ s,
      h k1 * h k2 * h k3 *
      (∑ y ∈ t, w3 y * phi y k3) *
      (∑ c ∈ t, w1 c * phi c k1 * phi c k2) *
      (∑ e ∈ t, w0 e * phi e k1) *
      (∑ f ∈ t, w2 f * phi f k2 * phi f k3) := by
  simp only [Finset.sum_mul,Finset.mul_sum]
  rw [sum4_sum3]
  rw [sum3_reverse]
  apply Finset.sum_congr rfl
  intro k1 hk1
  apply Finset.sum_congr rfl
  intro k2 hk2
  apply Finset.sum_congr rfl
  intro k3 hk3
  rw [sum4_reverse]
  apply Finset.sum_congr rfl
  intro y hy
  apply Finset.sum_congr rfl
  intro c hc
  apply Finset.sum_congr rfl
  intro e he
  apply Finset.sum_congr rfl
  intro f hf
  ring

#print axioms path_three_contract
end JonesRec.Holonomic.FiniteChannelNetwork
