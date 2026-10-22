import JonesRec.TL.BinaryFusionTree

/-! The integer-colour tree and product computed by `run.fused_norm`.
The prefix and suffix are combs; the marked block is a separate comb joined at
its recorded terminal. Affine specialization and knot geometry are separate.
-/
namespace JonesRec.SkeinUV.ProductionTree
open JonesRec.TLC
open JonesRec.TLC.BinaryFusionTree

/-- Append the recorded (leaf colour, resulting channel) pairs in source order. -/
def chain (initial : BinaryFusionTree) (steps : List (ℕ × ℕ)) : BinaryFusionTree :=
  steps.foldl (fun tree edge => .join edge.2 tree (.leaf edge.1)) initial

/-- The scalar loop used for each prefix, block, and suffix in `fused_norm`. -/
def chainProduct {K : Type*} [Field K] (theta : ℕ → ℕ → ℕ → K) (delta : ℕ → K)
    (previous : ℕ) : List (ℕ × ℕ) → K
  | [] => 1
  | (colour,total)::rest => theta previous colour total / delta total *
      chainProduct theta delta total rest

/-- Pure scalar norm with the same theta/Delta normalization at every vertex. -/
def product {K : Type*} [Field K] (theta : ℕ → ℕ → ℕ → K) (delta : ℕ → K) :
    BinaryFusionTree → K
  | .leaf _ => 1
  | .join z l r => product theta delta l * product theta delta r *
      (theta l.colour r.colour z / delta z)

theorem product_chain {K : Type*} [Field K] (theta : ℕ → ℕ → ℕ → K) (delta : ℕ → K)
    (initial : BinaryFusionTree) (steps : List (ℕ × ℕ)) :
    product theta delta (chain initial steps) =
      product theta delta initial * chainProduct theta delta initial.colour steps := by
  induction steps generalizing initial with
  | nil => simp [chain, chainProduct]
  | cons edge steps ih =>
    simpa [chain, List.foldl_cons, product, chainProduct, BinaryFusionTree.colour,
      mul_assoc] using ih (.join edge.2 initial (.leaf edge.1))

/-- A typed view of the four slices in `fused_norm`; no vertices are inferred. -/
structure FusedState where
  first : ℕ
  prefixSteps : List (ℕ × ℕ)
  blockFirst : ℕ
  block : List (ℕ × ℕ)
  terminal : ℕ
  suffixSteps : List (ℕ × ℕ)
  deriving DecidableEq

namespace FusedState

def left (s : FusedState) := chain (.leaf s.first) s.prefixSteps
def middle (s : FusedState) := chain (.leaf s.blockFirst) s.block
def tree (s : FusedState) := chain (.join s.terminal s.left s.middle) s.suffixSteps

def normProduct {K : Type*} [Field K] (s : FusedState)
    (theta : ℕ → ℕ → ℕ → K) (delta : ℕ → K) : K :=
  chainProduct theta delta s.first s.prefixSteps *
  chainProduct theta delta s.blockFirst s.block *
  (theta s.left.colour s.middle.colour s.terminal / delta s.terminal) *
  chainProduct theta delta s.terminal s.suffixSteps

theorem product_tree {K : Type*} [Field K] (s : FusedState)
    (theta : ℕ → ℕ → ℕ → K) (delta : ℕ → K) :
    product theta delta s.tree = s.normProduct theta delta := by
  simp [tree, product_chain, product, left, middle, normProduct,
    BinaryFusionTree.colour, mul_assoc]

/-- Original boundary colours and postorder intermediate channels. -/
def colors (s : FusedState) : List ℕ :=
  [s.first] ++ s.prefixSteps.map Prod.fst ++ [s.blockFirst] ++
    s.block.map Prod.fst ++ s.suffixSteps.map Prod.fst

def channels (s : FusedState) : List ℕ :=
  s.prefixSteps.map Prod.snd ++ s.block.map Prod.snd ++
    [s.terminal] ++ s.suffixSteps.map Prod.snd

def position (s : FusedState) := s.prefixSteps.length + 1
def blockSize (s : FusedState) := s.block.length + 1

end FusedState

/-- Ordered leaf colours and postorder node channels expose the serialized
layout independently of any arithmetic or TL semantics. -/
def leaves : BinaryFusionTree → List ℕ
  | .leaf n => [n]
  | .join _ l r => leaves l ++ leaves r

def internalChannels : BinaryFusionTree → List ℕ
  | .leaf _ => []
  | .join n l r => internalChannels l ++ internalChannels r ++ [n]

theorem leaves_chain (initial : BinaryFusionTree) (steps : List (ℕ × ℕ)) :
    leaves (chain initial steps) = leaves initial ++ steps.map Prod.fst := by
  induction steps generalizing initial with
  | nil => simp [chain]
  | cons edge steps ih =>
    simpa [chain, List.foldl_cons, leaves, List.append_assoc] using
      ih (.join edge.2 initial (.leaf edge.1))

theorem channels_chain (initial : BinaryFusionTree) (steps : List (ℕ × ℕ)) :
    internalChannels (chain initial steps) = internalChannels initial ++ steps.map Prod.snd := by
  induction steps generalizing initial with
  | nil => simp [chain]
  | cons edge steps ih =>
    simpa [chain, List.foldl_cons, internalChannels, List.append_assoc] using
      ih (.join edge.2 initial (.leaf edge.1))

theorem leaves_tree (s : FusedState) : leaves s.tree = s.colors := by
  simp [FusedState.tree, FusedState.left, FusedState.middle, leaves_chain,
    leaves, FusedState.colors, List.append_assoc]

theorem channels_tree (s : FusedState) : internalChannels s.tree = s.channels := by
  simp [FusedState.tree, FusedState.left, FusedState.middle, channels_chain,
    internalChannels, FusedState.channels, List.append_assoc]

/-- Use exactly the four slices of `run.fused_norm`. Roundtrip checks reject
truncated zip inputs or missing channels instead of silently discarding them.
This decoder is for natural-colour specializations, not raw affine labels. -/
def decode (colors state : List ℕ) (p n : ℕ) : Option FusedState :=
  if p=0 ∨ n=0 then none else
  match colors[0]?, colors[p]?, state[p+n-2]? with
  | some first, some blockFirst, some terminal =>
    let s : FusedState := ⟨first,
      ((colors.drop 1).take (p-1)).zip (state.take (p-1)), blockFirst,
      ((colors.drop (p+1)).take (n-1)).zip ((state.drop (p-1)).take (n-1)),
      terminal, (colors.drop (p+n)).zip (state.drop (p+n-1))⟩
    if s.colors=colors ∧ s.channels=state ∧ s.position=p ∧ s.blockSize=n then some s else none
  | _, _, _ => none

theorem decode_sound (colors state : List ℕ) (p n : ℕ) (s : FusedState)
    (h : decode colors state p n = some s) :
    s.colors=colors ∧ s.channels=state ∧ s.position=p ∧ s.blockSize=n := by
  unfold decode at h
  split at h
  · contradiction
  · split at h <;> try contradiction
    dsimp only at h
    split at h
    · rename_i hb
      cases Option.some.inj h
      exact hb
    · contradiction

theorem decode_tree_binding (colors state : List ℕ) (p n : ℕ) (s : FusedState)
    (h : decode colors state p n = some s) :
    leaves s.tree=colors ∧ internalChannels s.tree=state := by
  have hs := decode_sound colors state p n s h
  exact ⟨(leaves_tree s).trans hs.1, (channels_tree s).trans hs.2.1⟩


universe u
variable {K : Type*} [Field K]

/-- Specialization of the *whole* recursively computed native TL norm, including
right subtrees evaluated in shifted TL categories. -/
theorem norm_eq_engine_product (t : BinaryFusionTree) (T : TLCat.{u} K)
    (A : K) (hA : A ≠ 0) (h4 : A^(2:ℤ)-A^(-2:ℤ) ≠ 0)
    (hδA : T.δ = -(A^(2:ℤ)+A^(-2:ℤ))) (hδ : T.δ ≠ 0)
    (ha : t.Admissible) (hΔ : ∀ k ≤ t.width, JonesRec.JW.Δ T.δ k ≠ 0) :
    t.norm T hδ = product (Engine.theta A) (Engine.loop A) t := by
  induction t generalizing T with
  | leaf n => rfl
  | join z l r il ir =>
    have hl := l.colour_le_width ha.1
    have hr := r.colour_le_width ha.2.1
    have hz := ha.2.2.2.2.2
    have hleft := il T hδA hδ ha.1 (fun k hk => hΔ k (by change k ≤ l.width+r.width; omega))
    have hright := ir (T.shiftL l.colour hδ) hδA hδ ha.2.1
      (fun k hk => hΔ k (by change k ≤ l.width+r.width; omega))
    have ht := T.θg_engine A hA h4 hδA hδ ha.2.2
      (fun k hk => hΔ k (by change k ≤ l.width+r.width; omega))
    simp only [BinaryFusionTree.norm, product]
    rw [hleft, hright, ht, Δ_eq_loop' A hA h4 hδA]

/-- The production four-loop scalar product is the native tree Gram scalar. -/
theorem fused_norm_eq_native (s : FusedState) (T : TLCat.{u} K)
    (A : K) (hA : A ≠ 0) (h4 : A^(2:ℤ)-A^(-2:ℤ) ≠ 0)
    (hδA : T.δ = -(A^(2:ℤ)+A^(-2:ℤ))) (hδ : T.δ ≠ 0)
    (ha : s.tree.Admissible) (hΔ : ∀ k ≤ s.tree.width, JonesRec.JW.Δ T.δ k ≠ 0) :
    s.normProduct (Engine.theta A) (Engine.loop A) = s.tree.norm T hδ := by
  rw [norm_eq_engine_product s.tree T A hA h4 hδA hδ ha hΔ, s.product_tree]

/-- Closing adds the root Delta; the runtime's external normalization remains
explicit and is not silently identified with the unnormalized closure. -/
theorem normalized_closed_norm (s : FusedState) (T : TLCat.{u} K) (D : T.Dagger)
    (A : K) (hA : A ≠ 0) (h4 : A^(2:ℤ)-A^(-2:ℤ) ≠ 0)
    (hδA : T.δ = -(A^(2:ℤ)+A^(-2:ℤ))) (hδ : T.δ ≠ 0)
    (ha : s.tree.Admissible) (hΔ : ∀ k ≤ s.tree.width, JonesRec.JW.Δ T.δ k ≠ 0)
    (normalization : K) :
    T.pairH D s.tree.colour s.tree.width (s.tree.eval T hδ) (s.tree.eval T hδ) * normalization =
      s.normProduct (Engine.theta A) (Engine.loop A) *
        Engine.loop A s.tree.colour * normalization := by
  rw [s.tree.eval_closed_norm T D hδ ha hΔ,
    norm_eq_engine_product s.tree T A hA h4 hδA hδ ha hΔ,
    s.product_tree, Δ_eq_loop' A hA h4 hδA]

/-- Match the last `delta(2b)/theta(a,a,2b)` factor in `run.fused_norm`.
The root must be 2b; this binding is checked explicitly rather than assumed
from the scalar formula. -/
theorem runtime_normalized_norm (s : FusedState) (T : TLCat.{u} K) (D : T.Dagger)
    (A : K) (hA : A ≠ 0) (h4 : A^(2:ℤ)-A^(-2:ℤ) ≠ 0)
    (hδA : T.δ = -(A^(2:ℤ)+A^(-2:ℤ))) (hδ : T.δ ≠ 0)
    (ha : s.tree.Admissible) (hΔ : ∀ k ≤ s.tree.width, JonesRec.JW.Δ T.δ k ≠ 0)
    (a b : ℕ) (hroot : s.tree.colour = 2*b) :
    s.normProduct (Engine.theta A) (Engine.loop A) *
      (Engine.loop A (2*b) / Engine.theta A a a (2*b)) =
    T.pairH D s.tree.colour s.tree.width (s.tree.eval T hδ) (s.tree.eval T hδ) /
      Engine.theta A a a (2*b) := by
  rw [s.tree.eval_closed_norm T D hδ ha hΔ,
    norm_eq_engine_product s.tree T A hA h4 hδA hδ ha hΔ,
    s.product_tree, Δ_eq_loop' A hA h4 hδA, hroot]
  exact (mul_div_assoc _ _ _).symm

end JonesRec.SkeinUV.ProductionTree
#print axioms JonesRec.SkeinUV.ProductionTree.product_chain
#print axioms JonesRec.SkeinUV.ProductionTree.norm_eq_engine_product
#print axioms JonesRec.SkeinUV.ProductionTree.fused_norm_eq_native
#print axioms JonesRec.SkeinUV.ProductionTree.normalized_closed_norm

#print axioms JonesRec.SkeinUV.ProductionTree.decode_tree_binding
#print axioms JonesRec.SkeinUV.ProductionTree.runtime_normalized_norm
