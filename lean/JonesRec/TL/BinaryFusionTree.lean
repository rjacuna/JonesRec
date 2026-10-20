import JonesRec.TL.FusionDerivation

/-! Explicit finite binary fusion trees, their TL morphisms and recursive norms.
Leaves carry their Jones–Wenzl projector; each internal vertex is the actual
labelled trivalent TL morphism. No norm formula for a whole tree is assumed.
-/
namespace JonesRec.TLC

inductive BinaryFusionTree where
  | leaf (colour : ℕ)
  | join (colour : ℕ) (left right : BinaryFusionTree)
  deriving DecidableEq

namespace TLCat
universe u
variable {K : Type*} [Field K] (T : TLCat.{u} K)

noncomputable def joinTrees (hδ : T.δ ≠ 0) {a b p q : ℕ}
    (left : T.Hom a p) (right : (T.shiftL a hδ).Hom b q) (z : ℕ) : T.Hom z (p+q) :=
  T.comp (T.wrn q left) (T.comp right (T.Vg a b z))

theorem joinTrees_gram (D : Dagger T) (hδ : T.δ ≠ 0) {a b p q : ℕ}
    (left : T.Hom a p) (right : (T.shiftL a hδ).Hom b q) (z : ℕ) (nl nr : K)
    (hleft : T.comp (D.dag left) left = nl • T.f a a)
    (hright : T.comp (D.dag right) right = nr • T.fsh (a+b) a b)
    (hgen : right ∈ (T.shiftL a hδ).Gen b q)
    (hΔ : ∀ k ≤ a+b, JW.Δ T.δ k ≠ 0) :
    T.comp (D.dag (T.joinTrees hδ left right z)) (T.joinTrees hδ left right z) =
      (nl*nr*(T.θg a b z/JW.Δ T.δ z)) • T.f z z := by
  have hm : T.comp (D.dag (T.wrn q left)) (T.wrn q left) = nl • T.f (a+q) a := by
    rw [D.dag_wrn, ← T.wrn_comp, hleft, T.wrn_smul, T.wrn_f _ _ _ le_rfl]
  have hr : T.comp (D.dag right) (T.comp (T.f (a+q) a) right) =
      nr • T.comp (T.fsh (a+b) a b) (T.f (a+b) a) := by
    rw [T.f_gen_shiftL a hδ hgen, ← T.comp_assoc, hright, T.comp_smul_left]
  have hp : T.comp (T.comp (T.fsh (a+b) a b) (T.f (a+b) a)) (T.Vg a b z) = T.Vg a b z := by
    rw [T.comp_assoc, T.f_Vg a b z hΔ, T.fsh_Vg a b z hΔ]
  calc
    _ = T.comp (T.Vsg a b z)
        (T.comp (D.dag right) (T.comp (T.comp (D.dag (T.wrn q left)) (T.wrn q left))
          (T.comp right (T.Vg a b z)))) := by
      rw [joinTrees, D.dag_comp, D.dag_comp, D.dag_VgM]
      simp only [T.comp_assoc]
    _ = nl • T.comp (T.Vsg a b z)
        (T.comp (T.comp (D.dag right) (T.comp (T.f (a+q) a) right)) (T.Vg a b z)) := by
      rw [hm]
      simp only [T.comp_smul_left, T.comp_smul_right, T.comp_assoc]
    _ = (nl*nr) • T.comp (T.Vsg a b z) (T.Vg a b z) := by
      rw [hr, T.comp_smul_left, hp, T.comp_smul_right, smul_smul]
    _ = _ := by rw [T.bubbleM hδ hΔ, smul_smul]

end TLCat

namespace BinaryFusionTree

def colour : BinaryFusionTree → ℕ
  | .leaf n => n
  | .join n _ _ => n

def width : BinaryFusionTree → ℕ
  | .leaf n => n
  | .join _ l r => l.width+r.width

def Admissible : BinaryFusionTree → Prop
  | .leaf _ => True
  | .join n l r => l.Admissible ∧ r.Admissible ∧
      (l.colour+r.colour+n)%2=0 ∧ l.colour ≤ r.colour+n ∧
      r.colour ≤ l.colour+n ∧ n ≤ l.colour+r.colour

theorem colour_le_width (t : BinaryFusionTree) (h : t.Admissible) : t.colour ≤ t.width := by
  induction t with
  | leaf n => exact le_rfl
  | join n l r il ir =>
    have hl := il h.1
    have hr := ir h.2.1
    exact le_trans h.2.2.2.2.2 (Nat.add_le_add hl hr)

universe u
variable {K : Type*} [Field K]

noncomputable def eval (t : BinaryFusionTree) (T : TLCat.{u} K) (hδ : T.δ ≠ 0) :
    T.Hom t.colour t.width :=
  match t with
  | .leaf n => T.f n n
  | .join n l r => T.comp (T.wrn r.width (eval l T hδ))
      (T.comp (eval r (T.shiftL l.colour hδ) hδ) (T.Vg l.colour r.colour n))

noncomputable def norm (t : BinaryFusionTree) (T : TLCat.{u} K) (hδ : T.δ ≠ 0) : K :=
  match t with
  | .leaf _ => 1
  | .join n l r => norm l T hδ * norm r (T.shiftL l.colour hδ) hδ *
      (T.θg l.colour r.colour n / JonesRec.JW.Δ T.δ n)

theorem eval_gen (t : BinaryFusionTree) (T : TLCat.{u} K) (hδ : T.δ ≠ 0) :
    eval t T hδ ∈ T.Gen t.colour t.width := by
  induction t generalizing T with
  | leaf n => exact T.A_le_gen _ (T.f_mem_A _ _ le_rfl)
  | join n l r il ir =>
    exact T.gen_comp (T.wrn_mem_gen (il T hδ) r.width)
      (T.gen_comp (T.gen_shiftL l.colour hδ (ir (T.shiftL l.colour hδ) hδ))
        (T.VgM_mem_gen _ _ _ _))

/-- The full-tree Gram operator is the product of its recursively computed
vertex factors times the root projector, for every finite binary shape. -/
theorem eval_gram (t : BinaryFusionTree) (T : TLCat.{u} K) (D : T.Dagger)
    (hδ : T.δ ≠ 0) (hadm : t.Admissible)
    (hΔ : ∀ k ≤ t.width, JW.Δ T.δ k ≠ 0) :
    T.comp (D.dag (eval t T hδ)) (eval t T hδ) = norm t T hδ • T.f t.colour t.colour := by
  induction t generalizing T with
  | leaf n =>
    have hf : T.comp (D.dag (T.f n n)) (T.f n n) = T.f n n := by
      rw [D.dag_f]
      exact JW.idem (T.tl n) n le_rfl (fun k hk => hΔ k (Nat.le_of_lt hk))
    exact hf.trans (one_smul K (T.f n n)).symm
  | join z l r il ir =>
    have hl := colour_le_width l hadm.1
    have hr := colour_le_width r hadm.2.1
    have hleft := il T D hδ hadm.1 (fun k hk => hΔ k (by change k ≤ l.width+r.width; omega))
    have hright := ir (T.shiftL l.colour hδ) (D.shiftL l.colour hδ) hδ hadm.2.1
      (fun k hk => hΔ k (by change k ≤ l.width+r.width; omega))
    change T.comp (D.dag (eval r (T.shiftL l.colour hδ) hδ))
      (eval r (T.shiftL l.colour hδ) hδ) =
      norm r (T.shiftL l.colour hδ) hδ • (T.shiftL l.colour hδ).f r.colour r.colour at hright
    rw [T.shiftL_f l.colour hδ r.colour r.colour le_rfl] at hright
    exact T.joinTrees_gram D hδ (eval l T hδ) (eval r (T.shiftL l.colour hδ) hδ) z
      (norm l T hδ) (norm r (T.shiftL l.colour hδ) hδ) hleft hright
      (eval_gen r (T.shiftL l.colour hδ) hδ)
      (fun k hk => hΔ k (by change k ≤ l.width+r.width; omega))

/-- Closing the full tree against its mirror multiplies the recursive norm
by the root loop value. -/
theorem eval_closed_norm (t : BinaryFusionTree) (T : TLCat.{u} K) (D : T.Dagger)
    (hδ : T.δ ≠ 0) (hadm : t.Admissible)
    (hΔ : ∀ k ≤ t.width, JW.Δ T.δ k ≠ 0) :
    T.pairH D t.colour t.width (eval t T hδ) (eval t T hδ) =
      norm t T hδ * JW.Δ T.δ t.colour := by
  change T.tr t.colour (T.comp (D.dag (eval t T hδ)) (eval t T hδ)) = _
  rw [eval_gram t T D hδ hadm hΔ, map_smul, smul_eq_mul,
    T.tr_f t.colour t.colour hδ le_rfl
      (fun k hk => hΔ k (le_trans (Nat.le_of_lt hk) (colour_le_width t hadm))),
    Nat.sub_self, pow_zero, one_mul]

end BinaryFusionTree
end JonesRec.TLC

#print axioms JonesRec.TLC.TLCat.joinTrees_gram
#print axioms JonesRec.TLC.BinaryFusionTree.eval_gram
#print axioms JonesRec.TLC.BinaryFusionTree.eval_closed_norm
