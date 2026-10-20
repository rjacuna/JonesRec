import JonesRec.TL.BinaryFusionTree

/-! Orthogonality for all labellings of a fixed finite binary fusion-tree shape.
Different internal labellings are proved orthogonal; the Gram formula is not
an input assumption. -/
namespace JonesRec.TLC
namespace TLCat
universe u
variable {K : Type*} [Field K] (T : TLCat.{u} K)

theorem join_cross_left_zero (D : Dagger T) (hδ : T.δ ≠ 0)
    {a a' b b' p q : ℕ} (l : T.Hom a p) (l' : T.Hom a' p)
    (r : (T.shiftL a hδ).Hom b q) (r' : (T.shiftL a' hδ).Hom b' q) (z z' : ℕ)
    (hz : T.comp (D.dag l') l = 0) :
    T.comp (D.dag (T.joinTrees hδ l' r' z')) (T.joinTrees hδ l r z) = 0 := by
  rw [joinTrees, joinTrees, D.dag_comp, D.dag_comp, D.dag_VgM]
  simp only [T.comp_assoc]
  rw [← T.comp_assoc (D.dag (T.wrn q l')), D.dag_wrn, ← T.wrn_comp, hz,
    T.wrn_zero, T.zero_comp, T.comp_zero, T.comp_zero]

theorem join_cross_right_zero (D : Dagger T) (hδ : T.δ ≠ 0)
    {a b b' p q : ℕ} (l : T.Hom a p)
    (r : (T.shiftL a hδ).Hom b q) (r' : (T.shiftL a hδ).Hom b' q) (z z' : ℕ)
    (nl : K) (hl : T.comp (D.dag l) l = nl • T.f a a)
    (hr : T.comp (D.dag r') r = 0) (hg : r ∈ (T.shiftL a hδ).Gen b q) :
    T.comp (D.dag (T.joinTrees hδ l r' z')) (T.joinTrees hδ l r z) = 0 := by
  have hm : T.comp (D.dag (T.wrn q l)) (T.wrn q l) = nl • T.f (a+q) a := by
    rw [D.dag_wrn, ← T.wrn_comp, hl, T.wrn_smul, T.wrn_f _ _ _ le_rfl]
  have hmid : T.comp (D.dag r') (T.comp (T.f (a+q) a) r) = 0 := by
    rw [T.f_gen_shiftL a hδ hg, ← T.comp_assoc, hr, T.zero_comp]
  calc
    _ = T.comp (T.Vsg a b' z')
        (T.comp (D.dag r') (T.comp (T.comp (D.dag (T.wrn q l)) (T.wrn q l))
          (T.comp r (T.Vg a b z)))) := by
      rw [joinTrees, joinTrees, D.dag_comp, D.dag_comp, D.dag_VgM]
      simp only [T.comp_assoc]
    _ = nl • T.comp (T.Vsg a b' z') (T.comp (T.comp (D.dag r') (T.comp (T.f (a+q) a) r)) (T.Vg a b z)) := by
      rw [hm]
      simp only [T.comp_smul_left, T.comp_smul_right, T.comp_assoc]
    _ = 0 := by rw [hmid, T.zero_comp, T.comp_zero, smul_zero]

theorem join_cross_root_zero (D : Dagger T) (hδ : T.δ ≠ 0)
    {a b p q : ℕ} (l : T.Hom a p) (r : (T.shiftL a hδ).Hom b q) (z z' : ℕ)
    (nl nr : K) (hl : T.comp (D.dag l) l = nl • T.f a a)
    (hr : T.comp (D.dag r) r = nr • T.fsh (a+b) a b)
    (hg : r ∈ (T.shiftL a hδ).Gen b q)
    (hΔ : ∀ k ≤ a+b, JW.Δ T.δ k ≠ 0) (hz : z ≤ a+b) (hz' : z' ≤ a+b) (hne : z ≠ z') :
    T.comp (D.dag (T.joinTrees hδ l r z')) (T.joinTrees hδ l r z) = 0 := by
  have hm : T.comp (D.dag (T.wrn q l)) (T.wrn q l) = nl • T.f (a+q) a := by
    rw [D.dag_wrn, ← T.wrn_comp, hl, T.wrn_smul, T.wrn_f _ _ _ le_rfl]
  have hmid : T.comp (D.dag r) (T.comp (T.f (a+q) a) r) =
      nr • T.comp (T.fsh (a+b) a b) (T.f (a+b) a) := by
    rw [T.f_gen_shiftL a hδ hg, ← T.comp_assoc, hr, T.comp_smul_left]
  have hp : T.comp (T.comp (T.fsh (a+b) a b) (T.f (a+b) a)) (T.Vg a b z) = T.Vg a b z := by
    rw [T.comp_assoc, T.f_Vg a b z hΔ, T.fsh_Vg a b z hΔ]
  calc
    _ = T.comp (T.Vsg a b z')
        (T.comp (D.dag r) (T.comp (T.comp (D.dag (T.wrn q l)) (T.wrn q l))
          (T.comp r (T.Vg a b z)))) := by
      rw [joinTrees, joinTrees, D.dag_comp, D.dag_comp, D.dag_VgM]
      simp only [T.comp_assoc]
    _ = nl • T.comp (T.Vsg a b z')
        (T.comp (T.comp (D.dag r) (T.comp (T.f (a+q) a) r)) (T.Vg a b z)) := by
      rw [hm]
      simp only [T.comp_smul_left, T.comp_smul_right, T.comp_assoc]
    _ = (nl*nr) • T.comp (T.Vsg a b z') (T.Vg a b z) := by
      rw [hmid, T.comp_smul_left, hp, T.comp_smul_right, smul_smul]
    _ = 0 := by rw [T.Vsg_Vg_ne hδ hz hz' hΔ hne, smul_zero]

end TLCat

inductive FusionShape where
  | leaf (colour : ℕ)
  | node (left right : FusionShape)

namespace FusionShape

def width : FusionShape → ℕ
  | .leaf n => n
  | .node l r => l.width+r.width

def Labels : FusionShape → Type
  | .leaf _ => Unit
  | .node l r => ℕ × Labels l × Labels r

def colour : (s : FusionShape) → s.Labels → ℕ
  | .leaf n, _ => n
  | .node _ _, v => v.1

def Admissible : (s : FusionShape) → s.Labels → Prop
  | .leaf _, _ => True
  | .node l r, (z,ls,rs) => l.Admissible ls ∧ r.Admissible rs ∧
      (l.colour ls+r.colour rs+z)%2=0 ∧ l.colour ls ≤ r.colour rs+z ∧
      r.colour rs ≤ l.colour ls+z ∧ z ≤ l.colour ls+r.colour rs

private def admissibleDec : (s : FusionShape) → (v : s.Labels) → Decidable (s.Admissible v)
  | .leaf _, _ => isTrue trivial
  | .node l r, (z,ls,rs) =>
    letI : Decidable (l.Admissible ls) := admissibleDec l ls
    letI : Decidable (r.Admissible rs) := admissibleDec r rs
    inferInstanceAs (Decidable (l.Admissible ls ∧ r.Admissible rs ∧
      (l.colour ls+r.colour rs+z)%2=0 ∧ l.colour ls ≤ r.colour rs+z ∧
      r.colour rs ≤ l.colour ls+z ∧ z ≤ l.colour ls+r.colour rs))

instance admissibleDecidable (s : FusionShape) (v : s.Labels) : Decidable (s.Admissible v) :=
  admissibleDec s v

theorem colour_le_width (s : FusionShape) (v : s.Labels) (h : s.Admissible v) : s.colour v ≤ s.width := by
  induction s with
  | leaf => exact le_rfl
  | node l r il ir =>
    rcases v with ⟨z,ls,rs⟩
    have hl := il ls h.1
    have hr := ir rs h.2.1
    exact le_trans h.2.2.2.2.2 (Nat.add_le_add hl hr)

universe u
variable {K : Type*} [Field K]

noncomputable def eval (s : FusionShape) (v : s.Labels) (T : TLCat.{u} K) (hδ : T.δ ≠ 0) :
    T.Hom (s.colour v) s.width :=
  match s, v with
  | .leaf n, _ => T.f n n
  | .node l r, (z,ls,rs) => T.joinTrees hδ (eval l ls T hδ)
      (eval r rs (T.shiftL (l.colour ls) hδ) hδ) z

noncomputable def norm (s : FusionShape) (v : s.Labels) (T : TLCat.{u} K) (hδ : T.δ ≠ 0) : K :=
  match s, v with
  | .leaf _, _ => 1
  | .node l r, (z,ls,rs) => norm l ls T hδ * norm r rs (T.shiftL (l.colour ls) hδ) hδ *
      (T.θg (l.colour ls) (r.colour rs) z/JW.Δ T.δ z)

theorem eval_gen (s : FusionShape) (v : s.Labels) (T : TLCat.{u} K) (hδ : T.δ ≠ 0) :
    eval s v T hδ ∈ T.Gen (s.colour v) s.width := by
  induction s generalizing T with
  | leaf n => exact T.A_le_gen _ (T.f_mem_A _ _ le_rfl)
  | node l r il ir =>
    rcases v with ⟨z,ls,rs⟩
    exact T.gen_comp (T.wrn_mem_gen (il ls T hδ) r.width)
      (T.gen_comp (T.gen_shiftL _ hδ (ir rs (T.shiftL (l.colour ls) hδ) hδ))
        (T.VgM_mem_gen _ _ _ _))

theorem eval_gram (s : FusionShape) (v : s.Labels) (T : TLCat.{u} K) (D : T.Dagger)
    (hδ : T.δ ≠ 0) (ha : s.Admissible v) (hΔ : ∀ k ≤ s.width, JW.Δ T.δ k ≠ 0) :
    T.comp (D.dag (eval s v T hδ)) (eval s v T hδ) = norm s v T hδ • T.f (s.colour v) (s.colour v) := by
  induction s generalizing T with
  | leaf n =>
    have hf : T.comp (D.dag (T.f n n)) (T.f n n) = T.f n n := by
      rw [D.dag_f]
      exact JW.idem (T.tl n) n le_rfl (fun k hk => hΔ k (Nat.le_of_lt hk))
    exact hf.trans (one_smul K (T.f n n)).symm
  | node l r il ir =>
    rcases v with ⟨z,ls,rs⟩
    have hl := l.colour_le_width ls ha.1
    have hr := r.colour_le_width rs ha.2.1
    have gl := il ls T D hδ ha.1 (fun k hk => hΔ k (by change k ≤ l.width+r.width; omega))
    have gr := ir rs (T.shiftL (l.colour ls) hδ) (D.shiftL (l.colour ls) hδ) hδ ha.2.1
      (fun k hk => hΔ k (by change k ≤ l.width+r.width; omega))
    change T.comp (D.dag (eval r rs (T.shiftL (l.colour ls) hδ) hδ))
      (eval r rs (T.shiftL (l.colour ls) hδ) hδ) =
      norm r rs (T.shiftL (l.colour ls) hδ) hδ •
        (T.shiftL (l.colour ls) hδ).f (r.colour rs) (r.colour rs) at gr
    rw [T.shiftL_f _ hδ _ _ le_rfl] at gr
    exact T.joinTrees_gram D hδ (eval l ls T hδ) (eval r rs (T.shiftL (l.colour ls) hδ) hδ) z
      _ _ gl gr (r.eval_gen rs (T.shiftL (l.colour ls) hδ) hδ)
      (fun k hk => hΔ k (by change k ≤ l.width+r.width; omega))

/-- Distinct admissible internal labellings of the same binary shape are
orthogonal as operators, including when their root colours differ. -/
theorem eval_orthogonal (s : FusionShape) (v w : s.Labels)
    (T : TLCat.{u} K) (D : T.Dagger) (hδ : T.δ ≠ 0)
    (hv : s.Admissible v) (hw : s.Admissible w)
    (hΔ : ∀ k ≤ s.width, JW.Δ T.δ k ≠ 0) (hne : v ≠ w) :
    T.comp (D.dag (eval s w T hδ)) (eval s v T hδ) = 0 := by
  classical
  induction s generalizing T with
  | leaf n => cases v; cases w; exact (hne rfl).elim
  | node l r il ir =>
    rcases v with ⟨z,ls,rs⟩
    rcases w with ⟨z',ls',rs'⟩
    have hdl : ∀ k ≤ l.width, JW.Δ T.δ k ≠ 0 :=
      fun k hk => hΔ k (by change k ≤ l.width+r.width; omega)
    have hdr : ∀ k ≤ r.width, JW.Δ T.δ k ≠ 0 :=
      fun k hk => hΔ k (by change k ≤ l.width+r.width; omega)
    by_cases heql : ls=ls'
    · subst ls'
      have gl := eval_gram l ls T D hδ hv.1 hdl
      by_cases heqr : rs=rs'
      · subst rs'
        have gr := eval_gram r rs (T.shiftL (l.colour ls) hδ) (D.shiftL (l.colour ls) hδ)
          hδ hv.2.1 hdr
        change T.comp (D.dag (eval r rs (T.shiftL (l.colour ls) hδ) hδ))
          (eval r rs (T.shiftL (l.colour ls) hδ) hδ) =
          norm r rs (T.shiftL (l.colour ls) hδ) hδ •
            (T.shiftL (l.colour ls) hδ).f (r.colour rs) (r.colour rs) at gr
        rw [T.shiftL_f _ hδ _ _ le_rfl] at gr
        have hzz : z ≠ z' := by intro h; subst z'; exact hne rfl
        have hl := l.colour_le_width ls hv.1
        have hr := r.colour_le_width rs hv.2.1
        exact T.join_cross_root_zero D hδ (eval l ls T hδ)
          (eval r rs (T.shiftL (l.colour ls) hδ) hδ) z z'
          _ _ gl gr (r.eval_gen rs (T.shiftL (l.colour ls) hδ) hδ)
          (fun k hk => hΔ k (by change k ≤ l.width+r.width; omega))
          hv.2.2.2.2.2 hw.2.2.2.2.2 hzz
      · have gr := ir rs rs' (T.shiftL (l.colour ls) hδ)
          (D.shiftL (l.colour ls) hδ) hδ hv.2.1 hw.2.1 hdr heqr
        exact T.join_cross_right_zero D hδ (eval l ls T hδ)
          (eval r rs (T.shiftL (l.colour ls) hδ) hδ)
          (eval r rs' (T.shiftL (l.colour ls) hδ) hδ) z z'
          _ gl gr (r.eval_gen rs (T.shiftL (l.colour ls) hδ) hδ)
    · have gl := il ls ls' T D hδ hv.1 hw.1 hdl heql
      exact T.join_cross_left_zero D hδ (eval l ls T hδ) (eval l ls' T hδ)
        (eval r rs (T.shiftL (l.colour ls) hδ) hδ)
        (eval r rs' (T.shiftL (l.colour ls') hδ) hδ) z z' gl

private def labelsDecidableEq : (s : FusionShape) → DecidableEq s.Labels
  | .leaf _ => inferInstanceAs (DecidableEq Unit)
  | .node l r =>
    letI : DecidableEq l.Labels := labelsDecidableEq l
    letI : DecidableEq r.Labels := labelsDecidableEq r
    inferInstanceAs (DecidableEq (ℕ × l.Labels × r.Labels))

instance (s : FusionShape) : DecidableEq s.Labels := labelsDecidableEq s

def Rooted (s : FusionShape) (z : ℕ) := {v : s.Labels // s.colour v = z}
instance (s : FusionShape) (z : ℕ) : DecidableEq (Rooted s z) :=
  inferInstanceAs (DecidableEq {v : s.Labels // s.colour v = z})


noncomputable def evalRooted (s : FusionShape) (z : ℕ) (v : Rooted s z)
    (T : TLCat.{u} K) (hδ : T.δ ≠ 0) : T.Hom z s.width :=
  T.comp (eval s v.val T hδ) (T.eqH v.property.symm)

theorem rooted_gram_self (s : FusionShape) (z : ℕ) (v : Rooted s z)
    (T : TLCat.{u} K) (D : T.Dagger) (hδ : T.δ ≠ 0)
    (ha : s.Admissible v.val) (hΔ : ∀ k ≤ s.width, JW.Δ T.δ k ≠ 0) :
    T.comp (D.dag (evalRooted s z v T hδ)) (evalRooted s z v T hδ) =
      norm s v.val T hδ • T.f z z := by
  rcases v with ⟨v,hv⟩
  subst z
  simpa only [evalRooted, TLCat.eqH_self, T.comp_id] using eval_gram s v T D hδ ha hΔ

/-- Full Gram matrix of the rooted family, with both diagonal and off-diagonal
entries computed from local TL identities. -/
theorem rooted_pairing (s : FusionShape) (z : ℕ) (v w : Rooted s z)
    (T : TLCat.{u} K) (D : T.Dagger) (hδ : T.δ ≠ 0)
    (hv : s.Admissible v.val) (hw : s.Admissible w.val)
    (hΔ : ∀ k ≤ s.width, JW.Δ T.δ k ≠ 0) :
    T.pairH D z s.width (evalRooted s z v T hδ) (evalRooted s z w T hδ) =
      if v=w then norm s v.val T hδ * JW.Δ T.δ z else 0 := by
  classical
  by_cases heq : v=w
  · subst w
    rw [if_pos rfl]
    change T.tr z (T.comp (D.dag (evalRooted s z v T hδ)) (evalRooted s z v T hδ)) = _
    rw [rooted_gram_self s z v T D hδ hv hΔ, map_smul, smul_eq_mul,
      T.tr_f z z hδ le_rfl (fun k hk => hΔ k (by
        have h := s.colour_le_width v.val hv
        rw [v.property] at h
        omega)), Nat.sub_self, pow_zero, one_mul]
  · rw [if_neg heq]
    have hne : v.val ≠ w.val := fun h => heq (Subtype.ext h)
    have hz := eval_orthogonal s v.val w.val T D hδ hv hw hΔ hne
    change T.tr z (T.comp (D.dag (T.comp (eval s w.val T hδ) (T.eqH w.property.symm)))
      (T.comp (eval s v.val T hδ) (T.eqH v.property.symm))) = 0
    rw [D.dag_comp, D.dag_eqH]
    simp only [T.comp_assoc]
    rw [← T.comp_assoc (D.dag (eval s w.val T hδ)), hz,
      T.zero_comp, T.comp_zero, map_zero]

noncomputable def vertexFactors (s : FusionShape) (v : s.Labels)
    (T : TLCat.{u} K) (hδ : T.δ ≠ 0) : List K :=
  match s,v with
  | .leaf _,_ => []
  | .node l r,(z,ls,rs) => vertexFactors l ls T hδ ++
      vertexFactors r rs (T.shiftL (l.colour ls) hδ) hδ ++
      [T.θg (l.colour ls) (r.colour rs) z / JW.Δ T.δ z]

/-- The recursive norm is exactly the product of one theta/Delta factor at
each trivalent vertex; no factor is assigned to a leaf. -/
theorem norm_eq_vertex_product (s : FusionShape) (v : s.Labels)
    (T : TLCat.{u} K) (hδ : T.δ ≠ 0) :
    norm s v T hδ = (vertexFactors s v T hδ).prod := by
  induction s generalizing T with
  | leaf => rfl
  | node l r il ir =>
    rcases v with ⟨z,ls,rs⟩
    simp only [norm, vertexFactors, List.prod_append, List.prod_cons, List.prod_nil, mul_one]
    rw [il ls T hδ, ir rs (T.shiftL (l.colour ls) hδ) hδ]

end FusionShape

end JonesRec.TLC

#print axioms JonesRec.TLC.FusionShape.eval_gram
#print axioms JonesRec.TLC.FusionShape.eval_orthogonal

#print axioms JonesRec.TLC.FusionShape.rooted_pairing
#print axioms JonesRec.TLC.FusionShape.norm_eq_vertex_product
