import JonesRec.SkeinUV.EncirclingNaturality
import JonesRec.SkeinUV.TreeGluing
import JonesRec.SkeinUV.ProductionTree

namespace JonesRec.TLC.TLCat
universe u
variable {K : Type*} [Field K] [DecidableEq K] (T : TLCat.{u} K)

theorem meridian_on_projected (D : Dagger T) (A : K) (hA : A≠0)
    (h4 : A^(2:ℤ)-A^(-2:ℤ)≠0) (hδA : HδB T A) (hδ : T.δ≠0)
    (hΔ : ∀ k, JW.Δ T.δ k≠0) {n m : ℕ} (x : T.Hom n m)
    (hx : x∈T.Gen n m) (hf : T.comp x (T.f n n)=x) :
    T.comp (T.rightPartial m (T.meridianBraid A m)) x = (-Engine.casimir A n) • x := by
  have hn := T.meridian_natural D A hA hδA hx
  have hfn := T.meridian_natural D A hA hδA (T.A_le_gen _ (T.f_mem_A n n le_rfl))
  have he : T.encircle A n=T.comp (T.f n n) (T.rightPartial n (T.meridianBraid A n)) := by
    have hid : T.comp (T.f n n) (T.f n n)=T.f n n :=
      JW.idem (T.tl n) n le_rfl (fun k _ => hΔ k)
    unfold encircle
    rw [T.mul_def,T.mul_def,T.comp_assoc,hfn,← T.comp_assoc,hid]
  calc
    _ = T.comp x (T.rightPartial n (T.meridianBraid A n)) := hn
    _ = T.comp x (T.comp (T.f n n) (T.rightPartial n (T.meridianBraid A n))) := by rw [← T.comp_assoc,hf]
    _ = T.comp x (T.encircle A n) := by rw [he]
    _ = _ := by rw [T.encircle_eigen A hA h4 hδA hδ n hΔ,T.comp_smul_right,hf]

end JonesRec.TLC.TLCat

namespace JonesRec.TLC.FusionShape
universe u
variable {K : Type*} [Field K]

def selected : (s : FusionShape) → s.Labels → List Bool → Option ℕ
  | s, v, [] => some (s.colour v)
  | .leaf _, _, _::_ => none
  | .node l _, (_,ls,_), false::p => selected l ls p
  | .node _ r, (_,_,rs), true::p => selected r rs p

noncomputable def markedLoops (s : FusionShape) (v : s.Labels) (p : List Bool) (j : ℕ)
    (T : TLCat.{u} K) (hδ : T.δ≠0) (A : K) : T.Hom (s.colour v) s.width :=
  match s,v,p with
  | s,v,[] => JonesRec.SkeinUV.Gluing.powerApply
      (T.compL (T.rightPartial s.width (T.meridianBraid A s.width))) j (s.eval v T hδ)
  | .leaf n,_,_::_ => T.f n n
  | .node l r,(z,ls,rs),false::p => T.joinTrees hδ (markedLoops l ls p j T hδ A)
      (r.eval rs (T.shiftL (l.colour ls) hδ) hδ) z
  | .node l r,(z,ls,rs),true::p => T.joinTrees hδ (l.eval ls T hδ)
      (markedLoops r rs p j (T.shiftL (l.colour ls) hδ) hδ A) z

theorem eval_fixed (s : FusionShape) (v : s.Labels) (T : TLCat.{u} K)
    (hδ : T.δ≠0) (hΔ : ∀ k, JW.Δ T.δ k≠0) :
    T.comp (s.eval v T hδ) (T.f (s.colour v) (s.colour v))=s.eval v T hδ := by
  cases s with
  | leaf n => exact JW.idem (T.tl n) n le_rfl (fun k _ => hΔ k)
  | node l r =>
    rcases v with ⟨z,ls,rs⟩
    change T.comp (T.comp (T.wrn r.width (l.eval ls T hδ))
      (T.comp (r.eval rs (T.shiftL (l.colour ls) hδ) hδ) (T.Vg (l.colour ls) (r.colour rs) z)))
      (T.f z z) = _
    erw [T.comp_assoc,T.comp_assoc,T.VgM_f (fun k _ => hΔ k)]
    rfl

variable [DecidableEq K]
/-- A genuine loop inserted around any selected subtree, through its entire
cable width, acts by the eigenvalue of that subtree's recorded root color. -/
theorem markedLoops_eigen (s : FusionShape) (v : s.Labels) (p : List Bool) (c j : ℕ)
    (hs : selected s v p=some c) (T : TLCat.{u} K) (D : T.Dagger)
    (hδ : T.δ≠0) (A : K) (hA : A≠0) (h4 : A^(2:ℤ)-A^(-2:ℤ)≠0)
    (hδA : T.HδB A) (hΔ : ∀ k, JW.Δ T.δ k≠0) :
    markedLoops s v p j T hδ A=(-Engine.casimir A c)^j • s.eval v T hδ := by
  induction p generalizing s T c with
  | nil =>
    have hc : s.colour v=c := Option.some.inj (by simpa only [selected] using hs)
    have h := T.meridian_on_projected D A hA h4 hδA hδ hΔ
      (s.eval v T hδ) (s.eval_gen v T hδ) (s.eval_fixed v T hδ hΔ)
    have hp := JonesRec.SkeinUV.Gluing.power_basis (fun _ : Unit => s.eval v T hδ)
      (fun _ : Unit => ()) (fun _ : Unit => -Engine.casimir A (s.colour v))
      (T.compL (T.rightPartial s.width (T.meridianBraid A s.width))) (fun _ => h) j ()
    simpa only [markedLoops,hc] using hp
  | cons b p ih =>
    cases s with
    | leaf n => simp [selected] at hs
    | node l r =>
      rcases v with ⟨z,ls,rs⟩
      cases b with
      | false =>
        have h := ih l ls c hs T D hδ hδA hΔ
        simp only [markedLoops,h,eval,TLCat.joinTrees,T.wrn_smul,T.comp_smul_left]
        rfl
      | true =>
        have h := ih r rs c hs (T.shiftL (l.colour ls) hδ) (D.shiftL (l.colour ls) hδ)
          hδ hδA hΔ
        simp only [markedLoops,h,eval,TLCat.joinTrees]
        erw [T.comp_smul_left,T.comp_smul_right]
        rfl

end JonesRec.TLC.FusionShape
#print axioms JonesRec.TLC.FusionShape.markedLoops_eigen

namespace JonesRec.SkeinUV
open JonesRec.TLC
universe u
noncomputable section
variable {K I C : Type*} [Field K] [DecidableEq K]
variable [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]

def markedRooted (s : FusionShape) (z : ℕ) (v : s.Rooted z) (p : List Bool) (j : ℕ)
    (T : TLCat.{u} K) (hδ : T.δ≠0) (A : K) : T.Hom z s.width :=
  T.comp (s.markedLoops v.val p j T hδ A) (T.eqH v.property.symm)

/-- Runtime channel grouping equals closing actual multiple meridians around
the chosen block. Diagonal pairing and eigen-action are both derived from
native TL proofs; no loop-action or completed norm identity is an input. -/
theorem native_block_moment (s : FusionShape) (z : ℕ) (labels : I → s.Rooted z)
    (hinj : Function.Injective labels) (p : List Bool) (channel : I → C) (color : C → ℕ)
    (hselected : ∀ i, s.selected (labels i).val p=some (color (channel i)))
    (T : TLCat.{u} K) (D : T.Dagger) (hδ : T.δ≠0) (A : K) (hA : A≠0)
    (h4 : A^(2:ℤ)-A^(-2:ℤ)≠0) (hδA : T.HδB A)
    (ha : ∀ i, s.Admissible (labels i).val) (hΔ : ∀ k, JW.Δ T.δ k≠0)
    (left right : I → K) (j : ℕ) :
    Gluing.moment channel (closedTreeNorm s z labels T hδ) left right
      (fun c => -Engine.casimir A (color c)) j =
    T.pairH D z s.width (Gluing.combination (treeBasis s z labels T hδ) left)
      (Gluing.combination (fun i => markedRooted s z (labels i) p j T hδ A) right) := by
  have hm : ∀ i, markedRooted s z (labels i) p j T hδ A =
      (-Engine.casimir A (color (channel i)))^j • treeBasis s z labels T hδ i := by
    intro i
    unfold markedRooted treeBasis FusionShape.evalRooted
    rw [s.markedLoops_eigen (labels i).val p (color (channel i)) j (hselected i)
      T D hδ A hA h4 hδA hΔ,T.comp_smul_left]
  simp_rw [hm]
  have he : Gluing.combination
      (fun i => (-Engine.casimir A (color (channel i)))^j • treeBasis s z labels T hδ i) right =
      Gluing.combination (treeBasis s z labels T hδ)
        (fun i => right i * (-Engine.casimir A (color (channel i)))^j) := by
    simp only [Gluing.combination,smul_smul]
  rw [he,Gluing.diagonal_pairing _ _ _ _ _
    (tree_pairing_diagonal s z labels hinj T D hδ ha (fun k _ => hΔ k)),Gluing.moment_regroup]
  apply Finset.sum_congr rfl
  intro i hi
  ring

end
end JonesRec.SkeinUV
#print axioms JonesRec.SkeinUV.native_block_moment
