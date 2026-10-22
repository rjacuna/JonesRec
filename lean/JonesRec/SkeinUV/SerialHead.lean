import JonesRec.SkeinUV.SerialAction

/-! First-position vertices and their untouched native suffixes. -/
namespace JonesRec.SkeinUV.Serial
open JonesRec.TLC FusionSequence
noncomputable section
universe u
variable {K : Type*} [Field K]

theorem pair_eval (T : TLCat.{u} K) (hδ : T.δ ≠ 0) (hΔ : ∀ k, JW.Δ T.δ k ≠ 0) (a b z : ℕ) :
    (BinaryFusionTree.join z (.leaf a) (.leaf b)).eval T hδ=T.Vg a b z := by
  rw [FusionSequence.eval_append_leaf T hδ (.leaf a) b z hΔ]
  change T.comp (T.wrn b (T.f a a)) (T.Vg a b z)=_
  rw [T.wrn_f _ _ _ le_rfl,T.f_Vg a b z (fun k _ => hΔ k)]

structure PairLayout where
  a : ℕ
  b : ℕ
  z : ℕ
  tailEdges : List (ℕ × ℕ)

namespace PairLayout

def colors (s : PairLayout) := s.a::s.b::s.tailEdges.map Prod.fst
def state (s : PairLayout) := s.z::s.tailEdges.map Prod.snd
def root (s : PairLayout) := FusionSequence.Spine.finish s.z s.tailEdges
def swap (s : PairLayout) : PairLayout := {s with a:=s.b,b:=s.a}
def native (T : TLCat.{u} K) (s : PairLayout) :=
  (Spine.ofEdges s.z (s.a+s.b) s.tailEdges).context T (T.Vg s.a s.b s.z)

theorem width (s : PairLayout) :
    FusionSequence.Spine.widthAfter (s.a+s.b) (s.tailEdges.map Prod.fst)=s.colors.sum := by
  simp [widthAfter_eq,colors,Nat.add_assoc]

theorem tree_eq (s : PairLayout) : Morse.serialTree s.colors s.state =
    ProductionTree.chain (.join s.z (.leaf s.a) (.leaf s.b)) s.tailEdges := by
  simp only [colors,state,Morse.serialTree,List.zip_cons_cons,zip_projections,ProductionTree.chain,
    List.foldl_cons]

theorem basis_native (T : TLCat.{u} K) (hδ : T.δ ≠ 0) (hΔ : ∀ k, JW.Δ T.δ k ≠ 0) (s : PairLayout) :
    Morse.basis T hδ s.root s.colors s.state=T.comp (T.eqH s.width) (s.native T) := by
  apply eq_of_heq
  have h := basis_heq T hδ s.root s.colors s.state
    (by rw [s.tree_eq,chain_color]; rfl)
    (by rw [s.tree_eq,chain_width]; exact s.width)
  rw [s.tree_eq] at h
  have hc := chain_eval T hδ hΔ (.join s.z (.leaf s.a) (.leaf s.b)) s.tailEdges
  rw [pair_eval T hδ hΔ] at hc
  exact h.trans (hc.trans (Spine.postcast_heq T s.width _).symm)

theorem swap_width (s : PairLayout) :
    FusionSequence.Spine.widthAfter (s.a+s.b) (s.tailEdges.map Prod.fst)=s.swap.colors.sum := by
  simp [widthAfter_eq,swap,colors]
  omega

theorem crossing_native (T : TLCat.{u} K) (hδ : T.δ ≠ 0)
    (A : K) (hA : A ≠ 0) (hδA : T.HδB A) (hΔ : ∀ k, JW.Δ T.δ k ≠ 0)
    (s : PairLayout) (sign : Bool) :
    T.comp (T.Xab (if sign then A else A⁻¹)
      (FusionSequence.Spine.widthAfter (s.a+s.b) (s.tailEdges.map Prod.fst)) 0 s.a s.b) (s.native T) =
      Engine.twist A s.a s.b s.z sign •
        T.comp (T.eqH (congrArg (fun n => FusionSequence.Spine.widthAfter n (s.tailEdges.map Prod.fst))
          (by omega : s.b+s.a=s.a+s.b))) (s.swap.native T) := by
  have h := Spine.context_naturality T (T.Xab (if sign then A else A⁻¹) (s.a+s.b) 0 s.a s.b)
    (T.Vg s.a s.b s.z) s.tailEdges
  rw [Spine.lift_crossing T _ 0 s.a s.b (by omega),T.first_crossing hδ A hA hδA _ _ _ sign hΔ,
    map_smul,Spine.context_cast] at h
  exact h

def action (s : PairLayout) (sign : Bool) : Morse.Action := .crossing [] s.a s.b (s.tailEdges.map Prod.fst) sign

theorem crossing_sound (T : TLCat.{u} K) (hδ : T.δ ≠ 0)
    (A : K) (hA : A ≠ 0) (hδA : T.HδB A) (hΔ : ∀ k, JW.Δ T.δ k ≠ 0)
    (s : PairLayout) (sign : Bool) :
    Frontier.denote (Morse.basis T hδ s.root (s.action sign).output)
      (kernel A (s.action sign).input (s.action sign).event s.state) =
      T.comp ((s.action sign).code.eval T A) (Morse.basis T hδ s.root (s.action sign).input s.state) := by
  have hc : s.colors.sum=s.swap.colors.sum := s.width.symm.trans s.swap_width
  have hnative := s.crossing_native T hδ A hA hδA hΔ sign
  have hb := s.swap.basis_native T hδ hΔ
  have hcast : T.comp (T.eqH hc)
      (T.comp (T.Xab (if sign then A else A⁻¹) s.colors.sum 0 s.a s.b)
        (Morse.basis T hδ s.root s.colors s.state)) =
      Engine.twist A s.a s.b s.z sign • Morse.basis T hδ s.root s.swap.colors s.state := by
    dsimp only [root]
    erw [s.basis_native T hδ hΔ,← T.comp_assoc (T.Xab _ _ _ _ _) (T.eqH _),T.Xab_eqH,T.comp_assoc,hnative,
      T.comp_smul_right]
    erw [hb,T.comp_smul_right]
    dsimp only [swap] at *
    simp only [← T.comp_assoc,T.eqH_comp_eqH]
    rfl
  have hr : rows A (s.action sign).input s.state (s.action sign).event =
      [(s.state,Engine.twist A s.a s.b s.z sign)] := by
    simp [rows,action,Morse.Action.input,Morse.Action.event,state]
  rw [kernel,hr,FuseLocal.denote_collect]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  convert hcast.symm using 1 <;>
    simp [action,Morse.Action.input,Morse.Action.output,Morse.Action.event,Morse.Action.code,
      Morse.Code.eval,colors,state,swap,T.comp_assoc] <;> rfl

end PairLayout
end
end JonesRec.SkeinUV.Serial
#print axioms JonesRec.SkeinUV.Serial.PairLayout.crossing_sound
