import JonesRec.SkeinUV.SerialComposition

/-! The serial fusion path invariant, including the empty tensor unit. -/
namespace JonesRec.SkeinUV.Serial
open JonesRec.TLC FusionSequence

inductive Chain : ℕ → List ℕ → List ℕ → ℕ → Prop where
  | nil (x : ℕ) : Chain x [] [] x
  | cons {x c i z : ℕ} {cs ns : List ℕ} (adm : TLCat.Adm x c i)
      (tail : Chain i cs ns z) : Chain x (c::cs) (i::ns) z

namespace Chain

theorem length {x z : ℕ} {cs ns : List ℕ} (h : Chain x cs ns z) : cs.length=ns.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simpa using ih

theorem append {x y z : ℕ} {cs ds ns ms : List ℕ}
    (h : Chain x cs ns y) (g : Chain y ds ms z) : Chain x (cs++ds) (ns++ms) z := by
  induction h with
  | nil => exact g
  | cons ha _ ih => exact .cons ha (ih g)

theorem split {x z : ℕ} {cs ds ns : List ℕ} (h : Chain x (cs++ds) ns z) :
    ∃ y pre post, ns=pre++post ∧ Chain x cs pre y ∧ Chain y ds post z := by
  induction cs generalizing x ns with
  | nil => exact ⟨x,[],ns,rfl,.nil x,h⟩
  | cons c cs ih =>
    cases h with
    | cons ha ht =>
      obtain ⟨y,pre,post,he,hp,hq⟩ := ih ht
      exact ⟨y,_::pre,post,by simp [he],.cons ha hp,hq⟩

theorem finish {x z : ℕ} {es : List (ℕ × ℕ)}
    (h : Chain x (es.map Prod.fst) (es.map Prod.snd) z) :
    FusionSequence.Spine.finish x es=z := by
  induction es generalizing x with
  | nil => cases h; rfl
  | cons e es ih => cases h with | cons _ ht => exact ih ht

theorem tree_admissible {x z : ℕ} {cs ns : List ℕ} (h : Chain x cs ns z)
    (t : BinaryFusionTree) (ht : t.colour=x) (ha : t.Admissible) :
    (ProductionTree.chain t (cs.zip ns)).Admissible ∧
      (ProductionTree.chain t (cs.zip ns)).colour=z := by
  induction h generalizing t with
  | nil => exact ⟨ha,ht⟩
  | @cons x c i z cs ns hadm tail ih =>
    apply ih (.join i t (.leaf c)) rfl
    refine ⟨ha,trivial,?_⟩
    change TLCat.Adm t.colour c i
    rw [ht]
    exact hadm

theorem of_tree {t : BinaryFusionTree} {es : List (ℕ × ℕ)}
    (h : (ProductionTree.chain t es).Admissible) :
    Chain t.colour (es.map Prod.fst) (es.map Prod.snd) (FusionSequence.Spine.finish t.colour es) := by
  induction es generalizing t with
  | nil => exact .nil _
  | cons e es ih =>
    have hh := chain_admissible_start (.join e.2 t (.leaf e.1)) es h
    exact .cons hh.2.2 (ih h)

end Chain

inductive Valid : ℕ → List ℕ → List ℕ → Prop where
  | empty : Valid 0 [] []
  | cons {a z : ℕ} {cs ns : List ℕ} (path : Chain a cs ns z) : Valid z (a::cs) ns

theorem Valid.of_supported {z : ℕ} {cs ns : List ℕ} (h : Morse.Supported z cs ns) : Valid z cs ns := by
  cases cs with
  | nil => simp [Morse.Supported] at h
  | cons a cs =>
    have hl : cs.length=ns.length := by have hh:=h.1; simp only [List.length_cons] at hh; omega
    have hp := Chain.of_tree h.2.2.2
    change Chain a ((cs.zip ns).map Prod.fst) ((cs.zip ns).map Prod.snd) _ at hp
    rw [(zip_recover cs ns hl).1,(zip_recover cs ns hl).2] at hp
    have hc : FusionSequence.Spine.finish a (cs.zip ns)=z := by
      have hc := h.2.2.1
      change (ProductionTree.chain (.leaf a) (cs.zip ns)).colour=z at hc
      rw [chain_color] at hc
      exact hc
    change Chain a cs ns (FusionSequence.Spine.finish a (cs.zip ns)) at hp
    rw [hc] at hp
    exact .cons hp

theorem Valid.supported {z a : ℕ} {cs ns : List ℕ} (h : Valid z (a::cs) ns) : Morse.Supported z (a::cs) ns := by
  cases h with
  | cons path =>
    have ht := path.tree_admissible (.leaf a) rfl trivial
    refine ⟨by simp [path.length],?_,ht.2,ht.1⟩
    change ProductionTree.leaves (ProductionTree.chain (.leaf a) (cs.zip ns))=a::cs
    rw [ProductionTree.leaves_chain]
    simp [ProductionTree.leaves,(zip_recover cs ns path.length).1]

end JonesRec.SkeinUV.Serial
