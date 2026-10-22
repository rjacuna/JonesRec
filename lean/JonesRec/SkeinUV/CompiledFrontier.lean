import JonesRec.SkeinUV.MorseCompiler
import JonesRec.SkeinUV.ProductionTree
import JonesRec.SkeinUV.Semantics

/-! Explicit check of the remaining sparse-coordinate/native-compiler boundary.
This is a finite acceptance theorem, not a universal proof that serial_step
produces accepted frontiers. No supplied semantic equality is trusted unless
the native equality check succeeds in the chosen exact TL model. -/
namespace JonesRec.SkeinUV.Morse
open JonesRec.TLC
noncomputable section
universe u
variable {K : Type*} [Field K]

/-- The original serial left-comb tree represented by a runtime state tuple. -/
def serialTree (colors state : List ℕ) : BinaryFusionTree :=
  match colors with
  | [] => .leaf 0
  | first::rest => ProductionTree.chain (.leaf first) (rest.zip state)

def Supported (root : ℕ) (colors state : List ℕ) : Prop :=
  state.length+1=colors.length ∧
  ProductionTree.leaves (serialTree colors state)=colors ∧
  (serialTree colors state).colour=root ∧ (serialTree colors state).Admissible

private def admissibleDecidable (t : BinaryFusionTree) : Decidable t.Admissible :=
  match t with
  | .leaf _ => isTrue trivial
  | .join _ l r => by
    letI := admissibleDecidable l
    letI := admissibleDecidable r
    unfold BinaryFusionTree.Admissible
    infer_instance

instance (root : ℕ) (colors state : List ℕ) : Decidable (Supported root colors state) := by
  letI := admissibleDecidable (serialTree colors state)
  unfold Supported
  infer_instance

def basis (T : TLCat.{u} K) (hδ : T.δ ≠ 0) (root : ℕ) (colors state : List ℕ) :
    T.Hom root colors.sum :=
  let tree := serialTree colors state
  if h : tree.colour=root ∧ tree.width=colors.sum then
    T.comp (T.eqH h.2) (T.comp (tree.eval T hδ) (T.eqH h.1.symm))
  else 0

def frontierValue (T : TLCat.{u} K) (hδ : T.δ ≠ 0) (root : ℕ) (colors : List ℕ)
    (f : List ℕ →₀ K) : T.Hom root colors.sum := Frontier.denote (basis T hδ root colors) f

/-- The producer's initial singleton really is its trivalent input vertex;
the two leaf projectors are absorbed by the native vertex laws. -/
theorem basis_initial (T : TLCat.{u} K) (hδ : T.δ ≠ 0) (a root : ℕ)
    (hΔ : ∀ k ≤ a+a, JW.Δ T.δ k ≠ 0) :
    basis T hδ root [a,a] [root] = T.Vg a a root := by
  simp only [basis,serialTree,ProductionTree.chain,List.zip_cons_cons,List.zip_nil_left,
    List.foldl_cons,List.foldl_nil,BinaryFusionTree.colour,BinaryFusionTree.width,
    List.sum_cons,List.sum_nil,Nat.add_zero, and_self, dif_pos]
  simp only [T.eqH_self,T.id_comp,T.comp_id,BinaryFusionTree.eval,
    BinaryFusionTree.colour,BinaryFusionTree.width]
  rw [T.shiftL_f a hδ a a le_rfl,T.wrn_f _ _ _ le_rfl,
    T.fsh_Vg a a root hΔ,T.f_Vg a a root hΔ]

theorem frontierValue_initial (T : TLCat.{u} K) (hδ : T.δ ≠ 0) (a root : ℕ)
    (hΔ : ∀ k ≤ a+a, JW.Δ T.δ k ≠ 0) :
    frontierValue T hδ root [a,a] (Finsupp.single [root] 1) = T.Vg a a root := by
  simp only [frontierValue,Frontier.denote,Finsupp.linearCombination_single,one_smul]
  exact basis_initial T hδ a root hΔ

structure FrontierWitness where
  left : List ℕ →₀ K
  right : List ℕ →₀ K

variable (T : TLCat.{u} K) (hδ : T.δ ≠ 0) (A : K)
variable {a : ℕ} {events : List Event} (p : Pieces [a,a] events) (root : ℕ)

def compiledLeft : T.Hom root p.boundary.sum :=
  T.comp (p.prefixMap T A) (T.Vg a a root)

def compiledRight : T.Hom root p.boundary.sum :=
  T.comp (native T A p.right) (T.Vg a a root)

def FrontierWitness.Valid (w : FrontierWitness (K := K)) : Prop :=
  (∀ s ∈ w.left.support, Supported root p.boundary s) ∧
  (∀ s ∈ w.right.support, Supported root p.boundary s) ∧
  frontierValue T hδ root p.boundary w.left = compiledLeft T A p root ∧
  frontierValue T hδ root p.boundary w.right = compiledRight T A p root

instance (w : FrontierWitness (K := K))
    [DecidableEq (T.Hom root p.boundary.sum)] : Decidable (w.Valid T hδ A p root) := by
  unfold FrontierWitness.Valid
  infer_instance

/-- In an exact decidable model this checks actual native morphism equalities,
not hashes or a pre-asserted correctness flag from the Python producer. -/
def FrontierWitness.check (w : FrontierWitness (K := K))
    [DecidableEq (T.Hom root p.boundary.sum)] : Bool := decide (w.Valid T hδ A p root)

theorem FrontierWitness.check_sound (w : FrontierWitness (K := K))
    [DecidableEq (T.Hom root p.boundary.sum)] (h : w.check T hδ A p root = true) :
    w.Valid T hδ A p root := of_decide_eq_true h

/-- Accepted frontiers close to the tangle directly compiled from the input
Morse word. Initial trivalent endpoints remain explicit in the equation. -/
theorem FrontierWitness.closed_sound (D : T.Dagger) (w : FrontierWitness (K := K))
    [DecidableEq (T.Hom root p.boundary.sum)] (h : w.check T hδ A p root = true) :
    T.comp (D.dag (frontierValue T hδ root p.boundary w.right))
      (frontierValue T hδ root p.boundary w.left) =
    T.comp (D.dag (T.Vg a a root))
      (T.comp (p.closed T D A) (T.Vg a a root)) := by
  have hw := w.check_sound T hδ A p root h
  rw [hw.2.2.1,hw.2.2.2]
  simp only [compiledLeft,compiledRight,D.dag_comp,Pieces.closed,Pieces.prefixMap,
    Pieces.exterior,T.comp_assoc]
  exact congrArg (fun x => T.comp (D.dag (T.Vg a a root)) x)
    (T.comp_assoc (D.dag (native T A p.right)) (native T A p.left) (T.Vg a a root)).symm

end
end JonesRec.SkeinUV.Morse
#print axioms JonesRec.SkeinUV.Morse.FrontierWitness.check_sound
#print axioms JonesRec.SkeinUV.Morse.FrontierWitness.closed_sound
#print axioms JonesRec.SkeinUV.Morse.frontierValue_initial
