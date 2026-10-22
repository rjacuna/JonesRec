import JonesRec.SkeinUV.CableCorrectness
import JonesRec.SkeinUV.EncirclingProduction
import JonesRec.SkeinUV.DiagramFusion
import JonesRec.SkeinUV.ProductionTreeDecode

/-! Operation-level certificates for the implemented production formulas.
Native equalities are derived, not fields of a correctness record. -/
namespace JonesRec.SkeinUV.ImplementedOperations
open JonesRec.TLC Producer ProductionTree
noncomputable section
universe u
variable {K : Type*} [Field K]

/-- Path-list execution, including repeated keys, denotes the complete cable
program. Only initial admissibility is supplied. -/
theorem serial (T : TLCat.{u} K) (D : T.Dagger) (hδ : T.δ≠0)
    (A : K) (hA : A≠0) (h4 : A^(2:ℤ)-A^(-2:ℤ)≠0) (hδA : T.HδB A)
    (hΔ : ∀ k, JW.Δ T.δ k≠0) (a root : ℕ)
    {before after : List ℕ} {events : List Morse.Event}
    (program : Morse.Cable.Program before events after) (paths : Paths ℕ K)
    (hinit : Serial.AdmissibleFrontier root before (Frontier.collect paths)) :
    Morse.frontierValue T hδ root after
      (Frontier.collect (Producer.serial nativeGeometry (nativeScalars A a root) before events paths).2) =
      T.comp (program.native T D A) (Morse.frontierValue T hδ root before (Frontier.collect paths)) := by
  rw [(serial_cable A a root program paths).2]
  exact program.run_correct T D hδ A hA h4 hδA hΔ root _ hinit

/-- All four norm loops, including the external root normalization, compute
the normalized native Gram scalar of the decoded tuple. -/
theorem norm (T : TLCat.{u} K) (D : T.Dagger) (hδ : T.δ≠0)
    (A : K) (hA : A≠0) (h4 : A^(2:ℤ)-A^(-2:ℤ)≠0) (hδA : T.HδB A)
    (hΔ : ∀ k, JW.Δ T.δ k≠0) (a root : ℕ) (s : FusedState)
    (ha : s.tree.Admissible) (hr : s.tree.colour=root) :
    (nativeScalars A a root).norm s.colors s.channels s.position s.blockSize =
      T.pairH D s.tree.colour s.tree.width (s.tree.eval T hδ) (s.tree.eval T hδ) /
        Engine.theta A a a root := by
  change (match decode s.colors s.channels s.position s.blockSize with
    | none => 0
    | some t => t.normProduct (Engine.theta A) (Engine.loop A) *
        (Engine.loop A root / Engine.theta A a a root)) = _
  rw [s.decode_self]
  rw [s.tree.eval_closed_norm T D hδ ha (fun k _ => hΔ k),
    norm_eq_engine_product s.tree T A hA h4 hδA hδ ha (fun k _ => hΔ k),
    s.product_tree,Δ_eq_loop' A hA h4 hδA,hr]
  exact (mul_div_assoc _ _ _).symm

/-- The singleton and multi-leaf channel reads select the same actual subtree. -/
theorem channel (s : FusedState) :
    blockChannel nativeGeometry s.colors s.channels s.position s.blockSize=s.middle.colour := by
  change s.runtimeChannel=s.middle.colour
  exact s.runtimeChannel_eq_middle

/-- The scalar power read by the implementation is the repeated meridian
action on the selected fused subtree, for every natural exponent. -/
theorem encircling [DecidableEq K]
    (T : TLCat.{u} K) (D : T.Dagger) (hδ : T.δ≠0)
    (A : K) (hA : A≠0) (h4 : A^(2:ℤ)-A^(-2:ℤ)≠0) (hδA : T.HδB A)
    (hΔ : ∀ k, JW.Δ T.δ k≠0) (a root : ℕ) (s : FusedState) (j : ℕ) :
    (shapeOf s.tree).markedLoops (labelsOf s.tree) s.blockPath j T hδ A =
      ((nativeScalars A a root).eigen
        (blockChannel nativeGeometry s.colors s.channels s.position s.blockSize))^j •
          (shapeOf s.tree).eval (labelsOf s.tree) T hδ := by
  rw [channel]
  exact (shapeOf s.tree).markedLoops_eigen (labelsOf s.tree) s.blockPath s.middle.colour j
    s.block_selected T D hδ A hA h4 hδA hΔ

/-- Collecting two finite families and matching equal dictionary keys is
their diagonal pairing. No disjoint-support or nonzero-entry condition is
required; repeated arithmetic contributions have already been summed. -/
theorem diagonal {I : Type*} [Fintype I] [DecidableEq I]
    (states : I → List ℕ) (hinj : Function.Injective states)
    (w : List ℕ → K) (left right : I → K) :
    Producer.diagonal w
      (Gluing.combination (fun i => Finsupp.single (states i) (1:K)) left)
      (Gluing.combination (fun i => Finsupp.single (states i) (1:K)) right) =
      ∑ i, left i * right i * w (states i) := by
  apply Gluing.diagonal_pairing
  intro i j
  rw [Producer.diagonal_single]
  by_cases h : i=j
  · subst j; simp
  · have hn : states i≠states j := fun he => h (hinj he)
    simp [h,hn]

/-- The complete channel moment, external normalization and framing equal
the native marked pairing of a finite fusion-tree family. Orthogonality,
tree norms and meridian eigen-action are derived from TL, not assumed. -/
theorem normalized_moment [DecidableEq K]
    {I : Type*} [Fintype I] [DecidableEq I]
    (shape : FusionShape) (root : ℕ) (labels : I → shape.Rooted root)
    (hinj : Function.Injective labels) (path : List Bool) (color : I → ℕ)
    (hselected : ∀ i, shape.selected (labels i).val path=some (color i))
    (T : TLCat.{u} K) (D : T.Dagger) (hδ : T.δ≠0)
    (A : Kˣ) (h4 : (A:K)^(2:ℤ)-(A:K)^(-2:ℤ)≠0) (hδA : T.HδB (A:K))
    (ha : ∀ i, shape.Admissible (labels i).val) (hΔ : ∀ k, JW.Δ T.δ k≠0)
    (a : ℕ) (left right : I → K) (j : ℕ) (framing : ℤ) :
    (∑ i, left i * right i *
      (closedTreeNorm shape root labels T hδ i / Engine.theta (A:K) a a root) *
        (-Engine.casimir (A:K) (color i))^j * Framing.factor A framing) =
    Framing.factor A framing *
      T.pairH D root shape.width
        (Gluing.combination (treeBasis shape root labels T hδ) left)
        (Gluing.combination (fun i => markedRooted shape root (labels i) path j T hδ (A:K)) right) /
      Engine.theta (A:K) a a root := by
  rw [←native_block_moment shape root labels hinj path id color hselected T D hδ (A:K)
    (Units.ne_zero A) h4 hδA ha hΔ left right j,Gluing.moment_regroup]
  rw [Finset.mul_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  simp only [id_eq]
  ring

/-- One implemented diagonal weight: native norm, selected eigenvalue power,
and exactly one recorded framing factor. -/
theorem weight (T : TLCat.{u} K) (D : T.Dagger) (hδ : T.δ≠0)
    (A : Kˣ) (h4 : (A:K)^(2:ℤ)-(A:K)^(-2:ℤ)≠0) (hδA : T.HδB (A:K))
    (hΔ : ∀ k, JW.Δ T.δ k≠0) (a root : ℕ) (s : FusedState)
    (ha : s.tree.Admissible) (hr : s.tree.colour=root) (j : ℕ) (framing : ℤ) :
    (nativeScalars (A:K) a root).norm s.colors s.channels s.position s.blockSize *
      (nativeScalars (A:K) a root).eigen
        (blockChannel nativeGeometry s.colors s.channels s.position s.blockSize)^j *
      (nativeScalars (A:K) a root).frame framing =
    Framing.factor A framing *
      (T.pairH D s.tree.colour s.tree.width (s.tree.eval T hδ) (s.tree.eval T hδ) *
        (-Engine.casimir (A:K) s.middle.colour)^j) / Engine.theta (A:K) a a root := by
  rw [norm T D hδ (A:K) (Units.ne_zero A) h4 hδA hΔ a root s ha hr,channel]
  change _ * (-Engine.casimir (A:K) s.middle.colour)^j * Framing.factor A framing = _
  ring

/-- The same certificate at the implementation's actual arrays and indices,
rather than only at a separately reconstructed copy of those arrays. -/
theorem decoded_weight (T : TLCat.{u} K) (D : T.Dagger) (hδ : T.δ≠0)
    (A : Kˣ) (h4 : (A:K)^(2:ℤ)-(A:K)^(-2:ℤ)≠0) (hδA : T.HδB (A:K))
    (hΔ : ∀ k, JW.Δ T.δ k≠0) (a root : ℕ)
    (colors state : List ℕ) (p n : ℕ) (s : FusedState)
    (hd : decode colors state p n=some s) (ha : s.tree.Admissible)
    (hr : s.tree.colour=root) (j : ℕ) (framing : ℤ) :
    (nativeScalars (A:K) a root).norm colors state p n *
      (nativeScalars (A:K) a root).eigen (blockChannel nativeGeometry colors state p n)^j *
      (nativeScalars (A:K) a root).frame framing =
    Framing.factor A framing *
      (T.pairH D s.tree.colour s.tree.width (s.tree.eval T hδ) (s.tree.eval T hδ) *
        (-Engine.casimir (A:K) s.middle.colour)^j) / Engine.theta (A:K) a a root := by
  obtain ⟨hc,hs,hp,hn⟩ := decode_sound colors state p n s hd
  rw [←hc,←hs,←hp,←hn]
  exact weight T D hδ A h4 hδA hΔ a root s ha hr j framing

/-- The complete implemented fusion schedule with its native 6j coefficients.
Only unchanged contexts and local length/triangle conditions are inputs. -/
theorem fusion {M : Type*} [AddCommGroup M] [Module K M]
    (T : TLCat.{u} K) (D : T.Dagger) (hδ : T.δ≠0)
    (A : K) (hA : A≠0) (h4 : A^(2:ℤ)-A^(-2:ℤ)≠0) (hδA : T.HδB A)
    (hΔ : ∀ k, JW.Δ T.δ k≠0)
    (colors : List ℕ) (p n : ℕ) (hp : 1≤p) (hn : 1≤n) (hb : p+n≤colors.length)
    (g : ∀ outside, FusionSequence.DiagramGroup (M := M) T
      (colors.headD 0) ((colors.drop p).take n) outside)
    (f : List ℕ →₀ K) (hlen : ∀ s ∈ f.support, s.length=colors.length-1)
    (hs : ∀ s ∈ (Finsupp.mapDomain (FuseLocal.split (p-1) (n-1)) f).support,
      (g s.1).Supported s.2) :
    Frontier.denote (fun s => FusionSequence.afterPacked T hδ (colors.headD 0)
      ((colors.drop p).take n) g (FuseLocal.split (p-1) (n-1) s))
      (FuseLocal.fuseLocal 0 colors p n FuseLocal.integerCandidates (Engine.recouple A) f) =
    Frontier.denote (fun s => FusionSequence.beforePacked T (colors.headD 0)
      ((colors.drop p).take n) g (FuseLocal.split (p-1) (n-1) s)) f := by
  classical
  have hc := FusionSequence.runtime_coefficients T hδ A hA h4 hδA hΔ
  have he : IntegerRecoupling.runtimeRecouple A=Engine.recouple A := by
    funext a b i c d j
    exact IntegerRecoupling.runtimeRecouple_eq A a b i c d j
  rw [he] at hc
  exact FusionSequence.fuseLocal_diagram_sound T hδ D A hA h4 hδA hΔ
    (Engine.recouple A) hc 0 colors p n hp hn hb g f hlen hs

end
end JonesRec.SkeinUV.ImplementedOperations
#print axioms JonesRec.SkeinUV.ImplementedOperations.serial
#print axioms JonesRec.SkeinUV.ImplementedOperations.norm
#print axioms JonesRec.SkeinUV.ImplementedOperations.weight
#print axioms JonesRec.SkeinUV.ImplementedOperations.fusion
#print axioms JonesRec.SkeinUV.ImplementedOperations.encircling
#print axioms JonesRec.SkeinUV.ImplementedOperations.diagonal
#print axioms JonesRec.SkeinUV.ImplementedOperations.normalized_moment
#print axioms JonesRec.SkeinUV.ImplementedOperations.decoded_weight
