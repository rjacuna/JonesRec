import JonesRec.SkeinUV.SerialBoundary
import JonesRec.SkeinUV.DiagramFusion

/-! The native surrounding maps for a serial event are built from the prefix
and untouched suffix. Interchange is proved at mixed cable widths. -/
namespace JonesRec.TLC.TLCat
universe u
variable {K : Type*} [Field K] (T : TLCat.{u} K)

theorem wrnn_X_mixed {x N : ℕ} {P : T.Hom x N} (hP : P ∈ T.Gen x N)
    (a b : ℕ) (B : K) (i : ℕ) (h1 : 1 ≤ i) (h2 : i < a+b) :
    T.comp (T.wrn b (T.wrn a P)) (T.X B (x+a+b) (x+i)) =
      T.comp (T.X B (N+a+b) (N+i)) (T.wrn b (T.wrn a P)) := by
  have he := T.wrnn_e hP a b i h1 h2
  simp only [X,T.comp_add_right,T.comp_add_left,T.comp_smul_right,T.comp_smul_left,he]
  rw [show (1 : T.End (x+a+b)) = T.id _ from rfl,
    show (1 : T.End (N+a+b)) = T.id _ from rfl,T.comp_id,T.id_comp]

theorem wrnn_sOver_mixed {x N : ℕ} {P : T.Hom x N} (hP : P ∈ T.Gen x N)
    (a b : ℕ) (B : K) (k : ℕ) : ∀ j, k+j < a+b →
    T.comp (T.wrn b (T.wrn a P)) (T.sOver B (x+a+b) (x+k) j) =
      T.comp (T.sOver B (N+a+b) (N+k) j) (T.wrn b (T.wrn a P)) := by
  intro j
  induction j with
  | zero => intro _; exact (T.comp_id _).trans (T.id_comp _).symm
  | succ j ih =>
    intro h
    have hx := T.wrnn_X_mixed hP a b B (k+j+1) (by omega) (by omega)
    rw [show x+(k+j+1)=x+k+j+1 by omega,show N+(k+j+1)=N+k+j+1 by omega] at hx
    change T.comp _ (T.comp (T.X B _ (x+k+j+1)) (T.sOver B _ (x+k) j)) =
      T.comp (T.comp (T.X B _ (N+k+j+1)) (T.sOver B _ (N+k) j)) _
    rw [← T.comp_assoc,hx,T.comp_assoc,ih (by omega),T.comp_assoc]

theorem wrnn_Xab_mixed {x N : ℕ} {P : T.Hom x N} (hP : P ∈ T.Gen x N)
    (a b : ℕ) (B : K) : ∀ j, j ≤ a →
    T.comp (T.wrn b (T.wrn a P)) (T.Xab B (x+a+b) x j b) =
      T.comp (T.Xab B (N+a+b) N j b) (T.wrn b (T.wrn a P)) := by
  intro j
  induction j with
  | zero => intro _; exact (T.comp_id _).trans (T.id_comp _).symm
  | succ j ih =>
    intro h
    change T.comp _ (T.comp (T.Xab B _ x j b) (T.sOver B _ (x+j) b)) =
      T.comp (T.comp (T.Xab B _ N j b) (T.sOver B _ (N+j) b)) _
    rw [← T.comp_assoc,ih (by omega),T.comp_assoc,T.wrnn_sOver_mixed hP a b B j b (by omega),T.comp_assoc]

/-- Sliding a prefix through the crossing leaves the same literal local
three-leg map used in the runtime coefficient theorem. -/
theorem prefix_crossing {x N y : ℕ} (P : T.Hom x N) (hP : P ∈ T.Gen x N)
    (a b : ℕ) (B : K) (w : T.Hom y (x+a+b)) :
    T.comp (T.Xab B (N+a+b) N a b) (T.comp (T.wrn b (T.wrn a P)) w) =
      T.comp (T.wrn b (T.wrn a P)) (T.comp (T.Xab B (x+a+b) x a b) w) := by
  rw [← T.comp_assoc,← T.wrnn_Xab_mixed hP a b B a le_rfl,T.comp_assoc]

theorem binaryTree_projected (hδ : T.δ ≠ 0) (t : JonesRec.TLC.BinaryFusionTree)
    (hΔ : ∀ k, JW.Δ T.δ k ≠ 0) : T.comp (t.eval T hδ) (T.f t.colour t.colour) = t.eval T hδ := by
  cases t with
  | leaf a =>
    change T.comp (T.f a a) (T.f a a) = T.f a a
    rw [← T.mul_def]
    exact JW.idem (T.tl a) a le_rfl (fun k _ => hΔ k)
  | join z l r =>
    change T.comp (T.comp (T.wrn r.width (l.eval T hδ))
      (T.comp (r.eval (T.shiftL l.colour hδ) hδ) (T.Vg l.colour r.colour z))) (T.f z z) = _
    rw [T.comp_assoc,T.comp_assoc,T.VgM_f (fun k _ => hΔ k)]
    rfl

end JonesRec.TLC.TLCat
#print axioms JonesRec.TLC.TLCat.prefix_crossing

namespace JonesRec.TLC.TLCat
universe u
variable {K : Type*} [Field K] (T : TLCat.{u} K)

theorem dagger_word (D : T.Dagger) {x N : ℕ} {P : T.Hom x N}
    (hP : T.Word x N P) : D.dag P ∈ T.Gen N x := by
  induction hP with
  | id => rw [D.dag_id]; exact T.id_mem_gen _
  | @cup n i hi P hP ih =>
    rw [D.dag_comp,D.dag_cup n i hi]
    exact T.gen_comp ih (T.cap_mem_gen n i hi)
  | @cap n i hi P hP ih =>
    rw [D.dag_comp,D.dag_cap n i hi]
    exact T.gen_comp ih (T.cup_mem_gen n i hi)

theorem dagger_gen (D : T.Dagger) {x N : ℕ} {P : T.Hom x N}
    (hP : P ∈ T.Gen x N) : D.dag P ∈ T.Gen N x := by
  induction hP using Submodule.span_induction with
  | mem P hP => exact T.dagger_word D hP
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add P Q _ _ hP hQ => rw [map_add]; exact Submodule.add_mem _ hP hQ
  | smul a P _ hP => rw [map_smul]; exact Submodule.smul_mem _ a hP

theorem cap_end_gen (D : T.Dagger) {x N : ℕ} {P : T.Hom x N}
    (hP : P ∈ T.Gen x N) :
    T.comp (T.cap N N) (T.wr (T.wr P)) = T.comp P (T.cap x x) := by
  have h := congrArg D.dag (T.cup_end_gen (T.dagger_gen D hP))
  simpa only [D.dag_comp,D.dag_cup _ _ le_rfl,D.dag_wr,D.dag_dag] using h.symm

/-- The prefix cup relation includes its root projector, which is proved for
binary-tree prefixes by binaryTree_projected. -/
theorem prefix_cup {x N : ℕ} (P : T.Hom x N) (hP : P ∈ T.Gen x N)
    (hp : T.comp P (T.f x x)=P) :
    T.comp (T.cup N N) P = T.comp (T.wr (T.wr P)) (T.comp (T.cup x x) (T.f x x)) := by
  rw [← T.comp_assoc,← T.cup_end_gen hP,T.comp_assoc,hp]

end JonesRec.TLC.TLCat

namespace JonesRec.TLC.TLCat
universe u
variable {K : Type*} [Field K] (T : TLCat.{u} K)

theorem wrnn_as_wrn {x N : ℕ} (P : T.Hom x N) (a b : ℕ) :
    T.wrn b (T.wrn a P) = T.comp (T.eqH (Nat.add_assoc N a b).symm)
      (T.comp (T.wrn (a+b) P) (T.eqH (Nat.add_assoc x a b))) := by
  symm
  rw [← T.comp_assoc,T.eqH_wrn_add P a b,T.comp_assoc,T.eqH_comp_eqH,T.eqH_self,T.comp_id]

theorem wrnn_swap {x N : ℕ} (P : T.Hom x N) (a b : ℕ) :
    T.comp (T.wrn b (T.wrn a P)) (T.eqH (by omega : x+b+a=x+a+b)) =
      T.comp (T.eqH (by omega : N+b+a=N+a+b)) (T.wrn a (T.wrn b P)) := by
  rw [T.wrnn_as_wrn P a b,T.wrnn_as_wrn P b a]
  simp only [T.comp_assoc,T.eqH_comp_eqH_assoc,T.eqH_comp_eqH]
  have hn := T.eqH_wrn (by omega : b+a=a+b) P
  have hn' := congrArg (fun f => T.comp (T.eqH (Nat.add_assoc N a b).symm)
    (T.comp f (T.eqH (Nat.add_assoc x b a)))) hn
  simp only [T.comp_assoc,T.eqH_comp_eqH_assoc,T.eqH_comp_eqH] at hn'
  exact hn'.symm

end JonesRec.TLC.TLCat
