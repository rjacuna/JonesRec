import JonesRec.TL.Complete
import JonesRec.SkeinUV.GeometricSource
import JonesRec.SkeinUV.ColoredCapSupport
import JonesRec.SkeinUV.NativeColumnBinding

/-! Model-independent observation of the actual compiled Morse presentation.
The comparison uses the existing initiality theorem for the TL matching
category, not a supplied equality of diagram evaluations. All cups, caps,
projectors and crossings are transported through the same canonical functor.
This file does not identify the sparse `cableColumns` contraction with
`Pieces.observation`, nor construct a TL model from arbitrary geometric
relation data.
-/
namespace JonesRec.SkeinUV.Morse
open JonesRec.TLC
noncomputable section
universe u v
variable {K : Type*} [Field K]

namespace Observation
variable {S : TLCat.{u} K} {T : TLCat.{v} K} (F : TLFun S T)

private theorem map_eqH {a b : ℕ} (h : a=b) : F.F a b (S.eqH h)=T.eqH h := by
  subst b
  exact F.map_id a

private theorem map_wrn {a b : ℕ} (n : ℕ) (x : S.Hom a b) :
    F.F (a+n) (b+n) (S.wrn n x)=T.wrn n (F.F a b x) := by
  induction n with
  | zero => rfl
  | succ n ih => change F.F _ _ (S.wr (S.wrn n x))=_; rw [F.map_wr,ih]; rfl

private theorem map_cups (a p : ℕ) (hp : p≤a) (n : ℕ) :
    F.F a (a+2*n) (S.cupsG a p n)=T.cupsG a p n := by
  induction n with
  | zero => exact F.map_id a
  | succ n ih =>
    change F.F _ _ (S.comp (S.cup (a+2*n) (p+n)) (S.cupsG a p n))=_
    rw [F.map_comp,F.map_cup _ _ (by omega),ih]
    rfl

private theorem map_cupRP (a p : ℕ) :
    F.F p (p+a+a) (S.cupRP a p)=T.cupRP a p := by
  unfold TLCat.cupRP TLCat.Pnew TLCat.cupE
  rw [F.map_comp,F.map_mul,F.map_fsh,F.map_fsh,F.map_comp,map_eqH,map_cups F p p le_rfl]

private theorem map_f (n m : ℕ) : F.F n n (S.f n m)=T.f n m :=
  F.map_JWf _ _ F.δ_eq (fun i => F.map_e n i) m

private theorem map_ff (n a b : ℕ) : F.F n n (S.ff n a b)=T.ff n a b := by
  change F.F n n (S.f n a*S.fsh n a b)=_
  rw [F.map_mul,map_f,F.map_fsh]

private theorem map_V (m n p : ℕ) :
    F.F (n+p) (n+p+2*m) (S.V m n p)=T.V m n p := by
  unfold TLCat.V
  rw [F.map_comp,map_ff,F.map_comp]
  have hc : F.F (n+p) (n+p+2*m) (S.cupsN n p m)=T.cupsN n p m := by
    simpa only [TLCat.cupsN_eq_cupsG] using map_cups F (n+p) p (by omega) m
  rw [hc,map_f]

private theorem map_castV {z M : ℕ} (m n p : ℕ) (hz : n+p=z) (hM : n+p+2*m=M) :
    F.F z M (S.castV m n p hz hM)=T.castV m n p hz hM := by
  subst z M
  exact map_V F m n p

private theorem map_Vg (a b c : ℕ) : F.F c (a+b) (S.Vg a b c)=T.Vg a b c := by
  change F.F c (a+b) (S.VgM (a+b) a b c)=T.VgM (a+b) a b c
  unfold TLCat.VgM
  split_ifs with h
  · exact map_castV F _ _ _ h.1 h.2.1
  · exact map_zero _

end Observation

/-- The same entire word, including each crossing sign and every boundary
cast, denotes the image of one morphism under a TL functor. -/
theorem Code.map_eval {S : TLCat.{u} K} {T : TLCat.{v} K} (F : TLFun S T)
    (A : K) {n m : ℕ} (w : Code n m) :
    F.F n m (w.eval S A)=w.eval T A := by
  induction w with
  | id n => exact F.map_id n
  | cup n p h => exact F.map_cup n p h
  | cap n p h => exact F.map_cap n p h
  | crossing n p a b sign h => exact F.map_Xab _ n p b a
  | cast h => exact Observation.map_eqH F h
  | seq f g hf hg => rw [Code.eval,F.map_comp,hf,hg]; rfl

/-- Observation in any geometric TL model equals observation in the native
matching model. Closure compatibility follows from initiality. -/
theorem Code.trace_eq_matching (T : TLCat.{u} K) {δ : K} (hT : T.δ=δ)
    (A : K) {n : ℕ} (w : Code n n) :
    T.tr n (w.eval T A)=(Match.matchCat δ).tr n (w.eval (Match.matchCat δ) A) := by
  rw [←w.map_eval (Match.lift hT) A]
  exact Match.map_tr _ _

namespace Cable
namespace Observation
variable {δ : K} (T : TLCat.{u} K) (hT : T.δ=δ) (D : T.Dagger)

private theorem map_cap (a p : ℕ) :
    (Match.lift hT).F (p+a+a) p ((Match.matchCat δ).cableCap (Match.matchDagger δ) a p)=
      T.cableCap D a p := by
  rw [TLCat.cableCap,←Match.map_dagger (Match.lift hT) D,
    Morse.Observation.map_cupRP]
  rfl

private theorem map_action (A : K) (a : Action) :
    (Match.lift hT).F a.input.sum a.output.sum
      (a.native (Match.matchCat δ) (Match.matchDagger δ) A)=a.native T D A := by
  cases a with
  | ordinary a => exact a.code.map_eval (Match.lift hT) A
  | cap l a r =>
    simp only [Action.native]
    rw [(Match.lift hT).map_comp,Morse.Observation.map_eqH,
      (Match.lift hT).map_comp,Morse.Observation.map_wrn,map_cap,
      Morse.Observation.map_eqH]

end Observation

/-- Full cable programs, including arbitrary equal-colour caps, transport
without any per-event or per-output evaluation premise. -/
theorem Program.map_native {δ : K} (T : TLCat.{u} K) (hT : T.δ=δ) (D : T.Dagger)
    (A : K) {before after : List ℕ} {events : List Event}
    (p : Program before events after) :
    (Match.lift hT).F before.sum after.sum
      (p.native (Match.matchCat δ) (Match.matchDagger δ) A)=p.native T D A := by
  induction p with
  | nil colors => exact (Match.lift hT).map_id colors.sum
  | cons st accepted tail ih =>
    simp only [Program.native]
    rw [(Match.lift hT).map_comp,ih]
    congr 1
    rcases st with ⟨a,ha,he⟩
    cases ha
    cases he
    change (Match.lift hT).F a.input.sum a.output.sum
      ((Match.matchCat δ).comp (a.native (Match.matchCat δ) (Match.matchDagger δ) A)
        ((Match.matchCat δ).eqH rfl)) = T.comp (a.native T D A) (T.eqH rfl)
    simpa only [TLCat.eqH_self,TLCat.comp_id] using
      Observation.map_action T hT D A a

/-- Exact closure of the two compiled halves is independent of the TL model.
The right half uses the derived dagger compatibility, not coefficient
inversion. Diagram framing multiplies this scalar separately. -/
theorem Pieces.trace_eq_matching {δ : K} (T : TLCat.{u} K) (hT : T.δ=δ)
    (D : T.Dagger) (A : K) {initial : List ℕ} {events : List Event}
    (p : Pieces initial events) :
    T.tr initial.sum (p.closed T D A)=
      (Match.matchCat δ).tr initial.sum
        (p.closed (Match.matchCat δ) (Match.matchDagger δ) A) := by
  have h : (Match.lift hT).F initial.sum initial.sum
      (p.closed (Match.matchCat δ) (Match.matchDagger δ) A)=p.closed T D A := by
    simp only [Pieces.closed,Pieces.exterior,Pieces.prefixMap]
    rw [(Match.lift hT).map_comp,←Match.map_dagger (Match.lift hT) D,
      Program.map_native,Program.map_native]
  rw [←h]
  exact Match.map_tr _ _

/-- The geometric fundamental meridian around a contiguous block is written
as cup, two cable crossings, and cap, with every position derived from the
original boundary. -/
def blockMeridian (width startIndex block : ℕ) (fit : startIndex+block≤width) : Code width width :=
  .seq (.cup width (startIndex+block) fit)
    (.seq (.crossing (width+2) startIndex block 1 true (by omega))
      (.seq (.crossing (width+2) startIndex 1 block true (by omega))
        (.cap width (startIndex+block) fit)))

/-- With no exterior padding, this is exactly the native meridian used by
`encircle_eigen`, with the same crossing convention. -/
theorem blockMeridian_full (T : TLCat K) (A : K) (n : ℕ) :
    (blockMeridian n 0 n (by omega)).eval T A=
      T.rightPartial n (T.meridianBraid A n) := by
  simp only [blockMeridian,Code.eval,Nat.zero_add,ite_true]
  unfold TLCat.rightPartial TLCat.meridianBraid
  rw [T.wr_mul,T.wr_Xab (n+1) 0 1 n (by omega),
    T.wr_Xab (n+1) 0 n 1 (by omega)]
  simp only [T.mul_def,T.comp_assoc]

def repeatCode {width : ℕ} (code : Code width width) : ℕ → Code width width
  | 0 => .id width
  | n+1 => .seq (repeatCode code n) code

def Pieces.blockPrefix {initial : List ℕ} {events : List Event} (p : Pieces initial events) : ℕ :=
  (p.boundary.take p.split.position).sum

def Pieces.blockWidth {initial : List ℕ} {events : List Event} (p : Pieces initial events) : ℕ :=
  ((p.boundary.drop p.split.position).take p.split.count).sum

theorem Pieces.block_width_fits {initial : List ℕ} {events : List Event}
    (p : Pieces initial events) : p.blockPrefix+p.blockWidth≤p.boundary.sum := by
  have h1 := congrArg (fun xs : List ℕ => xs.sum)
    (List.take_append_drop p.split.position p.boundary)
  have h2 := congrArg (fun xs : List ℕ => xs.sum)
    (List.take_append_drop p.split.count (p.boundary.drop p.split.position))
  simp only [List.sum_append] at h1 h2
  unfold Pieces.blockPrefix Pieces.blockWidth
  omega

def Pieces.markedCode {initial : List ℕ} {events : List Event}
    (p : Pieces initial events) (j : ℕ) : Code p.boundary.sum p.boundary.sum :=
  repeatCode (blockMeridian p.boundary.sum p.blockPrefix p.blockWidth p.block_width_fits) j

/-- Closed TL network of the compiled source, with marked meridians inserted. -/
def Pieces.inserted {initial : List ℕ} {events : List Event}
    (p : Pieces initial events) (T : TLCat.{u} K) (D : T.Dagger) (A : K) (j : ℕ) :
    T.Hom initial.sum initial.sum :=
  T.comp (p.exterior T D A) (T.comp ((p.markedCode j).eval T A) (p.prefixMap T D A))

theorem Pieces.map_inserted {δ : K} (T : TLCat.{u} K) (hT : T.δ=δ)
    (D : T.Dagger) (A : K) {initial : List ℕ} {events : List Event}
    (p : Pieces initial events) (j : ℕ) :
    (Match.lift hT).F initial.sum initial.sum
      (p.inserted (Match.matchCat δ) (Match.matchDagger δ) A j)=p.inserted T D A j := by
  simp only [Pieces.inserted,Pieces.exterior,Pieces.prefixMap]
  rw [(Match.lift hT).map_comp,←Match.map_dagger (Match.lift hT) D,
    Program.map_native,(Match.lift hT).map_comp,Code.map_eval,Program.map_native]

/-- Root-channel projection, external theta normalization, and framing are
part of the observation, rather than extra equalities required of outputs. -/
def Pieces.observation {a : ℕ} {events : List Event} (p : Pieces [a,a] events)
    (T : TLCat.{u} K) (D : T.Dagger) (A : Kˣ) (root : ℕ) (framing : ℤ) (j : ℕ) : K :=
  Framing.factor A framing *
    (T.tr root (T.comp (D.dag (T.Vg a a root))
      (T.comp (p.inserted T D (A:K) j) (T.Vg a a root)))) /
    Engine.theta (A:K) a a root

/-- All channel observations of the complete marked TL presentation
agree in every TL model. No scalar-equality premise and
no full-handlebody separation assumption is used. -/
theorem Pieces.observation_eq_matching {δ : K} (T : TLCat.{u} K) (hT : T.δ=δ)
    (D : T.Dagger) (A : Kˣ) {a : ℕ} {events : List Event}
    (p : Pieces [a,a] events) (root : ℕ) (framing : ℤ) (j : ℕ) :
    p.observation T D A root framing j=
      p.observation (Match.matchCat δ) (Match.matchDagger δ) A root framing j := by
  have h : (Match.lift hT).F root root
      ((Match.matchCat δ).comp ((Match.matchDagger δ).dag ((Match.matchCat δ).Vg a a root))
        ((Match.matchCat δ).comp (p.inserted (Match.matchCat δ) (Match.matchDagger δ) (A:K) j)
          ((Match.matchCat δ).Vg a a root)))=
      T.comp (D.dag (T.Vg a a root)) (T.comp (p.inserted T D (A:K) j) (T.Vg a a root)) := by
    rw [(Match.lift hT).map_comp,←Match.map_dagger (Match.lift hT) D,
      Morse.Observation.map_Vg,(Match.lift hT).map_comp]
    erw [p.map_inserted T hT D (A:K) j]
    erw [Morse.Observation.map_Vg]
    rfl
  unfold Pieces.observation
  rw [←h,Match.map_tr]

end Cable
end
end JonesRec.SkeinUV.Morse
#print axioms JonesRec.SkeinUV.Morse.Code.trace_eq_matching
#print axioms JonesRec.SkeinUV.Morse.Cable.Program.map_native
#print axioms JonesRec.SkeinUV.Morse.Cable.Pieces.trace_eq_matching

#print axioms JonesRec.SkeinUV.Morse.Cable.Pieces.observation_eq_matching

namespace JonesRec.SkeinUV.Morse
open JonesRec.TLC
noncomputable section
variable {K : Type*} [Field K]

/-- Geometric mirror: reverse every crossing, keeping the same boundaries. -/
def Code.mirror {n m : ℕ} : Code n m → Code n m
  | .id n => .id n
  | .cup n p h => .cup n p h
  | .cap n p h => .cap n p h
  | .crossing n p a b sign h => .crossing n p a b (!sign) h
  | .cast h => .cast h
  | .seq f g => .seq f.mirror g.mirror

/-- The geometric mirror and A inversion agree on the entire Morse word,
not just on a final scalar or a single crossing. -/
theorem Code.eval_mirror (T : TLCat K) (A : K) {n m : ℕ} (w : Code n m) :
    w.mirror.eval T A=w.eval T A⁻¹ := by
  induction w with
  | id => rfl
  | cup => rfl
  | cap => rfl
  | crossing n p a b sign h => cases sign <;> simp [Code.mirror,Code.eval]
  | cast => rfl
  | seq f g hf hg => simp only [Code.mirror,Code.eval,hf,hg]

end
end JonesRec.SkeinUV.Morse

namespace JonesRec.SkeinUV.Projection
open Producer RationalReplay RationalReplay.Wire JonesRec.TLC
noncomputable section

/-- The integer-coloured input retains the exact marked geometric source. -/
def MarkedSweep.nativeInput (d : MarkedSweep) (a root : ℕ) (framing : ℤ) (count : ℕ)
    (table : Syntax.Query ℕ → Option Wire.Certificate)
    (arithmetic : Syntax.Expr ℕ → Option Wire.Fraction) : Producer.Native.Input :=
  ⟨a,root,d.word,framing,count,table,arithmetic⟩

/-- Retain the geometric sweep and its exact source while transporting the
compiled network observation. This proves model independence of that
network, not equality with the producer's sparse fused scalar rows. -/
theorem MarkedSweep.observation (d : MarkedSweep) (valid : d.diagram.Valid)
    (a root : ℕ) (framing : ℤ) (count : ℕ)
    (table : Syntax.Query ℕ → Option Wire.Certificate)
    (arithmetic : Syntax.Expr ℕ → Option Wire.Fraction)
    (P : (d.nativeInput a root framing count table arithmetic).Produced)
    {K : Type*} [Field K] (T : TLCat K) (D : T.Dagger) (A : Kˣ) :
    (P.pieces.split.left=d.before ∧ P.pieces.split.right=d.after ∧
      P.pieces.split.position=d.position ∧ P.pieces.split.count=d.size) ∧
    (∃ target,
      ElementaryWord d.diagram.segments d.diagram.lower d.diagram.windows
        d.diagram.boundary d.diagram.boundary (eraseMarkers d.word) target ∧
      AmbientRel (fixedExterior d.diagram.lower d.diagram.upper)
        (spatialSlab d.diagram.segments d.diagram.lower d.diagram.upper) target) ∧
    (∀ j : ℕ, P.pieces.observation T D A root framing j=
      P.pieces.observation (Match.matchCat T.δ) (Match.matchDagger T.δ) A root framing j) := by
  have hs : P.pieces.split=⟨d.before,d.position,d.size,d.after⟩ :=
    Option.some.inj (P.pieces.source_cut.symm.trans d.cut)
  refine ⟨?_,d.source_relative valid,?_⟩
  · rw [hs]
    exact ⟨rfl,rfl,rfl,rfl⟩
  · intro j
    exact P.pieces.observation_eq_matching T rfl D A root framing j

end
end JonesRec.SkeinUV.Projection
#print axioms JonesRec.SkeinUV.Morse.Code.eval_mirror
#print axioms JonesRec.SkeinUV.Projection.MarkedSweep.observation
