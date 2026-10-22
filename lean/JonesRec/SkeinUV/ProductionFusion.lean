import JonesRec.SkeinUV.FusionSchedule
import JonesRec.SkeinUV.ProductionTree

/-! From production channel tuples to complete native TL fusion sequences.
The tuple itself constructs the serial spine; no sequence of contexts or
claimed tangle equality is supplied by a certificate. -/
namespace JonesRec.SkeinUV.FusionSequence
open FuseLocal JonesRec.TLC
noncomputable section
universe u
variable {K : Type*} [Field K]

namespace Spine

def finish (root : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => root
  | (_,z)::rest => finish z rest

theorem finish_eq {y N r W : ℕ} (s : Spine y N r W) : finish y s.edges = r := by
  induction s with
  | nil => rfl
  | cons c z rest ih => exact ih

def widthAfter (width : ℕ) : List ℕ → ℕ
  | [] => width
  | c::cs => widthAfter (width+c) cs

/-- Decode all original channels, including the final marked terminal.
The length condition excludes Python zip truncation. -/
def fromChannels : (colors inner : List ℕ) → inner.length=colors.length →
    (terminal width : ℕ) → Spine (inner.headD terminal) width terminal (widthAfter width colors)
  | [], [], _, terminal, width => Spine.nil terminal width
  | [], _::_, h, _, _ => by simp at h
  | _::_, [], h, _, _ => by simp at h
  | c::cs, y::ys, h, terminal, width =>
      Spine.cons c (ys.headD terminal)
        (fromChannels cs ys (by simpa using h) terminal (width+c))

theorem fromChannels_colors (colors inner : List ℕ) (h : inner.length=colors.length)
    (terminal width : ℕ) :
    ((fromChannels colors inner h terminal width).edges.map Prod.fst) = colors := by
  induction colors generalizing inner width with
  | nil =>
    have hi : inner=[] := by simpa using h
    subst inner
    rfl
  | cons c cs ih =>
    cases inner with
    | nil => simp at h
    | cons y ys =>
      simp only [fromChannels, edges, List.map_cons]
      congr 1
      exact ih ys (by simpa using h) (width+c)

theorem fromChannels_old (colors inner : List ℕ) (h : inner.length=colors.length)
    (terminal width : ℕ) :
    oldChannels (inner.headD terminal) (fromChannels colors inner h terminal width).edges = inner := by
  induction colors generalizing inner width with
  | nil =>
    have hi : inner=[] := by simpa using h
    subst inner
    rfl
  | cons c cs ih =>
    cases inner with
    | nil => simp at h
    | cons y ys =>
      simp only [fromChannels, edges, oldChannels, List.headD_cons]
      congr 1
      exact ih ys (by simpa using h) (width+c)

theorem lastRoot_eq_finish (y : ℕ) (steps : List (ℕ × ℕ)) : lastRoot y steps=finish y steps := by
  induction steps generalizing y with
  | nil => rfl
  | cons p rest ih => exact ih p.2

end Spine

variable (T : TLCat.{u} K) (hδ : T.δ ≠ 0)

/-- Once all steps have been performed, the resulting tangle depends on the
replacement channels, not on the original channels that were overwritten. -/
theorem target_independent {u b y y' N r W : ℕ}
    (B : T.Hom (u+b) N) (s : Spine y N r W) (s' : Spine y' N r W)
    (hc : s.edges.map Prod.fst = s'.edges.map Prod.fst) (es : List ℕ) :
    target T hδ B s es = target T hδ B s' es := by
  induction s generalizing u b y' es with
  | nil root width =>
    cases s' with
    | nil => rfl
    | cons c z rest => simp [Spine.edges] at hc
  | @cons root width finish total c z rest ih =>
    cases s' with
    | nil => simp [Spine.edges] at hc
    | cons c' z' rest' =>
      simp only [Spine.edges, List.map_cons, List.cons.injEq] at hc
      obtain ⟨rfl,hc⟩ := hc
      cases es with
      | nil => rfl
      | cons e es => exact ih (expandBlock T hδ B c e) rest' hc es

theorem groupMap_eq_rows (coefficient : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → K)
    (fallback u b y : ℕ) (steps : List (ℕ × ℕ)) (outside : Key ℕ)
    (hu : outside.1.getLastD fallback=u)
    (hz : outside.2.headD fallback=lastRoot y steps) :
    groupMap fallback (b::steps.map Prod.fst) outside integerCandidates coefficient
      (Finsupp.single (oldChannels y steps) 1) =
      Frontier.collect (rows coefficient u b y steps) := by
  have hh := schedule_eq_rows coefficient fallback u b y steps [b] [] outside
    (by simp) hu hz (by simp)
  simpa [groupMap, List.range_eq_range'] using hh

/-- Native result for one parsed production tuple. Every intermediate context
is the one computed from its already fused block and remaining serial spine. -/
theorem tuple_sound (D : T.Dagger) (A : K) (hA : A ≠ 0)
    (h4 : A^(2:ℤ)-A^(-2:ℤ) ≠ 0) (hδA : T.δ = -(A^(2:ℤ)+A^(-2:ℤ)))
    (hΔ : ∀ k, JW.Δ T.δ k ≠ 0)
    (coefficient : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → K)
    (hc : Coefficients T hδ coefficient)
    {u b y N r W : ℕ} (B : T.Hom (u+b) N) (s : Spine y N r W)
    (fallback : ℕ) (outside : Key ℕ)
    (hu : outside.1.getLastD fallback=u) (hz : outside.2.headD fallback=r)
    (hxy : TLCat.Adm u b y) (hs : s.Valid) :
    Frontier.denote (target T hδ B s)
      (groupMap fallback (b::s.edges.map Prod.fst) outside integerCandidates coefficient
        (Finsupp.single (oldChannels y s.edges) 1)) = source T B s := by
  rw [groupMap_eq_rows coefficient fallback u b y s.edges outside hu
    (by simpa only [Spine.lastRoot_eq_finish, Spine.finish_eq] using hz)]
  exact output_sound T hδ D A hA h4 hδA hΔ coefficient hc B s hxy hs

/-- Canonical output interpretation: arbitrary original roots are ignored,
since target_independent proves they cannot change the final diagram. -/
def targetBasis {u b N : ℕ} (B : T.Hom (u+b) N) (colors : List ℕ) (terminal : ℕ) :
    List ℕ → T.Hom terminal (Spine.widthAfter N colors) :=
  target T hδ B (Spine.fromChannels colors (List.replicate colors.length 0)
    (by simp) terminal N)

def sourceBasis {u b N : ℕ} (B : T.Hom (u+b) N) (colors : List ℕ) (terminal : ℕ)
    (inner : List ℕ) : T.Hom terminal (Spine.widthAfter N colors) :=
  if h : inner.length=colors.length then source T B (Spine.fromChannels colors inner h terminal N)
  else 0

/-- Full sparse group soundness, including collisions, cancellation, and all
intermediate stages. The only state conditions are parsed lengths and local
triangle admissibility, not semantic equations. -/
theorem group_sound (D : T.Dagger) (A : K) (hA : A ≠ 0)
    (h4 : A^(2:ℤ)-A^(-2:ℤ) ≠ 0) (hδA : T.δ = -(A^(2:ℤ)+A^(-2:ℤ)))
    (hΔ : ∀ k, JW.Δ T.δ k ≠ 0)
    (coefficient : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → K)
    (hc : Coefficients T hδ coefficient)
    {u b N : ℕ} (B : T.Hom (u+b) N) (colors : List ℕ) (terminal fallback : ℕ)
    (outside : Key ℕ) (hu : outside.1.getLastD fallback=u)
    (hz : outside.2.headD fallback=terminal) (f : List ℕ →₀ K)
    (hlen : ∀ inner ∈ f.support, inner.length=colors.length)
    (hadm : ∀ inner ∈ f.support,
      TLCat.Adm u b (inner.headD terminal))
    (hspine : ∀ inner, ∀ hi : inner ∈ f.support,
      (Spine.fromChannels colors inner (hlen inner hi) terminal N).Valid) :
    Frontier.denote (targetBasis T hδ B colors terminal)
      (groupMap fallback (b::colors) outside integerCandidates coefficient f) =
      Frontier.denote (sourceBasis T B colors terminal) f := by
  classical
  have hlocal : ∀ inner ∈ f.support,
      Frontier.denote (targetBasis T hδ B colors terminal)
        (groupMap fallback (b::colors) outside integerCandidates coefficient
          (Finsupp.single inner 1)) = sourceBasis T B colors terminal inner := by
    intro inner hi
    let s := Spine.fromChannels colors inner (hlen inner hi) terminal N
    have hbasis : targetBasis T hδ B colors terminal = target T hδ B s := by
      funext es
      apply target_independent T hδ
      rw [Spine.fromChannels_colors, Spine.fromChannels_colors]
    rw [hbasis, sourceBasis, dif_pos (hlen inner hi)]
    have hh := tuple_sound T hδ D A hA h4 hδA hΔ coefficient hc B s fallback outside hu hz
      (hadm inner hi) (hspine inner hi)
    simpa only [s, Spine.fromChannels_colors, Spine.fromChannels_old] using hh
  have hexpand := linear_expansion ((Frontier.denote (targetBasis T hδ B colors terminal)).comp
    (groupMap fallback (b::colors) outside integerCandidates coefficient)) f
  simp only [LinearMap.comp_apply] at hexpand
  rw [hexpand]
  change f.sum (fun inner c => c • Frontier.denote (targetBasis T hδ B colors terminal)
    (groupMap fallback (b::colors) outside integerCandidates coefficient (Finsupp.single inner 1))) = _
  unfold Frontier.denote
  rw [Finsupp.linearCombination_apply]
  apply Finset.sum_congr rfl
  intro inner hi
  simpa only [Frontier.denote] using congrArg (fun v => f inner • v) (hlocal inner hi)

end
end JonesRec.SkeinUV.FusionSequence
#print axioms JonesRec.SkeinUV.FusionSequence.tuple_sound
#print axioms JonesRec.SkeinUV.FusionSequence.group_sound
