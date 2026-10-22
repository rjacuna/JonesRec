import JonesRec.SkeinUV.AffineRacah

/-! Checked boundary for the affine Racah sum. Failure to admit a triangle
returns zero; unsupported spans or factorial Counters return an error.
The bound certificate is constructed by comparisons, never supplied as a
claimed equality of the affine and integer sums. -/
namespace JonesRec.SkeinUV.AffineRacah
noncomputable section
open AffineNorm

def triangleAccepted (x y z : Label) : Prop :=
  ((x.add y).add z).AllEven ∧
  (sub (x.add y) z).LexNonnegative ∧
  (sub (y.add z) x).LexNonnegative ∧
  (sub (x.add z) y).LexNonnegative

private theorem even_arm (x y z : Label) (h : ((x.add y).add z).AllEven) :
    ((x.add y).add z.neg).AllEven := by
  rcases x with ⟨xa,xb,xc⟩
  rcases y with ⟨ya,yb,yc⟩
  rcases z with ⟨za,zb,zc⟩
  rcases h with ⟨⟨u,hu⟩,⟨v,hv⟩,⟨w,hw⟩⟩
  refine ⟨⟨u-za,?_⟩,⟨v-zb,?_⟩,⟨w-zc,?_⟩⟩ <;>
    simp only [Label.add, Label.neg] at * <;> omega

/-- Runtime admissibility yields the half-arm conditions in a sufficiently
large nested chamber. Coefficientwise parity is retained exactly. -/
theorem triangle_eventually (x y z : Label) (h : triangleAccepted x y z) :
    ∃ B : ℤ, ∀ b ≥ B, ∃ A : ℤ, ∀ a ≥ A, TriangleAt x y z a b := by
  classical
  let arms := [sub (x.add y) z, sub (y.add z) x, sub (x.add z) y]
  have ha : ∀ l ∈ arms.toFinset, l.LexNonnegative := by
    intro l hl
    simp only [List.mem_toFinset, arms, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl
    · exact h.2.1
    · exact h.2.2.1
    · exact h.2.2.2
  obtain ⟨B,hB⟩ := Label.finite_nonnegative_in_chamber arms.toFinset id ha
  have hy : ((y.add z).add x).AllEven := by
    simpa only [Label.AllEven, Label.add, add_comm, add_left_comm, add_assoc] using h.1
  have hz : ((x.add z).add y).AllEven := by
    simpa only [Label.AllEven, Label.add, add_comm, add_left_comm, add_assoc] using h.1
  refine ⟨B, fun b hb => ?_⟩
  obtain ⟨A,hA⟩ := hB b hb
  refine ⟨A, fun a ha' => ⟨h.1,?_,?_,?_⟩⟩
  · have hm := hA a ha' (sub (x.add y) z) (by simp [arms])
    rw [Label.half_evaluate _ (even_arm x y z h.1)]
    change 0 ≤ (sub (x.add y) z).evaluate a b / 2
    exact Int.ediv_nonneg hm (by norm_num)
  · have hm := hA a ha' (sub (y.add z) x) (by simp [arms])
    rw [Label.half_evaluate _ (even_arm y z x hy)]
    change 0 ≤ (sub (y.add z) x).evaluate a b / 2
    exact Int.ediv_nonneg hm (by norm_num)
  · have hm := hA a ha' (sub (x.add z) y) (by simp [arms])
    rw [Label.half_evaluate _ (even_arm x z y hz)]
    change 0 ≤ (sub (x.add z) y).evaluate a b / 2
    exact Int.ediv_nonneg hm (by norm_num)

def Input.Admitted (s : Input) : Prop :=
  triangleAccepted s.a s.b s.i ∧ triangleAccepted s.c s.d s.i ∧
  triangleAccepted s.a s.d s.j ∧ triangleAccepted s.b s.c s.j

/-- Lexicographic max/min, initialized at the first actual face, as in Python. -/
def maxLabel (x y : Label) : Label := by
  classical
  exact if (sub y x).LexNonnegative then y else x

def minLabel (x y : Label) : Label := by
  classical
  exact if (sub y x).LexNonnegative then x else y

def selectedLow (s : Input) : Label :=
  s.low.tail.foldl maxLabel (s.low.headD (Label.constant 0))
def selectedHigh (s : Input) : Label :=
  s.high.tail.foldl minLabel (s.high.headD (Label.constant 0))

private theorem constant_span (hi lo : Label)
    (h : hi.a = lo.a ∧ hi.b = lo.b ∧ 0 ≤ hi.c-lo.c) :
    hi = lo.add (Label.constant (hi.c-lo.c).toNat) := by
  rcases hi with ⟨ha,hb,hc⟩
  rcases lo with ⟨la,lb,lc⟩
  simp only [Label.add, Label.constant] at *
  rcases h with ⟨h1,h2,h3⟩
  congr 1 <;> omega

/-- The checks are finite. The membership/order checks certify the selected
extrema; the last check requires a finite nonnegative constant span. -/
def checkBounds (s : Input) : Option (Bounds s) := by
  classical
  let lo := selectedLow s
  let hi := selectedHigh s
  if hmem : lo ∈ s.low ∧ hi ∈ s.high then
    if horder : (∀ l ∈ s.low, (sub lo l).LexNonnegative) ∧
        (∀ h ∈ s.high, (sub h hi).LexNonnegative) then
      if hspan : hi.a = lo.a ∧ hi.b = lo.b ∧ 0 ≤ hi.c-lo.c then
        exact some {
          lo := lo, hi := hi, lo_mem := hmem.1, hi_mem := hmem.2,
          lower := horder.1, upper := horder.2,
          count := (hi.c-lo.c).toNat,
          span := constant_span hi lo ⟨hspan.1,hspan.2.1,hspan.2.2⟩ }
      else exact none
    else exact none
  else exact none

/-- Rat.value tests acceptance after summand assembly. Intermediate unbalanced
factorial lists are deliberately allowed. -/
def ProgramAccepted (p : Program) : Prop :=
  p.parity.SignAccepted ∧ AffineRat.Balanced p.facts ∧
  ∀ l ∈ p.facts.support, l.LexNonnegative

def recouple {K : Type*} [Field K] (s : Input) (A u v : Kˣ) : Except String K := by
  classical
  exact if s.Admitted then
    match checkBounds s with
    | none => .error "unsupported affine Racah interval"
    | some r => if s.EvenFaces ∧ ∀ p ∈ programs s r, ProgramAccepted p then
        .ok (value s r A u v)
      else .error "unsupported affine Racah factorials"
  else .ok 0

theorem recouple_zero {K : Type*} [Field K] (s : Input) (A u v : Kˣ)
    (h : ¬ s.Admitted) : recouple s A u v = .ok 0 := by
  classical
  simp [recouple,h]

theorem recouple_interval_rejected {K : Type*} [Field K] (s : Input) (A u v : Kˣ)
    (h : s.Admitted) (hr : checkBounds s = none) :
    recouple s A u v = .error "unsupported affine Racah interval" := by
  classical
  simp [recouple,h,hr]

/-- Acceptance provides exactly the scalar proved in AffineRacah; it does
not erase rejected intervals or silently substitute a zero coefficient. -/
theorem recouple_accepted {K : Type*} [Field K] (s : Input) (r : Bounds s) (A u v : Kˣ)
    (h : s.Admitted) (hr : checkBounds s = some r)
    (he : s.EvenFaces) (hp : ∀ p ∈ programs s r, ProgramAccepted p) :
    recouple s A u v = .ok (value s r A u v) := by
  classical
  have haccept : s.EvenFaces ∧ ∀ p ∈ programs s r, ProgramAccepted p := ⟨he,hp⟩
  unfold recouple
  rw [if_pos h, hr]
  exact if_pos haccept

/-- The checked runtime boundary and the complete affine sum specialize to
exactly the same integer recoupling coefficient. -/
theorem checked_specialize {K : Type*} [Field K]
    (s : Input) (r : Bounds s) (a b : ℤ) (A : Kˣ)
    (ha : s.Admitted) (hr : checkBounds s = some r)
    (hp : ∀ p ∈ programs s r, ProgramAccepted p)
    (he : s.EvenFaces) (hn : ∀ l ∈ s.colors, 0 ≤ l.evaluate a b)
    (hch : r.Chamber a b)
    (ht1 : TriangleAt s.a s.b s.i a b) (ht2 : TriangleAt s.c s.d s.i a b)
    (ht3 : TriangleAt s.a s.d s.j a b) (ht4 : TriangleAt s.b s.c s.j a b)
    (hq : ∀ n, quantumFactorial A n ≠ 0)
    (hden : (A:K)^2-(A:K)^(-2:ℤ) ≠ 0)
    (horders : ∀ p ∈ programs s r, ∀ l ∈ p.facts.support, 0 ≤ l.evaluate a b)
    (hf : ∀ n : ℕ, 1 ≤ n → balanced A n ≠ 0) :
    recouple s A (A^a) (A^b) = .ok (Engine.recouple (A:K)
      (natAt s.a a b) (natAt s.b a b) (natAt s.i a b)
      (natAt s.c a b) (natAt s.d a b) (natAt s.j a b)) := by
  rw [recouple_accepted s r A _ _ ha hr he hp]
  rw [value_specialize s r a b A he hn hch ht1 ht2 ht3 ht4 hq hden
    (fun p hm => (hp p hm).1) (fun p hm => (hp p hm).2.1) horders hf]

end
end JonesRec.SkeinUV.AffineRacah
#print axioms JonesRec.SkeinUV.AffineRacah.recouple_accepted
#print axioms JonesRec.SkeinUV.AffineRacah.recouple_interval_rejected

#print axioms JonesRec.SkeinUV.AffineRacah.checked_specialize

#print axioms JonesRec.SkeinUV.AffineRacah.triangle_eventually
