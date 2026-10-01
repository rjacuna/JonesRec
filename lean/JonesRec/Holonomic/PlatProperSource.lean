import JonesRec.Holonomic.PlatProperAtoms
import JonesRec.Ore.PlatSource

/-! Exact path-history expansion of the full plat word. The number of
history coordinates is the word length, independent of color. -/
namespace JonesRec.Holonomic.PlatProperSource
open JonesRec.Engine JonesRec.Engine.Plat JonesRec.Ore
noncomputable section
variable {K : Type*} [Field K] [DecidableEq K]

omit [DecidableEq K] in
theorem sum_flatMap {α : Type*} (l : List α) (f : α → List K) :
    (l.flatMap f).sum = (l.map fun a => (f a).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

def histories (n : ℕ) : List ℤ → List ℕ → List (List ℕ)
  | [], _ => [[]]
  | l::w, p => (chY (lab p (l.natAbs-1)) n (lab p (l.natAbs+1))).flatMap fun y =>
      (histories n w (p.set l.natAbs y)).map (fun h => y::h)

def historyEnd : List ℤ → List ℕ → List ℕ → List ℕ
  | l::w, p, y::h => historyEnd w (p.set l.natAbs y) h
  | _, p, _ => p

def historyFactor (A : K) (n : ℕ) : List ℤ → List ℕ → List ℕ → K
  | l::w, p, y::h => historyFactor A n w (p.set l.natAbs y) h *
      blk A (lab p (l.natAbs-1)) n (lab p (l.natAbs+1)) (decide (0<l)) y (lab p l.natAbs)
  | _, _, _ => 1

def historyBlocks (A : K) (n : ℕ) : List ℤ → List ℕ → List ℕ → List K
  | l::w, p, y::h =>
      blk A (lab p (l.natAbs-1)) n (lab p (l.natAbs+1)) (decide (0<l)) y (lab p l.natAbs) ::
        historyBlocks A n w (p.set l.natAbs y) h
  | _, _, _ => []

omit [DecidableEq K] in
theorem historyFactor_eq_product (A : K) (n : ℕ) (w : List ℤ) (p h : List ℕ) :
    historyFactor A n w p h = (historyBlocks A n w p h).prod := by
  induction w generalizing p h with
  | nil => simp [historyFactor, historyBlocks]
  | cons l w ih =>
    cases h with
    | nil => simp [historyFactor, historyBlocks]
    | cons y h => simp [historyFactor, historyBlocks, ih, mul_comm]

omit [DecidableEq K] in
theorem historyBlocks_length (A : K) (n : ℕ) (w : List ℤ) (p h : List ℕ)
    (hl : h.length = w.length) : (historyBlocks A n w p h).length = w.length := by
  induction w generalizing p h with
  | nil => simp [historyBlocks]
  | cons l w ih =>
    cases h with
    | nil => simp at hl
    | cons y h =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
      simp [historyBlocks, ih _ _ hl]

theorem histories_length (n : ℕ) (w : List ℤ) (p h : List ℕ)
    (hh : h ∈ histories n w p) : h.length = w.length := by
  induction w generalizing p h with
  | nil => simp [histories] at hh; subst h; rfl
  | cons l w ih =>
    simp only [histories, List.mem_flatMap, List.mem_map] at hh
    obtain ⟨y,hy,h,hh,rfl⟩ := hh
    simp [ih _ _ hh]

theorem foldr_history (A : K) (n : ℕ) (w : List ℤ) (V : List ℕ → K) (p : List ℕ) :
    w.foldr (fun l W => PlatSource.step A n W l) V p =
      ((histories n w p).map fun h => V (historyEnd w p h) * historyFactor A n w p h).sum := by
  induction w generalizing p with
  | nil => simp [histories, historyEnd, historyFactor]
  | cons l w ih =>
    simp only [List.foldr_cons, PlatSource.step, histories, List.map_flatMap, sum_flatMap]
    congr 1
    apply List.map_congr_left
    intro y hy
    rw [ih]
    simp only [List.map_map]
    rw [← List.sum_map_mul_right]
    congr 1
    apply List.map_congr_left
    intro h hh
    simp only [Function.comp_apply, historyEnd, historyFactor]
    ring

theorem foldl_history (A : K) (n : ℕ) (w : List ℤ) (V : List ℕ → K) (p : List ℕ) :
    w.foldl (PlatSource.step A n) V p =
      ((histories n w.reverse p).map fun h =>
        V (historyEnd w.reverse p h) * historyFactor A n w.reverse p h).sum := by
  rw [← List.foldr_reverse]
  exact foldr_history A n w.reverse V p

def cupGuard : List ℕ → List ℕ → Bool
  | [], p => decide (p = [0])
  | m::plan, p => decide (lab p (m+2) = lab p m) && cupGuard plan (delPath m p)

def cupFactors (A : K) (n : ℕ) : List ℕ → List ℕ → List K
  | [], _ => []
  | m::plan, p => cupAmp A n (lab p m) (lab p (m+1)) :: cupFactors A n plan (delPath m p)

omit [DecidableEq K] in
theorem cupFactors_length (A : K) (n : ℕ) (plan p : List ℕ) :
    (cupFactors A n plan p).length = plan.length := by
  induction plan generalizing p with
  | nil => rfl
  | cons m plan ih => simp [cupFactors, ih]

omit [DecidableEq K] in
theorem cupVec_eq_product (A : K) (n : ℕ) (plan p : List ℕ) :
    cupVec A n plan p = if cupGuard plan p then (cupFactors A n plan p).prod else 0 := by
  induction plan generalizing p with
  | nil => simp [cupVec, cupGuard, cupFactors]
  | cons m plan ih =>
    simp only [cupVec, cupGuard, cupFactors, List.prod_cons, ih]
    by_cases h : lab p (m+2) = lab p m
    · simp [h]
    · simp [h]

def cupProduct (A : K) (n : ℕ) (plan p : List ℕ) : K :=
  if cupGuard plan p then (cupFactors A n plan p).prod else 0

omit [DecidableEq K] in
theorem cupAmp_eq_finsum (A : K) (n x y : ℕ) :
    cupAmp A n x y = ∑ᶠ k : ℤ,
      wE A x n x 0 * PlatProperAtoms.recoupleProperSummand A x n y n x 0 k * dY A x n x y := by
  rw [cupAmp, PlatProperAtoms.recouple_eq_finsum_proper]
  simp only [mul_finsum, finsum_mul]

/-- Complete word and both cup vectors expanded into path histories and
finite products. Every history has |word| slots and each cup vector has
|plan| factors; neither number grows with color. -/
def closureHistory (A : K) (P : Engine.Plat) (n : ℕ) : K :=
  ((paths n (2*P.b)).map fun p =>
    ((histories n P.word.reverse p).map fun h =>
      cupProduct A n (cupPlan (2*P.b) P.top) p * metric A n (2*P.b) p *
      cupProduct A n (cupPlan (2*P.b) P.bot) (historyEnd P.word.reverse p h) *
      historyFactor A n P.word.reverse p h).sum).sum

theorem closureHistory_eq (A : K) (P : Engine.Plat) (n : ℕ) :
    closureHistory A P n = PlatSource.closureSum A P n := by
  unfold closureHistory PlatSource.closureSum
  congr 1
  apply List.map_congr_left
  intro p hp
  rw [foldl_history]
  simp only [cupVec_eq_product, cupProduct]
  rw [← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro h hh
  ring

def jonesHistory (A : K) (P : Engine.Plat) (n : ℕ) : K :=
  let wr := platWrithe P
  let J := closureHistory A P n * A ^ (-(wr * n * (n+2)))
  (if ((n : ℤ)*(wr+1)) % 2 = 0 then J else -J) / Engine.qint A (n+1)

theorem jonesHistory_eq (A : K) (P : Engine.Plat) (n : ℕ) :
    jonesHistory A P n = PlatSource.jonesSum A P n := by
  simp only [jonesHistory, PlatSource.jonesSum, closureHistory_eq]

/-- The outer summation coordinates have fixed arity for a presentation,
although their admissible ranges depend on the color. -/
theorem outer_coordinate_count (P : Engine.Plat) (n : ℕ) (p h : List ℕ)
    (hp : p ∈ paths n (2*P.b)) (hh : h ∈ histories n P.word.reverse p) :
    p.length + h.length = 2*P.b+1+P.word.length := by
  have hpl := ((mem_paths n (2*P.b) p).mp hp).1
  have hhl := histories_length n P.word.reverse p h hh
  simp only [List.length_reverse] at hhl
  omega

omit [DecidableEq K] in
theorem cup_factor_count (A : K) (P : Engine.Plat) (hP : IsPlat P) (n : ℕ) (p p' : List ℕ) :
    (cupFactors A n (cupPlan (2*P.b) P.top) p).length +
      (cupFactors A n (cupPlan (2*P.b) P.bot) p').length = 2*P.b := by
  rcases hP with ⟨hb, hw, hbot, htop⟩
  have hbl := (cupPlan_spec hbot).2.2
  have htl := (cupPlan_spec htop).2.2
  rw [cupFactors_length, cupFactors_length]
  omega

#print axioms foldl_history
#print axioms cupVec_eq_product
#print axioms jonesHistory_eq
end
end JonesRec.Holonomic.PlatProperSource
