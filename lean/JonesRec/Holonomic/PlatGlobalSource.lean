import JonesRec.Holonomic.PlatOuterLattice
import JonesRec.Holonomic.PlatMixedFactors

/-! One fixed-coordinate source for the full arbitrary plat closure.
Every coordinate count depends only on the plat presentation. -/
namespace JonesRec.Holonomic.PlatGlobalSource
open Engine Engine.Plat PlatProperSource PlatProperFlat PlatWordFlat PlatBlockFlat
open PlatOuterLattice FixedListSum FiniteContraction PlatMixedFactors
noncomputable section
variable {K : Type*} [Field K]

def castTuple {α : Type*} {a b : ℕ} (h : a=b) (x : Fin b → α) : Fin a → α :=
  fun i => x (Fin.cast h i)

theorem finsum_castTuple {α : Type*} {a b : ℕ} (h : a=b) (f : (Fin a → α) → K) :
    (∑ᶠ x, f x) = ∑ᶠ x : Fin b → α, f (castTuple h x) := by
  subst b
  rfl

theorem finiteSupport_castTuple {α : Type*} {a b : ℕ} (h : a=b) (f : (Fin a → α) → K)
    (hf : Function.HasFiniteSupport f) : Function.HasFiniteSupport (fun x => f (castTuple h x)) := by
  subst b
  exact hf

def cupTerm (A : K) (n : ℕ) (plan p : List ℕ) (t : Fin plan.length → ℤ) : K :=
  if cupGuard plan p then
    ∏ j : Fin plan.length,
      let xy := (cupSlots plan p).getD j.val (0,0)
      cupMixedSummand A n xy.1 xy.2 (t j)
  else 0

theorem cupTerm_finiteSupport (A : K) (hq : ∀ m : ℕ, QSeries.qn (A^2) (m+1) ≠ 0)
    (n : ℕ) (plan p : List ℕ) : Function.HasFiniteSupport (cupTerm A n plan p) := by
  by_cases h : cupGuard plan p = true
  · have he : cupTerm A n plan p = fun t : Fin plan.length → ℤ => ∏ j,
        let xy := (cupSlots plan p).getD j.val (0,0)
        cupMixedSummand A n xy.1 xy.2 (t j) := by
      funext t; simp only [cupTerm,h,if_true]
    rw [he]
    exact product_finiteSupport _ (fun j => cupMixedSummand_finiteSupport A hq n _ _)
  · have he : cupTerm A n plan p = fun _ => 0 := by funext t; simp [cupTerm,h]
    rw [he]
    simp [Function.HasFiniteSupport]

theorem cupVec_eq_finsum (A : K) (hq : ∀ m : ℕ, QSeries.qn (A^2) (m+1) ≠ 0)
    (n : ℕ) (plan p : List ℕ) : cupVec A n plan p = ∑ᶠ t, cupTerm A n plan p t := by
  have hl : List.ofFn (fun j : Fin plan.length => (cupSlots plan p).getD j.val (0,0)) = cupSlots plan p := by
    generalize hs : cupSlots plan p = slots
    have hlen : slots.length = plan.length := by rw [← hs]; exact cupSlots_length plan p
    rw [← hlen]
    convert List.ofFn_get slots using 1
    congr 1
    funext j
    simp [List.getD_eq_getElem?_getD]
  have hp := congrArg (fun l : List (ℕ × ℕ) => (l.map (fun xy => cupAmp A n xy.1 xy.2)).prod) hl
  simp only [List.map_ofFn, List.prod_ofFn] at hp
  rw [cupVec_eq_product, cupFactors_eq_slots, ← hp]
  by_cases h : cupGuard plan p = true
  · simp only [cupTerm,h,if_true]
    simp_rw [cupAmp_eq_finsum_mixed A hq]
    exact product_finsum _ (fun j => cupMixedSummand_finiteSupport A hq n _ _)
  · simp [cupTerm,h]

def wordTerm (A : K) (n : ℕ) (w : List ℤ) (p : List ℕ)
    (h : Fin w.length → ℤ) (t : Fin w.length → ℤ × ℤ × ℤ) : K :=
  wordTupleTerm A n w p (decode h)
    (castTuple (historySlots_length w p (decode h) (decode_length h)) t)

theorem wordTerm_finiteSupport (A : K) (n : ℕ) (w : List ℤ) (p : List ℕ)
    (h : Fin w.length → ℤ) : Function.HasFiniteSupport (wordTerm A n w p h) :=
  finiteSupport_castTuple (historySlots_length w p (decode h) (decode_length h))
    (wordTupleTerm A n w p (decode h)) (wordTupleTerm_finiteSupport A n w p (decode h))

theorem historyFactor_eq_finsum (A : K) (n : ℕ) (w : List ℤ) (p : List ℕ)
    (h : Fin w.length → ℤ) :
    historyFactor A n w p (decode h) = ∑ᶠ t, wordTerm A n w p h t := by
  rw [historyFactor_eq_tuple_sum]
  exact finsum_castTuple _ _

abbrev Internal (P : Engine.Plat) :=
  (Fin (cupPlan (2*P.b) P.top).length → ℤ) ×
  (Fin (cupPlan (2*P.b) P.bot).length → ℤ) ×
  (Fin P.word.reverse.length → ℤ × ℤ × ℤ)

def internalTerm (A : K) (P : Engine.Plat) (n : ℕ) (p : List ℕ)
    (h : Fin P.word.reverse.length → ℤ) (t : Internal P) : K :=
  cupTerm A n (cupPlan (2*P.b) P.top) p t.1 * metricMixed A n (2*P.b) p *
  cupTerm A n (cupPlan (2*P.b) P.bot) (historyEnd P.word.reverse p (decode h)) t.2.1 *
  wordTerm A n P.word.reverse p h t.2.2

theorem internalTerm_finiteSupport (A : K) (hq : ∀ m : ℕ, QSeries.qn (A^2) (m+1) ≠ 0)
    (P : Engine.Plat) (n : ℕ) (p : List ℕ) (h : Fin P.word.reverse.length → ℤ) :
    Function.HasFiniteSupport (internalTerm A P n p h) := by
  have ht := cupTerm_finiteSupport A hq n (cupPlan (2*P.b) P.top) p
  have hb := cupTerm_finiteSupport A hq n (cupPlan (2*P.b) P.bot)
    (historyEnd P.word.reverse p (decode h))
  have hw := wordTerm_finiteSupport A n P.word.reverse p h
  have hf := separated_product_finiteSupport _ _ ht (separated_product_finiteSupport _ _ hb hw)
  have he : internalTerm A P n p h = fun t : Internal P =>
      (cupTerm A n (cupPlan (2*P.b) P.top) p t.1 *
      (cupTerm A n (cupPlan (2*P.b) P.bot) (historyEnd P.word.reverse p (decode h)) t.2.1 *
      wordTerm A n P.word.reverse p h t.2.2)) * metricMixed A n (2*P.b) p := by
    funext t; unfold internalTerm; ring
  rw [he]
  exact hf.mul_left _

theorem closureWeight_eq_finsum (A : K) (hq : ∀ m : ℕ, QSeries.qn (A^2) (m+1) ≠ 0)
    (P : Engine.Plat) (n : ℕ) (p : List ℕ) (hp : AP n (2*P.b) p)
    (h : Fin P.word.reverse.length → ℤ) :
    closureWeight A P n p (decode h) = ∑ᶠ t, internalTerm A P n p h t := by
  have ht := cupTerm_finiteSupport A hq n (cupPlan (2*P.b) P.top) p
  have hb := cupTerm_finiteSupport A hq n (cupPlan (2*P.b) P.bot)
    (historyEnd P.word.reverse p (decode h))
  have hw := wordTerm_finiteSupport A n P.word.reverse p h
  have he : internalTerm A P n p h = fun t : Internal P =>
      (cupTerm A n (cupPlan (2*P.b) P.top) p t.1 *
      (cupTerm A n (cupPlan (2*P.b) P.bot) (historyEnd P.word.reverse p (decode h)) t.2.1 *
      wordTerm A n P.word.reverse p h t.2.2)) * metricMixed A n (2*P.b) p := by
    funext t; unfold internalTerm; ring
  rw [he, ← finsum_mul, ← mul_finsums _ _ ht (separated_product_finiteSupport _ _ hb hw),
    ← mul_finsums _ _ hb hw, ← cupVec_eq_finsum A hq, ← cupVec_eq_finsum A hq,
    ← historyFactor_eq_finsum, ← metric_eq_mixed A hq _ _ _ hp]
  unfold closureWeight cupProduct
  simp only [← cupVec_eq_product]
  ring

/-- A finite guard with finite fibers gives a finite joint source support. -/
theorem guarded_joint_finiteSupport {α β : Type*} (g : α → Prop) [DecidablePred g]
    (hg : Set.Finite {a | g a}) (f : α → β → K)
    (hf : ∀ a, g a → Function.HasFiniteSupport (f a)) :
    Function.HasFiniteSupport (fun p : α × β => if g p.1 then f p.1 p.2 else 0) := by
  apply (hg.biUnion (fun a ha => (hf a ha).image (fun b => (a,b)))).subset
  intro p hp
  have hga : g p.1 := by
    by_contra hn
    exact hp (by simp [hn])
  have hfb : p.2 ∈ Function.support (f p.1) := by
    intro hz
    exact hp (by simp [hga,hz])
  simp only [Set.mem_iUnion, Set.mem_image]
  exact ⟨p.1,hga,p.2,hfb,rfl⟩

abbrev PathIndex (P : Engine.Plat) := Fin (2*P.b+1) → ℤ
abbrev HistoryIndex (P : Engine.Plat) := Fin P.word.reverse.length → ℤ
abbrev Coordinates (P : Engine.Plat) := PathIndex P × HistoryIndex P × Internal P

abbrev historyDomain (P : Engine.Plat) (n : ℕ) (p : PathIndex P) (h : HistoryIndex P) : Prop :=
  (∀ i, 0 ≤ h i) ∧ historyGuardZ n P.word.reverse (List.ofFn p) (List.ofFn h)

local instance (P : Engine.Plat) (n : ℕ) (p : PathIndex P) : DecidablePred (historyDomain P n p) :=
  Classical.decPred _

def source (A : K) (P : Engine.Plat) (n : ℕ) (z : Coordinates P) : K :=
  if pathGuard n (2*P.b) z.1 then
    if historyDomain P n z.1 z.2.1 then internalTerm A P n (decode z.1) z.2.1 z.2.2 else 0
  else 0

theorem pathDomain_finite (P : Engine.Plat) (n : ℕ) :
    Set.Finite {p : PathIndex P | pathGuard n (2*P.b) p} := by
  have h := path_lattice_finiteSupport (K := ℚ) n (2*P.b) (fun _ => 1)
  apply Set.Finite.subset h
  intro p hp
  change pathGuard n (2*P.b) p at hp
  simpa [Function.mem_support, pathGuard] using hp

theorem historyDomain_finite (P : Engine.Plat) (n : ℕ) (p : PathIndex P)
    (hp : pathGuard n (2*P.b) p) : Set.Finite {h : HistoryIndex P | historyDomain P n p h} := by
  have h := history_lattice_finiteSupport (K := ℚ) n P.word.reverse p hp.1 (fun _ => 1)
  apply Set.Finite.subset h
  intro z hz
  change historyDomain P n p z at hz
  simp [Function.mem_support, historyDomain] at hz ⊢
  exact hz

theorem source_finiteSupport (A : K) (hq : ∀ m : ℕ, QSeries.qn (A^2) (m+1) ≠ 0)
    (P : Engine.Plat) (n : ℕ) : Function.HasFiniteSupport (source A P n) := by
  exact guarded_joint_finiteSupport (pathGuard n (2*P.b)) (pathDomain_finite P n)
    (fun p (z : HistoryIndex P × Internal P) =>
      if historyDomain P n p z.1 then internalTerm A P n (decode p) z.1 z.2 else 0)
    (fun p hp => guarded_joint_finiteSupport (historyDomain P n p) (historyDomain_finite P n p hp)
      (fun h t => internalTerm A P n (decode p) h t)
      (fun h _ => internalTerm_finiteSupport A hq P n (decode p) h))

/-- Full arbitrary-plat presentation theorem. The joint index type is fixed
by P, all support is proved, and every original path/cup/history guard remains. -/
theorem closure_eq_source [DecidableEq K] (A : K)
    (hq : ∀ m : ℕ, QSeries.qn (A^2) (m+1) ≠ 0) (P : Engine.Plat) (n : ℕ) :
    JonesRec.Ore.PlatSource.closureSum A P n = ∑ᶠ z : Coordinates P, source A P n z := by
  rw [closure_eq_affine_lattice, finsum_curry _ (source_finiteSupport A hq P n)]
  apply finsum_congr
  intro p
  by_cases hp : pathGuard n (2*P.b) p
  · simp only [source]
    simp only [if_pos hp]
    have hf := guarded_joint_finiteSupport (historyDomain P n p)
      (historyDomain_finite P n p hp)
      (fun h t => internalTerm A P n (decode p) h t)
      (fun h _ => internalTerm_finiteSupport A hq P n (decode p) h)
    rw [finsum_curry _ hf]
    apply finsum_congr
    intro h
    by_cases hh : historyDomain P n p h
    · simp only [if_pos hh]
      exact closureWeight_eq_finsum A hq P n (decode p)
        ((mem_paths n (2*P.b) _).mp ((pathGuard_iff n (2*P.b) p).mp hp).2) h
    · simp only [if_neg hh, finsum_zero]
  · simp [source,hp]

def coordinateCount (P : Engine.Plat) : ℕ :=
  (2*P.b+1) + P.word.reverse.length + (cupPlan (2*P.b) P.top).length +
    (cupPlan (2*P.b) P.bot).length + 3*P.word.reverse.length

theorem coordinateCount_eq (P : Engine.Plat) (hP : IsPlat P) :
    coordinateCount P = 4*P.b+1+4*P.word.length := by
  have h := cup_factor_count (K := ℚ) 1 P hP 0 [] []
  simp only [cupFactors_length] at h
  simp only [coordinateCount, List.length_reverse]
  omega

def framing (A : K) (P : Engine.Plat) (n : ℕ) : K :=
  (if ((n : ℤ)*(platWrithe P+1)) % 2 = 0 then A^(-(platWrithe P*n*(n+2)))
    else -A^(-(platWrithe P*n*(n+2)))) / Engine.qint A (n+1)

def jonesSource (A : K) (P : Engine.Plat) (n : ℕ) (z : Coordinates P) : K :=
  framing A P n * source A P n z

theorem jonesSource_finiteSupport (A : K) (hq : ∀ m : ℕ, QSeries.qn (A^2) (m+1) ≠ 0)
    (P : Engine.Plat) (n : ℕ) : Function.HasFiniteSupport (jonesSource A P n) :=
  (source_finiteSupport A hq P n).mul_right _

theorem jones_eq_source [DecidableEq K] (A : K)
    (hq : ∀ m : ℕ, QSeries.qn (A^2) (m+1) ≠ 0) (P : Engine.Plat) (n : ℕ) :
    JonesRec.Ore.PlatSource.jonesSum A P n = ∑ᶠ z : Coordinates P, jonesSource A P n z := by
  simp only [jonesSource, ← mul_finsum, ← closure_eq_source A hq P n]
  unfold JonesRec.Ore.PlatSource.jonesSum framing
  dsimp only
  split_ifs <;> ring

#print axioms coordinateCount_eq
#print axioms jones_eq_source
#print axioms source_finiteSupport
#print axioms closure_eq_source

end
end JonesRec.Holonomic.PlatGlobalSource
