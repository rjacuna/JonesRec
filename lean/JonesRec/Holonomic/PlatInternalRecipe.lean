import JonesRec.Holonomic.PlatGlobalRecipe
import JonesRec.Holonomic.BlockFactorRecipe
import JonesRec.Holonomic.TwistRecipe
import JonesRec.Holonomic.GuardedBlockTwistRecipe
import JonesRec.Holonomic.MixedRecipe
import JonesRec.Holonomic.JonesFramingRecipe

/-! Assembly of the actual plat's internal factors into explicit recipes. -/
namespace JonesRec.Holonomic.PlatInternalRecipe
open FactorialRecipe PlatResidueRecipe RecoupleRecipe PlatGlobalRecipe
open PlatProperAtoms PlatProperFlat PlatMixedFactors PlatProperSource PlatOuterLattice Engine.Plat
noncomputable section
open scoped Classical
variable {K : Type*} [Field K] {r : ℕ}

theorem domain_iff_adm (a b c : ℤ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) :
    AdmissibleRecipe.domain a b c ↔ Engine.adm a.toNat b.toNat c.toNat = true := by
  rw [Engine.adm_iff]
  unfold AdmissibleRecipe.domain
  omega

/-- The admissibility atoms in the cup recipe are exact support, rather than
an additional hypothesis: the actual recoupling summand vanishes off it. -/
theorem cup_compiled_actual (A : K)
    (hq : ∀ m : ℤ, 0 ≤ m → QSeries.qn (A^2) (m+1) ≠ 0)
    (n a b k : AffineIndex r) (ρ x : Index r)
    (hn : 0 ≤ n.eval (AffineIndex.residuePoint 2 ρ x))
    (ha : 0 ≤ a.eval (AffineIndex.residuePoint 2 ρ x))
    (hb : 0 ≤ b.eval (AffineIndex.residuePoint 2 ρ x)) :
    compiled (A^2) (AdmissibleRecipe.cup n a b k ρ) x =
      cupMixedSummand A (n.eval (AffineIndex.residuePoint 2 ρ x)).toNat
        (a.eval (AffineIndex.residuePoint 2 ρ x)).toNat
        (b.eval (AffineIndex.residuePoint 2 ρ x)).toNat (k.eval x) := by
  rw [AdmissibleRecipe.cup_compiled A hq]
  simp only [domain_iff_adm _ _ _ ha hn hb, domain_iff_adm _ _ _ hb hn ha]
  rw [← cupSlotSummand_eq_mixed_all A (fun m => hq m (by omega))]
  by_cases h1 : Engine.adm (a.eval (AffineIndex.residuePoint 2 ρ x)).toNat
      (n.eval (AffineIndex.residuePoint 2 ρ x)).toNat
      (b.eval (AffineIndex.residuePoint 2 ρ x)).toNat = true
  · by_cases h2 : Engine.adm (b.eval (AffineIndex.residuePoint 2 ρ x)).toNat
        (n.eval (AffineIndex.residuePoint 2 ρ x)).toNat
        (a.eval (AffineIndex.residuePoint 2 ρ x)).toNat = true
    · simp only [h1,h2,and_self,if_true]
    · have h2' : ¬Engine.adm (n.eval (AffineIndex.residuePoint 2 ρ x)).toNat
          (a.eval (AffineIndex.residuePoint 2 ρ x)).toNat
          (b.eval (AffineIndex.residuePoint 2 ρ x)).toNat = true := by
        intro h; apply h2; rw [Engine.adm_iff] at h ⊢; omega
      simp [h2, h2', cupSlotSummand, recoupleProperSummand]
  · simp [h1, cupSlotSummand, recoupleProperSummand]

#print axioms cup_compiled_actual

theorem list_label_nonnegative (p : List (AffineIndex r)) (ρ x : Index r)
    (hp : ∀ a ∈ p, 0 ≤ a.eval (AffineIndex.residuePoint 2 ρ x)) (j : ℕ) :
    0 ≤ (PlatAffineSelectors.label p j).eval (AffineIndex.residuePoint 2 ρ x) := by
  by_cases hj : j < p.length
  · have hmem := List.getElem_mem (l := p) (n := j) hj
    simpa [PlatAffineSelectors.label, List.getD_eq_getElem?_getD, hj] using hp p[j] hmem
  · simp [PlatAffineSelectors.label, List.getD_eq_getElem?_getD, hj]

theorem delete_nonnegative (p : List (AffineIndex r)) (ρ x : Index r)
    (hp : ∀ a ∈ p, 0 ≤ a.eval (AffineIndex.residuePoint 2 ρ x)) (m : ℕ) :
    ∀ a ∈ PlatAffineSelectors.delete m p, 0 ≤ a.eval (AffineIndex.residuePoint 2 ρ x) := by
  intro a ha
  simp only [PlatAffineSelectors.delete, List.mem_append] at ha
  rcases ha with ha | ha
  · exact hp a (List.mem_of_mem_take ha)
  · exact hp a (List.mem_of_mem_drop ha)

theorem cups_nonnegative (plan : List ℕ) (p : List (AffineIndex r)) (ρ x : Index r)
    (hp : ∀ a ∈ p, 0 ≤ a.eval (AffineIndex.residuePoint 2 ρ x)) :
    ∀ ab ∈ PlatAffineSelectors.cups plan p,
      0 ≤ ab.1.eval (AffineIndex.residuePoint 2 ρ x) ∧
      0 ≤ ab.2.eval (AffineIndex.residuePoint 2 ρ x) := by
  induction plan generalizing p with
  | nil => simp [PlatAffineSelectors.cups]
  | cons m plan ih =>
    intro ab hab
    simp only [PlatAffineSelectors.cups, List.mem_cons] at hab
    rcases hab with rfl | hab
    · exact ⟨list_label_nonnegative p ρ x hp m,list_label_nonnegative p ρ x hp (m+1)⟩
    · exact ih _ (delete_nonnegative p ρ x hp m) ab hab

def cupForms (plan : List ℕ) (p : List (AffineIndex r)) (j : ℕ) :
    AffineIndex r × AffineIndex r :=
  (PlatAffineSelectors.cups plan p).getD j (constant 0,constant 0)

theorem cupForms_nonnegative (plan : List ℕ) (p : List (AffineIndex r)) (ρ x : Index r)
    (hp : ∀ a ∈ p, 0 ≤ a.eval (AffineIndex.residuePoint 2 ρ x)) (j : ℕ) :
    0 ≤ (cupForms plan p j).1.eval (AffineIndex.residuePoint 2 ρ x) ∧
    0 ≤ (cupForms plan p j).2.eval (AffineIndex.residuePoint 2 ρ x) := by
  by_cases hj : j < (PlatAffineSelectors.cups plan p).length
  · have hmem := List.getElem_mem (l := PlatAffineSelectors.cups plan p) (n := j) hj
    simpa [cupForms, List.getD_eq_getElem?_getD, hj] using cups_nonnegative plan p ρ x hp _ hmem
  · simp [cupForms, List.getD_eq_getElem?_getD, hj]

theorem cupForms_actual (plan : List ℕ) (p : List (AffineIndex r)) (ρ x : Index r) (j : ℕ) :
    ((cupForms plan p j).1.eval (AffineIndex.residuePoint 2 ρ x)).toNat =
      ((cupSlots plan (PlatAffineSelectors.evaluate p (AffineIndex.residuePoint 2 ρ x))).getD j (0,0)).1 ∧
    ((cupForms plan p j).2.eval (AffineIndex.residuePoint 2 ρ x)).toNat =
      ((cupSlots plan (PlatAffineSelectors.evaluate p (AffineIndex.residuePoint 2 ρ x))).getD j (0,0)).2 := by
  rw [← PlatAffineSelectors.cups_eval plan p]
  have hz : ((constant 0 : AffineIndex r).eval (AffineIndex.residuePoint 2 ρ x)).toNat = 0 := by simp
  have he : ((0,0) : ℕ × ℕ) =
      (fun ab : AffineIndex r × AffineIndex r =>
        ((ab.1.eval (AffineIndex.residuePoint 2 ρ x)).toNat,
         (ab.2.eval (AffineIndex.residuePoint 2 ρ x)).toNat)) (constant 0,constant 0) := by simp
  rw [he, List.getD_map]
  exact ⟨rfl,rfl⟩

def cupProductRecipe (n : AffineIndex r) (plan : List ℕ) (p : List (AffineIndex r))
    (k : Fin plan.length → AffineIndex r) (ρ : Index r) : Data r :=
  product (List.ofFn (fun j =>
    AdmissibleRecipe.cup n (cupForms plan p j.val).1 (cupForms plan p j.val).2 (k j) ρ))

theorem cupProduct_compiled (A : K)
    (hq : ∀ m : ℤ, 0 ≤ m → QSeries.qn (A^2) (m+1) ≠ 0)
    (n : AffineIndex r) (plan : List ℕ) (p : List (AffineIndex r))
    (k : Fin plan.length → AffineIndex r) (ρ x : Index r)
    (hn : 0 ≤ n.eval (AffineIndex.residuePoint 2 ρ x))
    (hp : ∀ a ∈ p, 0 ≤ a.eval (AffineIndex.residuePoint 2 ρ x)) :
    compiled (A^2) (cupProductRecipe n plan p k ρ) x =
      ∏ j : Fin plan.length,
        let xy := (cupSlots plan (PlatAffineSelectors.evaluate p
          (AffineIndex.residuePoint 2 ρ x))).getD j.val (0,0)
        cupMixedSummand A (n.eval (AffineIndex.residuePoint 2 ρ x)).toNat xy.1 xy.2 ((k j).eval x) := by
  simp only [cupProductRecipe, product_compiled, List.map_ofFn, List.prod_ofFn, Function.comp_def]
  apply Finset.prod_congr rfl
  intro j _
  rw [cup_compiled_actual A hq _ _ _ _ ρ x hn
    (cupForms_nonnegative plan p ρ x hp j.val).1 (cupForms_nonnegative plan p ρ x hp j.val).2]
  rw [(cupForms_actual plan p ρ x j.val).1,(cupForms_actual plan p ρ x j.val).2]

#print axioms cupProduct_compiled

theorem evaluate_cast (p : List (AffineIndex r)) (ρ x : Index r)
    (hp : ∀ a ∈ p, 0 ≤ a.eval (AffineIndex.residuePoint 2 ρ x)) :
    (PlatAffineSelectors.evaluate p (AffineIndex.residuePoint 2 ρ x)).map Int.ofNat =
      integerEvaluate p ρ x := by
  simp only [PlatAffineSelectors.evaluate, integerEvaluate, List.map_map]
  apply List.map_congr_left
  intro a ha
  exact Int.toNat_of_nonneg (hp a ha)

def cupTermRecipe (n : AffineIndex r) (plan : List ℕ) (p : List (AffineIndex r))
    (k : Fin plan.length → AffineIndex r) (ρ : Index r) : Data r :=
  mul (inequalities (cupMatchingAtoms ρ plan p)) (cupProductRecipe n plan p k ρ)

/-- The entire actual cup term, including its nested deletion/matching guard,
is one fixed recipe. No cup-admissibility assumptions remain. -/
theorem cupTerm_compiled (A : K)
    (hq : ∀ m : ℤ, 0 ≤ m → QSeries.qn (A^2) (m+1) ≠ 0)
    (n : AffineIndex r) (plan : List ℕ) (p : List (AffineIndex r))
    (k : Fin plan.length → AffineIndex r) (ρ x : Index r)
    (hn : 0 ≤ n.eval (AffineIndex.residuePoint 2 ρ x))
    (hp : ∀ a ∈ p, 0 ≤ a.eval (AffineIndex.residuePoint 2 ρ x)) :
    compiled (A^2) (cupTermRecipe n plan p k ρ) x =
      PlatGlobalSource.cupTerm A (n.eval (AffineIndex.residuePoint 2 ρ x)).toNat plan
        (PlatAffineSelectors.evaluate p (AffineIndex.residuePoint 2 ρ x))
        (fun j => (k j).eval x) := by
  rw [cupTermRecipe, compiled_mul, cupMatching_compiled (A^2) hq,
    cupProduct_compiled A hq n plan p k ρ x hn hp]
  have he : cupGuardZ plan (integerEvaluate p ρ x) ↔
      PlatProperSource.cupGuard plan
        (PlatAffineSelectors.evaluate p (AffineIndex.residuePoint 2 ρ x)) = true := by
    rw [← evaluate_cast p ρ x hp, cupGuardZ_cast]
  simp only [he, PlatGlobalSource.cupTerm]
  split_ifs <;> simp only [one_mul,zero_mul]

#print axioms cupTerm_compiled

theorem set_nonnegative (p : List (AffineIndex r)) (ρ x : Index r)
    (hp : ∀ a ∈ p, 0 ≤ a.eval (AffineIndex.residuePoint 2 ρ x))
    (y : AffineIndex r) (hy : 0 ≤ y.eval (AffineIndex.residuePoint 2 ρ x)) (m : ℕ) :
    ∀ a ∈ p.set m y, 0 ≤ a.eval (AffineIndex.residuePoint 2 ρ x) := by
  intro a ha
  rcases List.mem_or_eq_of_mem_set ha with ha | ha
  · exact hp a ha
  · simpa only [ha] using hy

theorem endPath_nonnegative (w : List ℤ) (p h : List (AffineIndex r)) (ρ x : Index r)
    (hp : ∀ a ∈ p, 0 ≤ a.eval (AffineIndex.residuePoint 2 ρ x))
    (hh : ∀ a ∈ h, 0 ≤ a.eval (AffineIndex.residuePoint 2 ρ x)) :
    ∀ a ∈ PlatAffineSelectors.endPath w p h, 0 ≤ a.eval (AffineIndex.residuePoint 2 ρ x) := by
  induction w generalizing p h with
  | nil => exact hp
  | cons l w ih =>
    cases h with
    | nil => exact hp
    | cons y h =>
      apply ih
      · exact set_nonnegative p ρ x hp y (hh y (by simp)) l.natAbs
      · intro a ha; exact hh a (by simp [ha])

def coreRecipe (P : Engine.Plat) (color : AffineIndex r)
    (p : Fin (2*P.b+1) → AffineIndex r)
    (h : Fin P.word.reverse.length → AffineIndex r)
    (top : Fin (cupPlan (2*P.b) P.top).length → AffineIndex r)
    (bot : Fin (cupPlan (2*P.b) P.bot).length → AffineIndex r) (ρ : Index r) : Data r :=
  product [cupTermRecipe color (cupPlan (2*P.b) P.top) (List.ofFn p) top ρ,
    MetricRecipe.recipe color (2*P.b) (List.ofFn p) ρ,
    cupTermRecipe color (cupPlan (2*P.b) P.bot)
      (PlatAffineSelectors.endPath P.word.reverse (List.ofFn p) (List.ofFn h)) bot ρ]

/-- The exact top cup, path metric, and bottom cup product of any plat.
The bottom labels are compiled from the entire word history. -/
theorem core_compiled (A : K)
    (hq : ∀ m : ℤ, 0 ≤ m → QSeries.qn (A^2) (m+1) ≠ 0)
    (P : Engine.Plat) (color : AffineIndex r)
    (p : Fin (2*P.b+1) → AffineIndex r)
    (h : Fin P.word.reverse.length → AffineIndex r)
    (top : Fin (cupPlan (2*P.b) P.top).length → AffineIndex r)
    (bot : Fin (cupPlan (2*P.b) P.bot).length → AffineIndex r) (ρ x : Index r)
    (hn : 0 ≤ color.eval (AffineIndex.residuePoint 2 ρ x))
    (hp : pathDomain (color.eval (AffineIndex.residuePoint 2 ρ x)) (2*P.b)
      (fun i => (p i).eval (AffineIndex.residuePoint 2 ρ x)))
    (hh : ∀ i, 0 ≤ (h i).eval (AffineIndex.residuePoint 2 ρ x)) :
    compiled (A^2) (coreRecipe P color p h top bot ρ) x =
      PlatGlobalSource.cupTerm A (color.eval (AffineIndex.residuePoint 2 ρ x)).toNat
        (cupPlan (2*P.b) P.top)
        (PlatAffineSelectors.evaluate (List.ofFn p) (AffineIndex.residuePoint 2 ρ x))
        (fun j => (top j).eval x) *
      metric A (color.eval (AffineIndex.residuePoint 2 ρ x)).toNat (2*P.b)
        (PlatAffineSelectors.evaluate (List.ofFn p) (AffineIndex.residuePoint 2 ρ x)) *
      PlatGlobalSource.cupTerm A (color.eval (AffineIndex.residuePoint 2 ρ x)).toNat
        (cupPlan (2*P.b) P.bot)
        (historyEnd P.word.reverse
          (PlatAffineSelectors.evaluate (List.ofFn p) (AffineIndex.residuePoint 2 ρ x))
          (PlatAffineSelectors.evaluate (List.ofFn h) (AffineIndex.residuePoint 2 ρ x)))
        (fun j => (bot j).eval x) := by
  have hpl : ∀ a ∈ List.ofFn p, 0 ≤ a.eval (AffineIndex.residuePoint 2 ρ x) := by
    simpa only [List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff] using hp.1
  have hhl : ∀ a ∈ List.ofFn h, 0 ≤ a.eval (AffineIndex.residuePoint 2 ρ x) := by
    simpa only [List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff] using hh
  have hm : compiled (A^2) (MetricRecipe.recipe color (2*P.b) (List.ofFn p) ρ) x =
      metric A (color.eval (AffineIndex.residuePoint 2 ρ x)).toNat (2*P.b)
        (PlatAffineSelectors.evaluate (List.ofFn p) (AffineIndex.residuePoint 2 ρ x)) := by
    apply MetricRecipe.recipe_compiled A (fun m => hq m (by omega)) _ _ _ ρ x hn
    · exact label_nonnegative p ρ x hp.1
    · have he : MetricRecipe.evaluatedPath (List.ofFn p) ρ x =
          FixedListSum.decode (fun i => (p i).eval (AffineIndex.residuePoint 2 ρ x)) := by
        simp [MetricRecipe.evaluatedPath, FixedListSum.decode, Function.comp_def]
      rw [he]
      apply (Engine.Plat.mem_paths _ _ _).mp
      apply ((pathGuard_iff _ _ _).mp ?_).2
      change pathDomain (↑((color.eval (AffineIndex.residuePoint 2 ρ x)).toNat) : ℤ) (2*P.b)
        (fun i => (p i).eval (AffineIndex.residuePoint 2 ρ x))
      simpa only [Int.toNat_of_nonneg hn] using hp
  simp only [coreRecipe, product_compiled, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil]
  rw [cupTerm_compiled A hq _ _ _ _ ρ x hn hpl, hm,
    cupTerm_compiled A hq _ _ _ _ ρ x hn (endPath_nonnegative _ _ _ ρ x hpl hhl)]
  rw [PlatAffineSelectors.endPath_eval]
  ring

#print axioms core_compiled

def guardedCoreRecipe (P : Engine.Plat) (color : AffineIndex r)
    (p : Fin (2*P.b+1) → AffineIndex r)
    (h : Fin P.word.reverse.length → AffineIndex r)
    (top : Fin (cupPlan (2*P.b) P.top).length → AffineIndex r)
    (bot : Fin (cupPlan (2*P.b) P.bot).length → AffineIndex r) (ρ : Index r) : Data r :=
  mul (outerRecipe P color p h ρ) (coreRecipe P color p h top bot ρ)

/-- Global assembly of all cups, metric, and outer domains in the actual
source. Only the crossing-word product remains to be compiled. -/
theorem source_eq_compiled_core_mul_word (A : K)
    (hq : ∀ m : ℤ, 0 ≤ m → QSeries.qn (A^2) (m+1) ≠ 0)
    (P : Engine.Plat) (n : ℕ) (color : AffineIndex r)
    (p : Fin (2*P.b+1) → AffineIndex r)
    (h : Fin P.word.reverse.length → AffineIndex r)
    (top : Fin (cupPlan (2*P.b) P.top).length → AffineIndex r)
    (bot : Fin (cupPlan (2*P.b) P.bot).length → AffineIndex r) (ρ x : Index r)
    (hn : color.eval (AffineIndex.residuePoint 2 ρ x) = n)
    (t : Fin P.word.reverse.length → ℤ × ℤ × ℤ) :
    PlatGlobalSource.source A P n
      ((fun i => (p i).eval (AffineIndex.residuePoint 2 ρ x)),
       (fun i => (h i).eval (AffineIndex.residuePoint 2 ρ x)),
       (fun j => (top j).eval x),(fun j => (bot j).eval x),t) =
      compiled (A^2) (guardedCoreRecipe P color p h top bot ρ) x *
        PlatGlobalSource.wordTerm A n P.word.reverse
          (FixedListSum.decode (fun i => (p i).eval (AffineIndex.residuePoint 2 ρ x)))
          (fun i => (h i).eval (AffineIndex.residuePoint 2 ρ x)) t := by
  rw [source_eq_compiled_outer A hq P n color p h ρ x hn,
    guardedCoreRecipe, compiled_mul]
  by_cases hd : pathDomain (color.eval (AffineIndex.residuePoint 2 ρ x)) (2*P.b)
      (fun i => (p i).eval (AffineIndex.residuePoint 2 ρ x)) ∧
      (∀ i, 0 ≤ (h i).eval (AffineIndex.residuePoint 2 ρ x)) ∧
      historyGuardZ (color.eval (AffineIndex.residuePoint 2 ρ x)) P.word.reverse
        (List.ofFn (fun i => (p i).eval (AffineIndex.residuePoint 2 ρ x)))
        (List.ofFn (fun i => (h i).eval (AffineIndex.residuePoint 2 ρ x)))
  · rw [outer_compiled (A^2) hq]
    simp only [hd, if_true, one_mul]
    rw [core_compiled A hq P color p h top bot ρ x (by rw [hn]; omega) hd.1 hd.2.1]
    have he {m : ℕ} (a : Fin m → AffineIndex r) :
        PlatAffineSelectors.evaluate (List.ofFn a) (AffineIndex.residuePoint 2 ρ x) =
          FixedListSum.decode (fun i => (a i).eval (AffineIndex.residuePoint 2 ρ x)) := by
      simp [PlatAffineSelectors.evaluate, FixedListSum.decode, Function.comp_def]
    simp only [hn, Int.toNat_natCast, he, PlatGlobalSource.internalTerm, forall_true_iff, true_and, and_true, if_true, one_mul]
    have hpguard : pathGuard n (2*P.b)
        (fun i => (p i).eval (AffineIndex.residuePoint 2 ρ x)) := by
      change pathDomain n (2*P.b) _
      simpa only [hn] using hd.1
    rw [← metric_eq_mixed A (fun m => hq m (by omega)) _ _ _
      ((Engine.Plat.mem_paths _ _ _).mp ((pathGuard_iff _ _ _).mp hpguard).2)]
  · rw [outer_compiled (A^2) hq]
    simp only [hd, if_false, zero_mul]

#print axioms source_eq_compiled_core_mul_word

theorem blockDomain_iff (a n z y y' e : ℤ)
    (ha : 0≤a) (hn : 0≤n) (hz : 0≤z) (hy : 0≤y) (hy' : 0≤y') :
    GuardedBlockTwistRecipe.blockDomain a n z y y' e ↔
      Engine.adm a.toNat n.toNat y.toNat = true ∧
      Engine.adm n.toNat z.toNat y.toNat = true ∧
      Engine.adm a.toNat n.toNat y'.toNat = true ∧
      Engine.adm n.toNat z.toNat y'.toNat = true ∧
      PlatBlockFlat.channelGuard a.toNat n.toNat z.toNat e := by
  have hc : (AdmissibleRecipe.domain a e z ∧ AdmissibleRecipe.domain n n e) ↔
      PlatBlockFlat.channelGuard a.toNat n.toNat z.toNat e := by
    unfold AdmissibleRecipe.domain PlatBlockFlat.channelGuard
    omega
  have hyperm : Engine.adm y.toNat n.toNat z.toNat = true ↔
      Engine.adm n.toNat z.toNat y.toNat = true := by
    simp only [Engine.adm_iff]; omega
  have hyperm' : Engine.adm y'.toNat n.toNat z.toNat = true ↔
      Engine.adm n.toNat z.toNat y'.toNat = true := by
    simp only [Engine.adm_iff]; omega
  simp only [GuardedBlockTwistRecipe.blockDomain, domain_iff_adm a n y ha hn hy,
    domain_iff_adm y n z hy hn hz, domain_iff_adm a n y' ha hn hy',
    domain_iff_adm y' n z hy' hn hz, hyperm, hyperm', hc]

/-- The extra four local-domain clauses in the guarded crossing compiler are
exact zero support of the two actual recoupling factors. -/
theorem guardedBlock_eq_actual (A : K) (a n z y y' e s t : ℤ) (pos : Bool)
    (ha : 0≤a) (hn : 0≤n) (hz : 0≤z) (hy : 0≤y) (hy' : 0≤y') :
    (if GuardedBlockTwistRecipe.blockDomain a n z y y' e then
      GuardedBlockTwistRecipe.blockValue A a.toNat n.toNat z.toNat y.toNat y'.toNat e.toNat s t *
        Engine.twist A n.toNat n.toNat e.toNat pos else 0) =
      PlatBlockFlat.blockTerm A a.toNat n.toNat z.toNat pos y.toNat y'.toNat (e,t,s) := by
  rw [PlatBlockFlat.blockTerm_eq_affine_guard]
  simp only [blockDomain_iff a n z y y' e ha hn hz hy hy']
  by_cases hc : PlatBlockFlat.channelGuard a.toNat n.toNat z.toNat e
  · by_cases h1 : Engine.adm a.toNat n.toNat y.toNat = true <;>
      by_cases h2 : Engine.adm n.toNat z.toNat y.toNat = true <;>
      by_cases h3 : Engine.adm a.toNat n.toNat y'.toNat = true <;>
      by_cases h4 : Engine.adm n.toNat z.toNat y'.toNat = true
    all_goals simp only [h1,h2,h3,h4,hc,and_self,true_and,false_and,and_false,if_true,if_false]
    · unfold GuardedBlockTwistRecipe.blockValue PlatBlockFlat.coefficient
      ring
    all_goals simp [GuardedBlockTwistRecipe.blockValue, PlatBlockFlat.coefficient,
      recoupleProperSummand,h1,h2,h3,h4]
  · simp only [hc,and_false,if_false]

#print axioms guardedBlock_eq_actual

structure BlockIndices (r : ℕ) where
  channel : AffineIndex r
  left : AffineIndex r
  right : AffineIndex r

def blockRecipe (A : K) (color : AffineIndex r) (b : PlatAffineSelectors.BlockForms r)
    (t : BlockIndices r) (ρ σ : Index r) : MixedRecipe.Data K r :=
  MixedRecipe.fromPhased A
    (GuardedBlockTwistRecipe.fullData b.x color b.z b.y b.y' t.channel
      (residue t.right ρ) (residue t.left ρ) ρ σ)
    (GuardedBlockTwistRecipe.fullPhase color t.channel ρ σ b.pos)

theorem blockRecipe_compiled (A : K) (hA : A ≠ 0)
    (hq : ∀ m : ℤ, 0 ≤ m → QSeries.qn (A^2) (m+1) ≠ 0)
    (color : AffineIndex r) (b : PlatAffineSelectors.BlockForms r)
    (t : BlockIndices r) (ρ σ x : Index r)
    (hn : 0 ≤ color.eval (AffineIndex.residuePoint 2 ρ (AffineIndex.residuePoint 2 σ x)))
    (ha : 0 ≤ b.x.eval (AffineIndex.residuePoint 2 ρ (AffineIndex.residuePoint 2 σ x)))
    (hz : 0 ≤ b.z.eval (AffineIndex.residuePoint 2 ρ (AffineIndex.residuePoint 2 σ x)))
    (hy : 0 ≤ b.y.eval (AffineIndex.residuePoint 2 ρ (AffineIndex.residuePoint 2 σ x)))
    (hy' : 0 ≤ b.y'.eval (AffineIndex.residuePoint 2 ρ (AffineIndex.residuePoint 2 σ x))) :
    MixedRecipe.compiled (A^2) (blockRecipe A color b t ρ σ) x =
      PlatBlockFlat.blockTerm A
        (b.x.eval (AffineIndex.residuePoint 2 ρ (AffineIndex.residuePoint 2 σ x))).toNat
        (color.eval (AffineIndex.residuePoint 2 ρ (AffineIndex.residuePoint 2 σ x))).toNat
        (b.z.eval (AffineIndex.residuePoint 2 ρ (AffineIndex.residuePoint 2 σ x))).toNat b.pos
        (b.y.eval (AffineIndex.residuePoint 2 ρ (AffineIndex.residuePoint 2 σ x))).toNat
        (b.y'.eval (AffineIndex.residuePoint 2 ρ (AffineIndex.residuePoint 2 σ x))).toNat
        (t.channel.eval (AffineIndex.residuePoint 2 ρ (AffineIndex.residuePoint 2 σ x)),
         t.left.eval (AffineIndex.residuePoint 2 ρ (AffineIndex.residuePoint 2 σ x)),
         t.right.eval (AffineIndex.residuePoint 2 ρ (AffineIndex.residuePoint 2 σ x))) := by
  rw [blockRecipe, MixedRecipe.fromPhased_compiled,
    GuardedBlockTwistRecipe.full_compiled A hA hq]
  simp only [BlockFactorRecipe.natAt, residue_eval]
  exact guardedBlock_eq_actual A _ _ _ _ _ _ _ _ b.pos ha hn hz hy hy'

theorem blockRecipe_bases_nonzero (A : K) (hA : A ≠ 0) (color : AffineIndex r)
    (b : PlatAffineSelectors.BlockForms r) (t : BlockIndices r) (ρ σ : Index r) (i : Fin r) :
    (blockRecipe A color b t ρ σ).bases i ≠ 0 :=
  MixedRecipe.fromPhased_bases_nonzero A hA _ _ i

#print axioms blockRecipe_compiled

def zeroBlock : PlatAffineSelectors.BlockForms r :=
  ⟨constant 0,constant 0,false,constant 0,constant 0⟩

def blockNonnegative (b : PlatAffineSelectors.BlockForms r) (ρ x : Index r) : Prop :=
  0 ≤ b.x.eval (AffineIndex.residuePoint 2 ρ x) ∧
  0 ≤ b.z.eval (AffineIndex.residuePoint 2 ρ x) ∧
  0 ≤ b.y.eval (AffineIndex.residuePoint 2 ρ x) ∧
  0 ≤ b.y'.eval (AffineIndex.residuePoint 2 ρ x)

theorem blocks_nonnegative (w : List ℤ) (p h : List (AffineIndex r)) (ρ x : Index r)
    (hp : ∀ a ∈ p, 0 ≤ a.eval (AffineIndex.residuePoint 2 ρ x))
    (hh : ∀ a ∈ h, 0 ≤ a.eval (AffineIndex.residuePoint 2 ρ x)) :
    ∀ b ∈ PlatAffineSelectors.blocks w p h, blockNonnegative b ρ x := by
  induction w generalizing p h with
  | nil => simp [PlatAffineSelectors.blocks]
  | cons l w ih =>
    cases h with
    | nil => simp [PlatAffineSelectors.blocks]
    | cons y h =>
      intro b hb
      simp only [PlatAffineSelectors.blocks, List.mem_cons] at hb
      rcases hb with rfl | hb
      · exact ⟨list_label_nonnegative p ρ x hp _,list_label_nonnegative p ρ x hp _,
          hh y (by simp),list_label_nonnegative p ρ x hp _⟩
      · exact ih _ _ (set_nonnegative p ρ x hp y (hh y (by simp)) _) (fun a ha => hh a (by simp [ha])) b hb

def wordBlock (w : List ℤ) (p h : List (AffineIndex r)) (j : ℕ) :
    PlatAffineSelectors.BlockForms r := (PlatAffineSelectors.blocks w p h).getD j zeroBlock

theorem wordBlock_nonnegative (w : List ℤ) (p h : List (AffineIndex r)) (ρ x : Index r)
    (hp : ∀ a ∈ p, 0 ≤ a.eval (AffineIndex.residuePoint 2 ρ x))
    (hh : ∀ a ∈ h, 0 ≤ a.eval (AffineIndex.residuePoint 2 ρ x)) (j : ℕ) :
    blockNonnegative (wordBlock w p h j) ρ x := by
  by_cases hj : j < (PlatAffineSelectors.blocks w p h).length
  · have hmem := List.getElem_mem (l := PlatAffineSelectors.blocks w p h) (n := j) hj
    simpa [wordBlock, List.getD_eq_getElem?_getD, hj] using blocks_nonnegative w p h ρ x hp hh _ hmem
  · simp [wordBlock, List.getD_eq_getElem?_getD, hj, zeroBlock, blockNonnegative]

def zeroSlot : PlatWordFlat.BlockSlot := ⟨0,0,false,0,0⟩

theorem wordBlock_actual (w : List ℤ) (p h : List (AffineIndex r)) (v : Index r) (j : ℕ) :
    (wordBlock w p h j).evaluate v =
      (PlatWordFlat.historySlots w (PlatAffineSelectors.evaluate p v)
        (PlatAffineSelectors.evaluate h v)).getD j zeroSlot := by
  rw [← PlatAffineSelectors.blocks_eval w p h v]
  have hz : zeroSlot = (zeroBlock : PlatAffineSelectors.BlockForms r).evaluate v := by
    simp [zeroSlot,zeroBlock,PlatAffineSelectors.BlockForms.evaluate]
  rw [hz,List.getD_map]
  rfl

def wordRecipe (A : K) (color : AffineIndex r) (w : List ℤ) (p h : List (AffineIndex r))
    (t : Fin w.length → BlockIndices r) (ρ σ : Index r) : MixedRecipe.Data K r :=
  MixedRecipe.product (List.ofFn (fun j => blockRecipe A color (wordBlock w p h j.val) (t j) ρ σ))

theorem wordRecipe_compiled (A : K) (hA : A ≠ 0)
    (hq : ∀ m : ℤ, 0 ≤ m → QSeries.qn (A^2) (m+1) ≠ 0)
    (color : AffineIndex r) (w : List ℤ) (p h : List (AffineIndex r))
    (t : Fin w.length → BlockIndices r) (ρ σ x : Index r)
    (hn : 0 ≤ color.eval (AffineIndex.residuePoint 2 ρ (AffineIndex.residuePoint 2 σ x)))
    (hp : ∀ a ∈ p, 0 ≤ a.eval (AffineIndex.residuePoint 2 ρ (AffineIndex.residuePoint 2 σ x)))
    (hh : ∀ a ∈ h, 0 ≤ a.eval (AffineIndex.residuePoint 2 ρ (AffineIndex.residuePoint 2 σ x))) :
    MixedRecipe.compiled (A^2) (wordRecipe A color w p h t ρ σ) x =
      ∏ j : Fin w.length,
        let b := (PlatWordFlat.historySlots w
          (PlatAffineSelectors.evaluate p (AffineIndex.residuePoint 2 ρ (AffineIndex.residuePoint 2 σ x)))
          (PlatAffineSelectors.evaluate h (AffineIndex.residuePoint 2 ρ (AffineIndex.residuePoint 2 σ x)))).getD j.val zeroSlot
        PlatBlockFlat.blockTerm A b.x (color.eval (AffineIndex.residuePoint 2 ρ (AffineIndex.residuePoint 2 σ x))).toNat
          b.z b.pos b.y b.y'
          ((t j).channel.eval (AffineIndex.residuePoint 2 ρ (AffineIndex.residuePoint 2 σ x)),
           (t j).left.eval (AffineIndex.residuePoint 2 ρ (AffineIndex.residuePoint 2 σ x)),
           (t j).right.eval (AffineIndex.residuePoint 2 ρ (AffineIndex.residuePoint 2 σ x))) := by
  simp only [wordRecipe, MixedRecipe.product_compiled (A^2) (pow_ne_zero _ hA),
    List.map_ofFn,List.prod_ofFn,Function.comp_def]
  apply Finset.prod_congr rfl
  intro j _
  have hb := wordBlock_nonnegative w p h ρ (AffineIndex.residuePoint 2 σ x) hp hh j.val
  rw [blockRecipe_compiled A hA hq _ _ _ ρ σ x hn hb.1 hb.2.1 hb.2.2.1 hb.2.2.2]
  rw [← wordBlock_actual w p h _ j.val]
  rfl

theorem wordRecipe_bases_nonzero (A : K) (hA : A ≠ 0) (color : AffineIndex r)
    (w : List ℤ) (p h : List (AffineIndex r)) (t : Fin w.length → BlockIndices r)
    (ρ σ : Index r) (i : Fin r) : (wordRecipe A color w p h t ρ σ).bases i ≠ 0 := by
  apply MixedRecipe.product_bases_nonzero
  intro d hd
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hd
  exact blockRecipe_bases_nonzero A hA _ _ _ _ _

#print axioms wordRecipe_compiled

theorem prod_cast_coordinates {a b : ℕ} (hab : a=b) {T : Type*}
    (f : Fin a → T → K) (t : Fin b → T) :
    (∏ i : Fin a, f i (t (Fin.cast hab i))) =
      ∏ j : Fin b, f (Fin.cast hab.symm j) (t j) := by
  subst b
  rfl

theorem wordTerm_eq_prod (A : K) (n : ℕ) (w : List ℤ) (p : List ℕ)
    (h : Fin w.length → ℤ) (t : Fin w.length → ℤ × ℤ × ℤ) :
    PlatGlobalSource.wordTerm A n w p h t =
      ∏ j : Fin w.length,
        let b := (PlatWordFlat.historySlots w p (FixedListSum.decode h)).getD j.val zeroSlot
        PlatBlockFlat.blockTerm A b.x n b.z b.pos b.y b.y' (t j) := by
  unfold PlatGlobalSource.wordTerm PlatWordFlat.wordTupleTerm PlatGlobalSource.castTuple
  rw [prod_cast_coordinates]
  apply Finset.prod_congr rfl
  intro j _
  have hj : j.val < (PlatWordFlat.historySlots w p (FixedListSum.decode h)).length := by
    rw [PlatWordFlat.historySlots_length w p (FixedListSum.decode h) (FixedListSum.decode_length h)]
    exact j.isLt
  simp only [Fin.val_cast]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]

/-- The entire actual crossing-word summand is one mixed recipe. -/
theorem wordTerm_compiled (A : K) (hA : A ≠ 0)
    (hq : ∀ m : ℤ, 0 ≤ m → QSeries.qn (A^2) (m+1) ≠ 0)
    (color : AffineIndex r) (w : List ℤ) (p : List (AffineIndex r))
    (h : Fin w.length → AffineIndex r) (t : Fin w.length → BlockIndices r)
    (ρ σ x : Index r)
    (hn : 0 ≤ color.eval (AffineIndex.residuePoint 2 ρ (AffineIndex.residuePoint 2 σ x)))
    (hp : ∀ a ∈ p, 0 ≤ a.eval (AffineIndex.residuePoint 2 ρ (AffineIndex.residuePoint 2 σ x)))
    (hh : ∀ i, 0 ≤ (h i).eval (AffineIndex.residuePoint 2 ρ (AffineIndex.residuePoint 2 σ x))) :
    MixedRecipe.compiled (A^2) (wordRecipe A color w p (List.ofFn h) t ρ σ) x =
      PlatGlobalSource.wordTerm A
        (color.eval (AffineIndex.residuePoint 2 ρ (AffineIndex.residuePoint 2 σ x))).toNat w
        (PlatAffineSelectors.evaluate p (AffineIndex.residuePoint 2 ρ (AffineIndex.residuePoint 2 σ x)))
        (fun i => (h i).eval (AffineIndex.residuePoint 2 ρ (AffineIndex.residuePoint 2 σ x)))
        (fun j => ((t j).channel.eval (AffineIndex.residuePoint 2 ρ (AffineIndex.residuePoint 2 σ x)),
          (t j).left.eval (AffineIndex.residuePoint 2 ρ (AffineIndex.residuePoint 2 σ x)),
          (t j).right.eval (AffineIndex.residuePoint 2 ρ (AffineIndex.residuePoint 2 σ x)))) := by
  rw [wordRecipe_compiled A hA hq _ _ _ _ _ ρ σ x hn hp
    (by simpa only [List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff] using hh), wordTerm_eq_prod]
  have he : PlatAffineSelectors.evaluate (List.ofFn h)
      (AffineIndex.residuePoint 2 ρ (AffineIndex.residuePoint 2 σ x)) =
        FixedListSum.decode (fun i => (h i).eval (AffineIndex.residuePoint 2 ρ (AffineIndex.residuePoint 2 σ x))) := by
    simp [PlatAffineSelectors.evaluate, FixedListSum.decode, Function.comp_def]
  rw [he]

#print axioms wordTerm_compiled

def closureRecipe (A : K) (P : Engine.Plat) (color : AffineIndex r)
    (p : Fin (2*P.b+1) → AffineIndex r)
    (h : Fin P.word.reverse.length → AffineIndex r)
    (top : Fin (cupPlan (2*P.b) P.top).length → AffineIndex r)
    (bot : Fin (cupPlan (2*P.b) P.bot).length → AffineIndex r)
    (t : Fin P.word.reverse.length → BlockIndices r) (ρ σ : Index r) : MixedRecipe.Data K r :=
  MixedRecipe.mul
    (MixedRecipe.fromFactorial
      (RecipeSubstitution.substitute
        (guardedCoreRecipe P color p h (fun j => residue (top j) ρ) (fun j => residue (bot j) ρ) ρ)
        (fun i => residue (⟨0,fun j => if i=j then 1 else 0⟩ : AffineIndex r) σ)))
    (wordRecipe A color P.word.reverse (List.ofFn p) (List.ofFn h) t ρ σ)

theorem closureRecipe_bases_nonzero (A : K) (hA : A ≠ 0) (P : Engine.Plat)
    (color : AffineIndex r) (p : Fin (2*P.b+1) → AffineIndex r)
    (h : Fin P.word.reverse.length → AffineIndex r)
    (top : Fin (cupPlan (2*P.b) P.top).length → AffineIndex r)
    (bot : Fin (cupPlan (2*P.b) P.bot).length → AffineIndex r)
    (t : Fin P.word.reverse.length → BlockIndices r) (ρ σ : Index r) (i : Fin r) :
    (closureRecipe A P color p h top bot t ρ σ).bases i ≠ 0 := by
  apply MixedRecipe.mul_bases_nonzero
  · exact MixedRecipe.fromFactorial_bases_nonzero _
  · exact wordRecipe_bases_nonzero A hA _ _ _ _ _ _ _

/-- Actual full arbitrary-plat source compiled into a single mixed recipe.
Two residue refinements resolve the half-labels and the A-valued twist.
The theorem holds off every path/history support wall as well. -/
theorem closureRecipe_compiled (A : K) (hA : A ≠ 0)
    (hq : ∀ m : ℤ, 0 ≤ m → QSeries.qn (A^2) (m+1) ≠ 0)
    (P : Engine.Plat) (color : AffineIndex r)
    (p : Fin (2*P.b+1) → AffineIndex r)
    (h : Fin P.word.reverse.length → AffineIndex r)
    (top : Fin (cupPlan (2*P.b) P.top).length → AffineIndex r)
    (bot : Fin (cupPlan (2*P.b) P.bot).length → AffineIndex r)
    (t : Fin P.word.reverse.length → BlockIndices r) (ρ σ x : Index r)
    (hn : 0 ≤ color.eval (AffineIndex.residuePoint 2 ρ (AffineIndex.residuePoint 2 σ x))) :
    MixedRecipe.compiled (A^2) (closureRecipe A P color p h top bot t ρ σ) x =
      PlatGlobalSource.source A P
        (color.eval (AffineIndex.residuePoint 2 ρ (AffineIndex.residuePoint 2 σ x))).toNat
        ((fun i => (p i).eval (AffineIndex.residuePoint 2 ρ (AffineIndex.residuePoint 2 σ x))),
         (fun i => (h i).eval (AffineIndex.residuePoint 2 ρ (AffineIndex.residuePoint 2 σ x))),
         (fun j => (top j).eval (AffineIndex.residuePoint 2 ρ (AffineIndex.residuePoint 2 σ x))),
         (fun j => (bot j).eval (AffineIndex.residuePoint 2 ρ (AffineIndex.residuePoint 2 σ x))),
         (fun j => ((t j).channel.eval (AffineIndex.residuePoint 2 ρ (AffineIndex.residuePoint 2 σ x)),
           (t j).left.eval (AffineIndex.residuePoint 2 ρ (AffineIndex.residuePoint 2 σ x)),
           (t j).right.eval (AffineIndex.residuePoint 2 ρ (AffineIndex.residuePoint 2 σ x))))) := by
  let w := AffineIndex.residuePoint 2 σ x
  let u := AffineIndex.residuePoint 2 ρ w
  let n := (color.eval u).toNat
  let raw := guardedCoreRecipe P color p h (fun j => residue (top j) ρ) (fun j => residue (bot j) ρ) ρ
  let ts : Fin P.word.reverse.length → ℤ × ℤ × ℤ :=
    fun j => ((t j).channel.eval u,(t j).left.eval u,(t j).right.eval u)
  have hncast : color.eval u = n := (Int.toNat_of_nonneg hn).symm
  have hs := source_eq_compiled_core_mul_word A hq P n color p h
    (fun j => residue (top j) ρ) (fun j => residue (bot j) ρ) ρ w hncast ts
  simp only [residue_eval] at hs
  change MixedRecipe.compiled (A^2) (closureRecipe A P color p h top bot t ρ σ) x = _
  rw [closureRecipe, MixedRecipe.mul_compiled (A^2) (pow_ne_zero _ hA),
    MixedRecipe.fromFactorial_compiled, RecipeSubstitution.compiled_substitute,
    GuardedBlockTwistRecipe.residueCoordinates_eval]
  change compiled (A^2) raw w *
    MixedRecipe.compiled (A^2) (wordRecipe A color P.word.reverse (List.ofFn p) (List.ofFn h) t ρ σ) x = _
  rw [hs]
  by_cases hd : pathDomain (color.eval u) (2*P.b) (fun i => (p i).eval u) ∧
    (∀ i, 0 ≤ (h i).eval u) ∧ historyGuardZ (color.eval u) P.word.reverse
      (List.ofFn (fun i => (p i).eval u)) (List.ofFn (fun i => (h i).eval u))
  · have hw := wordTerm_compiled A hA hq color P.word.reverse (List.ofFn p) h t ρ σ x hn
      (by simpa only [List.mem_ofFn,forall_exists_index,forall_apply_eq_imp_iff] using hd.1.1) hd.2.1
    have he : PlatAffineSelectors.evaluate (List.ofFn p) u =
        FixedListSum.decode (fun i => (p i).eval u) := by
      simp [PlatAffineSelectors.evaluate, FixedListSum.decode, Function.comp_def]
    simpa only [he, raw, w, u, n, ts] using congrArg (compiled (A^2) raw w * ·) hw
  · have hz : compiled (A^2) raw w = 0 := by
      dsimp only [raw]
      rw [guardedCoreRecipe,compiled_mul,outer_compiled (A^2) hq]
      dsimp only [u] at hd
      simp only [hd,if_false,zero_mul]
    rw [hz,zero_mul,zero_mul]

#print axioms closureRecipe_compiled

def jonesRecipe (A : K) (P : Engine.Plat) (color : AffineIndex r)
    (p : Fin (2*P.b+1) → AffineIndex r)
    (h : Fin P.word.reverse.length → AffineIndex r)
    (top : Fin (cupPlan (2*P.b) P.top).length → AffineIndex r)
    (bot : Fin (cupPlan (2*P.b) P.bot).length → AffineIndex r)
    (t : Fin P.word.reverse.length → BlockIndices r) (ρ σ : Index r) : MixedRecipe.Data K r :=
  MixedRecipe.mul
    (JonesFramingRecipe.recipe A (platWrithe P) (residue (residue color ρ) σ))
    (closureRecipe A P color p h top bot t ρ σ)

theorem jonesRecipe_bases_nonzero (A : K) (hA : A ≠ 0) (P : Engine.Plat)
    (color : AffineIndex r) (p : Fin (2*P.b+1) → AffineIndex r)
    (h : Fin P.word.reverse.length → AffineIndex r)
    (top : Fin (cupPlan (2*P.b) P.top).length → AffineIndex r)
    (bot : Fin (cupPlan (2*P.b) P.bot).length → AffineIndex r)
    (t : Fin P.word.reverse.length → BlockIndices r) (ρ σ : Index r) (i : Fin r) :
    (jonesRecipe A P color p h top bot t ρ σ).bases i ≠ 0 := by
  apply MixedRecipe.mul_bases_nonzero
  · exact JonesFramingRecipe.recipe_bases_nonzero A hA _ _
  · exact closureRecipe_bases_nonzero A hA _ _ _ _ _ _ _ _ _

/-- Complete actual Jones integrand, including writhe, sign and quantum
dimension normalization, with no representation assumption. -/
theorem jonesRecipe_compiled (A : K) (hA : A ≠ 0)
    (hq : ∀ m : ℤ, 0 ≤ m → QSeries.qn (A^2) (m+1) ≠ 0)
    (P : Engine.Plat) (color : AffineIndex r)
    (p : Fin (2*P.b+1) → AffineIndex r)
    (h : Fin P.word.reverse.length → AffineIndex r)
    (top : Fin (cupPlan (2*P.b) P.top).length → AffineIndex r)
    (bot : Fin (cupPlan (2*P.b) P.bot).length → AffineIndex r)
    (t : Fin P.word.reverse.length → BlockIndices r) (ρ σ x : Index r)
    (hn : 0 ≤ color.eval (AffineIndex.residuePoint 2 ρ (AffineIndex.residuePoint 2 σ x))) :
    MixedRecipe.compiled (A^2) (jonesRecipe A P color p h top bot t ρ σ) x =
      PlatGlobalSource.jonesSource A P
        (color.eval (AffineIndex.residuePoint 2 ρ (AffineIndex.residuePoint 2 σ x))).toNat
        ((fun i => (p i).eval (AffineIndex.residuePoint 2 ρ (AffineIndex.residuePoint 2 σ x))),
         (fun i => (h i).eval (AffineIndex.residuePoint 2 ρ (AffineIndex.residuePoint 2 σ x))),
         (fun j => (top j).eval (AffineIndex.residuePoint 2 ρ (AffineIndex.residuePoint 2 σ x))),
         (fun j => (bot j).eval (AffineIndex.residuePoint 2 ρ (AffineIndex.residuePoint 2 σ x))),
         (fun j => ((t j).channel.eval (AffineIndex.residuePoint 2 ρ (AffineIndex.residuePoint 2 σ x)),
           (t j).left.eval (AffineIndex.residuePoint 2 ρ (AffineIndex.residuePoint 2 σ x)),
           (t j).right.eval (AffineIndex.residuePoint 2 ρ (AffineIndex.residuePoint 2 σ x))))) := by
  rw [jonesRecipe,MixedRecipe.mul_compiled _ (pow_ne_zero _ hA),
    JonesFramingRecipe.compiled_residue_framing A hA (fun m => hq m (by omega))]
  · simp only [residue_eval]
    rw [closureRecipe_compiled A hA hq _ _ _ _ _ _ _ _ _ _ hn]
    rfl
  · simpa only [residue_eval] using hn

#print axioms jonesRecipe_compiled
end
end JonesRec.Holonomic.PlatInternalRecipe
