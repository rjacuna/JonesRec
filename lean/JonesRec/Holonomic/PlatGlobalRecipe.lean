import JonesRec.Holonomic.PlatGlobalSource
import JonesRec.Holonomic.AdmissibleRecipe
import JonesRec.Holonomic.PlatAffineSelectors

/-! Exact factorial recipes for the outer domains of arbitrary plats.
Parity becomes constant after residue refinement. Support walls are retained. -/
namespace JonesRec.Holonomic.PlatGlobalRecipe
open FactorialRecipe PlatResidueRecipe RecoupleRecipe PlatOuterLattice
noncomputable section
open scoped Classical
variable {K : Type*} [Field K] {r : ℕ}

def triangleAtoms (a b c : AffineIndex r) (ρ : Index r) : List (AffineIndex r) :=
  [residue (sub (add a b) c) ρ, residue (sub (add b c) a) ρ,
   residue (sub (add a c) b) ρ,
   constant (if ((add (add a b) c).eval ρ)%2=0 then 0 else -1)]

theorem triangleAtoms_iff (a b c : AffineIndex r) (ρ x : Index r) :
    (∀ t ∈ triangleAtoms a b c ρ, 0 ≤ t.eval x) ↔
      intAdm (a.eval (AffineIndex.residuePoint 2 ρ x))
        (b.eval (AffineIndex.residuePoint 2 ρ x))
        (c.eval (AffineIndex.residuePoint 2 ρ x)) := by
  have he := AffineIndex.eval_residuePoint (add (add a b) c) 2 ρ x
  simp only [add_eval] at he
  unfold triangleAtoms intAdm
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, residue_eval, sub_eval, add_eval, constant_eval]
  split_ifs <;> omega

def equalityAtoms (a : AffineIndex r) : List (AffineIndex r) := [a,negate a]

theorem equalityAtoms_iff (a : AffineIndex r) (x : Index r) :
    (∀ t ∈ equalityAtoms a, 0 ≤ t.eval x) ↔ a.eval x=0 := by
  simp [equalityAtoms]
  omega

def pathAtoms (n : AffineIndex r) (L : ℕ) (p : Fin (L+1) → AffineIndex r)
    (ρ : Index r) : List (AffineIndex r) :=
  List.ofFn (fun i => residue (p i) ρ) ++
    equalityAtoms (residue (p ⟨0,by omega⟩) ρ) ++
    (List.ofFn (fun i : Fin L => triangleAtoms (p i.castSucc) n (p i.succ) ρ)).flatten ++
    equalityAtoms (residue (p ⟨L,by omega⟩) ρ)

def pathDomain (n : ℤ) (L : ℕ) (p : Fin (L+1) → ℤ) : Prop :=
  (∀ i, 0 ≤ p i) ∧ p ⟨0,by omega⟩=0 ∧
    (∀ i : Fin L, intAdm (p i.castSucc) n (p i.succ)) ∧ p ⟨L,by omega⟩=0

theorem pathAtoms_iff (n : AffineIndex r) (L : ℕ) (p : Fin (L+1) → AffineIndex r)
    (ρ x : Index r) :
    (∀ t ∈ pathAtoms n L p ρ, 0 ≤ t.eval x) ↔
      pathDomain (n.eval (AffineIndex.residuePoint 2 ρ x)) L
        (fun i => (p i).eval (AffineIndex.residuePoint 2 ρ x)) := by
  simp only [pathAtoms, List.mem_append, or_imp, forall_and, List.mem_ofFn,
    forall_exists_index, forall_apply_eq_imp_iff, residue_eval, equalityAtoms_iff,
    List.mem_flatten]
  simp only [forall_exists_index, and_imp, forall_apply_eq_imp_iff]
  rw [show (∀ (t : AffineIndex r) (i : Fin L),
    t ∈ triangleAtoms (p i.castSucc) n (p i.succ) ρ → 0 ≤ t.eval x) ↔
    (∀ i : Fin L, ∀ t ∈ triangleAtoms (p i.castSucc) n (p i.succ) ρ, 0 ≤ t.eval x)
    from forall_comm]
  simp only [triangleAtoms_iff, pathDomain, and_assoc]

theorem pathDomain_nat (n L : ℕ) (p : Fin (L+1) → ℤ) :
    pathDomain n L p ↔ pathGuard n L p := Iff.rfl

theorem path_compiled (v : K)
    (hq : ∀ m : ℤ, 0 ≤ m → QSeries.qn v (m+1) ≠ 0)
    (n : AffineIndex r) (L : ℕ) (p : Fin (L+1) → AffineIndex r) (ρ x : Index r) :
    compiled v (inequalities (pathAtoms n L p ρ)) x =
      if pathDomain (n.eval (AffineIndex.residuePoint 2 ρ x)) L
        (fun i => (p i).eval (AffineIndex.residuePoint 2 ρ x)) then 1 else 0 := by
  rw [inequalities_compiled v hq]
  simp only [pathAtoms_iff]

def historyAtoms (n : AffineIndex r) (ρ : Index r) :
    List ℤ → List (AffineIndex r) → List (AffineIndex r) → List (AffineIndex r)
  | [], _, [] => []
  | [], _, _::_ => [constant (-1)]
  | _::_, _, [] => [constant (-1)]
  | l::w, p, y::h =>
      triangleAtoms (PlatAffineSelectors.label p (l.natAbs-1)) n y ρ ++
      triangleAtoms y n (PlatAffineSelectors.label p (l.natAbs+1)) ρ ++
      historyAtoms n ρ w (p.set l.natAbs y) h

def integerEvaluate (p : List (AffineIndex r)) (ρ x : Index r) : List ℤ :=
  p.map (fun a => a.eval (AffineIndex.residuePoint 2 ρ x))

@[simp] theorem integerEvaluate_set (p : List (AffineIndex r)) (ρ x : Index r)
    (m : ℕ) (a : AffineIndex r) :
    integerEvaluate (p.set m a) ρ x =
      (integerEvaluate p ρ x).set m (a.eval (AffineIndex.residuePoint 2 ρ x)) :=
  List.map_set

@[simp] theorem integerEvaluate_label (p : List (AffineIndex r)) (ρ x : Index r) (m : ℕ) :
    (integerEvaluate p ρ x).getD m 0 =
      (PlatAffineSelectors.label p m).eval (AffineIndex.residuePoint 2 ρ x) := by
  unfold integerEvaluate PlatAffineSelectors.label
  have hz : (constant 0 : AffineIndex r).eval (AffineIndex.residuePoint 2 ρ x)=0 := by simp
  change (p.map (fun a => a.eval (AffineIndex.residuePoint 2 ρ x))).getD m 0 = _
  conv_lhs => rw [← hz, List.getD_map]

theorem historyAtoms_iff (n : AffineIndex r) (ρ x : Index r)
    (w : List ℤ) (p h : List (AffineIndex r)) :
    (∀ t ∈ historyAtoms n ρ w p h, 0 ≤ t.eval x) ↔
      historyGuardZ (n.eval (AffineIndex.residuePoint 2 ρ x)) w
        (integerEvaluate p ρ x) (integerEvaluate h ρ x) := by
  induction w generalizing p h with
  | nil => cases h <;> simp [historyAtoms, historyGuardZ, integerEvaluate]
  | cons l w ih =>
    cases h with
    | nil => simp [historyAtoms, historyGuardZ, integerEvaluate]
    | cons y h =>
      simp only [historyAtoms, List.mem_append, or_imp, forall_and, triangleAtoms_iff,
        integerEvaluate, List.map_cons, historyGuardZ]
      rw [← integerEvaluate, ← integerEvaluate, ← integerEvaluate_set, ← ih]
      simp only [integerEvaluate_label]
      tauto

def historyRecipe (n : AffineIndex r) (ρ : Index r) (w : List ℤ)
    (p h : List (AffineIndex r)) : Data r :=
  inequalities ((h.map (fun a => residue a ρ)) ++ historyAtoms n ρ w p h)

theorem history_compiled (v : K)
    (hq : ∀ m : ℤ, 0 ≤ m → QSeries.qn v (m+1) ≠ 0)
    (n : AffineIndex r) (ρ x : Index r) (w : List ℤ)
    (p h : List (AffineIndex r)) :
    compiled v (historyRecipe n ρ w p h) x =
      if (∀ a ∈ h, 0 ≤ a.eval (AffineIndex.residuePoint 2 ρ x)) ∧
        historyGuardZ (n.eval (AffineIndex.residuePoint 2 ρ x)) w
          (integerEvaluate p ρ x) (integerEvaluate h ρ x) then 1 else 0 := by
  rw [historyRecipe, inequalities_compiled v hq]
  have hm : (∀ t ∈ h.map (fun a => residue a ρ), 0 ≤ t.eval x) ↔
      (∀ a ∈ h, 0 ≤ a.eval (AffineIndex.residuePoint 2 ρ x)) := by
    constructor
    · intro H a ha
      simpa only [residue_eval] using H (residue a ρ) (List.mem_map.mpr ⟨a,ha,rfl⟩)
    · intro H t ht
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ht
      simpa only [residue_eval] using H a ha
  simp only [List.mem_append, or_imp, forall_and, hm, historyAtoms_iff]

#print axioms path_compiled
#print axioms history_compiled

/-- The two outer domains of the full plat source compile into one concrete
mixed-factorial recipe. The number of atoms depends only on the presentation. -/
def outerRecipe (P : Engine.Plat) (n : AffineIndex r)
    (p : Fin (2*P.b+1) → AffineIndex r)
    (h : Fin P.word.reverse.length → AffineIndex r) (ρ : Index r) : Data r :=
  mul (inequalities (pathAtoms n (2*P.b) p ρ))
    (historyRecipe n ρ P.word.reverse (List.ofFn p) (List.ofFn h))

theorem integerEvaluate_ofFn {m : ℕ} (a : Fin m → AffineIndex r) (ρ x : Index r) :
    integerEvaluate (List.ofFn a) ρ x =
      List.ofFn (fun i => (a i).eval (AffineIndex.residuePoint 2 ρ x)) := by
  simp [integerEvaluate, Function.comp_def]

theorem outer_compiled (v : K)
    (hq : ∀ m : ℤ, 0 ≤ m → QSeries.qn v (m+1) ≠ 0)
    (P : Engine.Plat) (n : AffineIndex r)
    (p : Fin (2*P.b+1) → AffineIndex r)
    (h : Fin P.word.reverse.length → AffineIndex r) (ρ x : Index r) :
    compiled v (outerRecipe P n p h ρ) x =
      if pathDomain (n.eval (AffineIndex.residuePoint 2 ρ x)) (2*P.b)
          (fun i => (p i).eval (AffineIndex.residuePoint 2 ρ x)) ∧
        (∀ i, 0 ≤ (h i).eval (AffineIndex.residuePoint 2 ρ x)) ∧
        historyGuardZ (n.eval (AffineIndex.residuePoint 2 ρ x)) P.word.reverse
          (List.ofFn (fun i => (p i).eval (AffineIndex.residuePoint 2 ρ x)))
          (List.ofFn (fun i => (h i).eval (AffineIndex.residuePoint 2 ρ x)))
      then 1 else 0 := by
  rw [outerRecipe, compiled_mul, path_compiled v hq, history_compiled v hq]
  simp only [List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff,
    integerEvaluate_ofFn]
  split_ifs <;> simp_all

/-- Exact outer-source assembly for the actual arbitrary plat source.
The payoff is the engine's cup/metric/crossing summand; its domains are
compiled explicitly rather than supplied as a representation assumption. -/
theorem source_eq_compiled_outer (A : K)
    (hq : ∀ m : ℤ, 0 ≤ m → QSeries.qn (A^2) (m+1) ≠ 0)
    (P : Engine.Plat) (n : ℕ) (color : AffineIndex r)
    (p : Fin (2*P.b+1) → AffineIndex r)
    (h : Fin P.word.reverse.length → AffineIndex r) (ρ x : Index r)
    (hn : color.eval (AffineIndex.residuePoint 2 ρ x) = n)
    (t : PlatGlobalSource.Internal P) :
    PlatGlobalSource.source A P n
      ((fun i => (p i).eval (AffineIndex.residuePoint 2 ρ x)),
       (fun i => (h i).eval (AffineIndex.residuePoint 2 ρ x)),t) =
    compiled (A^2) (outerRecipe P color p h ρ) x *
      PlatGlobalSource.internalTerm A P n
        (FixedListSum.decode (fun i => (p i).eval (AffineIndex.residuePoint 2 ρ x)))
        (fun i => (h i).eval (AffineIndex.residuePoint 2 ρ x)) t := by
  rw [outer_compiled (A^2) hq]
  simp only [hn, pathDomain_nat]
  simp only [PlatGlobalSource.source, PlatGlobalSource.historyDomain]
  have guard_mul (a b : Prop) [Decidable a] [Decidable b] (f : K) :
      (if a then if b then f else 0 else 0) = (if a ∧ b then 1 else 0)*f := by
    by_cases ha : a <;> by_cases hb : b <;> simp [ha,hb]
  exact guard_mul _ _ _

#print axioms outer_compiled
#print axioms source_eq_compiled_outer

theorem label_nonnegative {m : ℕ} (p : Fin m → AffineIndex r) (ρ x : Index r)
    (hp : ∀ i, 0 ≤ (p i).eval (AffineIndex.residuePoint 2 ρ x)) (j : ℕ) :
    0 ≤ ((List.ofFn p).getD j (constant 0)).eval (AffineIndex.residuePoint 2 ρ x) := by
  by_cases hj : j < m
  · simpa [List.getD_eq_getElem?_getD, hj] using hp ⟨j,hj⟩
  · simp [List.getD_eq_getElem?_getD, hj]

def guardedMetric (n : AffineIndex r) (L : ℕ)
    (p : Fin (L+1) → AffineIndex r) (ρ : Index r) : Data r :=
  mul (inequalities (residue n ρ :: pathAtoms n L p ρ))
    (MetricRecipe.recipe n L (List.ofFn p) ρ)

/-- A globally valid recipe for the comb metric and its actual path domain.
All positivity and admissibility requirements of the local metric formula
are proved from the explicit outer guard. -/
theorem guardedMetric_compiled (A : K)
    (hq : ∀ m : ℤ, 0 ≤ m → QSeries.qn (A^2) (m+1) ≠ 0)
    (n : AffineIndex r) (L : ℕ) (p : Fin (L+1) → AffineIndex r) (ρ x : Index r) :
    compiled (A^2) (guardedMetric n L p ρ) x =
      if 0 ≤ n.eval (AffineIndex.residuePoint 2 ρ x) ∧
        pathDomain (n.eval (AffineIndex.residuePoint 2 ρ x)) L
          (fun i => (p i).eval (AffineIndex.residuePoint 2 ρ x))
      then Engine.Plat.metric A (n.eval (AffineIndex.residuePoint 2 ρ x)).toNat L
        (MetricRecipe.evaluatedPath (List.ofFn p) ρ x) else 0 := by
  rw [guardedMetric, guarded_compiled (A^2) hq]
  simp only [List.mem_cons, forall_eq_or_imp, residue_eval, pathAtoms_iff]
  split_ifs with hd
  · apply MetricRecipe.recipe_compiled A
    · intro m; exact hq m (by omega)
    · exact hd.1
    · exact label_nonnegative p ρ x hd.2.1
    · have hs : MetricRecipe.evaluatedPath (List.ofFn p) ρ x =
          FixedListSum.decode (fun i => (p i).eval (AffineIndex.residuePoint 2 ρ x)) := by
        simp [MetricRecipe.evaluatedPath, FixedListSum.decode, Function.comp_def]
      rw [hs]
      apply (Engine.Plat.mem_paths _ _ _).mp
      apply ((pathGuard_iff _ _ _).mp ?_).2
      change pathDomain (↑((n.eval (AffineIndex.residuePoint 2 ρ x)).toNat) : ℤ) L
        (fun i => (p i).eval (AffineIndex.residuePoint 2 ρ x))
      simpa only [Int.toNat_of_nonneg hd.1] using hd.2
  · rfl

#print axioms guardedMetric_compiled

def cupMatchingAtoms (ρ : Index r) : List ℕ → List (AffineIndex r) → List (AffineIndex r)
  | [], [a] => equalityAtoms (residue a ρ)
  | [], _ => [constant (-1)]
  | m::plan, p =>
      equalityAtoms (residue (sub (PlatAffineSelectors.label p (m+2))
        (PlatAffineSelectors.label p m)) ρ) ++
      cupMatchingAtoms ρ plan (PlatAffineSelectors.delete m p)

def cupGuardZ : List ℕ → List ℤ → Prop
  | [], p => p = [0]
  | m::plan, p => p.getD (m+2) 0 = p.getD m 0 ∧
      cupGuardZ plan (p.take (m+1) ++ p.drop (m+3))

theorem integerEvaluate_delete (m : ℕ) (p : List (AffineIndex r)) (ρ x : Index r) :
    integerEvaluate (PlatAffineSelectors.delete m p) ρ x =
      (integerEvaluate p ρ x).take (m+1) ++ (integerEvaluate p ρ x).drop (m+3) := by
  simp [integerEvaluate, PlatAffineSelectors.delete]

theorem cupMatchingAtoms_iff (plan : List ℕ) (p : List (AffineIndex r)) (ρ x : Index r) :
    (∀ a ∈ cupMatchingAtoms ρ plan p, 0 ≤ a.eval x) ↔
      cupGuardZ plan (integerEvaluate p ρ x) := by
  induction plan generalizing p with
  | nil =>
    cases p with
    | nil => simp [cupMatchingAtoms, cupGuardZ, integerEvaluate]
    | cons a p =>
      cases p with
      | nil => simp [cupMatchingAtoms, cupGuardZ, integerEvaluate, equalityAtoms_iff, residue_eval]
      | cons b p => simp [cupMatchingAtoms, cupGuardZ, integerEvaluate]
  | cons m plan ih =>
    simp only [cupMatchingAtoms, List.mem_append, or_imp, forall_and, equalityAtoms_iff,
      residue_eval, sub_eval, cupGuardZ, ← integerEvaluate_delete, ← ih, integerEvaluate_label, sub_eq_zero]

theorem cupMatching_compiled (v : K)
    (hq : ∀ m : ℤ, 0 ≤ m → QSeries.qn v (m+1) ≠ 0)
    (plan : List ℕ) (p : List (AffineIndex r)) (ρ x : Index r) :
    compiled v (inequalities (cupMatchingAtoms ρ plan p)) x =
      if cupGuardZ plan (integerEvaluate p ρ x) then 1 else 0 := by
  rw [inequalities_compiled v hq]
  simp only [cupMatchingAtoms_iff]

#print axioms cupMatching_compiled

theorem cupGuardZ_cast (plan : List ℕ) (p : List ℕ) :
    cupGuardZ plan (p.map Int.ofNat) ↔ PlatProperSource.cupGuard plan p = true := by
  induction plan generalizing p with
  | nil =>
    simp only [cupGuardZ, PlatProperSource.cupGuard, decide_eq_true_eq]
    have he : ([0] : List ℤ) = ([0] : List ℕ).map Int.ofNat := rfl
    rw [he]
    exact (List.map_injective_iff.mpr (fun _ _ h => Int.ofNat_inj.mp h)).eq_iff
  | cons m plan ih =>
    simp only [cupGuardZ, PlatProperSource.cupGuard, Bool.and_eq_true, decide_eq_true_eq]
    have hz : (0 : ℤ)=Int.ofNat 0 := rfl
    rw [hz, List.getD_map, List.getD_map]
    simp only [← List.map_take, ← List.map_drop, ← List.map_append, ih,
      Engine.Plat.lab, Engine.Plat.delPath]
    change ((↑(p.getD (m+2) 0) : ℤ) = ↑(p.getD m 0) ∧ _) ↔ _
    simp only [Int.natCast_inj]

#print axioms cupGuardZ_cast
end
end JonesRec.Holonomic.PlatGlobalRecipe
