import JonesRec.Recon.Plat.QVariable

/-! Finite-sum source for every plat; no recurrence is assumed. -/
namespace JonesRec.Ore.PlatSource
open JonesRec.Engine JonesRec.Engine.Plat JonesRec.TLC
variable {K : Type*} [Field K] [DecidableEq K]

/-- Direct finite-sum letter action, without hash tables. -/
def step (A : K) (n : ℕ) (V : List ℕ → K) (l : ℤ) (p : List ℕ) : K :=
  ((chY (lab p (l.natAbs - 1)) n (lab p (l.natAbs + 1))).map fun y =>
    V (p.set l.natAbs y) *
      blk A (lab p (l.natAbs - 1)) n (lab p (l.natAbs + 1)) (decide (0 < l)) y (lab p l.natAbs)).sum

theorem step_eq (A : K) (n L : ℕ) (V W : List ℕ → K) (l : ℤ)
    (hl : 1 ≤ l.natAbs ∧ l.natAbs + 1 ≤ L)
    (hVW : ∀ p ∈ paths n L, V p = W p) (p : List ℕ) (hp : p ∈ paths n L) :
    step A n V l p = letterStep A n (paths n L) W l p := by
  unfold step letterStep
  congr 1
  apply List.map_congr_left
  intro y hy
  have hset : p.set l.natAbs y ∈ paths n L :=
    (mem_paths n L _).2 (((mem_paths n L p).1 hp).set hl.1 hl.2 hy)
  rw [look_tab (paths_nodup n L) W hset, hVW _ hset]

theorem fold_eq (A : K) (n L : ℕ) (V W : List ℕ → K)
    (hVW : ∀ p ∈ paths n L, V p = W p)
    (w : List ℤ) (hw : ∀ l ∈ w, 1 ≤ l.natAbs ∧ l.natAbs + 1 ≤ L) :
    ∀ p ∈ paths n L, w.foldl (step A n) V p = w.foldl (letterStep A n (paths n L)) W p := by
  induction w generalizing V W with
  | nil => exact hVW
  | cons l w ih =>
    simp only [List.foldl_cons]
    apply ih
    · exact step_eq A n L V W l (hw l (by simp)) hVW
    · intro l' hl'
      exact hw l' (by simp [hl'])

/-- Source expression built from diagram data and finite recoupling sums. -/
def closureSum (A : K) (P : Engine.Plat) (n : ℕ) : K :=
  ((paths n (2 * P.b)).map fun p =>
    cupVec A n (cupPlan (2 * P.b) P.top) p * metric A n (2 * P.b) p *
      P.word.foldl (step A n) (cupVec A n (cupPlan (2 * P.b) P.bot)) p).sum

theorem closureSum_eq (A : K) (P : Engine.Plat)
    (hw : ∀ l ∈ P.word, 1 ≤ l.natAbs ∧ l.natAbs + 1 ≤ 2 * P.b) (n : ℕ) :
    closureSum A P n = EngineP.closure A P n := by
  unfold EngineP.closure
  rw [closureP_eq]
  unfold closureSum
  congr 1
  apply List.map_congr_left
  intro p hp
  rw [fold_eq A n (2 * P.b) _ _ (fun _ _ => rfl) P.word hw p hp]

def jonesSum (A : K) (P : Engine.Plat) (n : ℕ) : K :=
  let wr := platWrithe P
  let J := closureSum A P n * A ^ (-(wr * n * (n + 2)))
  (if ((n : ℤ) * (wr + 1)) % 2 = 0 then J else -J) / Engine.qint A (n + 1)

theorem jonesSum_eq (A : K) (P : Engine.Plat)
    (hw : ∀ l ∈ P.word, 1 ≤ l.natAbs ∧ l.natAbs + 1 ≤ 2 * P.b) (n : ℕ) :
    jonesSum A P n = EngineP.jones A P n := by
  unfold jonesSum EngineP.jones
  rw [closureSum_eq A P hw n]

/-- All-color identification, derived from the plat presentation. -/
theorem source_eq_jones (A : K) (P : Engine.Plat) (hP : IsPlatKnot P)
    (hw : ∀ l ∈ P.word, 1 ≤ l.natAbs ∧ l.natAbs + 1 ≤ 2 * P.b)
    (n : ℕ) (hA : A ≠ 0) (hq : EngineGenericP A P.b n) :
    jonesSum A P n = LaurentPolynomial.eval₂ (Int.castRingHom K) (Units.mk0 A hA)
      (JonesRec.Recon.jonesPolyP P n) := by
  rw [jonesSum_eq A P hw n]
  exact JonesRec.Recon.jonesP_eq_eval_engine P hP n A hA hq

#print axioms source_eq_jones
end JonesRec.Ore.PlatSource
