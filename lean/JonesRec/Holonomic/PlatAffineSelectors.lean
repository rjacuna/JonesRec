import JonesRec.Holonomic.MetricRecipe
import JonesRec.Holonomic.PlatWordFlat

/-! Compile every path-history and cup label lookup to an affine form.
Only the fixed presentation chooses list positions; no branch depends on color. -/
namespace JonesRec.Holonomic.PlatAffineSelectors
open FactorialRecipe Engine.Plat PlatProperSource PlatWordFlat
noncomputable section
variable {r : ℕ}

def evaluate (p : List (AffineIndex r)) (x : Index r) : List ℕ :=
  p.map fun a => (a.eval x).toNat

def label (p : List (AffineIndex r)) (m : ℕ) : AffineIndex r := p.getD m (constant 0)

theorem label_eval (p : List (AffineIndex r)) (x : Index r) (m : ℕ) :
    lab (evaluate p x) m = ((label p m).eval x).toNat := by
  unfold lab evaluate label
  have hz : ((constant 0 : AffineIndex r).eval x).toNat = 0 := by simp
  rw [← hz, List.getD_map]

theorem evaluate_set (p : List (AffineIndex r)) (x : Index r) (m : ℕ) (a : AffineIndex r) :
    evaluate (p.set m a) x = (evaluate p x).set m (a.eval x).toNat := by
  exact List.map_set

def delete (m : ℕ) (p : List (AffineIndex r)) : List (AffineIndex r) :=
  p.take (m+1) ++ p.drop (m+3)

theorem evaluate_delete (m : ℕ) (p : List (AffineIndex r)) (x : Index r) :
    evaluate (delete m p) x = delPath m (evaluate p x) := by
  simp [evaluate, delete, delPath]

def endPath : List ℤ → List (AffineIndex r) → List (AffineIndex r) → List (AffineIndex r)
  | l::w, p, y::h => endPath w (p.set l.natAbs y) h
  | _, p, _ => p

theorem endPath_eval (w : List ℤ) (p h : List (AffineIndex r)) (x : Index r) :
    evaluate (endPath w p h) x = historyEnd w (evaluate p x) (evaluate h x) := by
  induction w generalizing p h with
  | nil => simp [endPath, historyEnd]
  | cons l w ih =>
    cases h with
    | nil => simp [endPath, historyEnd, evaluate]
    | cons y h =>
      simp only [endPath, evaluate, List.map_cons, historyEnd]
      rw [← evaluate, ← evaluate, ← evaluate_set, ih]
      rfl

structure BlockForms (r : ℕ) where
  x : AffineIndex r
  z : AffineIndex r
  pos : Bool
  y : AffineIndex r
  y' : AffineIndex r

def BlockForms.evaluate (b : BlockForms r) (x : Index r) : BlockSlot :=
  ⟨(b.x.eval x).toNat,(b.z.eval x).toNat,b.pos,(b.y.eval x).toNat,(b.y'.eval x).toNat⟩

def blocks : List ℤ → List (AffineIndex r) → List (AffineIndex r) → List (BlockForms r)
  | l::w, p, y::h =>
      ⟨label p (l.natAbs-1),label p (l.natAbs+1),decide (0<l),y,label p l.natAbs⟩ ::
        blocks w (p.set l.natAbs y) h
  | _, _, _ => []

theorem blocks_eval (w : List ℤ) (p h : List (AffineIndex r)) (x : Index r) :
    (blocks w p h).map (fun b => b.evaluate x) =
      historySlots w (evaluate p x) (evaluate h x) := by
  induction w generalizing p h with
  | nil => simp [blocks, historySlots]
  | cons l w ih =>
    cases h with
    | nil => simp [blocks, historySlots, evaluate]
    | cons y h =>
      change _ :: (blocks w (p.set l.natAbs y) h).map (fun b => b.evaluate x) =
        _ :: historySlots w ((evaluate p x).set l.natAbs (y.eval x).toNat) (evaluate h x)
      rw [ih, evaluate_set]
      simp only [BlockForms.evaluate, label_eval]

def cups : List ℕ → List (AffineIndex r) → List (AffineIndex r × AffineIndex r)
  | [], _ => []
  | m::plan, p => (label p m,label p (m+1)) :: cups plan (delete m p)

theorem cups_eval (plan : List ℕ) (p : List (AffineIndex r)) (x : Index r) :
    (cups plan p).map (fun ab => ((ab.1.eval x).toNat,(ab.2.eval x).toNat)) =
      PlatProperFlat.cupSlots plan (evaluate p x) := by
  induction plan generalizing p with
  | nil => rfl
  | cons m plan ih =>
    simp only [cups, List.map_cons, PlatProperFlat.cupSlots, ih, evaluate_delete, label_eval]

#print axioms blocks_eval
#print axioms cups_eval
#print axioms endPath_eval
end
end JonesRec.Holonomic.PlatAffineSelectors
