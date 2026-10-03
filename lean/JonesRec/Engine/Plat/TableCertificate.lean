import JonesRec.Engine.Plat.ListReplay

/-! Checked intermediate tables let a producer propose each braid state.
Every proposed transition is an equality to the exact local plat step;
the resulting closure includes the original cup, metric and cap factors. -/
namespace JonesRec.Engine.Plat
variable {K : Type*} [Field K]

inductive TableReplay (A : K) (n : ℕ) (S : List (List ℕ)) :
    List ℤ → List (List ℕ × K) → List (List ℕ × K) → Prop
  | nil (t) : TableReplay A n S [] t t
  | cons {l w t u r} (step : stepList A n S t l = u)
      (rest : TableReplay A n S w u r) : TableReplay A n S (l :: w) t r

theorem TableReplay.fold {A : K} {n : ℕ} {S : List (List ℕ)}
    {w : List ℤ} {t r : List (List ℕ × K)} (h : TableReplay A n S w t r) :
    w.foldl (stepList A n S) t = r := by
  induction h with
  | nil => rfl
  | cons step rest ih => rw [List.foldl_cons, step, ih]

theorem closureP_of_tableReplay (A : K) (n L : ℕ) (bot top : List ℕ)
    (w : List ℤ) (t : List (List ℕ × K))
    (h : TableReplay A n (paths n L) w (listTab (paths n L) (cupVec A n bot)) t) :
    closureP A n L bot top w =
      ((paths n L).map fun p => cupVec A n top p * metric A n L p * listLook t p).sum := by
  rw [closureP_list]
  dsimp only [closureList]
  rw [h.fold]

end JonesRec.Engine.Plat
#print axioms JonesRec.Engine.Plat.closureP_of_tableReplay
