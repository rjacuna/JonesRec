import JonesRec.Engine.Plat.Algorithm

/-! A list-only replay of the existing plat evaluator. The theorem removes
hash-table primitives from proof reduction; it changes neither the path
space nor any local coefficient or boundary contribution. -/
namespace JonesRec.Engine.Plat
variable {K : Type*} [Field K]

theorem look_tab_all (S : List (List ℕ)) (hS : S.Nodup)
    (V : List ℕ → K) (p : List ℕ) :
    look (tab S V) p = if p ∈ S then V p else 0 := by
  by_cases hp : p ∈ S
  · rw [if_pos hp, look_tab hS V hp]
  · rw [if_neg hp]
    unfold look tab
    apply Std.HashMap.getD_ofList_of_contains_eq_false
    simpa using hp

def letterPlain (A : K) (n : ℕ) (S : List (List ℕ))
    (V : List ℕ → K) (l : ℤ) (p : List ℕ) : K :=
  ((chY (lab p (l.natAbs - 1)) n (lab p (l.natAbs + 1))).map fun y =>
    (if p.set l.natAbs y ∈ S then V (p.set l.natAbs y) else 0) *
      blk A (lab p (l.natAbs - 1)) n (lab p (l.natAbs + 1))
        (decide (0 < l)) y (lab p l.natAbs)).sum

theorem letterStep_eq_plain (A : K) (n : ℕ) (S : List (List ℕ))
    (hS : S.Nodup) (V : List ℕ → K) (l : ℤ) :
    letterStep A n S V l = letterPlain A n S V l := by
  funext p
  simp only [letterStep, letterPlain, look_tab_all S hS]

theorem foldl_letter_plain (A : K) (n : ℕ) (S : List (List ℕ)) (hS : S.Nodup) :
    ∀ (w : List ℤ) (V : List ℕ → K),
      w.foldl (letterStep A n S) V = w.foldl (letterPlain A n S) V
  | [], _ => rfl
  | l :: w, V => by
    rw [List.foldl_cons, List.foldl_cons, letterStep_eq_plain A n S hS,
      foldl_letter_plain A n S hS w]

theorem closureP_plain (A : K) (n L : ℕ) (bot top : List ℕ) (w : List ℤ) :
    closureP A n L bot top w =
      ((paths n L).map fun p => cupVec A n top p * metric A n L p *
        (w.foldl (letterPlain A n (paths n L)) (cupVec A n bot)) p).sum := by
  rw [closureP_eq, foldl_letter_plain A n (paths n L) (paths_nodup n L)]

end JonesRec.Engine.Plat
#print axioms JonesRec.Engine.Plat.closureP_plain
