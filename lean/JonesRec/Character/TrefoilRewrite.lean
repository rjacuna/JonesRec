import JonesRec.Character.Riley

/-!
# Finite word certificates for the trefoil presentation

In `<a,b | a²=b³>`, write `c=a²=b³`. The rules below move this central
element to the left and reduce the remaining a and b powers. Only soundness
is needed: an accepted reduction to the empty word proves the relator.
No completeness or normal-form assertion is assumed.
-/

namespace JonesRec.Character.TrefoilRewrite

inductive Letter where
  | a | b | c | ai | bi | ci
  deriving DecidableEq, Repr

open Letter

def letterValue {G : Type*} [Group G] (x y : G) : Letter → G
  | a => x
  | b => y
  | c => x ^ 2
  | ai => x⁻¹
  | bi => y⁻¹
  | ci => (x ^ 2)⁻¹

def value {G : Type*} [Group G] (x y : G) (w : List Letter) : G :=
  (w.map (letterValue x y)).prod

theorem value_append {G : Type*} [Group G] (x y : G) (w v : List Letter) :
    value x y (w ++ v) = value x y w * value x y v := by
  simp [value]

def lhs : Fin 10 → List Letter :=
  ![[ai], [bi], [a,a], [b,b,b], [a,c], [b,c], [a,ci], [b,ci], [c,ci], [ci,c]]

def rhs : Fin 10 → List Letter :=
  ![[a,ci], [b,b,ci], [c], [c], [c,a], [c,b], [ci,a], [ci,b], [], []]

theorem rule_sound {G : Type*} [Group G] (x y : G) (h : x ^ 2 = y ^ 3) (r : Fin 10) :
    value x y (lhs r) = value x y (rhs r) := by
  fin_cases r <;> simp [value, letterValue, lhs, rhs]
  all_goals solve | group | (rw [h]; group) | simp [pow_two] | (rw [h]; simp [pow_succ]; group)

/-- A rule and the position at which to apply it. -/
abbrev Step := Fin 10 × ℕ

def applyStep (w : List Letter) (s : Step) : Option (List Letter) :=
  if lhs s.1 <+: w.drop s.2 then
    some (w.take s.2 ++ rhs s.1 ++ (w.drop s.2).drop (lhs s.1).length)
  else none

def run : List Step → List Letter → Option (List Letter)
  | [], w => some w
  | s :: ss, w => (applyStep w s).bind (run ss)

theorem run_append (xs ys : List Step) (w : List Letter) :
    run (xs ++ ys) w = (run xs w).bind (run ys) := by
  induction xs generalizing w with
  | nil => rfl
  | cons s xs ih => simp [run, ih, Option.bind_assoc]

theorem applyStep_sound {G : Type*} [Group G] (x y : G) (h : x ^ 2 = y ^ 3)
    (w v : List Letter) (s : Step) (hc : applyStep w s = some v) :
    value x y w = value x y v := by
  unfold applyStep at hc
  split_ifs at hc with hp
  · obtain ⟨tail, ht⟩ := hp
    have hv : v = w.take s.2 ++ rhs s.1 ++ tail := by
      simpa [← ht] using (Option.some.inj hc).symm
    rw [hv]
    calc
      value x y w = value x y (w.take s.2 ++ w.drop s.2) := by rw [List.take_append_drop]
      _ = value x y (w.take s.2 ++ lhs s.1 ++ tail) := by rw [← ht, List.append_assoc]
      _ = value x y (w.take s.2 ++ rhs s.1 ++ tail) := by
        simp only [value_append, rule_sound x y h]

theorem run_sound {G : Type*} [Group G] (x y : G) (h : x ^ 2 = y ^ 3)
    (ss : List Step) (w v : List Letter) (hc : run ss w = some v) :
    value x y w = value x y v := by
  induction ss generalizing w with
  | nil => simp only [run, Option.some.injEq] at hc; rw [hc]
  | cons s ss ih =>
    simp only [run] at hc
    cases hs : applyStep w s with
    | none => simp [hs] at hc
    | some w' =>
      have hnext : run ss w' = some v := by simpa [hs] using hc
      exact (applyStep_sound x y h w w' s hs).trans (ih w' hnext)

theorem eq_one_of_run {G : Type*} [Group G] (x y : G) (h : x ^ 2 = y ^ 3)
    (ss : List Step) (w : List Letter) (hc : run ss w = some []) : value x y w = 1 := by
  simpa [value] using run_sound x y h ss w [] hc

end JonesRec.Character.TrefoilRewrite
