import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import JonesRec.SkeinUV.Labels

/-! Finite sparse frontier semantics for serial_step and destination kernels.
Lists represent emitted contributions, not a uniqueness assumption: repeated
destinations add and zero coefficients have no support. All recursions are on
finite lists. Local transition coefficients remain separate proof obligations.
-/
namespace JonesRec.SkeinUV.Frontier
noncomputable section
variable {S T K : Type*} [Semiring K]

def collect (xs : List (S × K)) : S →₀ K :=
  (xs.map (fun x => Finsupp.single x.1 x.2)).sum

@[simp] theorem collect_nil : collect (S := S) (K := K) [] = 0 := rfl

@[simp] theorem collect_cons (x : S × K) (xs : List (S × K)) :
    collect (x::xs) = Finsupp.single x.1 x.2 + collect xs := by
  simp [collect]

theorem collect_append (xs ys : List (S × K)) :
    collect (xs++ys) = collect xs + collect ys := by
  simp [collect, List.sum_append]

/-- The production left-to-right dictionary accumulation has the same result. -/
theorem foldl_collect (xs : List (S × K)) (start : S →₀ K) :
    xs.foldl (fun out x => out + Finsupp.single x.1 x.2) start = start + collect xs := by
  induction xs generalizing start with
  | nil => simp [collect]
  | cons x xs ih => simp [List.foldl, ih, collect, add_assoc]

theorem collect_zero (s : S) (xs : List (S × K)) :
    collect ((s,0)::xs) = collect xs := by simp [collect]

theorem collect_collision (s : S) (c d : K) (xs : List (S × K)) :
    collect ((s,c)::(s,d)::xs) = collect ((s,c+d)::xs) := by
  simp [collect, Finsupp.single_add, add_assoc]

theorem collect_apply [DecidableEq S] (xs : List (S × K)) (t : S) :
    collect xs t = (xs.map fun x => if x.1=t then x.2 else 0).sum := by
  classical
  induction xs with
  | nil => simp [collect]
  | cons x xs ih =>
    simp only [collect_cons, Finsupp.add_apply, Finsupp.single_apply, ih]
    simp [eq_comm]

theorem collect_perm {xs ys : List (S × K)} (h : xs.Perm ys) : collect xs = collect ys := by
  exact (h.map (fun x => Finsupp.single x.1 x.2)).sum_eq

def weight (c : K) (xs : List (T × K)) : List (T × K) :=
  xs.map (fun x => (x.1,c*x.2))

theorem collect_weight (c : K) (xs : List (T × K)) :
    collect (weight c xs) = c • collect xs := by
  induction xs with
  | nil => simp [weight, collect]
  | cons x xs ih =>
    simp [weight, collect, smul_add, Finsupp.smul_single, smul_eq_mul] at *
    exact congrArg (fun y => Finsupp.single x.1 (c*x.2) + y) ih

def expand (kernel : S → List (T × K)) (xs : List (S × K)) : List (T × K) :=
  xs.flatMap (fun x => weight x.2 (kernel x.1))

def step (kernel : S → T →₀ K) : (S →₀ K) →ₗ[K] (T →₀ K) :=
  Finsupp.linearCombination K kernel

/-- Every emitted source/target contribution is accumulated exactly once. -/
theorem expand_correct (kernel : S → List (T × K)) (xs : List (S × K)) :
    collect (expand kernel xs) = step (fun s => collect (kernel s)) (collect xs) := by
  induction xs with
  | nil => simp [expand, collect, step]
  | cons x xs ih =>
    simp only [expand, List.flatMap_cons, collect_append, collect_weight, collect_cons]
    change x.2 • collect (kernel x.1) + collect (expand kernel xs) = _
    rw [ih]
    simp [step]

end
end JonesRec.SkeinUV.Frontier
#print axioms JonesRec.SkeinUV.Frontier.foldl_collect
#print axioms JonesRec.SkeinUV.Frontier.collect_perm
#print axioms JonesRec.SkeinUV.Frontier.expand_correct
