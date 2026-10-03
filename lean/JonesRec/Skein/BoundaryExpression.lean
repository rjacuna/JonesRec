import Mathlib.Algebra.Algebra.Equiv
import Mathlib.Tactic

/-! Noncommutative expression transport for a compositional certificate.
Physical word order is built into the recursion: the first stored letter
acts first, and the tail conjugation acts on its image. No PBW expansion
or extra sphere-algebra relation is required. -/
namespace JonesRec.Skein
universe u v

inductive BoundaryExpr (K : Type u) where
  | scalar : K → BoundaryExpr K
  | generator : Fin 3 → BoundaryExpr K
  | add : BoundaryExpr K → BoundaryExpr K → BoundaryExpr K
  | mul : BoundaryExpr K → BoundaryExpr K → BoundaryExpr K

namespace BoundaryExpr
variable {K : Type u} [Field K] {R : Type v} [Ring R] [Algebra K R]

def eval (state : Fin 3 → R) : BoundaryExpr K → R
  | scalar k => algebraMap K R k
  | generator i => state i
  | add x y => eval state x + eval state y
  | mul x y => eval state x * eval state y

def substitute (roots : Fin 3 → BoundaryExpr K) : BoundaryExpr K → BoundaryExpr K
  | scalar k => scalar k
  | generator i => roots i
  | add x y => add (substitute roots x) (substitute roots y)
  | mul x y => mul (substitute roots x) (substitute roots y)

theorem eval_substitute (state : Fin 3 → R) (roots : Fin 3 → BoundaryExpr K)
    (e : BoundaryExpr K) :
    eval state (substitute roots e) = eval (fun i => eval state (roots i)) e := by
  induction e with
  | scalar k => rfl
  | generator i => rfl
  | add x y hx hy => simp only [substitute, eval, hx, hy]
  | mul x y hx hy => simp only [substitute, eval, hx, hy]

theorem eval_algEquiv (C : R ≃ₐ[K] R) (state : Fin 3 → R) (e : BoundaryExpr K) :
    eval (fun i => C (state i)) e = C (eval state e) := by
  induction e with
  | scalar k => exact (C.commutes k).symm
  | generator i => rfl
  | add x y hx hy => simp only [eval, hx, hy, map_add]
  | mul x y hx hy => simp only [eval, hx, hy, map_mul]

def physicalWordImage (localMap : ℤ → Fin 3 → BoundaryExpr K) :
    List ℤ → Fin 3 → BoundaryExpr K
  | [], i => generator i
  | l :: w, i => substitute (physicalWordImage localMap w) (localMap l i)

noncomputable def physicalWordEquiv (cross : ℤ → R ≃ₐ[K] R) : List ℤ → R ≃ₐ[K] R
  | [] => AlgEquiv.refl
  | l :: w => (cross l).trans (physicalWordEquiv cross w)

/-- Each checked local map is transported through the entire stored word.
The hypothesis only concerns letters in that word, so no invalid crossing
letter or unproved boundary relation is introduced. -/
theorem physicalWordImage_eq (cross : ℤ → R ≃ₐ[K] R)
    (localMap : ℤ → Fin 3 → BoundaryExpr K) (state : Fin 3 → R)
    (w : List ℤ)
    (hl : ∀ l ∈ w, ∀ i, eval state (localMap l i) = cross l (state i)) (i : Fin 3) :
    eval state (physicalWordImage localMap w i) = physicalWordEquiv cross w (state i) := by
  induction w generalizing i with
  | nil => rfl
  | cons l w ih =>
    rw [physicalWordImage, eval_substitute]
    have ht : (fun j => eval state (physicalWordImage localMap w j)) =
        (fun j => physicalWordEquiv cross w (state j)) := by
      funext j
      exact ih (fun k hk => hl k (List.mem_cons_of_mem l hk)) j
    rw [ht, eval_algEquiv, hl l List.mem_cons_self i]
    rfl

#print axioms physicalWordImage_eq
end BoundaryExpr
end JonesRec.Skein
