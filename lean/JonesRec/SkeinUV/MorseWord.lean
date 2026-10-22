import JonesRec.TL.Braid

/-! Native mixed-colour Morse words. The reversal used by the production
right-half contraction reverses event order and exchanges cups/caps, while
retaining crossing signs. It is the linear TL dagger, not coefficient inversion.
-/
namespace JonesRec.SkeinUV.Morse
open JonesRec.TLC
noncomputable section
universe u
variable {K : Type*} [Field K]

inductive Code : ℕ → ℕ → Type where
  | id (n : ℕ) : Code n n
  | cup (n p : ℕ) (fit : p ≤ n) : Code n (n+2)
  | cap (n p : ℕ) (fit : p ≤ n) : Code (n+2) n
  | crossing (n p a b : ℕ) (positive : Bool) (fit : p+a+b ≤ n) : Code n n
  | cast {n m : ℕ} (h : n=m) : Code n m
  | seq {n m k : ℕ} (first : Code n m) (second : Code m k) : Code n k

namespace Code

def reverse {n m : ℕ} : Code n m → Code m n
  | .id n => .id n
  | .cup n p h => .cap n p h
  | .cap n p h => .cup n p h
  | .crossing n p a b sign h => .crossing n p b a sign (by omega)
  | .cast h => .cast h.symm
  | .seq first second => .seq second.reverse first.reverse

theorem reverse_reverse {n m : ℕ} (w : Code n m) : w.reverse.reverse = w := by
  induction w with
  | id => rfl
  | cup => rfl
  | cap => rfl
  | crossing => rfl
  | cast => rfl
  | seq f g hf hg => simp only [reverse,hf,hg]

variable (T : TLCat.{u} K) (A : K)

def eval {n m : ℕ} : Code n m → T.Hom n m
  | .id n => T.id n
  | .cup n p _ => T.cup n p
  | .cap n p _ => T.cap n p
  | .crossing n p a b sign _ => T.Xab (if sign then A else A⁻¹) n p a b
  | .cast h => T.eqH h
  | .seq first second => T.comp (eval second) (eval first)

end Code

namespace Native
variable (T : TLCat.{u} K) (D : T.Dagger)

theorem dag_crossing (B : K) (n p : ℕ) : D.dag (T.X B n p) = T.X B n p := by
  simp only [TLCat.X, map_add, map_smul, D.dag_one, D.dag_e]

theorem dag_sweep (B : K) (n p : ℕ) (b : ℕ) :
    D.dag (T.sOver B n p b) = T.sLeft B n p b := by
  induction b with
  | zero => exact D.dag_one n
  | succ b ih =>
    simp only [TLCat.sOver, TLCat.sLeft, D.dag_mul, dag_crossing T D, ih]

/-- Reflection swaps the two cable widths but retains B, hence the sign. -/
theorem dag_block_crossing (B : K) (n p a b : ℕ) :
    D.dag (T.Xab B n p a b) = T.Xab B n p b a := by
  induction a with
  | zero => simp [TLCat.Xab, D.dag_one, T.Xab_zero_right]
  | succ a ih =>
    rw [T.Xab_succ, D.dag_mul, dag_sweep T D, ih]
    rw [T.Xab_split_right n p b a 1, ← T.sLeft_eq_Xab]

end Native

/-- All native primitives and their compositions have the exact reverse
semantics required by the runtime's reverse=True traversal. -/
theorem Code.eval_reverse (T : TLCat.{u} K) (D : T.Dagger) (A : K)
    {n m : ℕ} (w : Code n m) : w.reverse.eval T A = D.dag (w.eval T A) := by
  induction w with
  | id => exact (D.dag_id _).symm
  | cup n p h => exact (D.dag_cup n p h).symm
  | cap n p h => exact (D.dag_cap n p h).symm
  | crossing n p a b sign h => exact (Native.dag_block_crossing T D _ n p a b).symm
  | cast h => exact (D.dag_eqH h).symm
  | seq f g hf hg => simp only [Code.reverse,Code.eval,D.dag_comp,hf,hg]

end
end JonesRec.SkeinUV.Morse
#print axioms JonesRec.SkeinUV.Morse.Code.eval_reverse
