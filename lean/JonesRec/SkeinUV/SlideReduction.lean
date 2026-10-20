import JonesRec.SkeinUV.Halving
import Mathlib.Algebra.Polynomial.Div
import Mathlib.LinearAlgebra.Span.Defs

/-! The degree-wise loop of quantum_longitude.py:SlideReducer.reduce.
Rows are independently supplied, monic after normalization, and available for
every degree actually reachable from the input bound. Their geometric validity
is not inferred from these algebraic termination and preservation proofs. -/
namespace JonesRec.SkeinUV
open Polynomial
noncomputable section
variable {K : Type*} [Field K]

structure NormalizedSlides (K : Type*) [Field K] where
  rank : ℕ
  bound : ℕ
  positive : 0 < rank
  row : ℕ → K[X]
  monic : ∀ d, rank ≤ d → d ≤ bound → (row d).Monic
  degree : ∀ d, rank ≤ d → d ≤ bound → (row d).natDegree = d

namespace NormalizedSlides
variable (R : NormalizedSlides K)

def cancel (p : K[X]) : K[X] := p - C p.leadingCoeff * R.row p.natDegree

theorem cancel_decreases (p : K[X]) (hr : R.rank ≤ p.natDegree)
    (hb : p.natDegree ≤ R.bound) : (R.cancel p).natDegree < p.natDegree := by
  have hpos := R.positive
  have hp : p ≠ 0 := by intro h; subst h; simp only [natDegree_zero] at hr; omega
  have hm := R.monic p.natDegree hr hb
  have hd := R.degree p.natDegree hr hb
  have hlc : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp
  have heq : p.degree = (C p.leadingCoeff * R.row p.natDegree).degree := by
    rw [degree_C_mul hlc, degree_eq_natDegree hp, degree_eq_natDegree hm.ne_zero, hd]
  have hlead : p.leadingCoeff = (C p.leadingCoeff * R.row p.natDegree).leadingCoeff := by
    rw [leadingCoeff_mul_monic hm, leadingCoeff_C]
  have hlt := degree_sub_lt heq hp hlead
  by_cases hz : R.cancel p = 0
  · rw [hz, natDegree_zero]; omega
  · apply (natDegree_lt_iff_degree_lt hz).mpr
    simpa only [cancel, degree_eq_natDegree hp] using hlt

def reduceAux (R : NormalizedSlides K) : ℕ → K[X] → K[X]
  | 0, p => p
  | fuel+1, p => if R.rank ≤ p.natDegree then reduceAux R fuel (R.cancel p) else p

def reduce (p : K[X]) : K[X] := R.reduceAux (R.bound+1) p

theorem reduceAux_degree (fuel : ℕ) (p : K[X]) (hb : p.natDegree ≤ R.bound)
    (hf : p.natDegree < fuel) : (R.reduceAux fuel p).natDegree < R.rank := by
  induction fuel generalizing p with
  | zero => omega
  | succ fuel ih =>
    by_cases hr : R.rank ≤ p.natDegree
    · have hlt := R.cancel_decreases p hr hb
      simpa only [reduceAux, if_pos hr] using
        ih (R.cancel p) (by omega) (by omega)
    · simpa only [reduceAux, if_neg hr] using Nat.lt_of_not_ge hr

theorem reduce_degree (p : K[X]) (hb : p.natDegree ≤ R.bound) :
    (R.reduce p).natDegree < R.rank := R.reduceAux_degree _ _ hb (by omega)

def relations : Submodule K K[X] :=
  Submodule.span K (R.row '' {d | R.rank ≤ d ∧ d ≤ R.bound})

theorem cancel_difference (p : K[X]) (hr : R.rank ≤ p.natDegree)
    (hb : p.natDegree ≤ R.bound) : p - R.cancel p ∈ R.relations := by
  have hm : R.row p.natDegree ∈ R.relations :=
    Submodule.subset_span ⟨p.natDegree, ⟨hr,hb⟩, rfl⟩
  have h := R.relations.smul_mem p.leadingCoeff hm
  simpa [cancel, ← smul_eq_C_mul] using h

theorem reduceAux_difference (fuel : ℕ) (p : K[X]) (hb : p.natDegree ≤ R.bound) :
    p - R.reduceAux fuel p ∈ R.relations := by
  induction fuel generalizing p with
  | zero => simp [reduceAux]
  | succ fuel ih =>
    by_cases hr : R.rank ≤ p.natDegree
    · have hlt := R.cancel_decreases p hr hb
      have h := R.relations.add_mem (R.cancel_difference p hr hb)
        (ih (R.cancel p) (by omega))
      simpa [reduceAux, hr] using h
    · simp [reduceAux, hr]

theorem reduce_difference (p : K[X]) (hb : p.natDegree ≤ R.bound) :
    p - R.reduce p ∈ R.relations := R.reduceAux_difference _ _ hb

end NormalizedSlides
end
end JonesRec.SkeinUV
#print axioms JonesRec.SkeinUV.NormalizedSlides.cancel_decreases
#print axioms JonesRec.SkeinUV.NormalizedSlides.reduce_degree
#print axioms JonesRec.SkeinUV.NormalizedSlides.reduce_difference
