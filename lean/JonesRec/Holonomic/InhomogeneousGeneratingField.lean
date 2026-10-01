import JonesRec.Holonomic.InhomogeneousGenerating
import JonesRec.Holonomic.LaurentRecurrenceSpecialization
import JonesRec.Holonomic.MultiAction

/-! Actual nonzero recurrence coefficients over the generating-variable field,
constructed from an inhomogeneous pointwise shifted relation. -/
namespace JonesRec.Holonomic
open Polynomial
open scoped LaurentPolynomial
variable {K α ι κ : Type*} [Field K] [Fintype ι] [Fintype κ]
noncomputable section

def generatingCoefficient (p : K[X][X]) : (RatFunc K)[X] :=
  (Polynomial.Bivariate.swap p).map (algebraMap K[X] (RatFunc K))

theorem generatingCoefficient_ne_zero (p : K[X][X]) (hp : p ≠ 0) :
    generatingCoefficient p ≠ 0 := by
  intro hz
  have hs : Polynomial.Bivariate.swap p = 0 := by
    apply Polynomial.map_injective (algebraMap K[X] (RatFunc K))
      (IsFractionRing.injective K[X] (RatFunc K))
    simpa only [Polynomial.map_zero, generatingCoefficient] using hz
  apply hp
  apply Polynomial.Bivariate.swap.injective
  simpa using hs

theorem generatingCoefficient_eval (p : K[X][X]) (u : K) :
    (generatingCoefficient p).eval ((algebraMap K[X] (RatFunc K)) (C u)) =
      rationalLaurent (Polynomial.toLaurent (p.map (Polynomial.evalRingHom u))) := by
  rw [generatingCoefficient, Polynomial.eval_map_apply, rationalLaurent_toLaurent]
  congr 1
  have h := swap_map_eval (Polynomial.Bivariate.swap p) u
  simpa only [Polynomial.Bivariate.swap_swap_apply] using h.symm

/-- Distinct internal shifts give a nonzero coefficient family over K(x).
The right side is the exact boundary generating source with its common
translation retained. No recurrence for that boundary is assumed here. -/
theorem exists_inhomogeneous_generating_field_relation
    (shift : κ → ℤ) (hinj : Function.Injective shift)
    (c : ι → κ → K[X]) (hc : ∃ i l, c i l ≠ 0)
    (u : α → K) (source : α → ι → K[T;T⁻¹]) (boundary : α → K[T;T⁻¹])
    (hlocal : ∀ n k, ∑ i, ∑ l, (c i l).eval (u n) *
      (source n i).coeff (k+shift l) = (boundary n).coeff k) :
    ∃ L : ℤ, ∃ p : ι → (RatFunc K)[X], (∃ i, p i ≠ 0) ∧
      ∀ n, ∑ i, (p i).eval ((algebraMap K[X] (RatFunc K)) (C (u n))) *
        rationalLaurent (source n i) =
          rationalLaurent (LaurentPolynomial.T L * boundary n) := by
  classical
  let L : ℤ := ∑ l, |shift l|
  have hL : ∀ l, shift l ≤ L := by
    intro l
    exact (le_abs_self _).trans
      (Finset.single_le_sum (fun j _ => abs_nonneg (shift j)) (Finset.mem_univ l))
  refine ⟨L, fun i => generatingCoefficient (shiftCoefficient shift L (c i)), ?_, ?_⟩
  · obtain ⟨i,l,hi⟩ := hc
    exact ⟨i, generatingCoefficient_ne_zero _ (shiftCoefficient_ne_zero shift hinj L hL (c i) l hi)⟩
  · intro n
    have h := laurent_relation_of_inhomogeneous_shifted_relation
      (Polynomial.evalRingHom (u n)) shift L hL c (source n) (boundary n) (hlocal n)
    have hmap := congrArg rationalLaurent h
    simpa only [map_sum, map_mul, ← generatingCoefficient_eval] using hmap

/-- The separating map is constructed from the finite shift family. Source
collisions under this map are summed exactly, including boundary terms. -/
theorem exists_lattice_generating_field_relation (r : ℕ)
    (shift : κ → Index r) (hinj : Function.Injective shift)
    (c : ι → κ → K[X]) (hc : ∃ i l, c i l ≠ 0)
    (u : α → K) (source : α → ι → AddMonoidAlgebra K (Index r))
    (boundary : α → AddMonoidAlgebra K (Index r))
    (hlocal : ∀ n k, ∑ i, ∑ l, (c i l).eval (u n) *
      (source n i).coeff (k+shift l) = (boundary n).coeff k) :
    ∃ ψ : Index r →+ ℤ, ∃ L : ℤ, ∃ p : ι → (RatFunc K)[X],
      (∃ i, p i ≠ 0) ∧ ∀ n,
        ∑ i, (p i).eval ((algebraMap K[X] (RatFunc K)) (C (u n))) *
          rationalLaurent (latticePushforward ψ (source n i)) =
            rationalLaurent (LaurentPolynomial.T L * latticePushforward ψ (boundary n)) := by
  obtain ⟨ψ,hψ⟩ := exists_separating_lattice_map r shift hinj
  obtain ⟨L,p,hp,h⟩ := exists_inhomogeneous_generating_field_relation
    (fun l => ψ (shift l)) hψ c hc u
    (fun n i => latticePushforward ψ (source n i))
    (fun n => latticePushforward ψ (boundary n))
    (fun n => latticePushforward_inhomogeneous_relation
      (Polynomial.evalRingHom (u n)) ψ shift c (source n) (boundary n) (hlocal n))
  exact ⟨ψ,L,p,hp,h⟩

end
end JonesRec.Holonomic

#print axioms JonesRec.Holonomic.exists_inhomogeneous_generating_field_relation
#print axioms JonesRec.Holonomic.exists_lattice_generating_field_relation
