import JonesRec.Holonomic.GeneratingSpecialization
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.RingTheory.Localization.Integral

/-! Clear a whole finite recurrence coefficient family over K(x) with one
nonzero polynomial in x. No evaluation of rational functions is involved. -/
namespace JonesRec.Holonomic
open Polynomial
variable {K ι : Type*} [Field K] [Fintype ι]

attribute [local instance] Polynomial.algebra Polynomial.isLocalization in
theorem exists_common_generating_denominator (p : ι → (RatFunc K)[X]) :
    ∃ d : K[X], d ≠ 0 ∧ ∃ b : ι → K[X][X],
      ∀ i, (b i).map (algebraMap K[X] (RatFunc K)) =
        C (algebraMap K[X] (RatFunc K) d) * p i := by
  classical
  obtain ⟨⟨_,d,hd,rfl⟩,h⟩ :=
    IsLocalization.exist_integer_multiples_of_finite
      (Submonoid.map (Polynomial.C : K[X] →+* K[X][X]) (nonZeroDivisors K[X])) p
  have hb : ∀ i, ∃ b : K[X][X],
      b.map (algebraMap K[X] (RatFunc K)) =
        C (algebraMap K[X] (RatFunc K) d) * p i := by
    intro i
    obtain ⟨b,hb,_⟩ := Polynomial.exists_support_eq_of_mem_lifts (h i)
    change b.map (algebraMap K[X] (RatFunc K)) =
      (C d).map (algebraMap K[X] (RatFunc K)) * p i at hb
    exact ⟨b, by simpa only [map_C] using hb⟩
  choose b hb using hb
  exact ⟨d, nonZeroDivisors.ne_zero hd, b, hb⟩

theorem exists_nonzero_cleared_generating_family (p : ι → (RatFunc K)[X])
    (hp : ∃ i, p i ≠ 0) :
    ∃ d : K[X], d ≠ 0 ∧ ∃ b : ι → K[X][X],
      (∃ i, b i ≠ 0) ∧ ∀ i,
        (b i).map (algebraMap K[X] (RatFunc K)) =
          C (algebraMap K[X] (RatFunc K) d) * p i := by
  obtain ⟨d,hd,b,hb⟩ := exists_common_generating_denominator p
  refine ⟨d,hd,b,?_,hb⟩
  obtain ⟨i,hi⟩ := hp
  refine ⟨i,?_⟩
  intro hz
  have he := hb i
  rw [hz, Polynomial.map_zero] at he
  have hd' : algebraMap K[X] (RatFunc K) d ≠ 0 :=
    by simpa using (IsFractionRing.injective K[X] (RatFunc K)).ne hd
  exact (mul_ne_zero (Polynomial.C_ne_zero.mpr hd') hi) he.symm

theorem swap_map_eval (p : K[X][X]) (u : K) :
    (Polynomial.Bivariate.swap p).map (Polynomial.evalRingHom u) = p.eval (C u) := by
  simpa [Polynomial.aeval_def] using
    (Polynomial.Bivariate.aveal_eq_map_swap (A := K) u p).symm

/-- Clearing denominators and extracting a uniform Taylor coefficient at one
produces a nonzero polynomial-Q relation. The rational coefficients need not
be defined at x=1; they are never evaluated there. -/
theorem exists_specialized_rational_generating_relation {α : Type*}
    (p : ι → (RatFunc K)[X]) (hp : ∃ i, p i ≠ 0)
    (u : α → K) (F : α → ι → K[X])
    (hrel : ∀ n, ∑ i,
      (p i).eval ((algebraMap K[X] (RatFunc K)) (C (u n))) *
        (algebraMap K[X] (RatFunc K)) (F n i) = 0) :
    ∃ c : ι → K[X], (∃ i, c i ≠ 0) ∧
      ∀ n, ∑ i, (c i).eval (u n) * (F n i).eval 1 = 0 := by
  classical
  obtain ⟨d,hd,b,hb,hmap⟩ := exists_nonzero_cleared_generating_family p hp
  have hpoly : ∀ n, ∑ i, (b i).eval (C (u n)) * F n i = 0 := by
    intro n
    apply (IsFractionRing.injective K[X] (RatFunc K))
    simp only [map_sum, map_mul, map_zero]
    have he : ∀ i, (algebraMap K[X] (RatFunc K)) ((b i).eval (C (u n))) =
        (algebraMap K[X] (RatFunc K)) d *
          (p i).eval ((algebraMap K[X] (RatFunc K)) (C (u n))) := by
      intro i
      rw [← Polynomial.eval₂_at_apply, ← Polynomial.eval_map, hmap,
        Polynomial.eval_mul, Polynomial.eval_C]
    simp_rw [he, mul_assoc]
    rw [← Finset.mul_sum, hrel, mul_zero]
  obtain ⟨c,hc,hs⟩ := exists_uniform_eval_one_relation Finset.univ
    (fun i => Polynomial.Bivariate.swap (b i))
    (fun n => Polynomial.evalRingHom (u n)) F
    (by
      obtain ⟨i,hi⟩ := hb
      refine ⟨i,Finset.mem_univ _,?_⟩
      intro hz
      apply hi
      apply Polynomial.Bivariate.swap.injective
      simpa using hz)
    (by intro n; simpa only [swap_map_eval] using hpoly n)
  exact ⟨c,by simpa using hc,hs⟩

end JonesRec.Holonomic

#print axioms JonesRec.Holonomic.exists_nonzero_cleared_generating_family
