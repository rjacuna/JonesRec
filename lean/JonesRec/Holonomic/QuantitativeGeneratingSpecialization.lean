import JonesRec.Holonomic.LaurentRecurrenceSpecialization
import JonesRec.Ore.GeneratingWindowBounds

/-! Degree and coefficient-band budgets through generating-field specialization.
Clearing a denominator in the generating variable does not increase Q-degree;
Taylor extraction preserves any supplied additive base-coefficient band. -/
namespace JonesRec.Holonomic
open Polynomial
open scoped LaurentPolynomial
noncomputable section
variable {K ι α : Type*} [Field K] [Fintype ι]

/-- Exact transposition of the two polynomial coefficient indices. -/
theorem coeff_coeff_swap (p : K[X][X]) (i j : ℕ) :
    ((Polynomial.Bivariate.swap p).coeff i).coeff j = (p.coeff j).coeff i := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add,coeff_add,hp,hq]
  | monomial n p =>
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add,coeff_add,hp,hq]
    | monomial m a =>
      rw [Polynomial.Bivariate.swap_monomial_monomial]
      by_cases hn : n=j <;> by_cases hm : m=i <;> simp [coeff_monomial,hn,hm]

theorem swap_coeff_natDegree_le (p : K[X][X]) (i : ℕ) :
    ((Polynomial.Bivariate.swap p).coeff i).natDegree ≤ p.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [coeff_coeff_swap,coeff_eq_zero_of_natDegree_lt hj,coeff_zero]

/-- An exact cleared generating family preserves the Q-degree of the original
family. The common denominator lies in K[x], independent of Q. -/
theorem cleared_generating_natDegree_le
    (p : ι → (RatFunc K)[X]) (d : K[X]) (b : ι → K[X][X])
    (hclear : ∀ i, (b i).map (algebraMap K[X] (RatFunc K)) =
      C (algebraMap K[X] (RatFunc K) d) * p i) (i : ι) :
    (b i).natDegree ≤ (p i).natDegree := by
  rw [← natDegree_map_eq_of_injective (IsFractionRing.injective K[X] (RatFunc K)) (b i),hclear]
  exact natDegree_C_mul_le _ _

/-- Specialization preserves a supplied coefficient band on the cleared
family. This is the interface for distinguished-base degree/span budgets;
no bound on that base is inferred merely from a bound on Q-degree. -/
theorem exists_specialized_rational_generating_relation_mem_of_cleared
    (p : ι → (RatFunc K)[X]) (hp : ∃ i, p i ≠ 0)
    (d : K[X]) (hd : d ≠ 0) (b : ι → K[X][X])
    (hclear : ∀ i, (b i).map (algebraMap K[X] (RatFunc K)) =
      C (algebraMap K[X] (RatFunc K) d) * p i)
    (B : AddSubgroup K[X])
    (hB : ∀ i j, (Polynomial.Bivariate.swap (b i)).coeff j ∈ B)
    (u : α → K) (F : α → ι → K[X])
    (hrel : ∀ n, ∑ i,
      (p i).eval ((algebraMap K[X] (RatFunc K)) (C (u n))) *
        (algebraMap K[X] (RatFunc K)) (F n i) = 0) :
    ∃ c : ι → K[X], (∃ i, c i ≠ 0) ∧ (∀ i, c i ∈ B) ∧
      ∀ n, ∑ i, (c i).eval (u n) * (F n i).eval 1 = 0 := by
  classical
  have hb : ∃ i, b i ≠ 0 := by
    obtain ⟨i,hi⟩ := hp
    refine ⟨i,?_⟩
    intro hz
    have he := hclear i
    rw [hz,Polynomial.map_zero] at he
    have hd' : algebraMap K[X] (RatFunc K) d ≠ 0 :=
      by simpa using (IsFractionRing.injective K[X] (RatFunc K)).ne hd
    exact (mul_ne_zero (Polynomial.C_ne_zero.mpr hd') hi) he.symm
  have hpoly : ∀ n, ∑ i, (b i).eval (C (u n)) * F n i = 0 := by
    intro n
    apply (IsFractionRing.injective K[X] (RatFunc K))
    simp only [map_sum,map_mul,map_zero]
    have he : ∀ i, (algebraMap K[X] (RatFunc K)) ((b i).eval (C (u n))) =
        (algebraMap K[X] (RatFunc K)) d *
          (p i).eval ((algebraMap K[X] (RatFunc K)) (C (u n))) := by
      intro i
      rw [← Polynomial.eval₂_at_apply,← Polynomial.eval_map,hclear,
        Polynomial.eval_mul,Polynomial.eval_C]
    simp_rw [he,mul_assoc]
    rw [← Finset.mul_sum,hrel,mul_zero]
  obtain ⟨c,hc,hcB,hs⟩ := exists_uniform_eval_one_relation_mem Finset.univ
    (fun i => Polynomial.Bivariate.swap (b i))
    (fun n => Polynomial.evalRingHom (u n)) F B (by simpa using hB)
    (by
      obtain ⟨i,hi⟩ := hb
      refine ⟨i,Finset.mem_univ _,?_⟩
      intro hz
      apply hi
      apply Polynomial.Bivariate.swap.injective
      simpa using hz)
    (by intro n; simpa only [swap_map_eval] using hpoly n)
  exact ⟨c,by simpa using hc,by simpa using hcB,hs⟩

/-- Rational generating specialization preserves an explicit polynomial-Q
budget and the original finite E-index set, including poles at x=1. -/
theorem exists_specialized_rational_generating_relation_degree
    (p : ι → (RatFunc K)[X]) (hp : ∃ i, p i ≠ 0) (D : ℕ)
    (hD : ∀ i, (p i).natDegree ≤ D)
    (u : α → K) (F : α → ι → K[X])
    (hrel : ∀ n, ∑ i,
      (p i).eval ((algebraMap K[X] (RatFunc K)) (C (u n))) *
        (algebraMap K[X] (RatFunc K)) (F n i) = 0) :
    ∃ c : ι → K[X], (∃ i, c i ≠ 0) ∧ (∀ i, (c i).natDegree ≤ D) ∧
      ∀ n, ∑ i, (c i).eval (u n) * (F n i).eval 1 = 0 := by
  obtain ⟨d,hd,b,hb⟩ := exists_common_generating_denominator p
  apply exists_specialized_rational_generating_relation_mem_of_cleared
    p hp d hd b hb (JonesRec.Ore.degreeBand K D) _ u F hrel
  intro i j
  exact (swap_coeff_natDegree_le (b i) j).trans
    ((cleared_generating_natDegree_le p d b hb i).trans (hD i))

/-- The same budgets descend from finite Laurent generating sources. Their
support translates do not change recurrence coefficients or their Q-degree. -/
theorem exists_specialized_laurent_relation_degree
    (p : ι → (RatFunc K)[X]) (hp : ∃ i, p i ≠ 0) (D : ℕ)
    (hD : ∀ i, (p i).natDegree ≤ D) (u : α → K)
    (T : α → ι → K[T;T⁻¹])
    (hrel : ∀ n, ∑ i,
      (p i).eval ((algebraMap K[X] (RatFunc K)) (C (u n))) * rationalLaurent (T n i) = 0) :
    ∃ c : ι → K[X], (∃ i, c i ≠ 0) ∧ (∀ i, (c i).natDegree ≤ D) ∧ ∀ n, ∑ i,
      (c i).eval (u n) * LaurentPolynomial.eval₂ (RingHom.id K) 1 (T n i) = 0 := by
  classical
  choose M F hF using fun n => exists_common_polynomial_sources (T n)
  have hmap : ∀ n i, (algebraMap K[X] (RatFunc K)) (F n i) =
      rationalLaurent (T n i) * rationalLaurent (LaurentPolynomial.T (M n:ℤ)) := by
    intro n i
    rw [← rationalLaurent_toLaurent,hF,map_mul]
  have hpoly : ∀ n, ∑ i,
      (p i).eval ((algebraMap K[X] (RatFunc K)) (C (u n))) *
        (algebraMap K[X] (RatFunc K)) (F n i) = 0 := by
    intro n
    simp_rw [hmap,← mul_assoc]
    rw [← Finset.sum_mul,hrel,zero_mul]
  obtain ⟨c,hc,hcD,hcF⟩ := exists_specialized_rational_generating_relation_degree p hp D hD u F hpoly
  refine ⟨c,hc,hcD,?_⟩
  intro n
  have hev : ∀ i, (F n i).eval 1 = LaurentPolynomial.eval₂ (RingHom.id K) 1 (T n i) :=
    fun i => polynomial_source_eval_one (T n i) (F n i) (M n) (hF n i)
  simpa only [hev] using hcF n

end
end JonesRec.Holonomic
#print axioms JonesRec.Holonomic.exists_specialized_laurent_relation_degree
#print axioms JonesRec.Holonomic.exists_specialized_rational_generating_relation_mem_of_cleared
