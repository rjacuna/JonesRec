import Mathlib

/-! Nonzero specialization of generating-variable relations. Naively setting
the generating variable to zero can erase every coefficient of a relation.
The least nonzero coefficient of the whole coefficient family avoids this:
all lower coefficients vanish, so the product identity specializes to a
nonzero relation on the constant terms of the generating functions. -/
namespace JonesRec.Holonomic
open Polynomial

variable {R ι : Type*} [CommRing R]

/-- The first nonzero degree of a finite family depends only on its
coefficients, not on the generating functions it will act on. -/
theorem exists_first_family_coefficient (I : Finset ι) (p : ι → R[X])
    (hp : ∃ i ∈ I, p i ≠ 0) :
    ∃ d : ℕ, (∃ i ∈ I, (p i).coeff d ≠ 0) ∧
      ∀ i ∈ I, ∀ k < d, (p i).coeff k = 0 := by
  classical
  have hex : ∃ d : ℕ, ∃ i ∈ I, (p i).coeff d ≠ 0 := by
    obtain ⟨i, hi, hp⟩ := hp
    by_contra hn
    apply hp
    ext d
    simp only [coeff_zero]
    by_contra hd
    exact hn ⟨d, i, hi, hd⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  intro i hi k hk
  by_contra hn
  exact Nat.find_min hex hk ⟨i, hi, hn⟩

/-- Taylor extraction at one does not enlarge an additive coefficient band.
Taking the band of q-Laurent polynomials supported in a fixed interval shows
that the nonzero-specialization step preserves the coefficient q-span budget. -/
theorem taylor_one_coeff_mem (B : AddSubgroup R) (p : R[X])
    (hp : ∀ k, p.coeff k ∈ B) (d : ℕ) : (taylor 1 p).coeff d ∈ B := by
  have he : taylor (1 : R) p =
      ∑ k ∈ p.support, taylor 1 (monomial k (p.coeff k)) := by
    rw [← map_sum, ← p.as_sum_support]
  rw [he, finsetSum_coeff]
  apply B.sum_mem
  intro k hk
  simp only [taylor_coeff, hasseDeriv_monomial, eval_monomial, one_pow, mul_one]
  simpa only [nsmul_eq_mul] using B.nsmul_mem (hp k) (k.choose d)

theorem coeff_mul_of_lower_zero (p f : R[X]) (d : ℕ)
    (hp : ∀ k < d, p.coeff k = 0) :
    (p * f).coeff d = p.coeff d * f.coeff 0 := by
  rw [coeff_mul]
  apply Finset.sum_eq_single (d, 0)
  · intro ij hij hne
    have hsum : ij.1 + ij.2 = d := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    have hlt : ij.1 < d := by
      by_contra hn
      have he : ij = (d, 0) := Prod.ext (by omega) (by omega)
      exact hne he
    rw [hp _ hlt, zero_mul]
  · intro hn
    exact (hn (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by simp))).elim

/-- A finite polynomial identity has a nonzero relation on constant terms,
obtained without supposing its naive constant-coefficient vector is nonzero. -/
theorem exists_nonzero_constant_relation (I : Finset ι) (p f : ι → R[X])
    (hp : ∃ i ∈ I, p i ≠ 0) (hrel : ∑ i ∈ I, p i * f i = 0) :
    ∃ d : ℕ, (∃ i ∈ I, (p i).coeff d ≠ 0) ∧
      (∀ i ∈ I, ∀ k < d, (p i).coeff k = 0) ∧
      ∑ i ∈ I, (p i).coeff d * (f i).coeff 0 = 0 := by
  obtain ⟨d, hd, hlow⟩ := exists_first_family_coefficient I p hp
  refine ⟨d, hd, hlow, ?_⟩
  have hh := congrArg (fun z : R[X] => z.coeff d) hrel
  simp only [finsetSum_coeff, coeff_zero] at hh
  convert hh using 1
  apply Finset.sum_congr rfl
  intro i hi
  exact (coeff_mul_of_lower_zero (p i) (f i) d (hlow i hi)).symm

/-- Specialization at an arbitrary point after extracting the first surviving
Taylor coefficient. In particular, use `x = 1` for generating functions. -/
theorem exists_nonzero_eval_relation (I : Finset ι) (p f : ι → R[X]) (x : R)
    (hp : ∃ i ∈ I, p i ≠ 0) (hrel : ∑ i ∈ I, p i * f i = 0) :
    ∃ d : ℕ, (∃ i ∈ I, (taylor x (p i)).coeff d ≠ 0) ∧
      ∑ i ∈ I, (taylor x (p i)).coeff d * (f i).eval x = 0 := by
  have hn : ∃ i ∈ I, taylor x (p i) ≠ 0 := by
    obtain ⟨i, hi, hp⟩ := hp
    exact ⟨i, hi, fun h => hp (comp_X_add_C_eq_zero_iff.mp h)⟩
  have hh : ∑ i ∈ I, taylor x (p i) * taylor x (f i) = 0 := by
    have h := congrArg (fun z : R[X] => z.comp (X + C x)) hrel
    simpa only [sum_comp, mul_comp, zero_comp, taylor_apply] using h
  obtain ⟨d, hd, _, he⟩ := exists_nonzero_constant_relation I
    (fun i => taylor x (p i)) (fun i => taylor x (f i)) hn hh
  exact ⟨d, hd, by simpa only [taylor_coeff_zero] using he⟩

/-- Uniform extraction through any family of coefficient homomorphisms.
For recurrences, the parameter is the sequence index and `specialize n`
evaluates Q at q^n. The surviving degree is chosen before this evaluation. -/
theorem exists_uniform_constant_relation {S α : Type*} [CommRing S]
    (I : Finset ι) (p : ι → R[X]) (specialize : α → R →+* S)
    (f : α → ι → S[X]) (hp : ∃ i ∈ I, p i ≠ 0)
    (hrel : ∀ n, ∑ i ∈ I, (p i).map (specialize n) * f n i = 0) :
    ∃ d : ℕ, (∃ i ∈ I, (p i).coeff d ≠ 0) ∧
      ∀ n, ∑ i ∈ I, specialize n ((p i).coeff d) * (f n i).coeff 0 = 0 := by
  obtain ⟨d, hd, hlow⟩ := exists_first_family_coefficient I p hp
  refine ⟨d, hd, ?_⟩
  intro n
  have hh := congrArg (fun z : S[X] => z.coeff d) (hrel n)
  simp only [finsetSum_coeff, coeff_zero] at hh
  convert hh using 1
  apply Finset.sum_congr rfl
  intro i hi
  have hl : ∀ k < d, ((p i).map (specialize n)).coeff k = 0 := by
    intro k hk
    simp only [coeff_map, hlow i hi k hk, map_zero]
  rw [coeff_mul_of_lower_zero _ _ d hl, coeff_map]

/-- Uniform specialization at one; this is the nonzero-output step for an
auxiliary generating variable. No injectivity of individual evaluations is
assumed, and no division by a generating-variable factor is required. -/
theorem exists_uniform_eval_one_relation {S α : Type*} [CommRing S]
    (I : Finset ι) (p : ι → R[X]) (specialize : α → R →+* S)
    (f : α → ι → S[X]) (hp : ∃ i ∈ I, p i ≠ 0)
    (hrel : ∀ n, ∑ i ∈ I, (p i).map (specialize n) * f n i = 0) :
    ∃ c : ι → R, (∃ i ∈ I, c i ≠ 0) ∧
      ∀ n, ∑ i ∈ I, specialize n (c i) * (f n i).eval 1 = 0 := by
  have hn : ∃ i ∈ I, taylor 1 (p i) ≠ 0 := by
    obtain ⟨i, hi, hp⟩ := hp
    exact ⟨i, hi, fun h => hp (comp_X_add_C_eq_zero_iff.mp h)⟩
  have hh : ∀ n, ∑ i ∈ I,
      (taylor 1 (p i)).map (specialize n) * taylor 1 (f n i) = 0 := by
    intro n
    have h := congrArg (taylor (1 : S)) (hrel n)
    simpa only [map_sum, taylor_mul, map_zero, map_taylor, map_one] using h
  obtain ⟨d, hd, he⟩ := exists_uniform_constant_relation I
    (fun i => taylor 1 (p i)) specialize (fun n i => taylor 1 (f n i)) hn hh
  refine ⟨fun i => (taylor 1 (p i)).coeff d, hd, ?_⟩
  intro n
  simpa only [taylor_coeff_zero] using he n

/-- The uniform extraction theorem with its coefficient-band preservation.
Only integer linear combinations are introduced by Taylor expansion at one. -/
theorem exists_uniform_eval_one_relation_mem {S α : Type*} [CommRing S]
    (I : Finset ι) (p : ι → R[X]) (specialize : α → R →+* S)
    (f : α → ι → S[X]) (B : AddSubgroup R)
    (hB : ∀ i ∈ I, ∀ k, (p i).coeff k ∈ B)
    (hp : ∃ i ∈ I, p i ≠ 0)
    (hrel : ∀ n, ∑ i ∈ I, (p i).map (specialize n) * f n i = 0) :
    ∃ c : ι → R, (∃ i ∈ I, c i ≠ 0) ∧ (∀ i ∈ I, c i ∈ B) ∧
      ∀ n, ∑ i ∈ I, specialize n (c i) * (f n i).eval 1 = 0 := by
  have hn : ∃ i ∈ I, taylor 1 (p i) ≠ 0 := by
    obtain ⟨i, hi, hp⟩ := hp
    exact ⟨i, hi, fun h => hp (comp_X_add_C_eq_zero_iff.mp h)⟩
  have hh : ∀ n, ∑ i ∈ I,
      (taylor 1 (p i)).map (specialize n) * taylor 1 (f n i) = 0 := by
    intro n
    have h := congrArg (taylor (1 : S)) (hrel n)
    simpa only [map_sum, taylor_mul, map_zero, map_taylor, map_one] using h
  obtain ⟨d, hd, he⟩ := exists_uniform_constant_relation I
    (fun i => taylor 1 (p i)) specialize (fun n i => taylor 1 (f n i)) hn hh
  refine ⟨fun i => (taylor 1 (p i)).coeff d, hd, ?_, ?_⟩
  · intro i hi
    exact taylor_one_coeff_mem B (p i) (hB i hi) d
  · intro n
    simpa only [taylor_coeff_zero] using he n

end JonesRec.Holonomic
