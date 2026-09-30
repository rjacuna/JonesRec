import Mathlib

/-!
# S9: reduction of a polynomial system mod `p` (C's Lemma 8)

A homogeneous linear system `L(x) w(g x) = N(x) w(x)` with `L ∈ ℤ[x]`, `N` a matrix over `ℤ[x]`, `g ∈ ℤ` (the class
system (★) in polynomial form, `JonesRec/Ore/Sys/Glue.lean`), and a nonzero solution `w` over `ℚ[x]` of degree
`≤ d`.

**Headlines** (namespace `JonesRec.Ore.Sys`).
* `exists_primitive_multiple`: clearing denominators and dividing by the content (the gcd of all coefficients of all
  entries) gives `v = a w` over `ℤ[x]`, `a ≠ 0`, of degree `≤ d`, with a coefficient prime to `p`.
* `exists_modp_multiple`: moreover `v` solves the system over `ℤ[x]`, so its reduction solves the reduced system.
* **`exists_modp_solution`**: a nonzero solution over `𝔽_p[x]` of degree `≤ d` of the reduced system.  So "no nonzero
  `𝔽_p`-solution of degree `≤ d`" (S10) implies "no nonzero `ℚ`-solution of degree `≤ d`".
-/

namespace JonesRec.Ore.Sys

open Polynomial

section Reduce

variable {ι : Type*} [Fintype ι]

/-- **Primitive multiple.**  A nonzero `w : ι → ℚ[x]` of degree `≤ d` has a nonzero rational multiple `a w` that is
the image of an integral `v : ι → ℤ[x]` of degree `≤ d` with some coefficient not divisible by `p`. -/
theorem exists_primitive_multiple (p : ℕ) [hp : Fact p.Prime] (d : ℕ) (w : ι → ℚ[X]) (hw : w ≠ 0)
    (hdeg : ∀ i, (w i).natDegree ≤ d) :
    ∃ (a : ℚ) (v : ι → ℤ[X]), a ≠ 0 ∧ (∀ i, (v i).map (Int.castRingHom ℚ) = C a * w i) ∧
      (∀ i, (v i).natDegree ≤ d) ∧ ∃ i t, ((v i).coeff t : ZMod p) ≠ 0 := by
  classical
  -- clear denominators
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    (fun it : ι × Fin (d + 1) => (w it.1).coeff it.2)
  have hb0 : (b : ℤ) ≠ 0 := nonZeroDivisors.coe_ne_zero b
  have hlift : ∀ i, ∃ u : ℤ[X], u.map (Int.castRingHom ℚ) = C ((b : ℤ) : ℚ) * w i := by
    intro i
    have : C ((b : ℤ) : ℚ) * w i ∈ lifts (Int.castRingHom ℚ) := by
      rw [lifts_iff_coeff_lifts]
      intro t
      rw [coeff_C_mul]
      by_cases ht : t ≤ d
      · obtain ⟨z, hz⟩ := hb (i, ⟨t, by omega⟩)
        refine ⟨z, ?_⟩
        rw [← zsmul_eq_mul]
        exact hz
      · rw [coeff_eq_zero_of_natDegree_lt (by have := hdeg i; omega), mul_zero]
        exact ⟨0, map_zero _⟩
    exact (mem_lifts _).1 this
  choose u hu using hlift
  have hinj : Function.Injective (Int.castRingHom ℚ) := RingHom.injective_int _
  have hudeg : ∀ i, (u i).natDegree ≤ d := fun i => by
    rw [← natDegree_map_eq_of_injective hinj, hu i]
    exact (natDegree_C_mul_le _ _).trans (hdeg i)
  -- the content `G` of all coefficients
  set s : Finset (ι × Fin (d + 1)) := Finset.univ
  set f : ι × Fin (d + 1) → ℤ := fun it => (u it.1).coeff it.2
  set G := s.gcd f
  have hne : ∃ i, w i ≠ 0 := by
    by_contra h
    push Not at h
    exact hw (funext h)
  obtain ⟨i₀, hi₀⟩ := hne
  obtain ⟨t₀, ht₀⟩ : ∃ t, (w i₀).coeff t ≠ 0 := by
    by_contra h
    push Not at h
    exact hi₀ (Polynomial.ext h)
  have ht₀d : t₀ ≤ d := by
    by_contra h
    exact ht₀ (coeff_eq_zero_of_natDegree_lt (by have := hdeg i₀; omega))
  have hf0 : f (i₀, ⟨t₀, by omega⟩) ≠ 0 := by
    intro h
    have := congrArg (fun q => q.coeff t₀) (hu i₀)
    simp only [coeff_map, coeff_C_mul] at this
    simp only [f] at h
    rw [h, map_zero] at this
    exact mul_ne_zero (by exact_mod_cast hb0) ht₀ this.symm
  have hG0 : G ≠ 0 := by
    intro h
    exact hf0 ((Finset.gcd_eq_zero_iff.1 h) _ (Finset.mem_univ _))
  have hdvd : ∀ i, C G ∣ u i := by
    intro i
    rw [C_dvd_iff_dvd_coeff]
    intro t
    by_cases ht : t ≤ d
    · exact Finset.gcd_dvd (f := f) (Finset.mem_univ (i, ⟨t, by omega⟩))
    · rw [coeff_eq_zero_of_natDegree_lt (by have := hudeg i; omega)]
      exact dvd_zero _
  choose v hv using hdvd
  refine ⟨((b : ℤ) : ℚ) / (G : ℚ), v, ?_, fun i => ?_, fun i => ?_, ?_⟩
  · exact div_ne_zero (by exact_mod_cast hb0) (by exact_mod_cast hG0)
  · have h := hu i
    rw [hv i, Polynomial.map_mul, map_C, eq_intCast] at h
    have hG' : (G : ℚ) ≠ 0 := by exact_mod_cast hG0
    calc (v i).map (Int.castRingHom ℚ) = C (G : ℚ)⁻¹ * (C (G : ℚ) * (v i).map (Int.castRingHom ℚ)) := by
          rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ hG', C_1, one_mul]
      _ = C (((b : ℤ) : ℚ) / (G : ℚ)) * w i := by
          rw [h, ← mul_assoc, ← C_mul, div_eq_inv_mul]
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro t ht
    have h := congrArg (fun q => q.coeff t) (hv i)
    simp only [coeff_C_mul] at h
    rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hudeg i) (by exact_mod_cast ht))] at h
    exact (mul_eq_zero.1 h.symm).resolve_left hG0
  · -- some coefficient of `v` is prime to `p`, else `p G ∣ G`
    by_contra h
    push Not at h
    have hpG : (p : ℤ) * G ∣ G := by
      apply Finset.dvd_gcd
      intro it _
      have h1 : f it = G * (v it.1).coeff it.2 := by
        simp only [f]; rw [hv it.1, coeff_C_mul]
      rw [h1, mul_comm (p : ℤ) G]
      exact mul_dvd_mul_left G ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 (h it.1 it.2))
    obtain ⟨c, hc⟩ := hpG
    have h1 : (p : ℤ) * c = 1 := by
      have : G * ((p : ℤ) * c) = G * 1 := by rw [mul_one, mul_left_comm, ← mul_assoc]; exact hc.symm
      exact mul_left_cancel₀ hG0 this
    have hunit : IsUnit (p : ℤ) := IsUnit.of_mul_eq_one _ h1
    rw [Int.isUnit_iff] at hunit
    have := hp.out.two_le
    omega

/-- **S9, with the integral multiple exposed.**  For a nonzero solution `w` over `ℚ[x]` of degree `≤ d` of
`L(x) w(g x) = N(x) w(x)` (`L`, `N` over `ℤ[x]`, `g ∈ ℤ`): a primitive integral multiple `v` (`v = a w`, `a ≠ 0`, a
coefficient prime to `p`) whose reduction solves the reduced system. -/
theorem exists_modp_multiple (p : ℕ) [Fact p.Prime] (g : ℤ) (L : ℤ[X]) (N : Matrix ι ι ℤ[X]) (d : ℕ)
    (w : ι → ℚ[X]) (hw : w ≠ 0) (hdeg : ∀ i, (w i).natDegree ≤ d)
    (hsys : ∀ I, L.map (Int.castRingHom ℚ) * (w I).comp (C (g : ℚ) * X) =
      ∑ J, (N I J).map (Int.castRingHom ℚ) * w J) :
    ∃ (a : ℚ) (v : ι → ℤ[X]), a ≠ 0 ∧ (∀ i, (v i).map (Int.castRingHom ℚ) = C a * w i) ∧
      (∀ i, (v i).natDegree ≤ d) ∧ (∃ i t, ((v i).coeff t : ZMod p) ≠ 0) ∧
      ∀ I, L.map (Int.castRingHom (ZMod p)) * ((v I).map (Int.castRingHom (ZMod p))).comp (C (g : ZMod p) * X) =
        ∑ J, (N I J).map (Int.castRingHom (ZMod p)) * (v J).map (Int.castRingHom (ZMod p)) := by
  obtain ⟨a, v, ha, hv, hvdeg, hprim⟩ := exists_primitive_multiple p d w hw hdeg
  have hinj : Function.Injective (Polynomial.map (Int.castRingHom ℚ)) :=
    Polynomial.map_injective _ (RingHom.injective_int _)
  -- the integral system
  have hZ : ∀ I, L * (v I).comp (C g * X) = ∑ J, N I J * v J := by
    intro I
    apply hinj
    rw [Polynomial.map_mul, Polynomial.map_comp, Polynomial.map_mul, map_C, map_X, eq_intCast, hv I,
      Polynomial.map_sum]
    simp only [Polynomial.map_mul, hv]
    rw [mul_comp, C_comp, mul_left_comm, hsys I, Finset.mul_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    ring
  refine ⟨a, v, ha, hv, hvdeg, hprim, fun I => ?_⟩
  have := congrArg (Polynomial.map (Int.castRingHom (ZMod p))) (hZ I)
  rw [Polynomial.map_mul, Polynomial.map_comp, Polynomial.map_mul, map_C, map_X, eq_intCast,
    Polynomial.map_sum] at this
  simpa only [Polynomial.map_mul] using this

/-- **S9 (C's Lemma 8).**  A nonzero solution over `ℚ[x]` of degree `≤ d` of `L(x) w(g x) = N(x) w(x)`, with `L`, `N`
over `ℤ[x]` and `g ∈ ℤ`, gives a nonzero solution over `𝔽_p[x]` of degree `≤ d` of the reduced system. -/
theorem exists_modp_solution (p : ℕ) [Fact p.Prime] (g : ℤ) (L : ℤ[X]) (N : Matrix ι ι ℤ[X]) (d : ℕ)
    (w : ι → ℚ[X]) (hw : w ≠ 0) (hdeg : ∀ i, (w i).natDegree ≤ d)
    (hsys : ∀ I, L.map (Int.castRingHom ℚ) * (w I).comp (C (g : ℚ) * X) =
      ∑ J, (N I J).map (Int.castRingHom ℚ) * w J) :
    ∃ wb : ι → (ZMod p)[X], wb ≠ 0 ∧ (∀ i, (wb i).natDegree ≤ d) ∧
      ∀ I, L.map (Int.castRingHom (ZMod p)) * (wb I).comp (C (g : ZMod p) * X) =
        ∑ J, (N I J).map (Int.castRingHom (ZMod p)) * wb J := by
  obtain ⟨-, v, -, -, hvdeg, ⟨i₀, t₀, ht₀⟩, hred⟩ := exists_modp_multiple p g L N d w hw hdeg hsys
  refine ⟨fun i => (v i).map (Int.castRingHom (ZMod p)), ?_, fun i => (natDegree_map_le).trans (hvdeg i), hred⟩
  intro h
  apply ht₀
  have := congrArg (fun q => q.coeff t₀) (congrFun h i₀)
  simpa [coeff_map] using this

end Reduce

end JonesRec.Ore.Sys
