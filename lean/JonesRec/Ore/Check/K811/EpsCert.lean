import JonesRec.Ore.Check.K811.Factor
import JonesRec.Ore.Check.K811.EpsData
import JonesRec.Ore.CertFp

/-!
# The `ε` certificate of `Â(8_11)` (L4): `hlc1` and `hS`

`ε(Â) ∈ ℚ(M)[L]` has the coefficients `e_b(M) = aᵦ(1, M)` (`ListPoly.coeff_eps_opQ`; there is no `(q - 1)`-content:
`e₁₃ ≠ 0`).  Over `ℚ(M)`, `ε(Â) = (L - 1)(L + M³)² A_K(M, L) · (content in M)` with `A_K` of `L`-degree `10`
irreducible, so every divisor of degree strictly between `0` and `13` has degree in `S = {1, 2, 3, 10, 11, 12}`.
This is certified without factoring over `ℚ(M)`:

1. the monic transform `F = C(e₁₃)⁻¹ · scaleRoots ε e₁₃ = Y¹³ + ∑_{i<13} eᵢ e₁₃^(12-i) Yⁱ` has coefficients in `ℤ[M]`
   (`Et`), and a divisor of `ε` of degree `k` gives a monic divisor of `F` of degree `k` over `ℚ(M)`;
2. Gauss's lemma for monic divisors (`ListPoly.exists_monic_factor_map_of_monic`) over `ℚ[M]` at `M = 3`, then over
   `ℤ` modulo `13`, gives a monic divisor of degree `k` of `F(3, Y) mod 13`;
3. `F(3, Y) mod 13 = (Y + 11)(Y + 2)² f₁₀` (evaluation at the 13 points of `𝔽_13`), with `f₁₀` irreducible (Rabin's
   test, `JonesRec/Ore/Rabin.lean`, with the certificate of `EpsData.lean`), so `k` is a subset sum of `(1, 1, 1, 10)`.

The values `e_b(3) mod 13` are the kernel checks `eps00`, …, `eps13` (`Ident00.lean`, …).

**Headlines** (namespace `JonesRec.Ore.Check.K811`).  `eps_natDegree : (eps Ahat).natDegree = 13` (`hlc1`) and
`eps_divisors` (`hS` with `S = {1, 2, 3, 10, 11, 12}`); `f10_irreducible`.
-/

set_option maxRecDepth 100000

namespace JonesRec.Ore.Check.K811

open Polynomial JonesRec.Ore JonesRec.Ore.ListPoly JonesRec.Ore.DCurv JonesRec.Ore.CertFp

/-! ## `f₁₀` is irreducible over `𝔽_13` -/

instance fact_prime_13 : Fact (Nat.Prime 13) := ⟨by norm_num⟩

theorem f10_monic : f10.Monic := by unfold f10; monicity!
theorem f10_deg : f10.natDegree = 10 := by unfold f10; compute_degree!

theorem A10_charpoly : A10.charpoly = f10 := by
  refine charpoly_eq_of_LU A10 f10 f10_monic f10_deg ts10 (by decide) Ls10 Us10
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro k
  fin_cases k <;> simp only [f10, eval_mul, eval_pow, eval_add, eval_C, eval_X] <;> decide +kernel

theorem B10_chain : ∀ j : Fin 10, B10 j.succ = B10 j.castSucc ^ 13 := by decide +kernel

theorem B10_last : B10 (Fin.last 10) = A10 := by decide +kernel

theorem B10_inv5 : (B10 5 - A10) * Binv5 = 1 := by decide +kernel

theorem B10_inv2 : (B10 2 - A10) * Binv2 = 1 := by decide +kernel

/-- **`f₁₀` is irreducible over `𝔽_13`** (Rabin's test for degree `10 = 2 · 5`). -/
theorem f10_irreducible : Irreducible f10 := by
  have hchain := pow_pow_of_chain A10 13 10 B10 (by decide +kernel) B10_chain
  refine irreducible_of_frobenius_matrix (by norm_num) f10 f10_monic f10_deg A10 A10_charpoly ?_ ?_
  · have h := hchain (Fin.last 10)
    rw [Fin.val_last] at h
    rw [ZMod.card, h, B10_last]
  · intro ℓ hℓ hdvd
    have hℓ10 : ℓ ≤ 10 := Nat.le_of_dvd (by norm_num) hdvd
    have h25 : ℓ = 2 ∨ ℓ = 5 := by
      interval_cases ℓ <;> first | (left; rfl) | (right; rfl) | (exfalso; revert hℓ; decide) |
        (exfalso; revert hdvd; decide)
    rw [ZMod.card]
    rcases h25 with rfl | rfl
    · have h := hchain ⟨5, by norm_num⟩
      rw [show (10 / 2 : ℕ) = 5 from rfl, h]
      exact (Matrix.isUnit_det_of_right_inverse B10_inv5).ne_zero
    · have h := hchain ⟨2, by norm_num⟩
      rw [show (10 / 5 : ℕ) = 2 from rfl, h]
      exact (Matrix.isUnit_det_of_right_inverse B10_inv2).ne_zero

/-! ## The coefficients of `ε(Â)` -/

/-- `e_b ∈ ℤ[M]`: the coefficient of `L^b` in `ε(Â(8_11))` (row `b` of `Â` at `q = 1`). -/
noncomputable def e (b : ℕ) : ℤ[X] := polyOfList (rowVals 1 (rows.getD b (0, [])))

lemma coeff_eps_Ahat (b : ℕ) : (eps Ahat).coeff b = ιZ1 (e b) := coeff_eps_opQ rows _ b

lemma e_of_le {b : ℕ} (hb : 14 ≤ b) : e b = 0 := by
  rw [e, rows_getD_of_le hb]; rfl

lemma epsVal (b : ℕ) (hb : b < 14) : hornerI (rowVals 1 (rows.getD b (0, []))) 3 % 13 = vv b := by
  interval_cases b
  · exact eps00
  · exact eps01
  · exact eps02
  · exact eps03
  · exact eps04
  · exact eps05
  · exact eps06
  · exact eps07
  · exact eps08
  · exact eps09
  · exact eps10
  · exact eps11
  · exact eps12
  · exact eps13

/-- `e_b(3) mod 13`. -/
lemma e_eval (b : ℕ) (hb : b < 14) : (((e b).eval 3 : ℤ) : ZMod 13) = (vv b : ZMod 13) := by
  rw [e, eval_polyOfList_int, ← epsVal b hb]
  exact (ZMod.intCast_mod _ 13).symm

lemma e13_ne : e 13 ≠ 0 := by
  intro h
  have := e_eval 13 (by norm_num)
  rw [h, eval_zero, Int.cast_zero] at this
  exact absurd this.symm (by decide)

/-- **`hlc1`: `ε(Â(8_11))` has degree `13` in `L`.** -/
theorem eps_natDegree : (eps Ahat).natDegree = 13 := by
  refine natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rw [coeff_eps_Ahat, e_of_le (by exact_mod_cast hN), map_zero]
  · rw [coeff_eps_Ahat]; exact ιZ1_ne_zero e13_ne

/-! ## The monic transform -/

/-- The coefficients `eᵢ e₁₃^(12-i)` of the monic transform. -/
noncomputable def et (i : ℕ) : ℤ[X] := e i * e 13 ^ (12 - i)

/-- `F = Y¹³ + ∑_{i<13} eᵢ e₁₃^(12-i) Yⁱ ∈ ℤ[M][Y]`. -/
noncomputable def Et : ℤ[X][X] := X ^ 13 + ∑ i : Fin 13, C (et i) * X ^ (i : ℕ)

lemma coeff_Et (n : ℕ) : Et.coeff n = if n = 13 then 1 else if n < 13 then et n else 0 := by
  rw [Et, coeff_add, coeff_X_pow, Fin.sum_univ_eq_sum_range (fun i => C (et i) * X ^ i) 13, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq (Finset.range 13) n]
  simp only [Finset.mem_range]
  split_ifs <;> first | omega | simp

theorem Et_monic : Et.Monic := by
  unfold Et
  refine monic_X_pow_add ?_
  exact lt_of_le_of_lt (degree_sum_le _ _) ((Finset.sup_lt_iff (WithBot.bot_lt_coe 13)).2 fun i _ =>
    lt_of_le_of_lt (degree_C_mul_X_pow_le _ _) (by exact_mod_cast i.isLt))

theorem Et_natDegree : Et.natDegree = 13 := by
  refine natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro N hN
    have hN' : (13 : ℕ) < N := by exact_mod_cast hN
    rw [coeff_Et, if_neg (by omega), if_neg (by omega)]
  · rw [coeff_Et, if_pos rfl]; exact one_ne_zero

/-- `scaleRoots ε e₁₃ = C e₁₃ · F`. -/
theorem scaleRoots_eps : (eps Ahat).scaleRoots (ιZ1 (e 13)) = C (ιZ1 (e 13)) * Et.map ιZ1 := by
  ext n
  rw [coeff_scaleRoots, eps_natDegree, coeff_C_mul, coeff_map, coeff_Et, coeff_eps_Ahat]
  rcases lt_trichotomy n 13 with hn | rfl | hn
  · rw [if_neg (by omega), if_pos hn, et, map_mul, map_pow, show 13 - n = (12 - n) + 1 by omega, pow_succ]
    ring
  · simp
  · rw [if_neg (by omega), if_neg (by omega), e_of_le (by omega)]; simp

/-! ## Reduction to `𝔽_13` -/

lemma map_evalRingHom_three (P : ℤ[X][X]) :
    (P.map (Polynomial.mapRingHom (Int.castRingHom ℚ))).map (evalRingHom (3 : ℚ)) =
      (P.map (evalRingHom (3 : ℤ))).map (algebraMap ℤ ℚ) := by
  rw [Polynomial.map_map, Polynomial.map_map]
  congr 1
  refine Polynomial.ringHom_ext (fun z => ?_) ?_ <;> simp

/-- `F(3, Y) mod 13` has the coefficient list `FL`. -/
theorem Fmod13 : (Et.map (evalRingHom (3 : ℤ))).map (Int.castRingHom (ZMod 13)) =
    (polyOfList FL).map (Int.castRingHom (ZMod 13)) := by
  ext n
  rw [coeff_map, coeff_map, coeff_map, coeff_polyOfList, coeff_Et]
  rcases lt_trichotomy n 13 with hn | rfl | hn
  · rw [if_neg (by omega), if_pos hn, et, coe_evalRingHom, eval_mul, eval_pow, eq_intCast, eq_intCast,
      Int.cast_mul, Int.cast_pow, e_eval n (by omega), e_eval 13 (by norm_num)]
    have key : ∀ m : Fin 13, (vv m : ZMod 13) * (vv 13 : ZMod 13) ^ (12 - (m : ℕ)) = (FL.getD m 0 : ZMod 13) := by
      decide +kernel
    exact key ⟨n, hn⟩
  · rw [if_pos rfl, coe_evalRingHom, eval_one, eq_intCast]
    rfl
  · rw [if_neg (by omega), if_neg (by omega), List.getD_eq_default _ _ (by rw [show FL.length = 14 from rfl]; omega)]
    simp

/-- Two monic polynomials of degree `n` that agree on `n` points are equal. -/
lemma eq_of_monic_of_evals {K : Type*} [Field K] (p q : K[X]) (n : ℕ) (hp : p.Monic) (hq : q.Monic)
    (hpd : p.natDegree = n) (hqd : q.natDegree = n) (s : Finset K) (hs : s.card = n)
    (h : ∀ x ∈ s, p.eval x = q.eval x) : p = q := by
  by_cases heq : p = q
  · exact heq
  refine eq_of_degree_sub_lt_of_eval_finset_eq s ?_ h
  have hlt := degree_sub_lt (p := p) (q := q)
    (by rw [degree_eq_natDegree hp.ne_zero, degree_eq_natDegree hq.ne_zero, hpd, hqd]) hp.ne_zero
    (by rw [hp.leadingCoeff, hq.leadingCoeff])
  rwa [degree_eq_natDegree hp.ne_zero, hpd, ← hs] at hlt

/-- The factored form of `F(3, Y) mod 13`. -/
noncomputable def Fbar : (ZMod 13)[X] := (X + C 11) * (X + C 2) ^ 2 * f10

lemma Fbar_monic : Fbar.Monic :=
  ((monic_X_add_C 11).mul ((monic_X_add_C 2).pow 2)).mul f10_monic

lemma Fbar_natDegree : Fbar.natDegree = 13 := by
  rw [Fbar, ((monic_X_add_C 11).mul ((monic_X_add_C 2).pow 2)).natDegree_mul f10_monic,
    (monic_X_add_C 11).natDegree_mul ((monic_X_add_C 2).pow 2), natDegree_pow, natDegree_X_add_C,
    natDegree_X_add_C, f10_deg]

/-- **`F(3, Y) ≡ (Y + 11)(Y + 2)² f₁₀ mod 13`.** -/
theorem Fmod13_factor : (Et.map (evalRingHom (3 : ℤ))).map (Int.castRingHom (ZMod 13)) = Fbar := by
  have hm : ((Et.map (evalRingHom (3 : ℤ))).map (Int.castRingHom (ZMod 13))).Monic :=
    (Et_monic.map _).map _
  have hd : ((Et.map (evalRingHom (3 : ℤ))).map (Int.castRingHom (ZMod 13))).natDegree = 13 := by
    rw [(Et_monic.map _).natDegree_map, Et_monic.natDegree_map, Et_natDegree]
  refine eq_of_monic_of_evals _ _ 13 hm Fbar_monic hd Fbar_natDegree Finset.univ (by simp) fun x _ => ?_
  rw [Fmod13, eval_polyOfList]
  simp only [Fbar, f10, eval_mul, eval_pow, eval_add, eval_C, eval_X]
  revert x
  decide +kernel

/-! ## `hS` -/

/-- **`hS`: every divisor of `ε(Â(8_11))` over `ℚ(M)` of degree strictly between `0` and `13` has degree in
`{1, 2, 3, 10, 11, 12}`.** -/
theorem eps_divisors : ∀ Dv : (RatFunc ℚ)[X], Dv ∣ eps Ahat → 0 < Dv.natDegree → Dv.natDegree < 13 →
    Dv.natDegree ∈ ({1, 2, 3, 10, 11, 12} : Finset ℕ) := by
  intro Dv hD h0 h13
  have hc : ιZ1 (e 13) ≠ 0 := ιZ1_ne_zero e13_ne
  have hP0 : eps Ahat ≠ 0 := fun h => by
    have := eps_natDegree; rw [h, natDegree_zero] at this; omega
  have hDv0 : Dv ≠ 0 := fun h => hP0 (zero_dvd_iff.1 (h ▸ hD))
  have hlc : Dv.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hDv0
  -- step 1: a monic divisor of degree `k` of `F` over `ℚ(M)`
  have hf_deg : (C Dv.leadingCoeff⁻¹ * Dv.scaleRoots (ιZ1 (e 13))).natDegree = Dv.natDegree := by
    rw [natDegree_C_mul (inv_ne_zero hlc), natDegree_scaleRoots]
  have hf_monic : (C Dv.leadingCoeff⁻¹ * Dv.scaleRoots (ιZ1 (e 13))).Monic := by
    rw [Monic, leadingCoeff, hf_deg, coeff_C_mul, coeff_scaleRoots, tsub_self, pow_zero, mul_one]
    exact inv_mul_cancel₀ hlc
  have hf_dvd : C Dv.leadingCoeff⁻¹ * Dv.scaleRoots (ιZ1 (e 13)) ∣ Et.map ιZ1 := by
    have h1 : C Dv.leadingCoeff⁻¹ * Dv.scaleRoots (ιZ1 (e 13)) ∣ Dv.scaleRoots (ιZ1 (e 13)) :=
      (isUnit_C.2 (Ne.isUnit (inv_ne_zero hlc))).mul_left_dvd.2 dvd_rfl
    have h2 := h1.trans (scaleRoots_dvd _ _ hD)
    rw [scaleRoots_eps] at h2
    exact (isUnit_C.2 (Ne.isUnit hc)).dvd_mul_left.1 h2
  -- step 2: Gauss over `ℚ[M]` at `M = 3`, then over `ℤ` mod `13`
  have hEtQ : Et.map ιZ1 = (Et.map (Polynomial.mapRingHom (Int.castRingHom ℚ))).map (algebraMap ℚ[X] (RatFunc ℚ)) := by
    rw [Polynomial.map_map]; rfl
  obtain ⟨f₁, hf₁m, hf₁d, hf₁⟩ := exists_monic_factor_map_of_monic (K := RatFunc ℚ) (evalRingHom (3 : ℚ))
    (Et.map (Polynomial.mapRingHom (Int.castRingHom ℚ))) (Et_monic.map _) ⟨_, hf_monic, hf_deg, hEtQ ▸ hf_dvd⟩
  rw [map_evalRingHom_three] at hf₁
  obtain ⟨f₂, -, hf₂d, hf₂⟩ := exists_monic_factor_map_of_monic (K := ℚ) (Int.castRingHom (ZMod 13))
    (Et.map (evalRingHom (3 : ℤ))) (Et_monic.map _) ⟨f₁, hf₁m, hf₁d, hf₁⟩
  rw [Fmod13_factor] at hf₂
  -- step 3: the factorisation pattern `(1, 1, 1, 10)`
  have hfac : Fbar = C 1 * ([(X + C (11 : ZMod 13), 1), (X + C 2, 2), (f10, 1)].map fun pm => pm.1 ^ pm.2).prod := by
    simp [Fbar, mul_assoc]
  have hirr : ∀ pm ∈ [(X + C (11 : ZMod 13), 1), (X + C 2, 2), (f10, 1)], Irreducible pm.1 := by
    intro pm hpm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
    rcases hpm with rfl | rfl | rfl
    · exact irreducible_of_degree_eq_one (degree_X_add_C _)
    · exact irreducible_of_degree_eq_one (degree_X_add_C _)
    · exact f10_irreducible
  have hmem := natDegree_dvd_mem_subsetSums' Fbar 1 _ hfac hirr Fbar_monic.ne_zero hf₂
  simp only [List.map, natDegree_X_add_C, f10_deg, hf₂d] at hmem
  have hS : subsetSums [(1, 1), (1, 2), (10, 1)] = {0, 1, 2, 3, 10, 11, 12, 13} := by decide
  rw [hS] at hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
  omega

end JonesRec.Ore.Check.K811
