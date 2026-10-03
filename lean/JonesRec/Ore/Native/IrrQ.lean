import JonesRec.Ore.Native.Rabin

/-!
# Irreducibility over `ℚ` from irreducibility mod `p`

For a monic `can ∈ ℚ[X]` of degree `e ≥ 1` (a canonical orbit polynomial of the system route, `polyQ can`): with
`D > 0` such that `h = D^e can(X / D)` (coefficients `can_i D^(e-i)`, `scaleIntL`) is integral, `h` is monic in
`ℤ[X]`; if its reduction mod a prime `p` is irreducible of the same degree (`RabinOK`), then `h` is irreducible over
`ℤ` (`Monic.irreducible_of_irreducible_map`), hence over `ℚ` (Gauss's lemma,
`Monic.irreducible_iff_irreducible_map_fraction_map`), and so is `can = h.scaleRoots D⁻¹`.

**Headlines** (namespace `JonesRec.Ore.Native`).
* `irreducible_scaleRoots` (over a field, `scaleRoots` by a nonzero scalar preserves irreducibility).
* `scaleIntL`, **`IrrQOK`** (decidable), **`irreducible_polyQ_of_irrQOK`**.

No `native_decide` here.
-/

namespace JonesRec.Ore.Native

open Polynomial JonesRec.Ore JonesRec.Ore.Sys JonesRec.Ore.DCurv

/-- Over a field, `scaleRoots` by a nonzero scalar preserves irreducibility. -/
theorem irreducible_scaleRoots {K : Type*} [Field K] {f : K[X]} (hf : Irreducible f) {s : K} (hs : s ≠ 0) :
    Irreducible (f.scaleRoots s) := by
  have hback : ∀ g : K[X], (g.scaleRoots s).scaleRoots s⁻¹ = g := fun g => by
    rw [← scaleRoots_mul, mul_inv_cancel₀ hs, scaleRoots_one]
  have hdeg : ∀ g : K[X], IsUnit g ↔ g ≠ 0 ∧ g.natDegree = 0 := fun g => by
    constructor
    · intro h; exact ⟨h.ne_zero, natDegree_eq_zero_of_isUnit h⟩
    · rintro ⟨h0, hd⟩; rw [Polynomial.isUnit_iff_degree_eq_zero, degree_eq_natDegree h0, hd]; rfl
  refine ⟨fun hu => hf.not_isUnit ?_, fun a b hab => ?_⟩
  · rw [hdeg] at hu ⊢
    refine ⟨fun h0 => hu.1 (by rw [h0, zero_scaleRoots]), ?_⟩
    rw [← hu.2, natDegree_scaleRoots]
  · have hf' : f = a.scaleRoots s⁻¹ * b.scaleRoots s⁻¹ := by
      rw [← mul_scaleRoots_of_noZeroDivisors, ← hab, hback]
    rcases hf.isUnit_or_isUnit hf' with h | h
    · left
      rw [hdeg] at h ⊢
      refine ⟨fun h0 => h.1 (by rw [h0, zero_scaleRoots]), ?_⟩
      rw [← h.2, natDegree_scaleRoots]
    · right
      rw [hdeg] at h ⊢
      refine ⟨fun h0 => h.1 (by rw [h0, zero_scaleRoots]), ?_⟩
      rw [← h.2, natDegree_scaleRoots]

/-- The coefficients `can_i · D^(e - i)` of `h = D^e can(X / D)`, `e = can.length - 1`. -/
def scaleIntL (can : List ℚ) (D : ℕ) : List ℚ :=
  (List.range can.length).map fun i => can.getD i 0 * (D : ℚ) ^ (can.length - 1 - i)

/-- **The irreducibility certificate** of a monic `can ∈ ℚ[X]` of degree `e = can.length - 1`: a scale `D > 0`
making `scaleIntL can D` integral, and Rabin's check mod `p` of its reduction. -/
def IrrQOK (p : ℕ) (can : List ℚ) (D : ℕ) : Prop :=
  0 < D ∧ can.getD (can.length - 1) 0 = 1 ∧ (∀ c ∈ scaleIntL can D, c.den = 1) ∧
    RabinOK p ((scaleIntL can D).map fun c : ℚ => ((c.num : ℤ) : ZMod p)) (can.length - 1)

instance (p : ℕ) (can : List ℚ) (D : ℕ) : Decidable (IrrQOK p can D) := by unfold IrrQOK; infer_instance

lemma polyL_map_num {l : List ℚ} (h : ∀ c ∈ l, c.den = 1) :
    (polyOfList (l.map (·.num))).map (Int.castRingHom ℚ) = polyL l := by
  rw [← polyL_map_intCast', List.map_map]
  congr 1
  conv_rhs => rw [← List.map_id l]
  refine List.map_congr_left fun c hc => ?_
  exact Rat.coe_int_num_of_den_eq_one (h c hc)

/-- **Irreducibility over `ℚ` from the certificate.** -/
theorem irreducible_polyQ_of_irrQOK {p : ℕ} [Fact p.Prime] {can : List ℚ} {D : ℕ} (h : IrrQOK p can D) :
    Irreducible (polyQ can) := by
  obtain ⟨hD, hlc, hint, hrab⟩ := h
  set e := can.length - 1 with he
  have hlen : 1 ≤ can.length := by
    by_contra h0; rw [List.getD_eq_default _ _ (by omega)] at hlc; exact zero_ne_one hlc
  set hz : List ℤ := (scaleIntL can D).map (·.num) with hhz
  -- `h` over `ℤ`, its reduction mod `p`, and its image over `ℚ`
  have hmodp : (polyOfList hz).map (Int.castRingHom (ZMod p)) =
      polyL ((scaleIntL can D).map fun c : ℚ => ((c.num : ℤ) : ZMod p)) := by
    rw [← polyL_map_intCast', hhz, List.map_map]; rfl
  have hQ : (polyOfList hz).map (Int.castRingHom ℚ) = polyL (scaleIntL can D) := polyL_map_num hint
  have hirrp : Irreducible ((polyOfList hz).map (Int.castRingHom (ZMod p))) := by
    rw [hmodp]; exact irreducible_of_rabinOK hrab
  -- `h` is monic
  have hmon : (polyOfList hz).Monic := by
    have hm := (monic_polyL hrab.2.1).1
    rw [← hmodp] at hm
    have hdz : (polyOfList hz).natDegree ≤ e := by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro i hi
      rw [coeff_polyOfList, List.getD_eq_default _ _ (by
        simp only [hhz, scaleIntL, List.length_map, List.length_range]; omega)]
    have hce : (polyOfList hz).coeff e = 1 := by
      rw [coeff_polyOfList, hhz, scaleIntL, List.getD_eq_getElem _ _ (by simp; omega)]
      simp only [List.getElem_map, List.getElem_range]
      rw [hlc, show can.length - 1 - e = 0 by omega, pow_zero, mul_one]; rfl
    have hde : (polyOfList hz).natDegree = e :=
      le_antisymm hdz (le_natDegree_of_ne_zero (by rw [hce]; exact one_ne_zero))
    rw [Monic, leadingCoeff, hde, hce]
  have hirrZ : Irreducible (polyOfList hz) := hmon.irreducible_of_irreducible_map _ _ hirrp
  have hirrQ : Irreducible (polyL (scaleIntL can D)) := by
    rw [← hQ]
    exact (hmon.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).1 hirrZ
  -- `polyL (scaleIntL can D) = (polyQ can).scaleRoots D`
  have hdegQ : (polyQ can).natDegree = e := natDegree_polyQ (by rw [hlc]; exact one_ne_zero)
  have hsc : polyL (scaleIntL can D) = (polyQ can).scaleRoots (D : ℚ) := by
    ext i
    rw [coeff_polyL, coeff_scaleRoots, coeff_polyQ, hdegQ, scaleIntL]
    by_cases hi : i < can.length
    · rw [getD_range_map _ _ hi]
    · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega), zero_mul]
  rw [hsc] at hirrQ
  have hD0 : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  have := irreducible_scaleRoots hirrQ (inv_ne_zero hD0)
  rwa [← scaleRoots_mul, mul_inv_cancel₀ hD0, scaleRoots_one] at this

end JonesRec.Ore.Native
