import JonesRec.Ore.Native.IrrQ

/-! Rational monic orbit irreducibility from an independently checked modular
irreducibility proof. This separates integer scaling and Gauss's lemma from
certificate arithmetic, allowing bounded Frobenius checkpoints instead of one
huge Rabin computation. No change to the irreducibility criterion. -/
namespace JonesRec.Ore.Native
open Polynomial JonesRec.Ore JonesRec.Ore.Sys JonesRec.Ore.DCurv

theorem irreducible_polyQ_of_integral_reduction {p : ℕ} [Fact p.Prime] {can : List ℚ} {D : ℕ} (hD : 0 < D) (hlc : can.getD (can.length - 1) 0 = 1)
    (hint : ∀ c ∈ scaleIntL can D, c.den = 1)
    (hred : Irreducible (polyL ((scaleIntL can D).map fun c : ℚ => ((c.num : ℤ) : ZMod p)))) :
    Irreducible (polyQ can) := by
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
    rw [hmodp]; exact hred
  -- `h` is monic
  have hmon : (polyOfList hz).Monic := by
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
#print axioms JonesRec.Ore.Native.irreducible_polyQ_of_integral_reduction
