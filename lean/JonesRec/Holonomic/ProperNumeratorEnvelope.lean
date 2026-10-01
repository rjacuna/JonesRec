import JonesRec.Holonomic.ProperEnvelope
import JonesRec.Holonomic.HabiroKernel

/-! Numerator factorial envelopes with their boundary defect retained.
Unlike reciprocal factorials, a zero-extended numerator factorial has a jump
at zero. The common-envelope identity is exact on the nonnegative lower
domain. Outside it the defect is confined to an explicit finite strip.
The cleared identity below does not authorize cancellation on that strip. -/
namespace JonesRec.Holonomic
open JonesRec.QSeries
variable {K : Type*} [Field K]

noncomputable def factorialZ (v : K) (m : ℤ) : K :=
  if m < 0 then 0 else qfac v m.toNat

theorem factorialZ_of_neg (v : K) {m : ℤ} (hm : m < 0) :
    factorialZ v m = 0 := by simp [factorialZ, hm]

theorem factorialZ_common_envelope (v : K) (m lower offset : ℤ)
    (hl : lower ≤ offset) (hm : 0 ≤ m+lower) :
    factorialZ v (m+offset) =
      factorialZ v (m+lower) * factorialMultiplier v m lower offset := by
  have he : (m+offset).toNat = (m+lower).toNat + (offset-lower).toNat := by omega
  have hc : ((m+lower).toNat : ℤ) = m+lower := by omega
  simp only [factorialZ, if_neg (show ¬m+offset < 0 by omega),
    if_neg (show ¬m+lower < 0 by omega), he,
    HabiroKernel.qfac_add_product, hc, factorialMultiplier]

/-- The exact defect of using the lower-factorial envelope. -/
noncomputable def numeratorDefect (v : K) (m lower offset : ℤ) : K :=
  factorialZ v (m+offset) -
    factorialZ v (m+lower) * factorialMultiplier v m lower offset

theorem numeratorDefect_support (v : K) (m lower offset : ℤ)
    (hl : lower ≤ offset) (h : numeratorDefect v m lower offset ≠ 0) :
    -offset ≤ m ∧ m < -lower := by
  have hlow : m+lower < 0 := by
    by_contra hn
    exact h (by rw [numeratorDefect, factorialZ_common_envelope v m lower offset hl
      (by omega), sub_self])
  have hhigh : 0 ≤ m+offset := by
    by_contra hn
    exact h (by simp [numeratorDefect, factorialZ_of_neg v hlow,
      factorialZ_of_neg v (show m+offset < 0 by omega)])
  omega

theorem numeratorDefect_finiteSupport (v : K) (lower offset : ℤ)
    (hl : lower ≤ offset) :
    Function.HasFiniteSupport (fun m => numeratorDefect v m lower offset) := by
  apply (Set.finite_Ico (-offset) (-lower)).subset
  intro m hm
  exact numeratorDefect_support v m lower offset hl hm

/-- The product crossing zero contains the zero q-integer. -/
theorem factorialMultiplier_zero_crossing (v : K) (m lower upper : ℤ)
    (hl : m+lower < 0) (hu : 0 ≤ m+upper) :
    factorialMultiplier v m lower upper = 0 := by
  let j := (-m-lower-1).toNat
  have hj : j < (upper-lower).toNat := by dsimp [j]; omega
  have he : m+lower+(j : ℤ)+1 = 0 := by dsimp [j]; omega
  apply Finset.prod_eq_zero (Finset.mem_range.mpr hj)
  rw [he, qn_zero]

/-- A common clearing factor makes every numerator shift identity global.
Its possible zeros are kept explicit by `numeratorDefect_support`; they must
be handled when summing rather than cancelled away. -/
theorem factorialZ_common_cleared (v : K) (m lower offset upper : ℤ)
    (hl : lower ≤ offset) (hu : offset ≤ upper) :
    factorialMultiplier v m lower upper * factorialZ v (m+offset) =
      factorialMultiplier v m lower upper *
        (factorialZ v (m+lower) * factorialMultiplier v m lower offset) := by
  by_cases hm : 0 ≤ m+lower
  · rw [factorialZ_common_envelope v m lower offset hl hm]
  · by_cases ho : m+offset < 0
    · simp [factorialZ_of_neg v ho, factorialZ_of_neg v (show m+lower < 0 by omega)]
    · rw [factorialMultiplier_zero_crossing v m lower upper (by omega) (by omega)]
      simp

/-- The boundary defect is an explicit finite sum on affine level sets.
After substituting an affine argument for m, these are the lower-dimensional
boundary pieces that the summation compiler must retain. -/
theorem numeratorDefect_eq_sum (v : K) (m lower offset : ℤ) (hl : lower ≤ offset) :
    numeratorDefect v m lower offset =
      ∑ j ∈ Finset.range (offset-lower).toNat,
        if m = -offset + (j : ℤ) then qfac v j else 0 := by
  classical
  by_cases hm : -offset ≤ m ∧ m < -lower
  · let j := (m+offset).toNat
    have hj : j < (offset-lower).toNat := by dsimp [j]; omega
    have he : m = -offset + (j : ℤ) := by dsimp [j]; omega
    rw [Finset.sum_eq_single j]
    · rw [if_pos he]
      simp [numeratorDefect, factorialZ, show m+lower < 0 by omega,
        show ¬m+offset < 0 by omega, j]
    · intro k _ hkj
      rw [if_neg]
      intro hk
      apply hkj
      omega
    · intro hn
      exact (hn (Finset.mem_range.mpr hj)).elim
  · have hz : numeratorDefect v m lower offset = 0 := by
      by_contra hn
      exact hm (numeratorDefect_support v m lower offset hl hn)
    rw [hz]
    symm
    apply Finset.sum_eq_zero
    intro j hj
    rw [if_neg]
    intro he
    have hj := Finset.mem_range.mp hj
    apply hm
    omega

/-- Exact envelope plus explicit boundary correction, with no vanishing
factor cancelled. This is valid on the full integer lattice. -/
theorem factorialZ_envelope_with_boundary (v : K) (m lower offset : ℤ)
    (hl : lower ≤ offset) :
    factorialZ v (m+offset) =
      factorialZ v (m+lower) * factorialMultiplier v m lower offset +
        ∑ j ∈ Finset.range (offset-lower).toNat,
          if m = -offset + (j : ℤ) then qfac v j else 0 := by
  rw [← numeratorDefect_eq_sum v m lower offset hl, numeratorDefect]
  ring

/-- A boundary strip with unit slope eliminates its summation coordinate
exactly. The remaining weight is arbitrary; its support need not be finite. -/
theorem finsum_numeratorDefect (v : K) (a : ℤ → K) (c lower offset : ℤ)
    (hl : lower ≤ offset) :
    (∑ᶠ k : ℤ, a k * numeratorDefect v (k+c) lower offset) =
      ∑ j ∈ Finset.range (offset-lower).toNat,
        a (-offset + (j : ℤ) - c) * qfac v j := by
  classical
  let s := (Finset.range (offset-lower).toNat).image
    (fun j : ℕ => -offset+(j : ℤ)-c)
  have hs : Function.support (fun k => a k * numeratorDefect v (k+c) lower offset) ⊆ s := by
    intro k hk
    have hd : numeratorDefect v (k+c) lower offset ≠ 0 := by
      intro hz
      exact hk (by simp [hz])
    have hm := numeratorDefect_support v (k+c) lower offset hl hd
    apply Finset.mem_image.mpr
    refine ⟨(k+c+offset).toNat, Finset.mem_range.mpr (by omega), by omega⟩
  rw [finsum_eq_sum_of_support_subset _ hs]
  change (∑ k ∈ (Finset.range (offset-lower).toNat).image
    (fun j : ℕ => -offset+(j : ℤ)-c), _) = _
  rw [Finset.sum_image (fun i _ j _ hij => by omega)]
  apply Finset.sum_congr rfl
  intro j hj
  have hj := Finset.mem_range.mp hj
  congr 1
  have hneg : (-offset+(j : ℤ)-c)+c+lower < 0 := by omega
  have he : (-offset+(j : ℤ)-c)+c+offset = (j : ℤ) := by omega
  rw [numeratorDefect, factorialZ_of_neg v hneg, zero_mul, sub_zero, he]
  simp [factorialZ]

end JonesRec.Holonomic

#print axioms JonesRec.Holonomic.numeratorDefect_support
#print axioms JonesRec.Holonomic.factorialZ_common_cleared
#print axioms JonesRec.Holonomic.factorialZ_envelope_with_boundary
#print axioms JonesRec.Holonomic.finsum_numeratorDefect
