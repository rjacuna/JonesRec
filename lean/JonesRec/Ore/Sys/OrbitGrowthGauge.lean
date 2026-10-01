import JonesRec.Ore.Sys.OrbitCert

/-! Relative finite-orbit normalization with arbitrary signed orbit growth.
The hypotheses are explicit valuation windows and their products, not a
finite-orbit normal-form conclusion or a recurrence assumption. -/
namespace JonesRec.Ore.Sys
open Polynomial IsDedekindDomain WithZero JonesRec.Ore JonesRec.Ore.DCurv Multiplicative
noncomputable section
variable {g : ℚ}
local instance : DecidableEq (HeightOneSpectrum ℚ[X]) := Classical.decEq _

/-- Removing an explicit divisor with the same orbit products leaves zero
orbit growth, to which the existing gauge theorem applies. -/
theorem exists_relative_gauge (hg : g ≠ 0 ∧ g ≠ 1 ∧ g ≠ -1)
    {c Om : QRat ℚ g} (hc : c ≠ 0) (hOm : Om ≠ 0)
    (hdata : ∀ B : HeightOneSpectrum ℚ[X], X ∉ B.asIdeal → ∃ a : ℤ, ∃ w : ℕ,
      (∀ j, (j < a ∨ a+w ≤ j) → vfam hg.1 B j c = 1 ∧ vfam hg.1 B j Om = 1) ∧
      (∏ i ∈ Finset.range w, vfam hg.1 B (a+i) c) =
        ∏ i ∈ Finset.range w, vfam hg.1 B (a+i) Om) :
    ∃ F : QRat ℚ g, F ≠ 0 ∧ ∃ z : ℚ, ∃ e : ℤ,
      c * σF F / F = algebraMap ℚ (QRat ℚ g) z * xQ ^ e * Om := by
  have hquot : ∀ B : HeightOneSpectrum ℚ[X], X ∉ B.asIdeal → ∃ a : ℤ, ∃ w : ℕ,
      (∀ j, (j < a ∨ a+w ≤ j) → vfam hg.1 B j (c/Om) = 1) ∧
      ∏ i ∈ Finset.range w, vfam hg.1 B (a+i) (c/Om) = 1 := by
    intro B hB
    obtain ⟨a,w,hout,hprod⟩ := hdata B hB
    refine ⟨a,w,?_,?_⟩
    · intro j hj
      rw [map_div₀,(hout j hj).1,(hout j hj).2,div_self one_ne_zero]
    · simp only [map_div₀]
      rw [Finset.prod_div_distrib,hprod]
      exact div_self (Finset.prod_ne_zero_iff.mpr (fun i _ => (Valuation.ne_zero_iff _).mpr hOm))
  obtain ⟨F,hF,z,e,he⟩ := exists_gauge hg (div_ne_zero hc hOm) hquot
  refine ⟨F,hF,z,e,?_⟩
  calc
    c*σF F/F = ((c/Om)*σF F/F)*Om := by field_simp
    _ = algebraMap ℚ (QRat ℚ g) z*xQ^e*Om := by rw [he]

/-- Canonical orbit divisor, normalized at zero. Signed growth is essential. -/
def orbitGrowthDivisor {ι : Type*} (I : Finset ι) (can : ι → ℚ[X]) (growth : ι → ℤ) : QRat ℚ g :=
  ∏ i ∈ I, (ιQ g (can i) / algebraMap ℚ (QRat ℚ g) ((can i).coeff 0)) ^ growth i

theorem orbitGrowthDivisor_ne_zero {ι : Type*} (I : Finset ι) (can : ι → ℚ[X]) (growth : ι → ℤ)
    (hcan : ∀ i ∈ I, can i ≠ 0) (hzero : ∀ i ∈ I, (can i).coeff 0 ≠ 0) :
    orbitGrowthDivisor (g:=g) I can growth ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro i hi
  exact zpow_ne_zero _ (div_ne_zero (ιQ_ne_zero (hcan i hi))
    ((_root_.map_ne_zero (algebraMap ℚ (QRat ℚ g))).mpr (hzero i hi)))

/-- Any specified generator of a prime is a uniformizer, independently of the
choice used by `unif`. This lets concrete canonical polynomials be used. -/
theorem intValuation_generator {B V : HeightOneSpectrum ℚ[X]} {p : ℚ[X]}
    (hp : p ≠ 0) (hspan : B.asIdeal = Ideal.span {p}) :
    V.intValuation p = if V=B then exp (-1 : ℤ) else 1 := by
  classical
  split_ifs with he
  · subst V
    exact B.intValuation_singleton hp hspan
  · apply HeightOneSpectrum.intValuation_eq_one_iff.mpr
    intro hm
    have hle : B.asIdeal ≤ V.asIdeal := by
      rw [hspan,Ideal.span_le,Set.singleton_subset_iff]
      exact hm
    exact he (HeightOneSpectrum.ext ((HeightOneSpectrum.isMaximal B).eq_of_le V.isPrime.ne_top hle)).symm

theorem vfam_normalized_generator (hg : g ≠ 0) (B V : HeightOneSpectrum ℚ[X]) (j : ℤ)
    (p : ℚ[X]) (hp : p ≠ 0) (hp0 : p.coeff 0 ≠ 0) (hspan : B.asIdeal = Ideal.span {p}) :
    vfam hg V j (ιQ g p / algebraMap ℚ (QRat ℚ g) (p.coeff 0)) =
      if orbitPrime hg V j=B then exp (-1 : ℤ) else 1 := by
  rw [map_div₀,vfam_ιQ]
  have hh : vfam hg V j (algebraMap ℚ (QRat ℚ g) (p.coeff 0)) = 1 := by
    rw [QRat.algebraMap_eq]
    exact vfam_const hg V j hp0
  rw [hh,div_one]
  exact intValuation_generator hp hspan

/-- For separated canonical orbit representatives the divisor has exactly one
valuation in each family: exponent minus the signed growth at index zero. -/
theorem vfam_orbitGrowthDivisor {ι : Type*} [DecidableEq ι]
    (hg : g ≠ 0) (I : Finset ι) (can : ι → ℚ[X]) (growth : ι → ℤ)
    (B : ι → HeightOneSpectrum ℚ[X])
    (hcan : ∀ i ∈ I, can i ≠ 0) (hzero : ∀ i ∈ I, (can i).coeff 0 ≠ 0)
    (hspan : ∀ i ∈ I, (B i).asIdeal = Ideal.span {can i})
    (hsep : ∀ i ∈ I, ∀ l ∈ I, ∀ j : ℤ, orbitPrime hg (B i) j=B l ↔ i=l ∧ j=0)
    (i : ι) (hi : i ∈ I) (j : ℤ) :
    vfam hg (B i) j (orbitGrowthDivisor (g:=g) I can growth) =
      if j=0 then exp (-growth i) else 1 := by
  classical
  simp only [orbitGrowthDivisor,map_prod,map_zpow₀]
  have hval (l : ι) (hl : l ∈ I) :
      vfam hg (B i) j (ιQ g (can l)/algebraMap ℚ (QRat ℚ g) ((can l).coeff 0)) =
        if i=l ∧ j=0 then exp (-1 : ℤ) else 1 := by
    rw [vfam_normalized_generator hg (B l) (B i) j (can l) (hcan l hl) (hzero l hl) (hspan l hl)]
    simp only [hsep i hi l hl j]
  by_cases hj : j=0
  · rw [if_pos hj]
    rw [Finset.prod_eq_single_of_mem i hi]
    · rw [hval i hi,if_pos ⟨rfl,hj⟩,←exp_zsmul,smul_eq_mul]
      congr 1
      ring
    · intro l hl hli
      rw [hval l hl,if_neg (by tauto),one_zpow]
  · rw [if_neg hj]
    apply Finset.prod_eq_one
    intro l hl
    rw [hval l hl,if_neg (by tauto),one_zpow]

/-- The single supported valuation is included once by any window containing
zero. This gives the signed orbit product needed by relative normalization. -/
theorem prod_window_of_spike (f : ℤ → ℤᵐ⁰) (v : ℤᵐ⁰)
    (hf : ∀ j, f j = if j=0 then v else 1)
    (a : ℤ) (w : ℕ) (ha : a ≤ 0) (hw : 0 < a+w) :
    (∏ i ∈ Finset.range w, f (a+i)) = v := by
  let t := (-a).toNat
  have ht : (t:ℤ) = -a := Int.toNat_of_nonneg (by omega)
  have htw : t ∈ Finset.range w := Finset.mem_range.mpr (by omega)
  rw [Finset.prod_eq_single_of_mem t htw]
  · rw [hf,if_pos (by omega)]
  · intro j hj hne
    rw [hf,if_neg]
    intro he
    have : j=t := by omega
    exact hne this

/-- Local cancellation is checked on actual valuation data: unit tails and a
product equal to the divisor's spike. It supplies both parts of zero growth. -/
theorem quotient_window_of_spike (hg : g ≠ 0) (B : HeightOneSpectrum ℚ[X])
    {c Om : QRat ℚ g} (hOm : Om ≠ 0) (growth : ℤ)
    (hOmval : ∀ j, vfam hg B j Om = if j=0 then exp (-growth) else 1)
    (a : ℤ) (w : ℕ) (ha : a ≤ 0) (hw : 0 < a+w)
    (hout : ∀ j, (j<a ∨ a+w≤j) → vfam hg B j c=1)
    (hprod : (∏ i ∈ Finset.range w, vfam hg B (a+i) c)=exp (-growth)) :
    (∀ j, (j<a ∨ a+w≤j) → vfam hg B j (c/Om)=1) ∧
      (∏ i ∈ Finset.range w, vfam hg B (a+i) (c/Om))=1 := by
  constructor
  · intro j hj
    rw [map_div₀,hout j hj,hOmval j,if_neg (by omega),div_one]
  · simp only [map_div₀]
    rw [Finset.prod_div_distrib,hprod,
      prod_window_of_spike (fun j => vfam hg B j Om) _ hOmval a w ha hw]
    exact div_self (by
      have hn := Finset.prod_ne_zero_iff.mpr (fun i (_ : i ∈ Finset.range w) =>
        (Valuation.ne_zero_iff (vfam hg B (a+i))).mpr hOm)
      rwa [prod_window_of_spike (fun j => vfam hg B j Om) _ hOmval a w ha hw] at hn)

/-- Outside every selected orbit the explicit divisor is a unit. The premise
is prime separation, not a requested gauge or finite-orbit normal form. -/
theorem vfam_orbitGrowthDivisor_outside {ι : Type*}
    (hg : g ≠ 0) (I : Finset ι) (can : ι → ℚ[X]) (growth : ι → ℤ)
    (B : ι → HeightOneSpectrum ℚ[X])
    (hcan : ∀ i ∈ I, can i ≠ 0) (hzero : ∀ i ∈ I, (can i).coeff 0 ≠ 0)
    (hspan : ∀ i ∈ I, (B i).asIdeal = Ideal.span {can i})
    (V : HeightOneSpectrum ℚ[X]) (j : ℤ)
    (hout : ∀ i ∈ I, orbitPrime hg V j ≠ B i) :
    vfam hg V j (orbitGrowthDivisor (g:=g) I can growth) = 1 := by
  simp only [orbitGrowthDivisor,map_prod,map_zpow₀]
  apply Finset.prod_eq_one
  intro i hi
  rw [vfam_normalized_generator hg (B i) V j (can i) (hcan i hi) (hzero i hi)
    (hspan i hi),if_neg (hout i hi),one_zpow]


/-- Local representative windows may be shifted to cover every finite place.
This is the globalization step after actual growth cancellation on each orbit. -/
theorem exists_relative_gauge_of_representative_windows
    (hg : g ≠ 0 ∧ g ≠ 1 ∧ g ≠ -1) {c Om : QRat ℚ g}
    (hc : c ≠ 0) (hOm : Om ≠ 0)
    (hdata : ∀ V : HeightOneSpectrum ℚ[X], X ∉ V.asIdeal →
      ∃ B : HeightOneSpectrum ℚ[X], ∃ i a : ℤ, ∃ w : ℕ,
        V=orbitPrime hg.1 B i ∧
        (∀ j, (j<a ∨ a+w≤j) → vfam hg.1 B j (c/Om)=1) ∧
        (∏ j ∈ Finset.range w, vfam hg.1 B (a+j) (c/Om))=1) :
    ∃ F : QRat ℚ g, F ≠ 0 ∧ ∃ z : ℚ, ∃ e : ℤ,
      c*σF F/F=algebraMap ℚ (QRat ℚ g) z*xQ^e*Om := by
  have hquot : ∀ V : HeightOneSpectrum ℚ[X], X ∉ V.asIdeal → ∃ a : ℤ, ∃ w : ℕ,
      (∀ j, (j<a ∨ a+w≤j) → vfam hg.1 V j (c/Om)=1) ∧
      (∏ j ∈ Finset.range w, vfam hg.1 V (a+j) (c/Om))=1 := by
    intro V hV
    obtain ⟨B,i,a,w,rfl,hout,hprod⟩ := hdata V hV
    refine ⟨a-i,w,?_,?_⟩
    · intro j hj
      rw [vfam_orbitPrime]
      exact hout (i+j) (by omega)
    · rw [←hprod]
      apply Finset.prod_congr rfl
      intro j _
      rw [vfam_orbitPrime]
      congr 2
      ring
  obtain ⟨F,hF,z,e,he⟩ := exists_gauge hg (div_ne_zero hc hOm) hquot
  refine ⟨F,hF,z,e,?_⟩
  calc
    c*σF F/F=((c/Om)*σF F/F)*Om := by field_simp
    _=algebraMap ℚ (QRat ℚ g) z*xQ^e*Om := by rw [he]

end
end JonesRec.Ore.Sys
#print axioms JonesRec.Ore.Sys.exists_relative_gauge
#print axioms JonesRec.Ore.Sys.vfam_orbitGrowthDivisor

#print axioms JonesRec.Ore.Sys.quotient_window_of_spike

#print axioms JonesRec.Ore.Sys.exists_relative_gauge_of_representative_windows
