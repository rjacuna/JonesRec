import JonesRec.Recon.Integrality
import JonesRec.Recon.DiagBound

/-!
# The band and the coefficient bound of `jonesPoly`

`Integrality.lean` defines one integral Laurent polynomial per word and colour,
`jonesPoly w n = frameZ n w · (cutR δZ n (cableR δZ unitT n w)) (id)`, and proves that it specialises to the engine
at every generic point.  The modular pipeline also needs to know, *before* it computes anything, how many points to
sample and how many primes to use.  This file gives both numbers explicitly:

* **Band** (`jonesPoly_supportedIn`, `jonesPoly_inBand`).  Every exponent of `jonesPoly w n` lies in `[-R, R]` with
  `R = jonesRadius w n = (n² + 2n)·|writhe w| + 3·|w|·n² + 8n`.
* **Size** (`l1_jonesPoly_le`, `abs_coeff_jonesPoly_le`).  The ℓ¹ mass of `jonesPoly w n`, hence every coefficient
  in absolute value, is at most `jonesCoeffBound w n = 3^{|w|·n²} · 16^n`.

**These bounds are crude but explicit.**  They are structural worst-case counts, not the sharp degree span.  For the
trefoil word `[1, 2, 1, 2]` at `n = 1` (length 4, writhe 4) the file gives `R = 12 + 12 + 8 = 32`, while the true
polynomial `A⁻⁴ + A⁻¹² − A⁻¹⁶` has exponents only in `-16..-4`; the coefficient bound is `3⁴ · 16 = 1296`.  They are
sufficient certificates: any band *proved* to contain `jonesPoly` serves the soundness theorem
(`pipeline_sound_of_bounds` in `JonesSound.lean`).  A heuristic band, such as the Le window that `skein/modjones.py`
uses in the variable `q = A⁻⁴`, is not covered until it is proved.  **The bounds hold for every word, knot or not**: nothing here uses
`IsKnotWord` (knot-ness is needed only for `jonesPoly` to *be* the Jones value, in `Integrality.lean`).

**The mathematics.**  Everything is tracked with the predicate `Bd X k B` of `DiagBound.lean` (every coefficient
supported in `[-k, k]`, total ℓ¹ mass at most `B`) through the definition of `jonesPoly`:
* the loop value `δZ = -(A² + A⁻²)` is supported in `[-2, 2]` with `l1 δZ ≤ 2` (`δZ_supportedIn`, `l1_δZ`), and an
  `e`-generator satisfies `Bd (eR δZ N i) 0 1` (`bd_eR`, from `bd_compR` and `nloops_cup`);
* a crossing `XR b b' = b · 1 + b' · e` with `b, b' ∈ {A, A⁻¹}` (`unit_bd`) acts on the right by
  `Y ↦ b Y + b' (Y e)`, which costs `(k + 3, 3B)` (`bd_compR_XR`); the braid generators `sOverR` and the cabled
  crossings `XabR` are products of such crossings, peeled one at a time with `compR_assoc`
  (`bd_compR_sOverR`, `bd_compR_XabR`, in `section Cable`), and the cabled braid has `|w|·n²` elementary crossings,
  so `Bd (cableR δZ unitT n w) (3|w|n²) (3^{|w|n²})` (`bd_cableR`);
* a partial closure `pcR = cap ∘ (Z ⊗ 1) ∘ cup` closes at most one loop on each side and costs `(k + 4, 4B)`
  (`bd_pcR`); the cut is `2n` closures, `(k + 8n, 16^n B)` (`bd_pcIterR`, `bd_cutR`, `bd_cut_cable`);
* the frame is a signed monomial, `frameZ n w = ±A^{-(n²+2n)·writhe w}` (`frameZ_eq`, via `val_unitT_zpow`), so it
  shifts the band by `(n² + 2n)·|writhe w|` and leaves the ℓ¹ mass unchanged (`l1_C_mul_T`).

**Sources.**  Mathlib supplies the Laurent-polynomial and unit algebra (`LaurentPolynomial.T_add`, `isUnit_T`,
`support_C_mul_T`, `Units.inv_eq_of_mul_eq_one_right`, `Units.val_mul`, `zpow_mul`, `Int.induction_on`,
`Int.even_or_odd` with `Even.neg_one_zpow` / `Odd.neg_one_zpow`, `abs_le`).  The ℓ¹ layer (`l1`, `l1_mul_le`,
`l1_add_le`, `SupportedIn.mul'`, `abs_coeff_le_l1`) is `LaurentL1.lean`; `Bd`, `bd_compR`, `compR_assoc`,
`compR_one_right` and the loop counts are `DiagBound.lean`.  New here: the per-generator, cable, cut and frame
bounds and the two explicit numbers `jonesRadius`, `jonesCoeffBound`.  Headlines: `jonesPoly_supportedIn`,
`abs_coeff_jonesPoly_le`, `jonesPoly_inBand`, `l1_jonesPoly_le`; also `frameZ_eq`, `bd_cableR`, `bd_cutR`.
-/

namespace JonesRec.Recon
open JonesRec.TLC JonesRec.TLC.TLCat JonesRec.TLC.Match LaurentPolynomial

/-! ### The loop value and the frame -/

/-- The integral loop value `δZ = -(A² + A⁻²)` is supported in `[-2, 2]`. -/
theorem δZ_supportedIn : SupportedIn δZ (-2) 2 :=
  ((supportedIn_T 2).mono' (by norm_num) le_rfl |>.add' ((supportedIn_T (-2)).mono' le_rfl (by norm_num))).neg'

/-- The integral loop value has ℓ¹ mass at most `2`. -/
theorem l1_δZ : l1 δZ ≤ 2 := by
  rw [δZ, l1_neg]; exact (l1_add_le _ _).trans (by rw [l1_T, l1_T])

theorem val_unitT_inv : ((unitT⁻¹ : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) = T (-1) :=
  Units.inv_eq_of_mul_eq_one_right (by rw [unitT, IsUnit.unit_spec, ← T_add]; simp)

/-- The powers of the unit `unitT` are the monomials `T z`. -/
theorem val_unitT_zpow (z : ℤ) : ((unitT ^ z : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) = T z := by
  induction z using Int.induction_on with
  | zero => simp
  | succ k ih => rw [zpow_add_one, Units.val_mul, ih, unitT, IsUnit.unit_spec, ← T_add]
  | pred k ih => rw [zpow_sub_one, Units.val_mul, ih, val_unitT_inv, ← T_add]; rfl

/-- **The frame is a signed monomial:** `frameZ n w = ±A^{-(n²+2n)·writhe w}`. -/
theorem frameZ_eq (n : ℕ) (w : List ℤ) : ∃ ε : ℤ, |ε| = 1 ∧
    (↑(frameZ n w) : LaurentPolynomial ℤ) = C ε * T (-(Engine.writhe w) * ((n ^ 2 + 2 * n : ℕ) : ℤ)) := by
  have hsplit : frameZ n w = ((-1) ^ n) ^ (-Engine.writhe w) *
      unitT ^ (-(Engine.writhe w) * ((n ^ 2 + 2 * n : ℕ) : ℤ)) := by
    rw [frameZ, mul_zpow, ← zpow_natCast unitT, ← zpow_mul, mul_comm (((n ^ 2 + 2 * n : ℕ) : ℤ))]
  rw [hsplit, Units.val_mul, val_unitT_zpow, ← zpow_natCast (-1 : (LaurentPolynomial ℤ)ˣ), ← zpow_mul]
  rcases Int.even_or_odd ((n : ℤ) * -Engine.writhe w) with h | h
  · exact ⟨1, by simp, by rw [h.neg_one_zpow, Units.val_one, map_one]⟩
  · exact ⟨-1, by simp, by rw [h.neg_one_zpow, Units.val_neg, Units.val_one, map_neg, map_one]⟩

/-! ### Crossings and the cabled braid -/

/-- An `e`-generator has support in `[0, 0]` and mass at most `1`. -/
theorem bd_eR (N i : ℕ) : Bd (eR δZ N i) 0 1 := by
  match N with
  | 0 => exact Bd.zero 0 1
  | 1 => exact Bd.zero 0 1
  | n + 2 =>
    simp only [eR]; split_ifs
    · simpa using bd_compR (d := δZ) δZ_supportedIn l1_δZ 0
        (fun x hx y hy => by
          obtain ⟨h, hx'⟩ := cupR_mem hx; obtain ⟨-, hy'⟩ := capR_mem hy
          rw [hx', hy', nloops_cup _ _ h]) (bd_cupR n (i - 1)) (bd_capR n (i - 1))
    · exact Bd.zero 0 1

/-- Stacking one crossing `b · 1 + b' · e` (with `b, b'` monomials of degree `±1`) underneath costs
`(k + 3, 3B)`. -/
theorem bd_compR_XR {N : ℕ} {Y : NCDiag N N →₀ ℤ[T;T⁻¹]} {k B : ℕ} (hY : Bd Y k B) (b b' : ℤ[T;T⁻¹])
    (hb : SupportedIn b (-1) 1) (hb1 : l1 b ≤ 1) (hb' : SupportedIn b' (-1) 1) (hb1' : l1 b' ≤ 1) (i : ℕ) :
    Bd (JonesRec.Recon.compR δZ Y (XR δZ b b' N i)) (k + 3) (3 * B) := by
  rw [XR, map_add, map_smul, map_smul, compR_one_right]
  have h1 : Bd (b • Y) (k + 3) B :=
    (Bd.smul (j := 1) (by exact_mod_cast hb) hY).mono (by omega) (by nlinarith)
  have h2 := bd_compR (d := δZ) δZ_supportedIn l1_δZ 1 (fun x _ y hy => eR_loops δZ N i x y hy) hY (bd_eR N i)
  have h3 : Bd (b' • JonesRec.Recon.compR δZ Y (eR δZ N i)) (k + 3) (2 * B) :=
    (Bd.smul (j := 1) (by exact_mod_cast hb') h2).mono (by omega) (by nlinarith)
  exact (h1.add h3).mono le_rfl (by omega)

section Cable
variable (b b' : ℤ[T;T⁻¹]) (hb : SupportedIn b (-1) 1) (hb1 : l1 b ≤ 1) (hb' : SupportedIn b' (-1) 1)
  (hb1' : l1 b' ≤ 1)
include hb hb1 hb' hb1'

theorem bd_compR_sOverR {N : ℕ} (j : ℕ) :
    ∀ (c : ℕ) {Y : NCDiag N N →₀ ℤ[T;T⁻¹]} {k B : ℕ}, Bd Y k B →
      Bd (JonesRec.Recon.compR δZ Y (sOverR δZ b b' N j c)) (k + 3 * c) (3 ^ c * B)
  | 0, Y, k, B, hY => by simpa [sOverR, compR_one_right] using hY
  | c + 1, Y, k, B, hY => by
    rw [sOverR, ← compR_assoc]
    refine (bd_compR_sOverR j c (bd_compR_XR hY b b' hb hb1 hb' hb1' _)).mono (by omega) (le_of_eq ?_)
    ring

theorem bd_compR_XabR {N : ℕ} (j c : ℕ) :
    ∀ (a : ℕ) {Y : NCDiag N N →₀ ℤ[T;T⁻¹]} {k B : ℕ}, Bd Y k B →
      Bd (JonesRec.Recon.compR δZ Y (XabR δZ b b' N j a c)) (k + 3 * (a * c)) (3 ^ (a * c) * B)
  | 0, Y, k, B, hY => by simpa [XabR, compR_one_right] using hY
  | a + 1, Y, k, B, hY => by
    rw [XabR, ← compR_assoc]
    refine (bd_compR_sOverR b b' hb hb1 hb' hb1' (j + a) c
      (bd_compR_XabR j c a hY)).mono (le_of_eq (by ring)) (le_of_eq ?_)
    rw [show (a + 1) * c = a * c + c by ring, pow_add]; ring
end Cable

/-- `A` and `A⁻¹` are supported in `[-1, 1]` with ℓ¹ mass at most `1`. -/
theorem unit_bd (v : (LaurentPolynomial ℤ)ˣ) (hv : v = unitT ∨ v = unitT⁻¹) :
    SupportedIn (v : ℤ[T;T⁻¹]) (-1) 1 ∧ l1 (v : ℤ[T;T⁻¹]) ≤ 1 := by
  rcases hv with rfl | rfl
  · rw [unitT, IsUnit.unit_spec]; exact ⟨(supportedIn_T 1).mono' (by norm_num) le_rfl, (l1_T 1).le⟩
  · rw [val_unitT_inv]; exact ⟨(supportedIn_T (-1)).mono' le_rfl (by norm_num), (l1_T _).le⟩

/-- **The cabled braid:** `|w|·n²` elementary crossings give `(3|w|n², 3^{|w|n²})`. -/
theorem bd_cableR (n : ℕ) : ∀ w : List ℤ,
    Bd (cableR δZ unitT n w) (3 * (w.length * n ^ 2)) (3 ^ (w.length * n ^ 2))
  | [] => by simpa [cableR] using bd_oneR (n + n + n)
  | l :: w => by
    rw [cableR, crossR]
    have h1 := unit_bd (if 0 < l then unitT else unitT⁻¹) (by split_ifs <;> simp)
    have h2 := unit_bd (if 0 < l then unitT⁻¹ else unitT) (by split_ifs <;> simp)
    refine (bd_compR_XabR _ _ h1.1 h1.2 h2.1 h2.2 _ n n (bd_cableR n w)).mono
      (le_of_eq (by simp only [List.length_cons]; ring)) (le_of_eq ?_)
    rw [List.length_cons, show (w.length + 1) * n ^ 2 = n * n + w.length * n ^ 2 by ring, pow_add]

/-! ### The cut and the two explicit numbers -/

/-- One partial closure (cap, strand, cup) costs `(k + 4, 4B)`. -/
theorem bd_pcR {m : ℕ} {Z : NCDiag (m + 1) (m + 1) →₀ ℤ[T;T⁻¹]} {k B : ℕ} (h : Bd Z k B) :
    Bd (pcR δZ Z) (k + 4) (4 * B) := by
  have h1 := bd_compR (d := δZ) δZ_supportedIn l1_δZ 1 (fun x _ y hy => cupR_loops m m x y hy)
    (bd_wrR h) (bd_cupR m m)
  have h2 := bd_compR (d := δZ) δZ_supportedIn l1_δZ 1 (fun x hx y _ => capR_loops m m y x hx)
    (bd_capR m m) h1
  exact h2.mono (by omega) (by omega)

theorem bd_pcIterR {m : ℕ} : ∀ (j : ℕ) {Z : NCDiag (m + j) (m + j) →₀ ℤ[T;T⁻¹]} {k B : ℕ}, Bd Z k B →
    Bd (pcIterR δZ j Z) (k + 4 * j) (4 ^ j * B)
  | 0, Z, k, B, h => by simpa [pcIterR] using h
  | j + 1, Z, k, B, h => by
    rw [pcIterR]
    refine (bd_pcIterR j (bd_pcR h)).mono (by omega) (le_of_eq ?_)
    rw [pow_succ]; ring

/-- **The cut:** closing off `2n` strands costs `(k + 8n, 16^n B)`. -/
theorem bd_cutR (n : ℕ) {C : NCDiag (n + n + n) (n + n + n) →₀ ℤ[T;T⁻¹]} {k B : ℕ} (h : Bd C k B) :
    Bd (cutR δZ n C) (k + 8 * n) (16 ^ n * B) := by
  refine (bd_pcIterR n (bd_pcIterR n h)).mono (by omega) (le_of_eq ?_)
  rw [show (16 : ℕ) = 4 * 4 by norm_num, mul_pow]; ring

/-- The explicit (crude) band radius: every exponent of `jonesPoly w n` lies in `[-R, R]`. -/
def jonesRadius (w : List ℤ) (n : ℕ) : ℕ :=
  (n ^ 2 + 2 * n) * (Engine.writhe w).natAbs + 3 * (w.length * n ^ 2) + 8 * n
/-- The explicit (crude) bound on the ℓ¹ mass, hence on every coefficient, of `jonesPoly w n`. -/
def jonesCoeffBound (w : List ℤ) (n : ℕ) : ℕ := 3 ^ (w.length * n ^ 2) * 16 ^ n

theorem bd_cut_cable (w : List ℤ) (n : ℕ) :
    Bd (cutR δZ n (cableR δZ unitT n w)) (3 * (w.length * n ^ 2) + 8 * n) (jonesCoeffBound w n) :=
  (bd_cutR n (bd_cableR n w)).mono le_rfl (le_of_eq (by rw [jonesCoeffBound, mul_comm]))

/-! ### Band and size of `jonesPoly` -/

/-- **Band.** `jonesPoly w n` is supported in `[-jonesRadius w n, jonesRadius w n]`, for every word. -/
theorem jonesPoly_supportedIn (w : List ℤ) (n : ℕ) :
    SupportedIn (jonesPoly w n) (-(jonesRadius w n : ℤ)) (jonesRadius w n) := by
  obtain ⟨ε, -, hε⟩ := frameZ_eq n w
  rw [jonesPoly, hε]
  set e0 : ℤ := -(Engine.writhe w) * ((n ^ 2 + 2 * n : ℕ) : ℤ) with he0
  have h : SupportedIn (C ε * T e0 : ℤ[T;T⁻¹]) e0 e0 := fun e he => by
    rw [Finset.mem_singleton.mp (support_C_mul_T ε e0 he)]; exact Finset.left_mem_Icc.mpr le_rfl
  have hc := (bd_cut_cable w n).1 (did admissible_nc n)
  have hb : |e0| = (((n ^ 2 + 2 * n) * (Engine.writhe w).natAbs : ℕ) : ℤ) := by
    rw [he0, abs_mul, abs_neg, Nat.abs_cast, Int.abs_eq_natAbs]; push_cast; ring
  have hR : (jonesRadius w n : ℤ) = (((n ^ 2 + 2 * n) * (Engine.writhe w).natAbs : ℕ) : ℤ) +
      ((3 * (w.length * n ^ 2) + 8 * n : ℕ) : ℤ) := by rw [jonesRadius]; push_cast; ring
  rw [hR]
  generalize (((n ^ 2 + 2 * n) * (Engine.writhe w).natAbs : ℕ) : ℤ) = a at hb ⊢
  generalize ((3 * (w.length * n ^ 2) + 8 * n : ℕ) : ℤ) = b at hc ⊢
  obtain ⟨h1, h2⟩ := abs_le.mp hb.le
  exact (h.mul' hc).mono' (by linarith) (by linarith)

/-- **Mass.** The ℓ¹ mass of `jonesPoly w n` is at most `jonesCoeffBound w n`, for every word. -/
theorem l1_jonesPoly_le (w : List ℤ) (n : ℕ) : l1 (jonesPoly w n) ≤ jonesCoeffBound w n := by
  obtain ⟨ε, hε1, hε⟩ := frameZ_eq n w
  rw [jonesPoly, hε]
  refine (l1_mul_le _ _).trans ?_
  rw [l1_C_mul_T hε1, one_mul]
  exact (l1_le_nrm _ _).trans (bd_cut_cable w n).2

/-- **Size.** Every coefficient of `jonesPoly w n` has absolute value at most `jonesCoeffBound w n`. -/
theorem abs_coeff_jonesPoly_le (w : List ℤ) (n : ℕ) (e : ℤ) :
    |(jonesPoly w n).coeff e| ≤ jonesCoeffBound w n :=
  (abs_coeff_le_l1 _ e).trans (by exact_mod_cast l1_jonesPoly_le w n)

/-- The band in the `InBand` form of `LaurentInterp`: `2R + 1` exponents starting at `-R`. -/
theorem jonesPoly_inBand (w : List ℤ) (n : ℕ) :
    InBand (jonesPoly w n) (-(jonesRadius w n : ℤ)) (2 * jonesRadius w n + 1) := by
  have h := (jonesPoly_supportedIn w n).inBand
  rwa [show ((jonesRadius w n : ℤ) + 1 - -(jonesRadius w n : ℤ)).toNat = 2 * jonesRadius w n + 1 by omega] at h

end JonesRec.Recon

#print axioms JonesRec.Recon.frameZ_eq
#print axioms JonesRec.Recon.bd_eR
#print axioms JonesRec.Recon.bd_cableR
#print axioms JonesRec.Recon.bd_cutR
#print axioms JonesRec.Recon.jonesPoly_supportedIn
#print axioms JonesRec.Recon.l1_jonesPoly_le
#print axioms JonesRec.Recon.abs_coeff_jonesPoly_le
#print axioms JonesRec.Recon.jonesPoly_inBand
