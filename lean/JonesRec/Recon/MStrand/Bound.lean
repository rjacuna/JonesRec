import JonesRec.Recon.MStrand.Integrality
import JonesRec.Recon.JonesBound

/-!
# The crude band and coefficient bound of `jonesPolyM`

`Recon/JonesBound.lean` gives, for a 3-strand word, an explicit band `[-R, R]` containing every exponent of
`jonesPoly w n` and an explicit bound on its ℓ¹ mass, before anything is computed.  This file does the same for the
`m`-strand polynomial `jonesPolyM k w n = frameZ n w · (cutRM δZ n k (cableRM δZ unitT n k w))(id)` of
`MStrand/Integrality.lean`, for every `m = k + 1`:

* **Band** (`jonesPolyM_supportedIn`, `jonesPolyM_inBand`).  Every exponent of `jonesPolyM k w n` lies in `[-R, R]`
  with `R = jonesRadiusM k w n = (n² + 2n)·|writhe w| + 3·|w|·n² + 4kn`.
* **Size** (`l1_jonesPolyM_le`, `abs_coeff_jonesPolyM_le`).  The ℓ¹ mass of `jonesPolyM k w n`, hence every
  coefficient in absolute value, is at most `jonesCoeffBoundCrudeM k w n = 3^{|w|·n²} · 4^{kn}`.
* **Three strands** (`jonesRadiusM_two`, `jonesCoeffBoundCrudeM_two`).  At `k = 2` the two numbers are the 3-strand
  ones, `jonesRadius w n` (with `8n = 4·2·n`) and `jonesCoeffBound w n` (with `16^n = 4^{2n}`), for every word.

**These bounds are crude but explicit**, as in the 3-strand file: structural worst-case counts, not the sharp span.
For the figure-eight word `[1, -2, 1, -2]` at `n = 1` (`k = 2`, writhe `0`) the radius is `0 + 12 + 8 = 20`, while
the true polynomial has exponents in `-8..8`.  **They hold for every word**: neither `Valid k w` nor `IsKnotWordM k w`
is used; an out-of-range letter is still some crossing `XabR` of the mirror, which is all the count needs.

**The mathematics.**  The predicate `Bd X k B` of `DiagBound.lean` (every coefficient supported in `[-k, k]`, total
ℓ¹ mass at most `B`) is tracked through the definition, reusing the per-generator lemmas of `JonesBound.lean`:
* one letter is the block crossing `XabR` of `n × n` elementary crossings at position `n (|l| − 1)` of `NS n k`
  strands, each costing `(k + 3, 3B)` (`bd_compR_XabR`), so `Bd (cableRM δZ unitT n k w) (3|w|n²) (3^{|w|n²})`
  (`bd_cableRM`), the proof of `bd_cableR` with the position left free;
* the cut `cutRM δZ n k` is `k` rounds of `pcIterR n`, i.e. `kn` partial closures of `(k + 4, 4B)` each
  (`bd_pcIterR`), so it costs `(k' + 4kn, 4^{kn} B)` (`bd_cutRM`);
* the frame is the signed monomial `±A^{-(n²+2n)·writhe w}` (`frameZ_eq`), shifting the band by
  `(n² + 2n)·|writhe w|` and leaving the ℓ¹ mass unchanged.

**Sources.**  Mathlib supplies the Laurent-polynomial algebra (`support_C_mul_T`, `abs_le`); the ℓ¹ layer is
`LaurentL1.lean`, `Bd` and `bd_oneR` are `DiagBound.lean`, and `frameZ_eq`, `unit_bd`, `bd_compR_XabR`,
`bd_pcIterR` are `JonesBound.lean`.  New here: the `m`-strand cable and cut bounds and the two explicit numbers
`jonesRadiusM`, `jonesCoeffBoundCrudeM`.  Headlines: `jonesPolyM_supportedIn`, `abs_coeff_jonesPolyM_le`; also
`bd_cableRM`, `bd_cutRM`, `l1_jonesPolyM_le`, `jonesPolyM_inBand`, `jonesRadiusM_two`,
`jonesCoeffBoundCrudeM_two`.
-/

namespace JonesRec.Recon
open JonesRec.TLC JonesRec.TLC.TLCat JonesRec.TLC.Match LaurentPolynomial

/-! ### The cabled braid and the cut on `k + 1` cables -/

/-- **The cabled `(k + 1)`-braid:** `|w|·n²` elementary crossings give `(3|w|n², 3^{|w|n²})`, for every word. -/
theorem bd_cableRM (n k : ℕ) : ∀ w : List ℤ,
    Bd (cableRM δZ unitT n k w) (3 * (w.length * n ^ 2)) (3 ^ (w.length * n ^ 2))
  | [] => by simpa [cableRM] using bd_oneR (NS n k)
  | l :: w => by
    rw [cableRM, crossRM]
    have h1 := unit_bd (if 0 < l then unitT else unitT⁻¹) (by split_ifs <;> simp)
    have h2 := unit_bd (if 0 < l then unitT⁻¹ else unitT) (by split_ifs <;> simp)
    refine (bd_compR_XabR _ _ h1.1 h1.2 h2.1 h2.2 _ n n (bd_cableRM n k w)).mono
      (le_of_eq (by simp only [List.length_cons]; ring)) (le_of_eq ?_)
    rw [List.length_cons, show (w.length + 1) * n ^ 2 = n * n + w.length * n ^ 2 by ring, pow_add]

/-- **The cut on `k + 1` cables:** closing off the last `k` cables (`kn` strands) costs `(k' + 4kn, 4^{kn} B)`. -/
theorem bd_cutRM (n : ℕ) : ∀ k {Z : NCDiag (NS n k) (NS n k) →₀ ℤ[T;T⁻¹]} {k' B : ℕ}, Bd Z k' B →
    Bd (cutRM δZ n k Z) (k' + 4 * k * n) (4 ^ (k * n) * B)
  | 0, Z, k', B, h => by show Bd Z _ _; exact h.mono (by omega) (by simp)
  | k + 1, Z, k', B, h => by
    rw [cutRM]
    refine (bd_cutRM n k (bd_pcIterR (m := NS n k) n h)).mono (le_of_eq (by ring)) (le_of_eq ?_)
    rw [show (k + 1) * n = k * n + n by ring, pow_add]; ring

/-! ### The two explicit numbers -/

/-- The explicit (crude) band radius on `m = k + 1` strands: every exponent of `jonesPolyM k w n` lies in
`[-R, R]`. -/
def jonesRadiusM (k : ℕ) (w : List ℤ) (n : ℕ) : ℕ :=
  (n ^ 2 + 2 * n) * (Engine.writhe w).natAbs + 3 * (w.length * n ^ 2) + 4 * k * n

/-- The explicit (crude) bound on the ℓ¹ mass, hence on every coefficient, of `jonesPolyM k w n`. -/
def jonesCoeffBoundCrudeM (k : ℕ) (w : List ℤ) (n : ℕ) : ℕ := 3 ^ (w.length * n ^ 2) * 4 ^ (k * n)

theorem bd_cut_cableM (k : ℕ) (w : List ℤ) (n : ℕ) :
    Bd (cutRM δZ n k (cableRM δZ unitT n k w)) (3 * (w.length * n ^ 2) + 4 * k * n)
      (jonesCoeffBoundCrudeM k w n) :=
  (bd_cutRM n k (bd_cableRM n k w)).mono le_rfl
    (le_of_eq (by rw [jonesCoeffBoundCrudeM, mul_comm]))

/-- **Three strands, radius.** At `k = 2` the radius is the 3-strand one, for every word. -/
theorem jonesRadiusM_two (w : List ℤ) (n : ℕ) : jonesRadiusM 2 w n = jonesRadius w n := by
  unfold jonesRadiusM jonesRadius; ring

/-- **Three strands, bound.** At `k = 2` the crude bound is the 3-strand one (`4^{2n} = 16^n`), for every word. -/
theorem jonesCoeffBoundCrudeM_two (w : List ℤ) (n : ℕ) :
    jonesCoeffBoundCrudeM 2 w n = jonesCoeffBound w n := by
  rw [jonesCoeffBoundCrudeM, jonesCoeffBound, pow_mul 4 2 n, show (4 : ℕ) ^ 2 = 16 by norm_num]

/-! ### Band and size of `jonesPolyM` -/

/-- **Band, `m = k + 1` strands.** `jonesPolyM k w n` is supported in `[-jonesRadiusM k w n, jonesRadiusM k w n]`,
for every word. -/
theorem jonesPolyM_supportedIn (k : ℕ) (w : List ℤ) (n : ℕ) :
    SupportedIn (jonesPolyM k w n) (-(jonesRadiusM k w n : ℤ)) (jonesRadiusM k w n) := by
  obtain ⟨ε, -, hε⟩ := frameZ_eq n w
  rw [jonesPolyM, hε]
  set e0 : ℤ := -(Engine.writhe w) * ((n ^ 2 + 2 * n : ℕ) : ℤ) with he0
  have h : SupportedIn (C ε * T e0 : ℤ[T;T⁻¹]) e0 e0 := fun e he => by
    rw [Finset.mem_singleton.mp (support_C_mul_T ε e0 he)]; exact Finset.left_mem_Icc.mpr le_rfl
  have hc := (bd_cut_cableM k w n).1 (did admissible_nc n)
  have hb : |e0| = (((n ^ 2 + 2 * n) * (Engine.writhe w).natAbs : ℕ) : ℤ) := by
    rw [he0, abs_mul, abs_neg, Nat.abs_cast, Int.abs_eq_natAbs]; push_cast; ring
  have hR : (jonesRadiusM k w n : ℤ) = (((n ^ 2 + 2 * n) * (Engine.writhe w).natAbs : ℕ) : ℤ) +
      ((3 * (w.length * n ^ 2) + 4 * k * n : ℕ) : ℤ) := by rw [jonesRadiusM]; push_cast; ring
  rw [hR]
  generalize (((n ^ 2 + 2 * n) * (Engine.writhe w).natAbs : ℕ) : ℤ) = a at hb ⊢
  generalize ((3 * (w.length * n ^ 2) + 4 * k * n : ℕ) : ℤ) = b at hc ⊢
  obtain ⟨h1, h2⟩ := abs_le.mp hb.le
  exact (h.mul' hc).mono' (by linarith) (by linarith)

/-- **Mass, `m = k + 1` strands.** The ℓ¹ mass of `jonesPolyM k w n` is at most `jonesCoeffBoundCrudeM k w n`,
for every word. -/
theorem l1_jonesPolyM_le (k : ℕ) (w : List ℤ) (n : ℕ) : l1 (jonesPolyM k w n) ≤ jonesCoeffBoundCrudeM k w n := by
  obtain ⟨ε, hε1, hε⟩ := frameZ_eq n w
  rw [jonesPolyM, hε]
  refine (l1_mul_le _ _).trans ?_
  rw [l1_C_mul_T hε1, one_mul]
  exact (l1_le_nrm _ _).trans (bd_cut_cableM k w n).2

/-- **Size, `m = k + 1` strands.** Every coefficient of `jonesPolyM k w n` has absolute value at most
`jonesCoeffBoundCrudeM k w n`, for every word. -/
theorem abs_coeff_jonesPolyM_le (k : ℕ) (w : List ℤ) (n : ℕ) (e : ℤ) :
    |(jonesPolyM k w n).coeff e| ≤ jonesCoeffBoundCrudeM k w n :=
  (abs_coeff_le_l1 _ e).trans (by exact_mod_cast l1_jonesPolyM_le k w n)

/-- The band in the `InBand` form of `LaurentInterp`: `2R + 1` exponents starting at `-R`. -/
theorem jonesPolyM_inBand (k : ℕ) (w : List ℤ) (n : ℕ) :
    InBand (jonesPolyM k w n) (-(jonesRadiusM k w n : ℤ)) (2 * jonesRadiusM k w n + 1) := by
  have h := (jonesPolyM_supportedIn k w n).inBand
  rwa [show ((jonesRadiusM k w n : ℤ) + 1 - -(jonesRadiusM k w n : ℤ)).toNat = 2 * jonesRadiusM k w n + 1 by
    omega] at h

end JonesRec.Recon

#print axioms JonesRec.Recon.bd_cableRM
#print axioms JonesRec.Recon.bd_cutRM
#print axioms JonesRec.Recon.jonesRadiusM_two
#print axioms JonesRec.Recon.jonesCoeffBoundCrudeM_two
#print axioms JonesRec.Recon.jonesPolyM_supportedIn
#print axioms JonesRec.Recon.l1_jonesPolyM_le
#print axioms JonesRec.Recon.abs_coeff_jonesPolyM_le
#print axioms JonesRec.Recon.jonesPolyM_inBand
