import JonesRec.Recon.MStrand.SignIso
import JonesRec.Recon.MStrand.Parity
import JonesRec.Recon.MStrand.Integrality
import JonesRec.Recon.QVariable

/-!
# The q-variable, `m` strands: the coloured Jones polynomial of a braid knot lives in `ℤ[A^{±4}]`

`Recon/QVariable.lean` proves that the coloured Jones Laurent polynomial of a 3-braid knot has every exponent
divisible by `4`, names the Laurent polynomial in `q = A⁻⁴` (`jonesQ`) and restates the specialisation in `q`.  This
file does the same for the Markov closure of a braid on `m = k + 1` strands, for every `k`, about the
Kauffman–Lins invariant `klJonesM` and its integral polynomial `jonesPolyM` (`Recon/MStrand/Integrality.lean`).  No
engine is involved; the engine-level forms are not stated here.

**Headlines** (namespace `JonesRec.Recon`).
* `eval_jonesPolyM_mul_I`: for every word `w` (knot or not), every field `K` with an `I` such that `I * I = -1`, and
  every `A ≠ 0` (no genericity), `jonesPolyM k w n` at `I·A` is `(−1)^{n (writhe w + k)}` times its value at `A`.
* `klJonesM_mul_I`: the same for the values `klJonesM` in the matching models, for a knot word on `k + 1` strands and
  `[j]_A ≠ 0` for `1 ≤ j ≤ n + 2`; `klJonesM_I_eq`: for a knot word the phase is `1`.
* `jonesPolyM_exponent_dvd_four` (**the q-variable fact**): for a knot word on `k + 1` strands (`Valid k w`,
  `IsKnotWordM k w`), `4 ∣ e` whenever the coefficient of `A^e` in `jonesPolyM k w n` is nonzero.
* `jonesQM k w n : ℤ[T;T⁻¹]`, the Laurent polynomial in `q` with `jonesPolyM = jonesQM (A⁻⁴)`:
  `eval₂_jonesPolyM_eq_jonesQM` (evaluation at any unit `x` of any commutative ring is evaluation of `jonesQM` at
  `x⁻⁴`), `jonesQM_coeff` (the coefficient of `q^j` is the coefficient of `A^{-4j}`), `jonesQM_supportedIn_of` (an
  `A`-band `[lo, hi]` gives the `q`-band `[-(hi / 4), (-lo) / 4]`) and `klJonesM_eq_eval_q` (the value at `A` is
  `jonesQM` at `A⁻⁴`).
* `jonesQM_two`: for a word with letters `±1, ±2`, `jonesQM 2 w n = jonesQ w n`.

**The mathematics.**  `Recon/QVariable.lean` obtains the value at `I·A` from the engine, which is the Kauffman–Lins
invariant of every Temperley–Lieb category with a dagger, applied to the sign twist of the matchings model.  Here
the twist is compared with the matchings model directly.  `SignIso.lean` gives a strict functor from the twist of
`matchCat δ` to `matchCat (−δ)`, `d ↦ (−1)^{sgnE d} d` (`signFun`), which keeps the identity coefficient; the
partial closures of the twist carry one sign each (`twist_cutM`), and the cabled braid of the twist at `I·A` is
`I^{n²·writhe}` times the one at `A` (`twist_cableM`, `Recon/MStrand/Twist.lean`).  Together
(`idCoeff_cutM_cableM_mul_I`) and with the framing, `jonesPolyM` at `I·A` is `(−1)^{n(writhe + k)}` times its value
at `A` (`eval_jonesPolyM_mul_I`).  A knot word's permutation is an `m`-cycle, so `writhe w + k` is even
(`even_writhe_add_of_knotM`, `Recon/MStrand/Parity.lean`) and the phase is `1`.  From values to coefficients the
argument is `Recon/QVariable.lean`'s: write `jonesPolyM = A^{lo} B(A)` (`bandPoly`); then `B(IX) I^{lo} − B(X)`
vanishes at every integer `A ≥ 2`, so it is zero, and its coefficient of `X^t` is `c_{lo+t} (I^{lo+t} − 1)`
(`I_zpow_eq_one`).

**Sources.**  Mathlib supplies `Complex.I`, `Polynomial.eq_zero_of_infinite_isRoot` and
`Polynomial.comp_C_mul_X_coeff`.  From this project: `jonesPolyM`, `klJonesM_eq_eval`, `jonesPolyM_two`
(`Recon/MStrand/Integrality.lean`), `bc_cableRM`, `bc_cutRM` (`Recon/MStrand/BaseChange.lean`), `idCoeff_bc`,
`eval_frameZ`, `eval_δZ`, `eval_unitT`, `zpow_I_two`, `qint_mul_I`, `I_zpow_eq_one`, `jonesQ`, `bandPoly`,
`eval₂_eq_of_inBand`, `eq_sum_of_inBand`, `coeff_C_mul_T`, and `signFun`, `twist_cutM`,
`idCoeff_cutM_cableM_mul_I` (`Recon/MStrand/SignIso.lean`).
-/

namespace JonesRec.Recon
open JonesRec.TLC JonesRec.TLC.TLCat JonesRec.TLC.Match LaurentPolynomial Polynomial

section Field
variable {K : Type*} [Field K]

/-- **The value of `jonesPolyM` at a point**, with no genericity hypothesis: the framing at `A` times the identity
coefficient of the cut cabled braid in `matchCat δ`, `δ = −(A² + A⁻²)`. -/
theorem eval_jonesPolyM (k : ℕ) (w : List ℤ) (n : ℕ) (A : K) (hA : A ≠ 0) (δ : K)
    (hδ : δ = -(A ^ (2 : ℤ) + A ^ (-2 : ℤ))) :
    eval₂ (Int.castRingHom K) (Units.mk0 A hA) (jonesPolyM k w n) =
      ((-1) ^ n * A ^ (n ^ 2 + 2 * n)) ^ (-Engine.writhe w) *
        idCoeff δ (cutM (matchCat δ) n k ((matchCat δ).cableM A n k w)) := by
  set φ := LaurentPolynomial.eval₂ (Int.castRingHom K) (Units.mk0 A hA)
  have hd : φ δZ = δ := by rw [eval_δZ A hA, hδ]
  have hu : φ ↑unitT = A := eval_unitT A hA
  have hc : (matchCat δ).cableM A n k w = bc φ (cableRM δZ unitT n k w) := by
    rw [bc_cableRM φ δZ δ hd, hu]
  rw [hc, ← bc_cutRM φ δZ δ hd, idCoeff_bc, jonesPolyM, map_mul, eval_frameZ]

/-- The phase `I^{−2n·wr} (−1)^{nk}` as one sign. -/
theorem phase_I {I : K} (hI : I * I = -1) (n k : ℕ) (wr : ℤ) :
    I ^ (-(2 * (n : ℤ) * wr)) * (-1) ^ (n * k) = (-1 : K) ^ ((n : ℤ) * (wr + k)) := by
  have hI2 : I ^ (2 : ℤ) = -1 := zpow_I_two hI
  have h1 : I ^ (-(2 * (n : ℤ) * wr)) = (-1 : K) ^ (-((n : ℤ) * wr)) := by
    rw [show -(2 * (n : ℤ) * wr) = 2 * (-((n : ℤ) * wr)) by ring, zpow_mul, hI2]
  have hm1 : (-1 : K) ≠ 0 := by norm_num
  rw [h1, ← zpow_natCast (-1 : K) (n * k), ← zpow_add₀ hm1, show ((n : ℤ) * (wr + k)) =
    (-((n : ℤ) * wr) + ((n * k : ℕ) : ℤ)) + 2 * ((n : ℤ) * wr) by push_cast; ring,
    zpow_add₀ hm1 _ (2 * _), zpow_mul]
  norm_num

/-- **`jonesPolyM` at `I·A`** (`I² = −1`), for every word and every `A ≠ 0`:
`jonesPolyM(I A) = (−1)^{n (writhe w + k)} · jonesPolyM(A)`.  The sign functor (`SignIso.lean`) carries the twist of
`matchCat δ` at `I·A` to `matchCat (−δ)` at `I·A`, which is what `jonesPolyM` evaluates to there. -/
theorem eval_jonesPolyM_mul_I {I : K} (hI : I * I = -1) (k : ℕ) (w : List ℤ) (n : ℕ) (A : K) (hA : A ≠ 0)
    (hIA : I * A ≠ 0) :
    eval₂ (Int.castRingHom K) (Units.mk0 (I * A) hIA) (jonesPolyM k w n) =
      (-1 : K) ^ ((n : ℤ) * (Engine.writhe w + k)) * eval₂ (Int.castRingHom K) (Units.mk0 A hA) (jonesPolyM k w n) := by
  have hI0 : I ≠ 0 := by rintro rfl; norm_num at hI
  set δ : K := -(A ^ (2 : ℤ) + A ^ (-2 : ℤ)) with hδdef
  have hδ' : -δ = -((I * A) ^ (2 : ℤ) + (I * A) ^ (-2 : ℤ)) := by
    rw [mul_zpow, mul_zpow, zpow_I_two hI, zpow_neg I 2, zpow_I_two hI, inv_neg_one, hδdef]; ring
  rw [eval_jonesPolyM k w n (I * A) hIA (-δ) hδ', eval_jonesPolyM k w n A hA δ rfl,
    idCoeff_cutM_cableM_mul_I hI δ A n k w, ← phase_I hI n k (Engine.writhe w), mul_pow]
  have hF : ((-1 : K) ^ n * (I ^ (n ^ 2 + 2 * n) * A ^ (n ^ 2 + 2 * n))) ^ (-Engine.writhe w) =
      I ^ ((((n ^ 2 + 2 * n : ℕ) : ℤ)) * -Engine.writhe w) * ((-1) ^ n * A ^ (n ^ 2 + 2 * n)) ^ (-Engine.writhe w) := by
    rw [mul_left_comm, mul_zpow, ← zpow_natCast I, ← zpow_mul]
  have hexp : I ^ ((((n ^ 2 + 2 * n : ℕ) : ℤ)) * -Engine.writhe w) * I ^ (((n * n : ℕ) : ℤ) * Engine.writhe w) =
      I ^ (-(2 * (n : ℤ) * Engine.writhe w)) := by
    rw [← zpow_add₀ hI0]; congr 1; push_cast; ring
  rw [hF, ← hexp]
  ring

/-- **The `m`-strand Kauffman–Lins value at `I·A`** (`I² = −1`), for a knot word on `k + 1` strands and every `A ≠ 0`
with `[j]_A ≠ 0` for `1 ≤ j ≤ n + 2`: the phase `(−1)^{n (writhe w + k)}` times the value at `A`, in the matching
models with loop values `−((IA)² + (IA)⁻²)` and `−(A² + A⁻²)`. -/
theorem klJonesM_mul_I {I : K} (hI : I * I = -1) (k : ℕ) (w : List ℤ) (hv : Valid k w)
    (hw : IsKnotWordM k w) (n : ℕ) (A : K) (hA : A ≠ 0) (hq : ∀ j, 1 ≤ j → j ≤ n + 2 → Engine.qint A j ≠ 0) :
    (matchCat (-((I * A) ^ (2 : ℤ) + (I * A) ^ (-2 : ℤ)))).klJonesM (I * A) n k w =
      (-1 : K) ^ ((n : ℤ) * (Engine.writhe w + k)) * (matchCat (-(A ^ (2 : ℤ) + A ^ (-2 : ℤ)))).klJonesM A n k w := by
  classical
  have hI0 : I ≠ 0 := by rintro rfl; norm_num at hI
  have hIA : I * A ≠ 0 := mul_ne_zero hI0 hA
  have hq' : ∀ j, 1 ≤ j → j ≤ n + 2 → Engine.qint (I * A) j ≠ 0 := fun j h1 h2 => by
    rw [qint_mul_I hI]; exact mul_ne_zero (neg_ne_zero.2 (pow_ne_zero _ (by norm_num))) (hq j h1 h2)
  rw [klJonesM_eq_eval k w hv hw n (I * A) hIA hq', klJonesM_eq_eval k w hv hw n A hA hq,
    eval_jonesPolyM_mul_I hI k w n A hA hIA]

/-- For a knot word the phase is `1`: the permutation is an `m`-cycle, so `writhe w + k` is even
(`even_writhe_add_of_knotM`). -/
theorem klJonesM_I_eq {I : K} (hI : I * I = -1) (k : ℕ) (w : List ℤ) (hv : Valid k w)
    (hw : IsKnotWordM k w) (n : ℕ) (A : K) (hA : A ≠ 0) (hq : ∀ j, 1 ≤ j → j ≤ n + 2 → Engine.qint A j ≠ 0) :
    (matchCat (-((I * A) ^ (2 : ℤ) + (I * A) ^ (-2 : ℤ)))).klJonesM (I * A) n k w =
      (matchCat (-(A ^ (2 : ℤ) + A ^ (-2 : ℤ)))).klJonesM A n k w := by
  rw [klJonesM_mul_I hI k w hv hw n A hA hq, ((even_writhe_add_of_knotM k w hv hw).mul_left (n : ℤ)).neg_one_zpow,
    one_mul]

end Field

/-! ### From values to coefficients, over `ℂ` -/

/-- **The q-variable fact, `m` strands.** Every exponent of the coloured Jones Laurent polynomial of a knot word on
`k + 1` strands is divisible by `4`: `jonesPolyM k w n ∈ ℤ[A^{±4}]`, a Laurent polynomial in `q = A^{-4}`. -/
theorem jonesPolyM_exponent_dvd_four (k : ℕ) (w : List ℤ) (hv : Valid k w) (hw : IsKnotWordM k w) (n : ℕ)
    (e : ℤ) (he : (jonesPolyM k w n).coeff e ≠ 0) : 4 ∣ e := by
  classical
  have hph : (-1 : ℂ) ^ ((n : ℤ) * (Engine.writhe w + k)) = 1 :=
    ((even_writhe_add_of_knotM k w hv hw).mul_left (n : ℤ)).neg_one_zpow
  set P := jonesPolyM k w n with hPdef
  set M : ℕ := P.coeff.support.sup Int.natAbs
  set lo : ℤ := -(M : ℤ)
  set N : ℕ := 2 * M + 1
  have hband : InBand P lo N := by
    intro x hx
    have : x.natAbs ≤ M := Finset.le_sup (f := Int.natAbs) (Finsupp.mem_support_iff.mpr hx)
    rcases Int.natAbs_eq x with h | h <;> omega
  set φ := Int.castRingHom ℂ
  set B := bandPoly P lo N
  set Bc := B.map φ
  have heval : ∀ A : ℂ, (hA : A ≠ 0) → eval₂ φ (Units.mk0 A hA) P = A ^ lo * Bc.eval A := by
    intro A hA
    rw [eval₂_eq_of_inBand φ _ hband, Units.val_zpow_eq_zpow_val, Units.val_mk0, Polynomial.eval_map]
  set g : ℂ[X] := Bc.comp (Polynomial.C Complex.I * Polynomial.X) * Polynomial.C (Complex.I ^ lo) - Bc
  have hroot : ∀ m : ℕ, g.IsRoot ((m + 2 : ℕ) : ℂ) := by
    intro m
    set A : ℂ := ((m + 2 : ℕ) : ℂ)
    have hA : A ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hIA : Complex.I * A ≠ 0 := mul_ne_zero Complex.I_ne_zero hA
    have h2 := eval_jonesPolyM_mul_I Complex.I_mul_I k w n A hA hIA
    rw [hph, one_mul, heval, heval, mul_zpow] at h2
    have hAlo : A ^ lo ≠ 0 := zpow_ne_zero _ hA
    show (Bc.comp (Polynomial.C Complex.I * Polynomial.X) * Polynomial.C (Complex.I ^ lo) - Bc).eval A = 0
    rw [eval_sub, eval_mul, eval_comp, eval_mul, eval_C, eval_X, eval_C]
    have : A ^ lo * (Bc.eval (Complex.I * A) * Complex.I ^ lo - Bc.eval A) = 0 := by linear_combination h2
    exact (mul_eq_zero.mp this).resolve_left hAlo
  have hg : g = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot g ?_
    refine Set.infinite_of_injective_forall_mem (f := fun m : ℕ => ((m + 2 : ℕ) : ℂ)) ?_ hroot
    intro a b hab; have := Nat.cast_injective hab; omega
  obtain ⟨hlo, hhi⟩ := hband e he
  set t : ℕ := (e - lo).toNat
  have hkt : e = lo + t := by omega
  have hBt : B.coeff t = P.coeff e := by
    simp only [B, bandPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    rw [Finset.sum_eq_single t (fun b _ hb => if_neg hb) (fun ht => absurd (Finset.mem_range.mpr (by omega)) ht),
      if_pos rfl, ← hkt]
  have hc := congrArg (fun p : ℂ[X] => p.coeff t) hg
  simp only [g, Polynomial.coeff_sub, Polynomial.coeff_mul_C, Polynomial.comp_C_mul_X_coeff, Bc,
    Polynomial.coeff_map, hBt, Polynomial.coeff_zero] at hc
  have hP0 : (φ (P.coeff e)) ≠ 0 := by simpa [φ] using he
  have hI : Complex.I ^ (t : ℤ) * Complex.I ^ lo = 1 := by
    have : φ (P.coeff e) * (Complex.I ^ t * Complex.I ^ lo - 1) = 0 := by linear_combination hc
    rw [zpow_natCast]
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hP0)
  rw [← zpow_add₀ Complex.I_ne_zero] at hI
  rw [hkt]; exact I_zpow_eq_one (by rwa [add_comm] at hI)

/-- The Laurent polynomial in `q = A^{-4}` of an `m`-strand knot word, read off the band of `jonesPolyM`. -/
noncomputable def jonesQM (k : ℕ) (w : List ℤ) (n : ℕ) : ℤ[T;T⁻¹] :=
  let P := jonesPolyM k w n
  let M : ℕ := P.coeff.support.sup Int.natAbs
  ∑ t ∈ Finset.range (2 * M + 1), LaurentPolynomial.C (P.coeff (-(M : ℤ) + t)) * T (-((-(M : ℤ) + t) / 4))

/-- **`jonesPolyM = jonesQM (A^{-4})`**: for a knot word on `k + 1` strands, evaluating `jonesPolyM` at any unit
`x` of any commutative ring is evaluating `jonesQM` at `x^{-4}`. -/
theorem eval₂_jonesPolyM_eq_jonesQM (k : ℕ) (w : List ℤ) (hv : Valid k w) (hw : IsKnotWordM k w) (n : ℕ)
    {S : Type*} [CommRing S] (f : ℤ →+* S) (x : Sˣ) :
    eval₂ f x (jonesPolyM k w n) = eval₂ f (x ^ (-4 : ℤ)) (jonesQM k w n) := by
  set P := jonesPolyM k w n with hPdef
  set M : ℕ := P.coeff.support.sup Int.natAbs
  have hband : InBand P (-(M : ℤ)) (2 * M + 1) := by
    intro x hx
    have : x.natAbs ≤ M := Finset.le_sup (f := Int.natAbs) (Finsupp.mem_support_iff.mpr hx)
    rcases Int.natAbs_eq x with h | h <;> omega
  conv_lhs => rw [eq_sum_of_inBand hband]
  simp only [jonesQM, map_sum, map_mul, LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases h0 : P.coeff (-(M : ℤ) + t) = 0
  · have h0' : P.coeff (-((P.coeff.support.sup Int.natAbs : ℕ) : ℤ) + t) = 0 := h0
    simp only [← hPdef, h0, h0', map_zero, zero_mul]
  · have h4 := jonesPolyM_exponent_dvd_four k w hv hw n _ h0
    rw [← hPdef, ← zpow_mul, show (-4 : ℤ) * -((-(M : ℤ) + t) / 4) = -(M : ℤ) + t by
      rw [neg_mul_neg, Int.mul_ediv_cancel' h4]]

/-- **The coefficients of `jonesQM`**: the coefficient of `q^j` is the coefficient of `A^{-4j}` in
`jonesPolyM k w n`. -/
theorem jonesQM_coeff (k : ℕ) (w : List ℤ) (hv : Valid k w) (hw : IsKnotWordM k w) (n : ℕ) (j : ℤ) :
    (jonesQM k w n).coeff j = (jonesPolyM k w n).coeff (-4 * j) := by
  set P := jonesPolyM k w n with hPdef
  set M : ℕ := P.coeff.support.sup Int.natAbs with hM
  have hsupp : ∀ e, P.coeff e ≠ 0 → e.natAbs ≤ M := fun e he =>
    Finset.le_sup (f := Int.natAbs) (Finsupp.mem_support_iff.mpr he)
  have hQ : jonesQM k w n =
      ∑ t ∈ Finset.range (2 * M + 1), LaurentPolynomial.C (P.coeff (-(M : ℤ) + t)) * T (-((-(M : ℤ) + t) / 4)) :=
    rfl
  rw [hQ, AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
  simp only [coeff_C_mul_T]
  have hterm : ∀ t : ℕ, (if -((-(M : ℤ) + t) / 4) = j then P.coeff (-(M : ℤ) + t) else 0) =
      if -(M : ℤ) + t = -4 * j then P.coeff (-4 * j) else 0 := by
    intro t
    by_cases h0 : P.coeff (-(M : ℤ) + t) = 0
    · by_cases he : -(M : ℤ) + t = -4 * j
      · rw [if_pos he, ← he, h0, ite_self]
      · rw [if_neg he, h0, ite_self]
    · obtain ⟨c, hc⟩ := jonesPolyM_exponent_dvd_four k w hv hw n _ h0
      rw [hc, show 4 * c / 4 = c by omega]
      by_cases h : -c = j
      · rw [if_pos h, if_pos (by omega), show -4 * j = 4 * c by omega]
      · rw [if_neg h, if_neg (by omega)]
  simp only [hterm]
  by_cases hj : (-4 * j).natAbs ≤ M
  · rw [Finset.sum_eq_single (-4 * j + M).toNat]
    · rw [if_pos (by omega)]
    · intro b _ hb
      rw [if_neg (by omega)]
    · intro hn; exfalso; apply hn; rw [Finset.mem_range]; omega
  · have h0 : P.coeff (-4 * j) = 0 := by
      by_contra hne; exact hj (hsupp _ hne)
    rw [h0]
    exact Finset.sum_eq_zero fun t _ => ite_self _

/-- **The `q`-band from an `A`-band**: if the exponents of `jonesPolyM k w n` lie in `[lo, hi]`, the exponents of
`jonesQM k w n` lie in `[-(hi / 4), (-lo) / 4]`, i.e. `[⌈-hi/4⌉, ⌊-lo/4⌋]`. -/
theorem jonesQM_supportedIn_of {k : ℕ} {w : List ℤ} (hv : Valid k w) (hw : IsKnotWordM k w) {n : ℕ} {lo hi : ℤ}
    (h : SupportedIn (jonesPolyM k w n) lo hi) : SupportedIn (jonesQM k w n) (-(hi / 4)) ((-lo) / 4) := by
  intro j hj
  rw [Finsupp.mem_support_iff, jonesQM_coeff k w hv hw n j] at hj
  have := Finset.mem_Icc.mp (h (Finsupp.mem_support_iff.mpr hj))
  rw [Finset.mem_Icc]
  omega

/-- **Three strands.** For a word with letters `±1, ±2`, the `m`-strand `q`-polynomial at `m = 3` is the
3-strand one, `jonesQ` (from `jonesPolyM_two`). -/
theorem jonesQM_two (w : List ℤ) (hv : Valid 2 w) (n : ℕ) : jonesQM 2 w n = jonesQ w n := by
  simp only [jonesQM, jonesQ, jonesPolyM_two w hv n]

/-- **The Kauffman–Lins value in the variable `q = A⁻⁴`**: for a knot word on `k + 1` strands, at every `A ≠ 0`
of every field with `[j]_A ≠ 0` for `1 ≤ j ≤ n + 2`, the value in `matchCat δ` is `jonesQM k w n` at `A⁻⁴`. -/
theorem klJonesM_eq_eval_q {K : Type*} [Field K] (k : ℕ) (w : List ℤ) (hv : Valid k w) (hw : IsKnotWordM k w)
    (n : ℕ) (A : K) (hA : A ≠ 0) (hq : ∀ j, 1 ≤ j → j ≤ n + 2 → Engine.qint A j ≠ 0) :
    (matchCat (-(A ^ (2 : ℤ) + A ^ (-2 : ℤ)))).klJonesM A n k w =
      eval₂ (Int.castRingHom K) (Units.mk0 A hA ^ (-4 : ℤ)) (jonesQM k w n) := by
  rw [klJonesM_eq_eval k w hv hw n A hA hq, eval₂_jonesPolyM_eq_jonesQM k w hv hw n]

end JonesRec.Recon

#print axioms JonesRec.Recon.eval_jonesPolyM
#print axioms JonesRec.Recon.eval_jonesPolyM_mul_I
#print axioms JonesRec.Recon.klJonesM_mul_I
#print axioms JonesRec.Recon.klJonesM_I_eq
#print axioms JonesRec.Recon.jonesPolyM_exponent_dvd_four
#print axioms JonesRec.Recon.eval₂_jonesPolyM_eq_jonesQM
#print axioms JonesRec.Recon.jonesQM_coeff
#print axioms JonesRec.Recon.jonesQM_supportedIn_of
#print axioms JonesRec.Recon.jonesQM_two
#print axioms JonesRec.Recon.klJonesM_eq_eval_q
