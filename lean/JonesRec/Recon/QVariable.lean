import JonesRec.Recon.Twist
import JonesRec.Recon.Specialise
import JonesRec.Recon.JonesSound

/-!
# The q-variable: the coloured Jones polynomial of a 3-braid knot lives in `ℤ[A^{±4}]`

`skein/modjones.py` interpolates the engine's values in the variable `q = A⁻⁴`, not in `A`.  That is legitimate only
if the Laurent polynomial `jonesPoly w n` of `Integrality.lean` has every exponent divisible by `4`.  This file proves
that for every 3-braid knot word, names the Laurent polynomial in `q` (`jonesQ`), and restates the engine's
specialisation in `q`.

**Headlines** (namespace `JonesRec.Recon`).
* `jones_mul_I`: for any word `w`, any field `K` with an `I` such that `I * I = -1`, and `A ≠ 0` with
  `[k]_A ≠ 0` for `1 ≤ k ≤ 30n + 8`,
  `Engine.jones (I * A) w n = I ^ (-(2n · writhe w)) * Engine.jones A w n`.
* `even_writhe_of_knot`: a knot word has even writhe, so for knots the factor is `1` (`jones_I_eq`, over `ℂ`).
* `jonesPoly_exponent_dvd_four` (**the q-variable fact**): for a 3-braid knot word, `4 ∣ k` whenever the
  coefficient of `A^k` in `jonesPoly w n` is nonzero.
* `jonesQ w n : ℤ[T;T⁻¹]`, the Laurent polynomial in `q` with `jonesPoly = jonesQ (A⁻⁴)`:
  `eval₂_jonesPoly_eq_jonesQ` (evaluation at any unit `x` of any commutative ring is evaluation of `jonesQ` at
  `x⁻⁴`) and `jonesQ_coeff` (the coefficient of `q^j` is the coefficient of `A^{-4j}`).
* `jonesQ_supportedIn_of`: an `A`-band `[lo, hi]` for `jonesPoly w n` gives the `q`-band `[-(hi / 4), (-lo) / 4]`
  for `jonesQ w n` (Lean's `/` on `ℤ` rounds down for the divisor `4`, so these are `⌈-hi/4⌉` and `⌊-lo/4⌋`).
* `jones_eq_eval_q`: at every `A ≠ 0` of every field with `EngineGeneric A n` (`[k]_A ≠ 0` for `k ≤ 3n + 1`),
  `Engine.jones A w n = eval₂ (Int.castRingHom K) (A⁻⁴) (jonesQ w n)`.  This is the statement that the values
  `modjones.py` interpolates, at points `a` and `q = a⁻⁴`, come from one integral Laurent polynomial in `q`.

**The mathematics.**  `jones_eq_klJones_of_qint` (`TL/KLJones.lean`) identifies the engine with the Kauffman–Lins
invariant of *every* Temperley–Lieb category with a dagger and loop value `-(A² + A⁻²)`.  The sign twist of the
matchings model (`TLCat.twist`, `Twist.lean`) is such a category at `I·A`, since its loop value is `-δ`, and its
invariant at `I·A` is `I^{-2n·writhe}` times the matchings invariant at `A` (`TLCat.twist_klJones`).  Genericity
transfers because `[k]_{IA} = -(-1)^k [k]_A` (`qint_mul_I`).  That gives `jones_mul_I`.  A knot word's permutation
of `Fin 3` has no fixed point, hence sign `1` (checked by `decide`), so the word has even length, and writhe and
length have the same parity (`even_writhe_of_knot`).  To pass from values to coefficients, write
`jonesPoly w n = A^{lo} B(A)` with an ordinary polynomial `B` over `ℂ` (`bandPoly`); then `B(IX) I^{lo} - B(X)`
vanishes at every integer `A ≥ 2`, which is engine-generic at every order (`qint_nat_ne`), so it is the zero
polynomial (`Polynomial.eq_zero_of_infinite_isRoot`).  Its coefficient of `X^t` is `c_{lo+t} (I^{lo+t} - 1)`, and
`I^m = 1` forces `4 ∣ m` (`I_zpow_eq_one`).  `jonesQ` then collects the coefficients `c_k` at `q^{-k/4}`.

**Sources.**  Mathlib supplies `Complex.I` (`Complex.I_mul_I`, `Complex.I_pow_four`),
`Polynomial.eq_zero_of_infinite_isRoot`, `Polynomial.comp_C_mul_X_coeff` and `Equiv.Perm.sign`.  From this project:
`jones_eq_klJones_of_qint`, `jones_eq_klJones_match`, `jones_eq_eval` (`Integrality.lean`), `jones_eq_eval_engine`
(`Specialise.lean`), `EngineGeneric` (`Pipeline.lean`), `bandPoly`, `eval₂_eq_of_inBand`, `eq_sum_of_inBand`,
`coeff_C_mul_T` (`LaurentInterp.lean`) and `wordPerm`/`IsKnotWord` (`KnotMerge.lean`).
-/

namespace JonesRec.Recon
open JonesRec.TLC JonesRec.TLC.TLCat JonesRec.TLC.Match LaurentPolynomial Polynomial

section Field
variable {K : Type*} [Field K]

theorem zpow_I_two {I : K} (hI : I * I = -1) : I ^ (2 : ℤ) = -1 := by rw [zpow_two, hI]

theorem qint_mul_I [DecidableEq K] {I : K} (hI : I * I = -1) (A : K) (k : ℕ) :
    Engine.qint (I * A) k = -(-1) ^ k * Engine.qint A k := by
  have e1 : I ^ ((2 * k : ℕ) : ℤ) = (-1) ^ k := by
    rw [zpow_natCast, pow_mul, sq, hI]
  have e2 : I ^ (-((2 * k : ℕ) : ℤ)) = (-1) ^ k := by
    rw [zpow_neg, e1, ← inv_pow, inv_neg_one]
  have e3 : I ^ (-2 : ℤ) = -1 := by rw [zpow_neg, zpow_I_two hI, inv_neg_one]
  unfold Engine.qint
  rw [mul_zpow, mul_zpow, mul_zpow, mul_zpow, e1, e2, zpow_I_two hI, e3]
  rw [show (-1 : K) * A ^ (2 : ℤ) - -1 * A ^ (-2 : ℤ) = -(A ^ (2 : ℤ) - A ^ (-2 : ℤ)) by ring, div_neg,
    show (-1 : K) ^ k * A ^ ((2 * k : ℕ) : ℤ) - (-1) ^ k * A ^ (-((2 * k : ℕ) : ℤ)) =
      (-1) ^ k * (A ^ ((2 * k : ℕ) : ℤ) - A ^ (-((2 * k : ℕ) : ℤ))) by ring, mul_div_assoc]
  ring

/-- **The engine at `I·A`** (`I² = -1`): `Engine.jones (I A) w n = I^{-2n·writhe} · Engine.jones A w n`, for every
3-braid word and every engine-generic `A`.  Proof: the engine is the Kauffman–Lins invariant of ANY TL category with
a dagger (`jones_eq_klJones_of_qint`); apply it to the sign twist of `matchCat δ` at `I·A` and compare. -/
theorem jones_mul_I [DecidableEq K] {I : K} (hI : I * I = -1) (A : K) (hA : A ≠ 0) (n : ℕ)
    (hq : ∀ k, 1 ≤ k → k ≤ 30 * n + 8 → Engine.qint A k ≠ 0) (w : List ℤ) :
    Engine.jones (I * A) w n = I ^ (-(2 * (n : ℤ) * Engine.writhe w)) * Engine.jones A w n := by
  set δ : K := -(A ^ (2 : ℤ) + A ^ (-2 : ℤ)) with hδdef
  have hI0 : I ≠ 0 := by rintro rfl; norm_num at hI
  have hIA : I * A ≠ 0 := mul_ne_zero hI0 hA
  have hq' : ∀ k, 1 ≤ k → k ≤ 30 * n + 8 → Engine.qint (I * A) k ≠ 0 := fun k h1 h2 => by
    rw [qint_mul_I hI]; exact mul_ne_zero (neg_ne_zero.2 (pow_ne_zero _ (by norm_num))) (hq k h1 h2)
  have hδ' : ((matchCat δ).twist (matchCat_oddZero δ)).δ = -((I * A) ^ (2 : ℤ) + (I * A) ^ (-2 : ℤ)) := by
    rw [twist_δ, matchCat_δ, mul_zpow, mul_zpow, zpow_I_two hI, zpow_neg I 2, zpow_I_two hI, inv_neg_one, hδdef]
    ring
  rw [((matchCat δ).twist (matchCat_oddZero δ)).jones_eq_klJones_of_qint
      (twistDagger _ (matchCat_oddZero δ) (matchDagger δ)) (I * A) hIA hδ' n hq' w,
    twist_klJones _ _ hI A n w, jones_eq_klJones_match A hA n hq w]

end Field

/-! ### Knot words have even writhe -/

theorem sign_letterPerm (l : ℤ) : Equiv.Perm.sign (letterPerm l) = -1 := by
  unfold letterPerm; split_ifs <;> exact Equiv.Perm.sign_swap (by decide)

theorem sign_wordPerm : ∀ w : List ℤ, Equiv.Perm.sign (wordPerm w) = (-1) ^ w.length
  | [] => by simp [wordPerm]
  | l :: w => by rw [wordPerm, map_mul, sign_wordPerm w, sign_letterPerm, List.length_cons]; exact (pow_succ _ _).symm

theorem writhe_add_length_even : ∀ w : List ℤ, Even (Engine.writhe w + w.length)
  | [] => by simp [Engine.writhe]
  | l :: w => by
    rw [Engine.writhe_cons, List.length_cons]
    have ih := writhe_add_length_even w
    have h2 : Even ((if 0 < l then (1 : ℤ) else -1) + 1) := by split_ifs <;> decide
    have := ih.add h2
    rw [show (if 0 < l then (1 : ℤ) else -1) + Engine.writhe w + ((w.length + 1 : ℕ) : ℤ) =
      Engine.writhe w + (w.length : ℤ) + ((if 0 < l then (1 : ℤ) else -1) + 1) by push_cast; ring]
    exact this

theorem even_writhe_of_knot {w : List ℤ} (hw : IsKnotWord w) : Even (Engine.writhe w) := by
  have h3 : ∀ π : Equiv.Perm (Fin 3), (∀ i, π i ≠ i) → Equiv.Perm.sign π = 1 := by decide
  have hs := h3 _ hw
  rw [sign_wordPerm] at hs
  have hl : Even w.length := by
    have h1 := congrArg (fun u : ℤˣ => (u : ℤ)) hs
    push_cast at h1
    exact (neg_one_pow_eq_one_iff_even (by norm_num)).mp h1
  have := writhe_add_length_even w
  have hl' : Even (w.length : ℤ) := by exact_mod_cast hl
  simpa using (Int.even_add.mp this).mpr hl'

/-! ### From values to coefficients, over `ℂ` -/

theorem qint_nat_ne [DecidableEq ℂ] (m : ℕ) (hm : 2 ≤ m) (k : ℕ) (hk : 1 ≤ k) : Engine.qint (m : ℂ) k ≠ 0 := by
  have key : ∀ j : ℕ, 1 ≤ j → (m : ℂ) ^ ((2 * j : ℕ) : ℤ) - (m : ℂ) ^ (-((2 * j : ℕ) : ℤ)) ≠ 0 := by
    intro j hj h
    have hm0 : ((m : ℂ) ^ ((2 * j : ℕ) : ℤ)) ≠ 0 := zpow_ne_zero _ (by exact_mod_cast (by omega : m ≠ 0))
    rw [sub_eq_zero, zpow_neg, ← mul_eq_one_iff_eq_inv₀ hm0, zpow_natCast] at h
    have h' : m ^ (2 * j) * m ^ (2 * j) = 1 := by exact_mod_cast h
    have hx : 1 < m ^ (2 * j) := Nat.one_lt_pow (by omega) (by omega)
    nlinarith
  unfold Engine.qint
  refine div_ne_zero (key k hk) ?_
  simpa using key 1 le_rfl

theorem I_zpow_eq_one {m : ℤ} (h : Complex.I ^ m = 1) : 4 ∣ m := by
  have h4 : Complex.I ^ (4 : ℤ) = 1 := by rw [show (4 : ℤ) = ((4 : ℕ) : ℤ) by rfl, zpow_natCast, Complex.I_pow_four]
  have hm : m = 4 * (m / 4) + m % 4 := by omega
  rw [hm, zpow_add₀ Complex.I_ne_zero, zpow_mul, h4, one_zpow, one_mul] at h
  have hr : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
  rcases hr with hr | hr | hr | hr
  · exact Int.dvd_of_emod_eq_zero hr
  · rw [hr, zpow_one] at h; norm_num [Complex.ext_iff] at h
  · rw [hr, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, Complex.I_sq] at h; norm_num at h
  · rw [hr, show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, zpow_natCast, pow_succ, Complex.I_sq] at h
    norm_num [Complex.ext_iff] at h

/-- The engine's values at `A` and `I·A` agree for a knot word (even writhe). -/
theorem jones_I_eq [DecidableEq ℂ] (w : List ℤ) (hw : IsKnotWord w) (n : ℕ) (A : ℂ) (hA : A ≠ 0)
    (hq : ∀ k, 1 ≤ k → k ≤ 30 * n + 8 → Engine.qint A k ≠ 0) :
    Engine.jones (Complex.I * A) w n = Engine.jones A w n := by
  rw [jones_mul_I Complex.I_mul_I A hA n hq w]
  obtain ⟨t, ht⟩ := even_writhe_of_knot hw
  rw [ht, show -(2 * (n : ℤ) * (t + t)) = 4 * (-(n * t)) by ring, zpow_mul,
    show Complex.I ^ (4 : ℤ) = 1 by rw [show (4 : ℤ) = ((4 : ℕ) : ℤ) by rfl, zpow_natCast, Complex.I_pow_four],
    one_zpow, one_mul]

/-- **The q-variable fact.** Every exponent of the coloured Jones Laurent polynomial of a 3-braid knot word is
divisible by `4`: `jonesPoly w n ∈ ℤ[A^{±4}]`, a Laurent polynomial in `q = A^{-4}`. -/
theorem jonesPoly_exponent_dvd_four (w : List ℤ) (hw : IsKnotWord w) (n : ℕ) (k : ℤ)
    (hk : (jonesPoly w n).coeff k ≠ 0) : 4 ∣ k := by
  classical
  set P := jonesPoly w n with hPdef
  set M : ℕ := P.coeff.support.sup Int.natAbs
  set lo : ℤ := -(M : ℤ)
  set N : ℕ := 2 * M + 1
  have hband : InBand P lo N := by
    intro e he
    have : e.natAbs ≤ M := Finset.le_sup (f := Int.natAbs) (Finsupp.mem_support_iff.mpr he)
    rcases Int.natAbs_eq e with h | h <;> omega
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
    have hq : ∀ k, 1 ≤ k → k ≤ 30 * n + 8 → Engine.qint A k ≠ 0 := fun k h1 _ => qint_nat_ne (m + 2) (by omega) k h1
    have hq' : ∀ k, 1 ≤ k → k ≤ 30 * n + 8 → Engine.qint (Complex.I * A) k ≠ 0 := fun k h1 h2 => by
      rw [qint_mul_I Complex.I_mul_I]; exact mul_ne_zero (neg_ne_zero.2 (pow_ne_zero _ (by norm_num))) (hq k h1 h2)
    have h1 := jones_eq_eval w hw n A hA hq
    have h2 := jones_eq_eval w hw n (Complex.I * A) hIA hq'
    rw [jones_I_eq w hw n A hA hq, h1, heval, heval, mul_zpow] at h2
    have hAlo : A ^ lo ≠ 0 := zpow_ne_zero _ hA
    show (Bc.comp (Polynomial.C Complex.I * Polynomial.X) * Polynomial.C (Complex.I ^ lo) - Bc).eval A = 0
    rw [eval_sub, eval_mul, eval_comp, eval_mul, eval_C, eval_X, eval_C]
    have : A ^ lo * (Bc.eval (Complex.I * A) * Complex.I ^ lo - Bc.eval A) = 0 := by linear_combination -h2
    exact (mul_eq_zero.mp this).resolve_left hAlo
  have hg : g = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot g ?_
    refine Set.infinite_of_injective_forall_mem (f := fun m : ℕ => ((m + 2 : ℕ) : ℂ)) ?_ hroot
    intro a b hab; have := Nat.cast_injective hab; omega
  -- read off the coefficient `k = lo + t`
  obtain ⟨hlo, hhi⟩ := hband k hk
  set t : ℕ := (k - lo).toNat
  have hkt : k = lo + t := by omega
  have hBt : B.coeff t = P.coeff k := by
    simp only [B, bandPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    rw [Finset.sum_eq_single t (fun b _ hb => if_neg hb) (fun ht => absurd (Finset.mem_range.mpr (by omega)) ht),
      if_pos rfl, ← hkt]
  have hc := congrArg (fun p : ℂ[X] => p.coeff t) hg
  simp only [g, Polynomial.coeff_sub, Polynomial.coeff_mul_C, Polynomial.comp_C_mul_X_coeff, Bc,
    Polynomial.coeff_map, hBt, Polynomial.coeff_zero] at hc
  have hP0 : (φ (P.coeff k)) ≠ 0 := by simpa [φ] using hk
  have hI : Complex.I ^ (t : ℤ) * Complex.I ^ lo = 1 := by
    have : φ (P.coeff k) * (Complex.I ^ t * Complex.I ^ lo - 1) = 0 := by linear_combination hc
    rw [zpow_natCast]
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hP0)
  rw [← zpow_add₀ Complex.I_ne_zero] at hI
  rw [hkt]; exact I_zpow_eq_one (by rwa [add_comm] at hI)

/-- The Laurent polynomial in `q = A^{-4}` (the Python's `P`), read off the band of `jonesPoly`. -/
noncomputable def jonesQ (w : List ℤ) (n : ℕ) : ℤ[T;T⁻¹] :=
  let P := jonesPoly w n
  let M : ℕ := P.coeff.support.sup Int.natAbs
  ∑ t ∈ Finset.range (2 * M + 1), LaurentPolynomial.C (P.coeff (-(M : ℤ) + t)) * T (-((-(M : ℤ) + t) / 4))

/-- **`jonesPoly = jonesQ (A^{-4})`**: for a 3-braid knot word, evaluating `jonesPoly` at any unit `x` of any
commutative ring is evaluating `jonesQ` at `x^{-4}`. -/
theorem eval₂_jonesPoly_eq_jonesQ (w : List ℤ) (hw : IsKnotWord w) (n : ℕ) {S : Type*} [CommRing S] (f : ℤ →+* S)
    (x : Sˣ) : eval₂ f x (jonesPoly w n) = eval₂ f (x ^ (-4 : ℤ)) (jonesQ w n) := by
  set P := jonesPoly w n with hPdef
  set M : ℕ := P.coeff.support.sup Int.natAbs
  have hband : InBand P (-(M : ℤ)) (2 * M + 1) := by
    intro e he
    have : e.natAbs ≤ M := Finset.le_sup (f := Int.natAbs) (Finsupp.mem_support_iff.mpr he)
    rcases Int.natAbs_eq e with h | h <;> omega
  conv_lhs => rw [eq_sum_of_inBand hband]
  simp only [jonesQ, map_sum, map_mul, LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases h0 : P.coeff (-(M : ℤ) + t) = 0
  · have h0' : P.coeff (-((P.coeff.support.sup Int.natAbs : ℕ) : ℤ) + t) = 0 := h0
    simp only [← hPdef, h0, h0', map_zero, zero_mul]
  · have h4 := jonesPoly_exponent_dvd_four w hw n _ h0
    rw [← hPdef, ← zpow_mul, show (-4 : ℤ) * -((-(M : ℤ) + t) / 4) = -(M : ℤ) + t by
      rw [neg_mul_neg, Int.mul_ediv_cancel' h4]]


/-- **The coefficients of `jonesQ`**: the coefficient of `q^j` is the coefficient of `A^{-4j}` in `jonesPoly w n`. -/
theorem jonesQ_coeff (w : List ℤ) (hw : IsKnotWord w) (n : ℕ) (j : ℤ) :
    (jonesQ w n).coeff j = (jonesPoly w n).coeff (-4 * j) := by
  set P := jonesPoly w n with hPdef
  set M : ℕ := P.coeff.support.sup Int.natAbs with hM
  have hsupp : ∀ e, P.coeff e ≠ 0 → e.natAbs ≤ M := fun e he =>
    Finset.le_sup (f := Int.natAbs) (Finsupp.mem_support_iff.mpr he)
  have hQ : jonesQ w n =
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
    · obtain ⟨c, hc⟩ := jonesPoly_exponent_dvd_four w hw n _ h0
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

/-- **The `q`-band from an `A`-band**: if the exponents of `jonesPoly w n` lie in `[lo, hi]`, the exponents of
`jonesQ w n` lie in `[-(hi / 4), (-lo) / 4]`, i.e. `[⌈-hi/4⌉, ⌊-lo/4⌋]`. -/
theorem jonesQ_supportedIn_of {w : List ℤ} (hw : IsKnotWord w) {n : ℕ} {lo hi : ℤ}
    (h : SupportedIn (jonesPoly w n) lo hi) : SupportedIn (jonesQ w n) (-(hi / 4)) ((-lo) / 4) := by
  intro j hj
  rw [Finsupp.mem_support_iff, jonesQ_coeff w hw n j] at hj
  have := Finset.mem_Icc.mp (h (Finsupp.mem_support_iff.mpr hj))
  rw [Finset.mem_Icc]
  omega

/-- **The engine in the variable `q = A⁻⁴`**: at every engine-generic `A ≠ 0` (`[k]_A ≠ 0` for `k ≤ 3n + 1`),
`Engine.jones A w n` is `jonesQ w n` evaluated at `A⁻⁴`, the quantity `modjones.py` interpolates. -/
theorem jones_eq_eval_q {K : Type*} [Field K] [DecidableEq K] (w : List ℤ) (hw : IsKnotWord w) (n : ℕ) (A : K)
    (hA : A ≠ 0) (hq : EngineGeneric A n) :
    Engine.jones A w n = eval₂ (Int.castRingHom K) (Units.mk0 A hA ^ (-4 : ℤ)) (jonesQ w n) := by
  rw [jones_eq_eval_engine w hw n A hA hq, eval₂_jonesPoly_eq_jonesQ w hw n]

end JonesRec.Recon

#print axioms JonesRec.Recon.qint_mul_I
#print axioms JonesRec.Recon.jones_mul_I
#print axioms JonesRec.Recon.even_writhe_of_knot
#print axioms JonesRec.Recon.jones_I_eq
#print axioms JonesRec.Recon.jonesPoly_exponent_dvd_four
#print axioms JonesRec.Recon.eval₂_jonesPoly_eq_jonesQ
#print axioms JonesRec.Recon.jonesQ_coeff
#print axioms JonesRec.Recon.jonesQ_supportedIn_of
#print axioms JonesRec.Recon.jones_eq_eval_q
