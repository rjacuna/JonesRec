import JonesRec.Recon.Plat.Twist
import JonesRec.Recon.Plat.EvalEngine
import JonesRec.Recon.MStrand.QVariable

/-!
# The q-variable, plats: the coloured Jones polynomial of a plat knot lives in `ℤ[A^{±4}]`

`Recon/MStrand/QVariable.lean` proves that the coloured Jones Laurent polynomial of the Markov closure of a knot word
has every exponent divisible by `4` and names the Laurent polynomial in `q = A⁻⁴`.  This file does the same for the
plat polynomial `jonesPolyP P n` of `Recon/Plat/Integrality.lean`, for a plat knot on `2b` strands, **under the plat
parity** `PlatParity P` (`Recon/Plat/Twist.lean`), a decidable hypothesis checked per plat.

**Headlines** (namespace `JonesRec.Recon`).
* `eval_jonesPolyP_mul_I`: for every plat (`IsPlat P`, knot or not), every field `K` with an `I` such that
  `I * I = -1`, and every `A ≠ 0` (no genericity), `jonesPolyP P n` at `I·A` is
  `I^{−(n²+2n)·wr + n²·ε} (−1)^{n (2b − 1 + |Eword P|)}` times its value at `A` (`wr = platWrithe P`,
  `ε = Engine.writhe P.word`).  `eval_jonesPolyP_I_eq`: under `PlatParity P` the phase is `1`.
* `klJonesP_I_eq`: for a plat knot with `PlatParity P` and `[j]_A ≠ 0` for `1 ≤ j ≤ n + 2`, the Kauffman–Lins values
  `klJonesP` at `I·A` and at `A` (in the matching models with loop values `−((IA)² + (IA)⁻²)`, `−(A² + A⁻²)`) agree.
* `jonesPolyP_exponent_dvd_four` (**the q-variable fact, plats**): for a plat knot (`IsPlatKnot P`) with
  `PlatParity P`, `4 ∣ e` whenever the coefficient of `A^e` in `jonesPolyP P n` is nonzero.
* `jonesQP P n : ℤ[T;T⁻¹]`, the Laurent polynomial in `q` with `jonesPolyP = jonesQP (A⁻⁴)`:
  `eval₂_jonesPolyP_eq_jonesQP`, `jonesQP_coeff` (the coefficient of `q^j` is that of `A^{-4j}`),
  `jonesQP_supportedIn_of` (an `A`-band `[lo, hi]` gives the `q`-band `[-(hi / 4), (-lo) / 4]`),
  `klJonesP_eq_eval_q`.
* **The engine** (`jonesP_eq_eval_q`): for a plat knot with `PlatParity P`, at every `A ≠ 0` of every field with
  `EngineGenericP A P.b n` (`[j]_A ≠ 0` for `1 ≤ j ≤ bn + 1`), `EngineP.jones A P n = jonesQP P n` at `A⁻⁴`;
  `jonesP_zmod_eval_q` over `GF(p)`.
* `jonesQP_ofBraid`: on the nested plat of a knot word on `k + 1` strands, `jonesQP` is `jonesQM k w n`; there
  `PlatParity` holds (`platParity_ofBraid`).

**The mathematics.**  As for Markov closures: `SignIso.lean`'s sign functor `signFun δ` carries the twist of
`matchCat δ` to `matchCat (−δ)` and keeps the identity coefficient; here it is also carried through the cabled
cup–cap letters of the plat word (`TLFun.map_Ecab`, `TLFun.map_cableW`, which need the letters in range, `ValidW`).
The cut of the twist over `2b − 1` cables gives `(−1)^{n(2b−1)}` (`twist_cutM`), the word `I^{n²ε} (−1)^{n|Eword|}`
(`twist_cableW`), and the framing `I^{−(n²+2n) wr}` (`idCoeff_cutM_cableW_mul_I`, `eval_jonesPolyP_mul_I`).  Under
`PlatParity P` this is `1` (`Engine.Plat.platPhase_eq_one`, as `2b − 1` is odd).  From values to coefficients the
argument is `Recon/QVariable.lean`'s: `B(IX) I^{lo} − B(X)` vanishes at every integer `A ≥ 2`, so it is zero.

**What this does not claim.**  `PlatParity` is a hypothesis: that every plat knot satisfies it is not proved here
(on nested plats it is, `platParity_ofBraid`).  That the Python engines compute `EngineP.jones` is checked by tests.

**Sources.**  Mathlib supplies `Complex.I` and `Polynomial.eq_zero_of_infinite_isRoot`.  From this project:
`jonesPolyP`, `cableWR`, `bc_cableWR`, `eval_frameZP`, `klJonesP_eq_eval` (`Recon/Plat/Integrality.lean`),
`jonesP_eq_eval_engine` (`Recon/Plat/EvalEngine.lean`), `platWord_valid` (`Recon/Plat/Word.lean`), `TLFun`,
`signFun`, `idCoeff_signFun`, `twist_cutM`, `cutM_smul` (`Recon/MStrand/SignIso.lean`), `bc_cutRM`
(`Recon/MStrand/BaseChange.lean`), `jonesQM` (`Recon/MStrand/QVariable.lean`), `bandPoly`, `eval₂_eq_of_inBand`,
`eq_sum_of_inBand`, `coeff_C_mul_T`, `zpow_I_two`, `qint_mul_I`, `I_zpow_eq_one` (`Recon/QVariable.lean`), and
`twist_cableW`, `PlatParity`, `platPhase_eq_one`, `platParity_ofBraid` (`Recon/Plat/Twist.lean`).
-/

/-! ### Strict functors and the plat word -/

namespace JonesRec.TLC
namespace TLFun
universe u v
variable {K : Type*} [Field K] {T : TLCat.{u} K} {T' : TLCat.{v} K} (Φ : TLFun T T')

theorem map_eqH {a b : ℕ} (h : a = b) : Φ.F a b (T.eqH h) = T'.eqH h := by
  subst h; exact Φ.map_id a

theorem map_conjH {a b : ℕ} (h : a = b) (x : T.End a) : Φ.F b b (T.conjH h x) = T'.conjH h (Φ.F a a x) := by
  unfold TLCat.conjH; rw [Φ.map_comp, Φ.map_comp, Φ.map_eqH, Φ.map_eqH]

theorem map_cupsG (C q : ℕ) (hq : q ≤ C) : ∀ m, Φ.F C (C + 2 * m) (T.cupsG C q m) = T'.cupsG C q m
  | 0 => Φ.map_id C
  | m + 1 => by
    rw [TLCat.cupsG_succ, TLCat.cupsG_succ, Φ.map_comp, map_cupsG C q hq m]
    exact congrArg (T'.comp · (T'.cupsG C q m)) (Φ.map_cup (C + 2 * m) (q + m) (by omega))

theorem map_capsG (C q : ℕ) (hq : q ≤ C) : ∀ m, Φ.F (C + 2 * m) C (T.capsG C q m) = T'.capsG C q m
  | 0 => Φ.map_id C
  | m + 1 => by
    rw [TLCat.capsG_succ, TLCat.capsG_succ, Φ.map_comp, map_capsG C q hq m]
    exact congrArg (T'.comp (T'.capsG C q m) ·) (Φ.map_cap (C + 2 * m) (q + m) (by omega))

theorem map_Ecab (C q n : ℕ) (hq : q ≤ C) : Φ.F _ _ (T.Ecab C q n) = T'.Ecab C q n := by
  unfold TLCat.Ecab; rw [Φ.map_comp, Φ.map_cupsG C q hq, Φ.map_capsG C q hq]

theorem map_EcabM (n k j : ℕ) (hj : j ≤ k) : Φ.F _ _ (T.EcabM n k j) = T'.EcabM n k j := by
  cases k with
  | zero => exact Φ.map_one _
  | succ k =>
    show Φ.F _ _ (T.conjH _ (T.Ecab (n * k) (n * (j - 1)) n)) = T'.conjH _ (T'.Ecab (n * k) (n * (j - 1)) n)
    rw [Φ.map_conjH, Φ.map_Ecab _ _ _ (Nat.mul_le_mul_left n (by omega))]

theorem map_letterM (A : K) (n k : ℕ) (a : Letter) (ha : ValidW k [a]) :
    Φ.F _ _ (T.letterM A n k a) = T'.letterM A n k a := by
  cases a with
  | X l => exact Φ.map_crossM A n k l
  | E j => exact Φ.map_EcabM n k j (ha _ List.mem_cons_self).2

/-- A strict functor keeps the cabled braid–Temperley–Lieb word, letters in range. -/
theorem map_cableW (A : K) (n k : ℕ) : ∀ w, ValidW k w → Φ.F _ _ (T.cableW A n k w) = T'.cableW A n k w
  | [], _ => Φ.map_one _
  | a :: w, hv => by
    rw [TLCat.cableW, TLCat.cableW, Φ.map_mul, map_cableW A n k w (fun b hb => hv b (List.mem_cons_of_mem _ hb)),
      Φ.map_letterM A n k a (fun b hb => hv b (by rw [List.mem_singleton.1 hb]; exact List.mem_cons_self))]

end TLFun
end JonesRec.TLC

namespace JonesRec.Recon
open JonesRec.TLC JonesRec.TLC.TLCat JonesRec.TLC.Match LaurentPolynomial Polynomial JonesRec.Engine.Plat

/-- **The cut plat word at `I·A` in the matching model with loop value `−δ`**, on `k + 2` cables, is
`(−1)^{n(k+1)} I^{n²·writheW w} (−1)^{n·ecountW w}` times the one at `A` with loop value `δ`, in the identity
coefficient; `δ` and `A` are unrelated here. -/
theorem idCoeff_cutM_cableW_mul_I {K : Type*} [Field K] {I : K} (hI : I * I = -1) (δ A : K) (n k : ℕ)
    (w : List Letter) (hv : ValidW (k + 1) w) :
    idCoeff (-δ) (cutM (matchCat (-δ)) n (k + 1) ((matchCat (-δ)).cableW (I * A) n (k + 1) w)) =
      (-1 : K) ^ (n * (k + 1)) * (I ^ (((n * n : ℕ) : ℤ) * writheW w) * (-1 : K) ^ (n * ecountW w)) *
        idCoeff δ (cutM (matchCat δ) n (k + 1) ((matchCat δ).cableW A n (k + 1) w)) := by
  rw [← (signFun δ).map_cableW _ n (k + 1) w hv, ← (signFun δ).map_cutM, idCoeff_signFun,
    twist_cutM _ (matchCat_oddZero δ), twist_cableW _ (matchCat_oddZero δ) hI, cutM_smul, smul_smul, idCoeff_smul]

section Field
variable {K : Type*} [Field K]

/-- **The value of `jonesPolyP` at a point**, with no genericity hypothesis: the framing at `A` times the identity
coefficient of the cut plat word in `matchCat δ`, `δ = −(A² + A⁻²)`. -/
theorem eval_jonesPolyP (P : Engine.Plat) (n : ℕ) (A : K) (hA : A ≠ 0) (δ : K)
    (hδ : δ = -(A ^ (2 : ℤ) + A ^ (-2 : ℤ))) :
    eval₂ (Int.castRingHom K) (Units.mk0 A hA) (jonesPolyP P n) =
      ((-1) ^ n * A ^ (n ^ 2 + 2 * n)) ^ (-platWrithe P) *
        idCoeff δ (cutM (matchCat δ) n P.k ((matchCat δ).cableW A n P.k (platWord P))) := by
  set φ := LaurentPolynomial.eval₂ (Int.castRingHom K) (Units.mk0 A hA)
  have hd : φ δZ = δ := by rw [eval_δZ A hA, hδ]
  have hu : φ ↑unitT = A := eval_unitT A hA
  have hc : (matchCat δ).cableW A n P.k (platWord P) = bc φ (cableWR δZ unitT n P.k (platWord P)) := by
    rw [bc_cableWR φ δZ δ hd, hu]
  rw [hc, ← bc_cutRM φ δZ δ hd, idCoeff_bc, jonesPolyP, map_mul, eval_frameZP]

/-- **`jonesPolyP` at `I·A`** (`I² = −1`), for every plat and every `A ≠ 0`:
`jonesPolyP(I A) = I^{−(n²+2n) wr + n² ε} (−1)^{n (2b − 1 + |Eword P|)} · jonesPolyP(A)`. -/
theorem eval_jonesPolyP_mul_I {I : K} (hI : I * I = -1) (P : Engine.Plat) (hP : IsPlat P) (n : ℕ) (A : K)
    (hA : A ≠ 0) (hIA : I * A ≠ 0) :
    eval₂ (Int.castRingHom K) (Units.mk0 (I * A) hIA) (jonesPolyP P n) =
      I ^ (-((n : ℤ) ^ 2 + 2 * n) * platWrithe P + (n : ℤ) ^ 2 * Engine.writhe P.word) *
        (-1 : K) ^ (n * (P.k + (Eword P).length)) * eval₂ (Int.castRingHom K) (Units.mk0 A hA) (jonesPolyP P n) := by
  have hI0 : I ≠ 0 := by rintro rfl; norm_num at hI
  obtain ⟨k, hk⟩ : ∃ k, P.k = k + 1 := ⟨P.k - 1, by have := hP.1; unfold Engine.Plat.k; omega⟩
  set δ : K := -(A ^ (2 : ℤ) + A ^ (-2 : ℤ)) with hδdef
  have hδ' : -δ = -((I * A) ^ (2 : ℤ) + (I * A) ^ (-2 : ℤ)) := by
    rw [mul_zpow, mul_zpow, zpow_I_two hI, zpow_neg I 2, zpow_I_two hI, inv_neg_one, hδdef]; ring
  have key := idCoeff_cutM_cableW_mul_I hI δ A n k (platWord P) (hk ▸ platWord_valid P hP)
  rw [← hk, writheW_platWord, ecountW_platWord] at key
  rw [eval_jonesPolyP P n (I * A) hIA (-δ) hδ', eval_jonesPolyP P n A hA δ rfl, key, mul_pow]
  have hF : ((-1 : K) ^ n * (I ^ (n ^ 2 + 2 * n) * A ^ (n ^ 2 + 2 * n))) ^ (-platWrithe P) =
      I ^ ((((n ^ 2 + 2 * n : ℕ) : ℤ)) * -platWrithe P) * ((-1) ^ n * A ^ (n ^ 2 + 2 * n)) ^ (-platWrithe P) := by
    rw [mul_left_comm, mul_zpow, ← zpow_natCast I, ← zpow_mul]
  have hexp : I ^ ((((n ^ 2 + 2 * n : ℕ) : ℤ)) * -platWrithe P) * I ^ (((n * n : ℕ) : ℤ) * Engine.writhe P.word) =
      I ^ (-((n : ℤ) ^ 2 + 2 * n) * platWrithe P + (n : ℤ) ^ 2 * Engine.writhe P.word) := by
    rw [← zpow_add₀ hI0]; congr 1; push_cast; ring
  rw [hF, ← hexp, mul_add, pow_add]
  ring

/-- The cut over `2b − 1` cables and the picture's `Δ_n` give the same sign. -/
theorem neg_one_pow_k_add (P : Engine.Plat) (hb : 1 ≤ P.b) (n : ℕ) :
    (-1 : K) ^ (n * (P.k + (Eword P).length)) = (-1) ^ (n * ((Eword P).length + 1)) := by
  rw [show n * (P.k + (Eword P).length) = n * ((Eword P).length + 1) + 2 * (n * (P.b - 1)) by
    unfold Engine.Plat.k; rw [show 2 * P.b - 1 = 1 + 2 * (P.b - 1) by omega]; ring, pow_add, pow_mul]
  norm_num

/-- **Under the plat parity the value at `I·A` is the value at `A`.** -/
theorem eval_jonesPolyP_I_eq {I : K} (hI : I * I = -1) (P : Engine.Plat) (hP : IsPlat P) (hpar : PlatParity P)
    (n : ℕ) (A : K) (hA : A ≠ 0) (hIA : I * A ≠ 0) :
    eval₂ (Int.castRingHom K) (Units.mk0 (I * A) hIA) (jonesPolyP P n) =
      eval₂ (Int.castRingHom K) (Units.mk0 A hA) (jonesPolyP P n) := by
  rw [eval_jonesPolyP_mul_I hI P hP n A hA hIA, neg_one_pow_k_add P hP.1 n, platPhase_eq_one hI n P hpar, one_mul]

/-- **The plat Kauffman–Lins value at `I·A`** (`I² = −1`), for a plat knot with `PlatParity P` and every `A ≠ 0`
with `[j]_A ≠ 0` for `1 ≤ j ≤ n + 2`: the value at `A`, in the matching models with loop values
`−((IA)² + (IA)⁻²)` and `−(A² + A⁻²)`. -/
theorem klJonesP_I_eq {I : K} (hI : I * I = -1) (P : Engine.Plat) (hP : IsPlatKnot P) (hpar : PlatParity P)
    (n : ℕ) (A : K) (hA : A ≠ 0) (hq : ∀ j, 1 ≤ j → j ≤ n + 2 → Engine.qint A j ≠ 0) :
    (matchCat (-((I * A) ^ (2 : ℤ) + (I * A) ^ (-2 : ℤ)))).klJonesP (I * A) n P =
      (matchCat (-(A ^ (2 : ℤ) + A ^ (-2 : ℤ)))).klJonesP A n P := by
  classical
  have hI0 : I ≠ 0 := by rintro rfl; norm_num at hI
  have hIA : I * A ≠ 0 := mul_ne_zero hI0 hA
  have hq' : ∀ j, 1 ≤ j → j ≤ n + 2 → Engine.qint (I * A) j ≠ 0 := fun j h1 h2 => by
    rw [qint_mul_I hI]; exact mul_ne_zero (neg_ne_zero.2 (pow_ne_zero _ (by norm_num))) (hq j h1 h2)
  rw [klJonesP_eq_eval P hP n (I * A) hIA hq', klJonesP_eq_eval P hP n A hA hq,
    eval_jonesPolyP_I_eq hI P hP.1 hpar n A hA hIA]

end Field

/-! ### From values to coefficients, over `ℂ` -/

/-- **The q-variable fact, plats.** Every exponent of the coloured Jones Laurent polynomial of a plat knot with the
plat parity is divisible by `4`: `jonesPolyP P n ∈ ℤ[A^{±4}]`, a Laurent polynomial in `q = A^{-4}`. -/
theorem jonesPolyP_exponent_dvd_four (P : Engine.Plat) (hP : IsPlatKnot P) (hpar : PlatParity P) (n : ℕ)
    (e : ℤ) (he : (jonesPolyP P n).coeff e ≠ 0) : 4 ∣ e := by
  classical
  set Q := jonesPolyP P n with hQdef
  set M : ℕ := Q.coeff.support.sup Int.natAbs
  set lo : ℤ := -(M : ℤ)
  set N : ℕ := 2 * M + 1
  have hband : InBand Q lo N := by
    intro x hx
    have : x.natAbs ≤ M := Finset.le_sup (f := Int.natAbs) (Finsupp.mem_support_iff.mpr hx)
    rcases Int.natAbs_eq x with h | h <;> omega
  set φ := Int.castRingHom ℂ
  set B := bandPoly Q lo N
  set Bc := B.map φ
  have heval : ∀ A : ℂ, (hA : A ≠ 0) → eval₂ φ (Units.mk0 A hA) Q = A ^ lo * Bc.eval A := by
    intro A hA
    rw [eval₂_eq_of_inBand φ _ hband, Units.val_zpow_eq_zpow_val, Units.val_mk0, Polynomial.eval_map]
  set g : ℂ[X] := Bc.comp (Polynomial.C Complex.I * Polynomial.X) * Polynomial.C (Complex.I ^ lo) - Bc
  have hroot : ∀ m : ℕ, g.IsRoot ((m + 2 : ℕ) : ℂ) := by
    intro m
    set A : ℂ := ((m + 2 : ℕ) : ℂ)
    have hA : A ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hIA : Complex.I * A ≠ 0 := mul_ne_zero Complex.I_ne_zero hA
    have h2 := eval_jonesPolyP_I_eq Complex.I_mul_I P hP.1 hpar n A hA hIA
    rw [heval, heval, mul_zpow] at h2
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
  have hBt : B.coeff t = Q.coeff e := by
    simp only [B, bandPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    rw [Finset.sum_eq_single t (fun b _ hb => if_neg hb) (fun ht => absurd (Finset.mem_range.mpr (by omega)) ht),
      if_pos rfl, ← hkt]
  have hc := congrArg (fun p : ℂ[X] => p.coeff t) hg
  simp only [g, Polynomial.coeff_sub, Polynomial.coeff_mul_C, Polynomial.comp_C_mul_X_coeff, Bc,
    Polynomial.coeff_map, hBt, Polynomial.coeff_zero] at hc
  have hP0 : (φ (Q.coeff e)) ≠ 0 := by simpa [φ] using he
  have hI : Complex.I ^ (t : ℤ) * Complex.I ^ lo = 1 := by
    have : φ (Q.coeff e) * (Complex.I ^ t * Complex.I ^ lo - 1) = 0 := by linear_combination hc
    rw [zpow_natCast]
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hP0)
  rw [← zpow_add₀ Complex.I_ne_zero] at hI
  rw [hkt]; exact I_zpow_eq_one (by rwa [add_comm] at hI)

/-- The Laurent polynomial in `q = A^{-4}` of a plat, read off the band of `jonesPolyP`. -/
noncomputable def jonesQP (P : Engine.Plat) (n : ℕ) : ℤ[T;T⁻¹] :=
  let Q := jonesPolyP P n
  let M : ℕ := Q.coeff.support.sup Int.natAbs
  ∑ t ∈ Finset.range (2 * M + 1), LaurentPolynomial.C (Q.coeff (-(M : ℤ) + t)) * T (-((-(M : ℤ) + t) / 4))

/-- **`jonesPolyP = jonesQP (A^{-4})`**: for a plat knot with the plat parity, evaluating `jonesPolyP` at any unit
`x` of any commutative ring is evaluating `jonesQP` at `x^{-4}`. -/
theorem eval₂_jonesPolyP_eq_jonesQP (P : Engine.Plat) (hP : IsPlatKnot P) (hpar : PlatParity P) (n : ℕ)
    {S : Type*} [CommRing S] (f : ℤ →+* S) (x : Sˣ) :
    eval₂ f x (jonesPolyP P n) = eval₂ f (x ^ (-4 : ℤ)) (jonesQP P n) := by
  set Q := jonesPolyP P n with hQdef
  set M : ℕ := Q.coeff.support.sup Int.natAbs
  have hband : InBand Q (-(M : ℤ)) (2 * M + 1) := by
    intro x hx
    have : x.natAbs ≤ M := Finset.le_sup (f := Int.natAbs) (Finsupp.mem_support_iff.mpr hx)
    rcases Int.natAbs_eq x with h | h <;> omega
  conv_lhs => rw [eq_sum_of_inBand hband]
  simp only [jonesQP, map_sum, map_mul, LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases h0 : Q.coeff (-(M : ℤ) + t) = 0
  · have h0' : Q.coeff (-((Q.coeff.support.sup Int.natAbs : ℕ) : ℤ) + t) = 0 := h0
    simp only [← hQdef, h0, h0', map_zero, zero_mul]
  · have h4 := jonesPolyP_exponent_dvd_four P hP hpar n _ h0
    rw [← hQdef, ← zpow_mul, show (-4 : ℤ) * -((-(M : ℤ) + t) / 4) = -(M : ℤ) + t by
      rw [neg_mul_neg, Int.mul_ediv_cancel' h4]]

/-- **The coefficients of `jonesQP`**: the coefficient of `q^j` is the coefficient of `A^{-4j}` in
`jonesPolyP P n`. -/
theorem jonesQP_coeff (P : Engine.Plat) (hP : IsPlatKnot P) (hpar : PlatParity P) (n : ℕ) (j : ℤ) :
    (jonesQP P n).coeff j = (jonesPolyP P n).coeff (-4 * j) := by
  set Q := jonesPolyP P n with hQdef
  set M : ℕ := Q.coeff.support.sup Int.natAbs with hM
  have hsupp : ∀ e, Q.coeff e ≠ 0 → e.natAbs ≤ M := fun e he =>
    Finset.le_sup (f := Int.natAbs) (Finsupp.mem_support_iff.mpr he)
  have hQ : jonesQP P n =
      ∑ t ∈ Finset.range (2 * M + 1), LaurentPolynomial.C (Q.coeff (-(M : ℤ) + t)) * T (-((-(M : ℤ) + t) / 4)) :=
    rfl
  rw [hQ, AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
  simp only [coeff_C_mul_T]
  have hterm : ∀ t : ℕ, (if -((-(M : ℤ) + t) / 4) = j then Q.coeff (-(M : ℤ) + t) else 0) =
      if -(M : ℤ) + t = -4 * j then Q.coeff (-4 * j) else 0 := by
    intro t
    by_cases h0 : Q.coeff (-(M : ℤ) + t) = 0
    · by_cases he : -(M : ℤ) + t = -4 * j
      · rw [if_pos he, ← he, h0, ite_self]
      · rw [if_neg he, h0, ite_self]
    · obtain ⟨c, hc⟩ := jonesPolyP_exponent_dvd_four P hP hpar n _ h0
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
  · have h0 : Q.coeff (-4 * j) = 0 := by
      by_contra hne; exact hj (hsupp _ hne)
    rw [h0]
    exact Finset.sum_eq_zero fun t _ => ite_self _

/-- **The `q`-band from an `A`-band**: if the exponents of `jonesPolyP P n` lie in `[lo, hi]`, the exponents of
`jonesQP P n` lie in `[-(hi / 4), (-lo) / 4]`, i.e. `[⌈-hi/4⌉, ⌊-lo/4⌋]`. -/
theorem jonesQP_supportedIn_of {P : Engine.Plat} (hP : IsPlatKnot P) (hpar : PlatParity P) {n : ℕ} {lo hi : ℤ}
    (h : SupportedIn (jonesPolyP P n) lo hi) : SupportedIn (jonesQP P n) (-(hi / 4)) ((-lo) / 4) := by
  intro j hj
  rw [Finsupp.mem_support_iff, jonesQP_coeff P hP hpar n j] at hj
  have := Finset.mem_Icc.mp (h (Finsupp.mem_support_iff.mpr hj))
  rw [Finset.mem_Icc]
  omega

/-- **Markov closures.**  On the nested plat of a knot word on `k + 1` strands, `jonesQP` is `jonesQM k w n` (from
`jonesPolyP_ofBraid`). -/
theorem jonesQP_ofBraid (k : ℕ) (w : List ℤ) (hv : Valid k w) (hw : IsKnotWordM k w) (n : ℕ) :
    jonesQP (ofBraid (k + 1) w) n = jonesQM k w n := by
  simp only [jonesQP, jonesQM, jonesPolyP_ofBraid k w hv hw n]

/-- **The Kauffman–Lins value of a plat knot in the variable `q = A⁻⁴`**: with the plat parity, at every `A ≠ 0`
of every field with `[j]_A ≠ 0` for `1 ≤ j ≤ n + 2`, the value in `matchCat δ` is `jonesQP P n` at `A⁻⁴`. -/
theorem klJonesP_eq_eval_q {K : Type*} [Field K] (P : Engine.Plat) (hP : IsPlatKnot P) (hpar : PlatParity P)
    (n : ℕ) (A : K) (hA : A ≠ 0) (hq : ∀ j, 1 ≤ j → j ≤ n + 2 → Engine.qint A j ≠ 0) :
    (matchCat (-(A ^ (2 : ℤ) + A ^ (-2 : ℤ)))).klJonesP A n P =
      eval₂ (Int.castRingHom K) (Units.mk0 A hA ^ (-4 : ℤ)) (jonesQP P n) := by
  rw [klJonesP_eq_eval P hP n A hA hq, eval₂_jonesPolyP_eq_jonesQP P hP hpar n]

/-- **The plat engine in the variable `q = A⁻⁴`.**  For a plat knot `P` on `2b` strands with the plat parity, at
every `A ≠ 0` of every field with `EngineGenericP A P.b n` (`[j]_A ≠ 0` for `1 ≤ j ≤ bn + 1`),
`EngineP.jones A P n` is `jonesQP P n` evaluated at `A⁻⁴`. -/
theorem jonesP_eq_eval_q {K : Type*} [Field K] (P : Engine.Plat) (hP : IsPlatKnot P) (hpar : PlatParity P)
    (n : ℕ) (A : K) (hA : A ≠ 0) (hq : EngineGenericP A P.b n) :
    EngineP.jones A P n = eval₂ (Int.castRingHom K) (Units.mk0 A hA ^ (-4 : ℤ)) (jonesQP P n) := by
  rw [jonesP_eq_eval_engine P hP n A hA hq, eval₂_jonesPolyP_eq_jonesQP P hP hpar n]

/-- `jonesP_eq_eval_q` over `GF(p)`. -/
theorem jonesP_zmod_eval_q (p : ℕ) [Fact p.Prime] (P : Engine.Plat) (hP : IsPlatKnot P) (hpar : PlatParity P)
    (n : ℕ) (g : ZMod p) (hg : g ≠ 0) (hq : EngineGenericP g P.b n) :
    EngineP.jones g P n = eval₂ (Int.castRingHom (ZMod p)) (Units.mk0 g hg ^ (-4 : ℤ)) (jonesQP P n) :=
  jonesP_eq_eval_q P hP hpar n g hg hq

end JonesRec.Recon

#print axioms JonesRec.TLC.TLFun.map_cableW
#print axioms JonesRec.Recon.idCoeff_cutM_cableW_mul_I
#print axioms JonesRec.Recon.eval_jonesPolyP
#print axioms JonesRec.Recon.eval_jonesPolyP_mul_I
#print axioms JonesRec.Recon.eval_jonesPolyP_I_eq
#print axioms JonesRec.Recon.klJonesP_I_eq
#print axioms JonesRec.Recon.jonesPolyP_exponent_dvd_four
#print axioms JonesRec.Recon.eval₂_jonesPolyP_eq_jonesQP
#print axioms JonesRec.Recon.jonesQP_coeff
#print axioms JonesRec.Recon.jonesQP_supportedIn_of
#print axioms JonesRec.Recon.jonesQP_ofBraid
#print axioms JonesRec.Recon.klJonesP_eq_eval_q
#print axioms JonesRec.Recon.jonesP_eq_eval_q
#print axioms JonesRec.Recon.jonesP_zmod_eval_q
