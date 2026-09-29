import JonesRec.Recon.Plat.Integrality
import JonesRec.Recon.MStrand.Bound

/-!
# The crude band and coefficient bound of `jonesPolyP`

`Recon/MStrand/Bound.lean` gives, for the Markov closure of a word on `k + 1` strands, an explicit band `[-R, R]`
containing every exponent of `jonesPolyM k w n` and an explicit bound on its ℓ¹ mass, before anything is computed.
This file does the same for the plat polynomial
`jonesPolyP P n = frameZP n P · (cutRM δZ n P.k (cableWR δZ unitT n P.k (platWord P)))(id)` of
`Recon/Plat/Integrality.lean`, for every plat on `2b` strands (`P.k = 2b − 1`):

* **Band** (`jonesPolyP_supportedIn`, `jonesPolyP_inBand`).  Every exponent of `jonesPolyP P n` lies in `[-R, R]`
  with `R = jonesRadiusP P n = (n² + 2n)·|wr| + 3·|w|·n² + 2n·|Eword P| + 4·P.k·n`, `wr = platWrithe P`,
  `w = P.word`.
* **Size** (`l1_jonesPolyP_le`, `abs_coeff_jonesPolyP_le`).  The ℓ¹ mass of `jonesPolyP P n`, hence every
  coefficient in absolute value, is at most `jonesCoeffBoundCrudeP P n = 3^{|w|·n²} · 2^{n·|Eword P|} · 4^{P.k·n}`.

**The cup–cap letters cost `(2n, 2^n)` each.**  Beyond the crossings and the cut of the Markov case, the plat word
carries the `|Eword P|` cabled cup–caps of the pairings (`2` for a 4-plat, `4` for `9_42`'s 6-plat).  One of them is
`n` nested cups over `n` nested caps (`EcabR`).  Stacking a diagram on a cup closes at most one loop, so each cup
costs `(2, 2)` (`bd_compR` with `L = 1`, `cupR_loops`); stacking on a cap closes none (`nloops_capB`), so the caps are
free.  Hence `(2n, 2^n)` per letter (`bd_compR_EcabR`); the casts `conjHR` cost nothing (`bd_compR_conjHR`, from
`compR_one_left`, `compR_one_right`).

**These bounds are crude but explicit**, as in the Markov file: structural worst-case counts, not the sharp span.
They were checked against the 1,970 stored plat colours (52 two-bridge 4-plats and `9_42`) before the proof: every
stored polynomial lies in the band and under the bound.  **They hold for every plat**: neither `IsPlat P` nor
`IsPlatKnot P` is used; an out-of-range letter is still some crossing or cup–cap of the mirror, which is all the count
needs.

**The mathematics.**  The predicate `Bd X k B` of `DiagBound.lean` is tracked through the definition:
* a crossing letter is the block crossing `XabR` of `n × n` elementary crossings, `(3n², 3^{n²})`
  (`bd_compR_XabR` of `JonesBound.lean`); a cup–cap letter `(2n, 2^n)` as above (`bd_compR_letterRM`); so a word
  costs the sum and the product of its letters' costs (`bd_cableWR`), for the plat word
  `(3|w|n² + 2n|Eword|, 3^{|w|n²} 2^{n|Eword|})` (`radW_platWord`, `massW_platWord`);
* the cut `cutRM δZ n P.k` costs `(4·P.k·n, 4^{P.k·n})` (`bd_cutRM` of `MStrand/Bound.lean`);
* the frame is the signed monomial `±A^{-(n²+2n)·wr}` (`frameZP_eq`).

**Sources.**  Mathlib supplies the Laurent-polynomial algebra; the ℓ¹ layer is `LaurentL1.lean`, `Bd`, `bd_compR`,
`cupR_loops`, `capR_mem` are `DiagBound.lean`, `nloops_capB` and `idP_comp` are the matching model, and
`bd_compR_XabR`, `unit_bd`, `bd_cutRM` are `JonesBound.lean` and `MStrand/Bound.lean`.  Headlines:
`jonesPolyP_supportedIn`, `abs_coeff_jonesPolyP_le`; also `bd_cableWR`, `l1_jonesPolyP_le`, `jonesPolyP_inBand`,
`jonesRadiusP`, `jonesCoeffBoundCrudeP`.
-/

namespace JonesRec.Recon
open JonesRec.TLC JonesRec.TLC.TLCat JonesRec.TLC.Match LaurentPolynomial JonesRec.Engine.Plat

/-- `oneR` is a left unit for stacking. -/
theorem compR_one_left {R : Type*} [CommRing R] (d : R) {n m : ℕ} (X : NCDiag n m →₀ R) :
    compR d (oneR m) X = X := by
  induction X using Finsupp.induction_linear with
  | zero => simp
  | add X X' hX hX' => simp only [map_add, hX, hX']
  | single x a =>
    rw [oneR, compR_single]
    have e : dcomp admissible_nc (did admissible_nc m) x = x := Subtype.ext (idP_comp m x.1)
    rw [e]; simp [did, nloops_idP_left]

/-! ### The cabled cup–cap -/

/-- Stacking on `m` nested cups costs `(2m, 2^m)`: each cup closes at most one loop. -/
theorem bd_compR_cupsGR (C q : ℕ) : ∀ m {M : ℕ} {Y : NCDiag (C + 2 * m) M →₀ ℤ[T;T⁻¹]} {r B : ℕ}, Bd Y r B →
    Bd (compR δZ Y (cupsGR δZ C q m)) (r + 2 * m) (2 ^ m * B)
  | 0, M, Y, r, B, h => by simpa [cupsGR, compR_one_right] using h
  | m + 1, M, Y, r, B, h => by
    rw [cupsGR, ← compR_assoc]
    have h1 := bd_compR (d := δZ) δZ_supportedIn l1_δZ 1 (fun x _ y hy => cupR_loops _ _ x y hy) h
      (bd_cupR (C + 2 * m) (q + m))
    refine (bd_compR_cupsGR C q m h1).mono (by omega) (le_of_eq ?_)
    rw [pow_succ]; ring

/-- Stacking on `m` nested caps is free: a cap underneath closes no loop. -/
theorem bd_compR_capsGR (C q : ℕ) : ∀ m {M : ℕ} {Y : NCDiag C M →₀ ℤ[T;T⁻¹]} {r B : ℕ}, Bd Y r B →
    Bd (compR δZ Y (capsGR δZ C q m)) r B
  | 0, M, Y, r, B, h => by simpa [capsGR, compR_one_right] using h
  | m + 1, M, Y, r, B, h => by
    rw [capsGR, ← compR_assoc]
    have h1 := bd_compR_capsGR C q m h
    refine (bd_compR (d := δZ) δZ_supportedIn l1_δZ 0 (fun x _ y hy => ?_) h1
      (bd_capR (C + 2 * m) (q + m))).mono (by omega) (by simp)
    obtain ⟨hi, hy'⟩ := capR_mem hy
    rw [hy', nloops_capB _ _ hi]

/-- **The cabled cup–cap costs `(2n, 2^n)`.** -/
theorem bd_compR_EcabR (C q n : ℕ) {M : ℕ} {Y : NCDiag (C + 2 * n) M →₀ ℤ[T;T⁻¹]} {r B : ℕ} (h : Bd Y r B) :
    Bd (compR δZ Y (EcabR δZ C q n)) (r + 2 * n) (2 ^ n * B) := by
  rw [EcabR, ← compR_assoc]
  exact bd_compR_capsGR C q n (bd_compR_cupsGR C q n h)

/-- The casts cost nothing. -/
theorem bd_compR_conjHR {a b : ℕ} (h : a = b) {X : NCDiag a a →₀ ℤ[T;T⁻¹]} {c M : ℕ}
    (hX : ∀ {Y : NCDiag a a →₀ ℤ[T;T⁻¹]} {r B : ℕ}, Bd Y r B → Bd (compR δZ Y X) (r + c) (M * B))
    {Y : NCDiag b b →₀ ℤ[T;T⁻¹]} {r B : ℕ} (hY : Bd Y r B) :
    Bd (compR δZ Y (conjHR δZ h X)) (r + c) (M * B) := by
  subst h
  have e : conjHR δZ (rfl : a = a) X = X := by
    show compR δZ (oneR a) (compR δZ X (oneR a)) = X
    rw [compR_one_right, compR_one_left]
  rw [e]; exact hX hY

/-! ### Letters and words -/

/-- The band cost of one letter: `3n²` for a crossing, `2n` for a cup–cap. -/
def letterRad (n : ℕ) : Letter → ℕ
  | .X _ => 3 * n ^ 2
  | .E _ => 2 * n

/-- The mass factor of one letter: `3^{n²}` for a crossing, `2^n` for a cup–cap. -/
def letterMass (n : ℕ) : Letter → ℕ
  | .X _ => 3 ^ (n ^ 2)
  | .E _ => 2 ^ n

/-- The band cost of a word. -/
def radW (n : ℕ) (w : List Letter) : ℕ := (w.map (letterRad n)).sum

/-- The mass factor of a word. -/
def massW (n : ℕ) (w : List Letter) : ℕ := (w.map (letterMass n)).prod

/-- Stacking one letter costs the letter's cost. -/
theorem bd_compR_letterRM (n k : ℕ) (a : Letter) {Y : NCDiag (NS n k) (NS n k) →₀ ℤ[T;T⁻¹]} {r B : ℕ}
    (h : Bd Y r B) : Bd (compR δZ Y (letterRM δZ unitT n k a)) (r + letterRad n a) (letterMass n a * B) := by
  cases a with
  | X l =>
    rw [letterRM, crossRM]
    have h1 := unit_bd (if 0 < l then unitT else unitT⁻¹) (by split_ifs <;> simp)
    have h2 := unit_bd (if 0 < l then unitT⁻¹ else unitT) (by split_ifs <;> simp)
    exact (bd_compR_XabR _ _ h1.1 h1.2 h2.1 h2.2 _ n n h).mono (le_of_eq (by simp only [letterRad]; ring))
      (le_of_eq (by simp only [letterMass]; ring))
  | E j =>
    rw [letterRM]
    cases k with
    | zero =>
      rw [EcabMR, compR_one_right]
      exact h.mono (by omega) (by simp only [letterMass]; nlinarith [Nat.one_le_two_pow (n := n)])
    | succ k =>
      rw [EcabMR]
      exact bd_compR_conjHR (NS_succ_eq n k) (fun hY => bd_compR_EcabR _ _ n hY) h

/-- **The cabled plat word:** a word costs the sum and the product of its letters' costs, for every word. -/
theorem bd_cableWR (n k : ℕ) : ∀ w : List Letter, Bd (cableWR δZ unitT n k w) (radW n w) (massW n w)
  | [] => by simpa [cableWR, radW, massW] using bd_oneR (NS n k)
  | a :: w => by
    rw [cableWR]
    refine (bd_compR_letterRM n k a (bd_cableWR n k w)).mono (le_of_eq ?_) (le_of_eq ?_)
    · simp only [radW, List.map_cons, List.sum_cons]; ring
    · simp only [massW, List.map_cons, List.prod_cons]

theorem radW_append (n : ℕ) (u v : List Letter) : radW n (u ++ v) = radW n u + radW n v := by
  simp only [radW, List.map_append, List.sum_append]

theorem massW_append (n : ℕ) (u v : List Letter) : massW n (u ++ v) = massW n u * massW n v := by
  simp only [massW, List.map_append, List.prod_append]

theorem radW_map_X (n : ℕ) (w : List ℤ) : radW n (w.map Letter.X) = 3 * (w.length * n ^ 2) := by
  induction w with
  | nil => simp [radW]
  | cons l w ih =>
    simp only [radW, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    rw [ih]; simp only [letterRad]; ring

theorem radW_map_E (n : ℕ) (e : List ℕ) : radW n (e.map Letter.E) = 2 * n * e.length := by
  induction e with
  | nil => simp [radW]
  | cons j e ih =>
    simp only [radW, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    rw [ih]; simp only [letterRad]; ring

theorem massW_map_X (n : ℕ) (w : List ℤ) : massW n (w.map Letter.X) = 3 ^ (w.length * n ^ 2) := by
  induction w with
  | nil => simp [massW]
  | cons l w ih =>
    simp only [massW, List.map_cons, List.prod_cons, List.length_cons] at ih ⊢
    rw [ih]; simp only [letterMass]; rw [← pow_add]; ring_nf

theorem massW_map_E (n : ℕ) (e : List ℕ) : massW n (e.map Letter.E) = 2 ^ (n * e.length) := by
  induction e with
  | nil => simp [massW]
  | cons j e ih =>
    simp only [massW, List.map_cons, List.prod_cons, List.length_cons] at ih ⊢
    rw [ih]; simp only [letterMass]; rw [← pow_add]; ring_nf

/-- The band cost of the plat word: `3|w|n²` for the braid, `2n` per cup–cap letter. -/
theorem radW_platWord (n : ℕ) (P : Engine.Plat) :
    radW n (platWord P) = 3 * (P.word.length * n ^ 2) + 2 * n * (Eword P).length := by
  rw [platWord, radW_append, radW_map_X, radW_map_E]

/-- The mass factor of the plat word: `3^{|w|n²}` for the braid, `2^n` per cup–cap letter. -/
theorem massW_platWord (n : ℕ) (P : Engine.Plat) :
    massW n (platWord P) = 3 ^ (P.word.length * n ^ 2) * 2 ^ (n * (Eword P).length) := by
  rw [platWord, massW_append, massW_map_X, massW_map_E]

/-! ### The two explicit numbers -/

/-- The explicit (crude) band radius of a plat: every exponent of `jonesPolyP P n` lies in `[-R, R]`. -/
def jonesRadiusP (P : Engine.Plat) (n : ℕ) : ℕ :=
  (n ^ 2 + 2 * n) * (platWrithe P).natAbs + 3 * (P.word.length * n ^ 2) + 2 * n * (Eword P).length + 4 * P.k * n

/-- The explicit (crude) bound on the ℓ¹ mass, hence on every coefficient, of `jonesPolyP P n`. -/
def jonesCoeffBoundCrudeP (P : Engine.Plat) (n : ℕ) : ℕ :=
  3 ^ (P.word.length * n ^ 2) * 2 ^ (n * (Eword P).length) * 4 ^ (P.k * n)

theorem bd_cut_cableWP (P : Engine.Plat) (n : ℕ) :
    Bd (cutRM δZ n P.k (cableWR δZ unitT n P.k (platWord P)))
      (3 * (P.word.length * n ^ 2) + 2 * n * (Eword P).length + 4 * P.k * n) (jonesCoeffBoundCrudeP P n) := by
  have h := bd_cutRM n P.k (bd_cableWR n P.k (platWord P))
  rw [radW_platWord, massW_platWord] at h
  exact h.mono le_rfl (le_of_eq (by rw [jonesCoeffBoundCrudeP]; ring))

/-- **The plat frame is a signed monomial:** `frameZP n P = ±A^{-(n²+2n)·wr}`. -/
theorem frameZP_eq (n : ℕ) (P : Engine.Plat) : ∃ ε : ℤ, |ε| = 1 ∧
    (↑(frameZP n P) : LaurentPolynomial ℤ) = C ε * T (-(platWrithe P) * ((n ^ 2 + 2 * n : ℕ) : ℤ)) := by
  have hsplit : frameZP n P = ((-1) ^ n) ^ (-platWrithe P) *
      unitT ^ (-(platWrithe P) * ((n ^ 2 + 2 * n : ℕ) : ℤ)) := by
    rw [frameZP, mul_zpow, ← zpow_natCast unitT, ← zpow_mul, mul_comm (((n ^ 2 + 2 * n : ℕ) : ℤ))]
  rw [hsplit, Units.val_mul, val_unitT_zpow, ← zpow_natCast (-1 : (LaurentPolynomial ℤ)ˣ), ← zpow_mul]
  rcases Int.even_or_odd ((n : ℤ) * -platWrithe P) with h | h
  · exact ⟨1, by simp, by rw [h.neg_one_zpow, Units.val_one, map_one]⟩
  · exact ⟨-1, by simp, by rw [h.neg_one_zpow, Units.val_neg, Units.val_one, map_neg, map_one]⟩

/-! ### Band and size of `jonesPolyP` -/

/-- **Band, plats.** `jonesPolyP P n` is supported in `[-jonesRadiusP P n, jonesRadiusP P n]`, for every plat. -/
theorem jonesPolyP_supportedIn (P : Engine.Plat) (n : ℕ) :
    SupportedIn (jonesPolyP P n) (-(jonesRadiusP P n : ℤ)) (jonesRadiusP P n) := by
  obtain ⟨ε, -, hε⟩ := frameZP_eq n P
  rw [jonesPolyP, hε]
  set e0 : ℤ := -(platWrithe P) * ((n ^ 2 + 2 * n : ℕ) : ℤ) with he0
  have h : SupportedIn (C ε * T e0 : ℤ[T;T⁻¹]) e0 e0 := fun e he => by
    rw [Finset.mem_singleton.mp (support_C_mul_T ε e0 he)]; exact Finset.left_mem_Icc.mpr le_rfl
  have hc := (bd_cut_cableWP P n).1 (did admissible_nc n)
  have hb : |e0| = (((n ^ 2 + 2 * n) * (platWrithe P).natAbs : ℕ) : ℤ) := by
    rw [he0, abs_mul, abs_neg, Nat.abs_cast, Int.abs_eq_natAbs]; push_cast; ring
  have hR : (jonesRadiusP P n : ℤ) = (((n ^ 2 + 2 * n) * (platWrithe P).natAbs : ℕ) : ℤ) +
      ((3 * (P.word.length * n ^ 2) + 2 * n * (Eword P).length + 4 * P.k * n : ℕ) : ℤ) := by
    rw [jonesRadiusP]; push_cast; ring
  rw [hR]
  generalize (((n ^ 2 + 2 * n) * (platWrithe P).natAbs : ℕ) : ℤ) = a at hb ⊢
  generalize ((3 * (P.word.length * n ^ 2) + 2 * n * (Eword P).length + 4 * P.k * n : ℕ) : ℤ) = b at hc ⊢
  obtain ⟨h1, h2⟩ := abs_le.mp hb.le
  exact (h.mul' hc).mono' (by linarith) (by linarith)

/-- **Mass, plats.** The ℓ¹ mass of `jonesPolyP P n` is at most `jonesCoeffBoundCrudeP P n`, for every plat. -/
theorem l1_jonesPolyP_le (P : Engine.Plat) (n : ℕ) : l1 (jonesPolyP P n) ≤ jonesCoeffBoundCrudeP P n := by
  obtain ⟨ε, hε1, hε⟩ := frameZP_eq n P
  rw [jonesPolyP, hε]
  refine (l1_mul_le _ _).trans ?_
  rw [l1_C_mul_T hε1, one_mul]
  exact (l1_le_nrm _ _).trans (bd_cut_cableWP P n).2

/-- **Size, plats.** Every coefficient of `jonesPolyP P n` has absolute value at most `jonesCoeffBoundCrudeP P n`,
for every plat. -/
theorem abs_coeff_jonesPolyP_le (P : Engine.Plat) (n : ℕ) (e : ℤ) :
    |(jonesPolyP P n).coeff e| ≤ jonesCoeffBoundCrudeP P n :=
  (abs_coeff_le_l1 _ e).trans (by exact_mod_cast l1_jonesPolyP_le P n)

/-- The band in the `InBand` form of `LaurentInterp`: `2R + 1` exponents starting at `-R`. -/
theorem jonesPolyP_inBand (P : Engine.Plat) (n : ℕ) :
    InBand (jonesPolyP P n) (-(jonesRadiusP P n : ℤ)) (2 * jonesRadiusP P n + 1) := by
  have h := (jonesPolyP_supportedIn P n).inBand
  rwa [show ((jonesRadiusP P n : ℤ) + 1 - -(jonesRadiusP P n : ℤ)).toNat = 2 * jonesRadiusP P n + 1 by
    omega] at h

end JonesRec.Recon

#print axioms JonesRec.Recon.bd_compR_EcabR
#print axioms JonesRec.Recon.bd_cableWR
#print axioms JonesRec.Recon.jonesPolyP_supportedIn
#print axioms JonesRec.Recon.l1_jonesPolyP_le
#print axioms JonesRec.Recon.abs_coeff_jonesPolyP_le
#print axioms JonesRec.Recon.jonesPolyP_inBand
