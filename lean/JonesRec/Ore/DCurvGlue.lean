import JonesRec.Ore.DCurv
import JonesRec.Ore.DCurvSpec
import JonesRec.Ore.GaussP

/-!
# The d-curvature exclusion of right factors

For `R ∈ Dg g = ℚ(x)[E; x ↦ g x]` with integer polynomial coefficients `r₀, …, r_n`, a prime `p ∤ g` with
`r̄_n ≠ 0` mod `p`, and `d` with `ḡ^d = 1` in `𝔽_p`: a right factor of `R` of exact order `k` over `ℚ(x)` makes the
characteristic polynomial of the `n × n` matrix `Φ₀(x₀) = C₀(x₀) C₀(ḡ x₀) ⋯ C₀(ḡ^{d-1} x₀)` over `𝔽_p` have a monic
divisor of degree `k`, for every `x₀ ∈ 𝔽_p`.  Here `C₀ = r̄_n · C` is the scaled column companion matrix:
`C₀[j+1, j] = r̄_n`, `C₀[i, n-1] = -r̄ᵢ`.  So a certificate that `charpoly Φ₀(x₀)` has no divisor of degree `k`
proves that `R` has no right factor of order `k`.

The chain: the Gauss lemma mod `p` (`exists_rightFactor_modp`, `JonesRec/Ore/GaussP.lean`) gives a right factor of
order `k` of `R̄` over `𝔽_p(x)`; `σ(x) = ḡ x` has order dividing `d` (`QRat.smul_eq_self_of_pow_eq_one`), so the
d-curvature criterion (`exists_monic_factor_smul_dmat`, `JonesRec/Ore/DCurv.lean`) applies to `Δ E^d`,
`Δ = ∏_{i<d} σⁱ(lc R̄)` (`Delta`, σ-invariant: `Delta_invariant`); the matrix of `Δ E^d` is the polynomial matrix
`Φ₀` (`smul_dmat_eq_Phi0`); Gauss's lemma for monic divisors specialises it at `x₀`
(`exists_monic_factor_map`, `JonesRec/Ore/DCurvSpec.lean`); and the value is the product of the `C₀(ḡⁱ x₀)`
(`Phi0_map_eval`).

**Headlines** (namespace `JonesRec.Ore.DCurv`).
* Over any field `k` and `a ∈ k` (the reduced ring is `QWeyl k a`): `C0poly rb n` (the matrix `C₀` over `k[x]`),
  `Phi0 rb n a m` (`Φ₀`, by the recursion of `dmat`), `smul_dmat_eq_Phi0` (`Δ • Φ_d = Φ₀`), `Phi0_map_eval`, and
  `exists_monic_factor_eval`: a right factor of exact order `s` of `P ∈ QWeyl k a` (coefficients `ιQ a (rbᵢ)`,
  `a^d = 1`) gives a monic factor of degree `s` of `charpoly (∏_{i<d} C₀(aⁱ x₀))`.
* The integer layer: `polyOfList` (a coefficient list as an element of `ℤ[x]`), `hornerZ` (computable Horner
  evaluation into any ring, `eval_polyOfList`), and `C0L p r n y`, the matrix `C₀(y)` over `ZMod p` computed from the
  coefficient lists (`C0poly_map_eval`), which the kernel evaluates with `decide +kernel`.
* `no_rightFactor_of_dcurv`: **the d-curvature exclusion.**  Inputs: `g`, `p ∤ g`, `d` with `ḡ^d = 1`, the coefficient
  lists `r i` of `R` (`R.coeff i = ιZx g (polyOfList (r i))` for `i ≤ n`, `R` of exact order `n`), some coefficient
  of `r n` nonzero mod `p`, a point `x₀`, a matrix `M` equal to `∏_{i<d} C0L p r n (ḡⁱ x₀)` (a decidable check), and
  a certificate that no divisor of `charpoly M` has degree `k`.  Output: `R ≠ Q * A` for every `A` of exact order
  `k`.
-/

namespace JonesRec.Ore.DCurv

open Polynomial Multiplicative JonesRec.Ore

/-! ## The polynomial matrix `Φ₀` -/

section Generic

variable {k : Type*} [Field k]

/-- The scaled companion matrix `C₀ = lc · C` over `k[x]`: `C₀[j+1, j] = r_n`, `C₀[i, n-1] = -rᵢ`. -/
noncomputable def C0poly (rb : ℕ → k[X]) (n : ℕ) : Matrix (Fin n) (Fin n) k[X] :=
  Matrix.of fun i j => if (j : ℕ) + 1 < n then (if (i : ℕ) = j + 1 then rb n else 0) else -rb i

/-- `p(x) ↦ p(a x)` on `k[x]`. -/
noncomputable abbrev shiftPoly (a : k) : k[X] →+* k[X] := Polynomial.compRingHom (Polynomial.C a * Polynomial.X)

/-- `Φ₀ = C₀(x) C₀(a x) ⋯ C₀(a^{m-1} x)`, by the recursion of `dmat`. -/
noncomputable def Phi0 (rb : ℕ → k[X]) (n : ℕ) (a : k) : ℕ → Matrix (Fin n) (Fin n) k[X]
  | 0 => 1
  | m + 1 => C0poly rb n * (Phi0 rb n a m).map (shiftPoly a)

variable {a : k}

/-- `Δ_m = ∏_{i<m} σⁱ(lc P)`. -/
noncomputable def Delta (P : QWeyl k a) (n m : ℕ) : QRat k a :=
  ∏ i ∈ Finset.range m, (ofAdd i • P.coeff n : QRat k a)

lemma Delta_succ (P : QWeyl k a) (n m : ℕ) : Delta P n (m + 1) = P.coeff n * σF (Delta P n m) := by
  rw [Delta, Delta, Finset.prod_range_succ', map_prod, mul_comm, ofAdd_zero, one_smul]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [σF_smul]

/-- `Δ_d` is fixed by `σ` when `σ^d = id`. -/
lemma Delta_invariant {P : QWeyl k a} {n d : ℕ} (hd : ∀ c : QRat k a, (ofAdd d • c : QRat k a) = c)
    (hn : P.coeff n ≠ 0) : (ofAdd 1 • Delta P n d : QRat k a) = Delta P n d := by
  set f : ℕ → QRat k a := fun i => ofAdd i • P.coeff n
  have h1 := Finset.prod_range_succ f d
  have h2 := Finset.prod_range_succ' f d
  have hf0 : f 0 = P.coeff n := by simp only [f, ofAdd_zero, one_smul]
  have hfd : f d = P.coeff n := hd _
  rw [h1, hfd, hf0] at h2
  have h3 := (mul_left_inj' hn).1 h2
  show σF (Delta P n d) = Delta P n d
  rw [Delta, map_prod]
  refine Eq.trans (Finset.prod_congr rfl fun i _ => ?_) h3.symm
  rw [σF_smul]

/-- `lc · C = C₀`, mapped into `QRat k a`. -/
lemma smul_comp_eq_C0poly (rb : ℕ → k[X]) {n : ℕ} (P : QWeyl k a)
    (hPc : ∀ i ≤ n, P.coeff i = ιQ a (rb i)) (hn : P.coeff n ≠ 0) :
    P.coeff n • comp P n = (C0poly rb n).map (ιQ a) := by
  ext i j
  have hi := i.isLt
  simp only [Matrix.smul_apply, comp, C0poly, Matrix.of_apply, Matrix.map_apply, smul_eq_mul]
  split_ifs with h1 h2
  · rw [mul_one, hPc n le_rfl]
  · rw [mul_zero, map_zero]
  · rw [map_neg, ← hPc i (by omega), mul_neg, mul_div_cancel₀ _ hn]

/-- **The matrix of `Δ E^m` is the polynomial matrix `Φ₀`**: `Δ_m • Φ_m = Φ₀.map ι`. -/
theorem smul_dmat_eq_Phi0 (ha : a ≠ 0) (rb : ℕ → k[X]) {n : ℕ} (P : QWeyl k a)
    (hPc : ∀ i ≤ n, P.coeff i = ιQ a (rb i)) (hn : P.coeff n ≠ 0) (m : ℕ) :
    Delta P n m • dmat P n m = (Phi0 rb n a m).map (ιQ a) := by
  induction m with
  | zero =>
    rw [Delta, Finset.prod_range_zero, one_smul, dmat, Phi0, Matrix.map_one _ (map_zero _) (map_one _)]
  | succ m ih =>
    have hmap : (Delta P n m • dmat P n m).map σF = σF (Delta P n m) • (dmat P n m).map σF := by
      ext i j
      simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul]
    have hσι : ⇑(σF : QRat k a →+* QRat k a) ∘ ⇑(ιQ a) = ⇑(ιQ a) ∘ ⇑(shiftPoly a) := by
      funext q
      simp only [Function.comp_apply, MulSemiringAction.toRingHom_apply, coe_compRingHom_apply]
      rw [smul_ιQ ha, pow_one]
    calc Delta P n (m + 1) • dmat P n (m + 1)
        = (P.coeff n • comp P n) * (Delta P n m • dmat P n m).map σF := by
          rw [Delta_succ, dmat, hmap, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      _ = (C0poly rb n).map (ιQ a) * ((Phi0 rb n a m).map (ιQ a)).map σF := by
          rw [smul_comp_eq_C0poly rb P hPc hn, ih]
      _ = (Phi0 rb n a (m + 1)).map (ιQ a) := by
          rw [Phi0, Matrix.map_mul, Matrix.map_map, Matrix.map_map, hσι]

/-- **The value of `Φ₀` at `x₀`** is `C₀(x₀) C₀(a x₀) ⋯ C₀(a^{m-1} x₀)`. -/
theorem Phi0_map_eval (rb : ℕ → k[X]) (n : ℕ) (a : k) (m : ℕ) (x₀ : k) :
    (Phi0 rb n a m).map (evalRingHom x₀) =
      (List.ofFn fun i : Fin m => (C0poly rb n).map (evalRingHom (a ^ (i : ℕ) * x₀))).prod := by
  induction m generalizing x₀ with
  | zero =>
    rw [Phi0, Matrix.map_one _ (map_zero _) (map_one _), List.ofFn_zero, List.prod_nil]
  | succ m ih =>
    have hev : ⇑(evalRingHom x₀) ∘ ⇑(shiftPoly a) = ⇑(evalRingHom (a * x₀)) := by
      funext q
      simp only [Function.comp_apply, coe_compRingHom_apply, coe_evalRingHom, eval_comp, eval_mul, eval_C,
        eval_X]
    have hfun : (fun i : Fin m => (C0poly rb n).map (evalRingHom (a ^ (i : ℕ) * (a * x₀)))) =
        fun i : Fin m => (C0poly rb n).map (evalRingHom (a ^ ((i.succ : Fin (m + 1)) : ℕ) * x₀)) :=
      funext fun i => by rw [Fin.val_succ, pow_succ, mul_assoc]
    rw [Phi0, Matrix.map_mul, Matrix.map_map, hev, ih (a * x₀), hfun, List.ofFn_succ, List.prod_cons,
      Fin.val_zero, pow_zero, one_mul]

/-- **The d-curvature criterion at a point.**  Over `QWeyl k a` with `a^d = 1`: if `P` has exact order `n` and
coefficients `ιQ a (rbᵢ)`, a right factor of exact order `s` gives a monic factor of degree `s` of the
characteristic polynomial of `C₀(x₀) C₀(a x₀) ⋯ C₀(a^{d-1} x₀)`, for every `x₀ ∈ k`. -/
theorem exists_monic_factor_eval (ha : a ≠ 0) {d : ℕ} (hd : a ^ d = 1) (rb : ℕ → k[X]) {n s : ℕ}
    (P G Y : QWeyl k a) (hPc : ∀ i ≤ n, P.coeff i = ιQ a (rb i)) (hP : ExactOrd P n) (hG : ExactOrd G s)
    (hfac : P = Y * G) (x₀ : k) :
    ∃ f : k[X], f.Monic ∧ f.natDegree = s ∧
      f ∣ (List.ofFn fun i : Fin d => (C0poly rb n).map (evalRingHom (a ^ (i : ℕ) * x₀))).prod.charpoly := by
  have hσd : ∀ c : QRat k a, (ofAdd d • c : QRat k a) = c := QRat.smul_eq_self_of_pow_eq_one hd
  obtain ⟨h, hm, hdeg, hdvd⟩ :=
    exists_monic_factor_smul_dmat d hσd (Delta P n d) (Delta_invariant hσd hP.2) hP hG hfac
  rw [smul_dmat_eq_Phi0 ha rb P hPc hP.2 d] at hdvd
  set M := Phi0 rb n a d
  set e : RatFunc k →+* QRat k a := (QRat.ofRat a).toRingHom
  have hM : M.map (ιQ a) = (M.map (algebraMap k[X] (RatFunc k))).map e := by
    rw [Matrix.map_map]; rfl
  rw [hM, Matrix.charpoly_map] at hdvd
  have h' : h.map (QRat.ofRat a).symm.toRingHom ∣ (M.map (algebraMap k[X] (RatFunc k))).charpoly := by
    have := Polynomial.map_dvd (QRat.ofRat a).symm.toRingHom hdvd
    rwa [Polynomial.map_map, RingEquiv.symm_toRingHom_comp_toRingHom, Polynomial.map_id] at this
  obtain ⟨f, hfm, hfd, hfdvd⟩ := exists_monic_factor_map (K := RatFunc k) (evalRingHom x₀) M
    ⟨_, hm.map _, by rw [hm.natDegree_map, hdeg], h'⟩
  rw [Phi0_map_eval] at hfdvd
  exact ⟨f, hfm, hfd, hfdvd⟩

end Generic

/-! ## Integer coefficient lists and the headline -/

section Int

/-- The integer polynomial with coefficient list `l` (constant term first). -/
noncomputable def polyOfList : List ℤ → ℤ[X]
  | [] => 0
  | c :: l => Polynomial.C c + Polynomial.X * polyOfList l

/-- Horner evaluation of the coefficient list `l` (constant term first) at `y`; computable, for `decide +kernel`
over `ZMod p`. -/
def hornerZ {R : Type*} [Ring R] : List ℤ → R → R
  | [], _ => 0
  | c :: l, y => (c : R) + y * hornerZ l y

/-- **The Horner bridge**: `hornerZ l y` is the value at `y` of the image of `polyOfList l`. -/
theorem eval_polyOfList {R : Type*} [CommRing R] (l : List ℤ) (y : R) :
    ((polyOfList l).map (Int.castRingHom R)).eval y = hornerZ l y := by
  induction l with
  | nil => simp [polyOfList, hornerZ]
  | cons c l ih => simp [polyOfList, hornerZ, ih]

lemma coeff_polyOfList (l : List ℤ) (i : ℕ) : (polyOfList l).coeff i = l.getD i 0 := by
  induction l generalizing i with
  | nil => simp [polyOfList]
  | cons c l ih =>
    cases i with
    | zero => rw [polyOfList, coeff_add, coeff_C_zero, coeff_X_mul_zero, add_zero]; rfl
    | succ i => rw [polyOfList, coeff_add, coeff_C_succ, Polynomial.coeff_X_mul, ih, zero_add]; rfl

/-- A coefficient not divisible by `p` makes the reduction mod `p` nonzero. -/
theorem redZ_polyOfList_ne_zero {p : ℕ} {l : List ℤ} (hl : ∃ c ∈ l, (c : ZMod p) ≠ 0) :
    redZ p (polyOfList l) ≠ 0 := by
  obtain ⟨c, hc, hc0⟩ := hl
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hc
  intro h0
  have := congrArg (fun q => Polynomial.coeff q i) h0
  simp only [redZ_apply, coeff_map, coeff_polyOfList, coeff_zero, eq_intCast] at this
  rw [List.getD_eq_getElem _ _ hi] at this
  exact hc0 this

/-- The matrix `C₀(y)` over `ZMod p`, computed from the coefficient lists `r 0, …, r n` of `R`. -/
def C0L (p : ℕ) (r : ℕ → List ℤ) (n : ℕ) (y : ZMod p) : Matrix (Fin n) (Fin n) (ZMod p) :=
  Matrix.of fun i j => if (j : ℕ) + 1 < n then (if (i : ℕ) = j + 1 then hornerZ (r n) y else 0)
    else -hornerZ (r i) y

theorem C0poly_map_eval (p : ℕ) [Fact p.Prime] (r : ℕ → List ℤ) (n : ℕ) (y : ZMod p) :
    (C0poly (fun i => redZ p (polyOfList (r i))) n).map (evalRingHom y) = C0L p r n y := by
  ext i j
  simp only [C0poly, C0L, Matrix.map_apply, Matrix.of_apply]
  split_ifs <;> simp [redZ_apply, eval_polyOfList]

/-- **The d-curvature exclusion.**  Let `g ∈ ℤ`, `p` a prime with `p ∤ g` and `ḡ^d = 1` in `𝔽_p`, and `R ∈ Dg g` of
exact order `n` with coefficients `R.coeff i = r i ∈ ℤ[x]` (as coefficient lists, `i ≤ n`), some coefficient of
`r n` not divisible by `p`.  If `M = C₀(x₀) C₀(ḡ x₀) ⋯ C₀(ḡ^{d-1} x₀)` over `𝔽_p` (checked by `decide +kernel`) and no
divisor of `charpoly M` has degree `k`, then `R` has no right factor of exact order `k` over `ℚ(x)`. -/
theorem no_rightFactor_of_dcurv (g : ℤ) (p : ℕ) [Fact p.Prime] (hgp : (g : ZMod p) ≠ 0)
    (d : ℕ) (hd : (g : ZMod p) ^ d = 1) (n : ℕ) (r : ℕ → List ℤ) (R : Dg (g : ℚ))
    (hRc : ∀ i ≤ n, R.coeff i = ιZx g (polyOfList (r i))) (hR : ExactOrd R n)
    (hlc : ∃ c ∈ r n, (c : ZMod p) ≠ 0) (x₀ : ZMod p) (M : Matrix (Fin n) (Fin n) (ZMod p))
    (hM : M = (List.ofFn fun i : Fin d => C0L p r n ((g : ZMod p) ^ (i : ℕ) * x₀)).prod)
    (k : ℕ) (hcert : ∀ Dv : (ZMod p)[X], Dv ∣ M.charpoly → Dv.natDegree ≠ k) :
    ∀ Q A : Dg (g : ℚ), ExactOrd A k → R ≠ Q * A := by
  intro Q A hA hfac
  obtain ⟨Rb, Qb, Ab, hRbc, hRb, hAb, hfacb⟩ := exists_rightFactor_modp hgp R Q A n k
    (fun i => polyOfList (r i)) hRc hR (redZ_polyOfList_ne_zero hlc) hA hfac
  obtain ⟨f, -, hfd, hfdvd⟩ := exists_monic_factor_eval hgp hd (fun i => redZ p (polyOfList (r i))) Rb Ab Qb
    hRbc hRb hAb hfacb x₀
  have hfun : (fun i : Fin d => (C0poly (fun i => redZ p (polyOfList (r i))) n).map
      (evalRingHom ((g : ZMod p) ^ (i : ℕ) * x₀))) = fun i : Fin d => C0L p r n ((g : ZMod p) ^ (i : ℕ) * x₀) :=
    funext fun i => C0poly_map_eval p r n _
  rw [hfun, ← hM] at hfdvd
  exact hcert f hfdvd hfd

end Int

end JonesRec.Ore.DCurv
