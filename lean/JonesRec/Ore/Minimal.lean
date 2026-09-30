import JonesRec.Ore.Reduce
import JonesRec.Ore.Divisors
import JonesRec.Ore.ExtPow
import JonesRec.Ore.Ann

/-!
# (M7) The minimal annihilator of an integral `q`-holonomic sequence

`f : ℕ → ℤ[q^±]` is a sequence of integral Laurent polynomials, `germQ f` its germ at infinity over `ℚ(q)`, and
`Â ∈ Dq = ℚ(q)(x)[E; x ↦ q x]` an operator with coefficients in `ℤ[q][x]` (`IntCoeffs`) of exact order `r` that kills
`germQ f`.  This file proves that `Â` generates the whole annihilator ideal, `ann (germQ f) = Dq · Â`, from checkable
hypotheses: a finite set `S` of candidate orders obtained at `q = 1`, and, for each `s ∈ S`, a statement about the
specialisation `Â_g` at a rational `q = g` (which may depend on `s`) and the rational sequence `f_g`.

**Headline** (namespace `JonesRec.Ore`).
* (M7) `ann_eq_span_of_certificates`: suppose `Â • f = 0`, `f` is not eventually `0`, `ε(Â)` has degree `r` in `L`,
  and every divisor of `ε(Â)` of degree strictly between `0` and `r` has its degree in `S`.  If for every `s ∈ S`
  there is a generic `g s ∈ ℚ` with `lc(Â)(g s, x) ≠ 0` such that no right factor of `Â_{g s}` of exact order `s`
  kills `f_{g s}` (`Hs`, left as a hypothesis here), then `ann (germQ f) = span {Â}`.  The proof excludes, order by
  order, a right factor `G` of `Â` of exact order `s < r` that kills `f` (`ann_eq_span_of_no_rightFactor`,
  `JonesRec/Ore/Ann.lean`): for `s = 0` because the germ module is torsion-free and `f ≠ 0`; for `s ∉ S` by (M5),
  which makes `s` the degree of a divisor of `ε(Â)`; for `s ∈ S` by (M4) at `q = g s`, which carries `G` to a right
  factor of `Â_{g s}` of the same order that kills `f_{g s}`.  `ann_eq_span_of_certificates'` takes
  `g s ∉ {0, 1, -1}` as the genericity hypothesis.  `ann_eq_span_of_certificate` and `ann_eq_span_of_certificate'`
  (the form stated in the plan) are the special case of one `g` for every order.
* `ann_eq_span_of_factorisations` (one `g s` per order) and `ann_eq_span_of_factorisation` (one `g`): the same with
  `S` computed from a factorisation `ε(Â) = c · ∏ Pᵢ ^ mᵢ` into irreducibles over `ℚ(M)`, as the subset sums of the
  degrees strictly between `0` and `r` (`JonesRec/Ore/Divisors.lean`).

**Discharging `Hs`** (for any field `K` and `q` neither zero nor a root of unity; apply them with `K = ℚ`, `q = g`,
`P = Â_g`, `u = f_g`).
* `not_smul_of_rightFactors` (any `s`): a list of operators that contains every right factor of `P` of exact order
  `s` up to a nonzero scalar on the left, none of which kills `u`.  For `s = r - 1` this is the shape the adjoint
  certificate will produce; the completeness of such a list is not proved here.
* `not_smul_of_order1_candidates` (`s = 1`): every order-`1` right factor is `c (E - a)`
  (`eq_C_mul_E_sub_C`), so it suffices to list every `a` with `E - a` a right factor of `P` (what a qHyper
  certificate provides) and to show that `(E - a) • u ≠ 0` for each.  `E_sub_C_smul_coe` writes `(E - a) • u` as the
  sequence `u (N + 1) - a(qᴺ) u N`, to which `germ_ne_zero_of_window` (`JonesRec/Ore/Seq.lean`) applies.
* `no_rightFactor_of_extPow` (`1 ≤ s`): if `P.coeff 0 ≠ 0` and an operator `W` with (H∧) for `(P, s)` has no
  order-`1` right factor, then `P` has no right factor of exact order `s` at all (M6, `JonesRec/Ore/ExtPow.lean`);
  `not_smul_of_extPow` is the `Hs`-shaped consequence.
* `not_smul_of_leftFactor_extPow` (`2 ≤ s`, `JonesRec/Ore/ExtPow.lean`): the cofactor route.  If `P = X * R` with
  `X` of exact order `1`, `P.coeff 0 ≠ 0` and `R • u ≠ 0`, it suffices that an operator `W` with (H∧) for
  `(R, s - 1)` has no order-`1` right factor.  For `s - 1 = 1` take `W = R` (`extPowAnn_one`,
  `no_order1_rightFactor_of_mul`).  The dual form through the adjoint of `R` is not formalised.

The hypotheses `R • u ≠ 0` and `(E - a) • u ≠ 0` are statements about germs: a nonzero value in a finite window
proves them only past the last zero of the trailing coefficient of a recurrence that the sequence in question
satisfies (`germ_ne_zero_of_window`, `E_sub_C_smul_ne_zero_of_window`).
-/

namespace JonesRec.Ore

open Filter SkewPolynomial

/-! ## Discharge lemmas -/

section Discharge

variable {K : Type*} [Field K] (q : K) [QGeneric q]

/-- **A complete list of right factors.**  If every right factor of `P` of exact order `s` is `C c * R` with
`c ≠ 0` and `R` in the list `Rs`, and no `R ∈ Rs` kills `u`, then no right factor of `P` of exact order `s` kills
`u`. -/
theorem not_smul_of_rightFactors (P : QWeyl K q) (s : ℕ) (u : Gm K) (Rs : List (QWeyl K q))
    (hcomplete : ∀ Yb Gb : QWeyl K q, ExactOrd Gb s → P = Yb * Gb →
      ∃ R ∈ Rs, ∃ c : QRat K q, c ≠ 0 ∧ Gb = C c * R)
    (hwin : ∀ R ∈ Rs, R • u ≠ 0) :
    ∀ Yb Gb : QWeyl K q, ExactOrd Gb s → P = Yb * Gb → Gb • u ≠ 0 := by
  intro Yb Gb hG hfac hGu
  obtain ⟨R, hR, c, hc, rfl⟩ := hcomplete Yb Gb hG hfac
  rw [mul_smul] at hGu
  exact ((C_smul_eq_zero_iff q c _).1 hGu).elim hc (hwin R hR)

omit [QGeneric q] in
/-- **An order-`1` operator is a scalar times `E - a`**: `G = G₁ (E - a)` with `a = -G₀ / G₁`. -/
theorem eq_C_mul_E_sub_C {G : QWeyl K q} (hG : ExactOrd G 1) :
    G = C (G.coeff 1) * (monomial 1 1 - C (-G.coeff 0 / G.coeff 1)) := by
  ext n
  rw [GaussData.coeff_C_mul, SkewPolynomial.coeff_sub, coeff_monomial, coeff_C]
  rcases n with _ | _ | n
  · rw [if_neg one_ne_zero, if_pos rfl, zero_sub, neg_div, neg_neg, mul_div_cancel₀ _ hG.2]
  · rw [zero_add, if_neg one_ne_zero, sub_zero, if_pos rfl, mul_one]
  · rw [if_neg (by omega), if_neg (by omega), sub_zero, mul_zero]
    exact hG.1 _ (by omega)

/-- **`s = 1`: a complete list of candidate roots.**  If every `a` such that `E - a` right-divides `P` lies in
`cands`, and for each such `a` the operator `E - a` does not kill `u`, then no right factor of `P` of exact order `1`
kills `u`. -/
theorem not_smul_of_order1_candidates (P : QWeyl K q) (u : Gm K) (cands : List (QRat K q))
    (hcomplete : ∀ (a : QRat K q) (Q : QWeyl K q), P = Q * (monomial 1 1 - C a) → a ∈ cands)
    (hwin : ∀ a ∈ cands, ∀ Q : QWeyl K q, P = Q * (monomial 1 1 - C a) → (monomial 1 1 - C a) • u ≠ 0) :
    ∀ Yb Gb : QWeyl K q, ExactOrd Gb 1 → P = Yb * Gb → Gb • u ≠ 0 := by
  intro Yb Gb hG hfac hGu
  set a : QRat K q := -Gb.coeff 0 / Gb.coeff 1
  have hGb := eq_C_mul_E_sub_C q hG
  have hP : P = (Yb * C (Gb.coeff 1)) * (monomial 1 1 - C a) := by rw [mul_assoc, ← hGb, hfac]
  rw [hGb, mul_smul] at hGu
  exact ((C_smul_eq_zero_iff q _ _).1 hGu).elim hG.2 (hwin a (hcomplete a _ hP) _ hP)

/-- `(E - a) • u` is the sequence `u (N + 1) - a(qᴺ) u N`. -/
theorem E_sub_C_smul_coe (a : QRat K q) (u : ℕ → K) :
    (monomial 1 1 - C a : QWeyl K q) • (u : Gm K) =
      ((fun N => u (N + 1) - evq q N ((QRat.ofRat q).symm a) * u N : ℕ → K) : Gm K) := by
  rw [sub_smul, E_smul, C_smul, shiftG_coe]
  rfl

/-- **A window shows that `E - a` does not kill `u`**: if `v N = u (N + 1) - a(qᴺ) u N` satisfies a recurrence with
nonzero trailing coefficient from `N₀` on, and `v N ≠ 0` at some `N ≥ N₀`, then `(E - a) • u ≠ 0`. -/
theorem E_sub_C_smul_ne_zero_of_window (a : QRat K q) (u : ℕ → K) (r N₀ : ℕ) (b : ℕ → ℕ → K)
    (hrec : ∀ N, N₀ ≤ N → ∑ i ∈ Finset.range (r + 1),
      b i N * (u (N + i + 1) - evq q (N + i) ((QRat.ofRat q).symm a) * u (N + i)) = 0)
    (htc : ∀ N, N₀ ≤ N → b 0 N ≠ 0) (N : ℕ) (hN : N₀ ≤ N)
    (hv : u (N + 1) - evq q N ((QRat.ofRat q).symm a) * u N ≠ 0) :
    (monomial 1 1 - C a : QWeyl K q) • (u : Gm K) ≠ 0 := by
  rw [E_sub_C_smul_coe]
  exact germ_ne_zero_of_window _ r N₀ b hrec htc N hN hv

/-- **`1 ≤ s`: exterior powers.**  If `P.coeff 0 ≠ 0`, `W` satisfies (H∧) for `(P, s)`, and `W` has no right factor
`E - a`, then `P` has no right factor of exact order `s`. -/
theorem no_rightFactor_of_extPow (P W : QWeyl K q) (s : ℕ) (hs : 1 ≤ s) (htc : P.coeff 0 ≠ 0)
    (hW : ExtPowAnn q P W s) (hno : ∀ (a : QRat K q) (Q : QWeyl K q), W ≠ Q * (monomial 1 1 - C a)) :
    ∀ Yb Gb : QWeyl K q, ExactOrd Gb s → P ≠ Yb * Gb := by
  intro Yb Gb hG hfac
  have hGtc : Gb.coeff 0 ≠ 0 := fun h => htc (by rw [hfac, coeff_mul_zero, h, mul_zero])
  obtain ⟨Q, hQ⟩ := extPow_rightFactor_casCoeff q P Yb Gb W s hs hG hGtc hfac hW
  exact hno _ Q hQ

/-- `no_rightFactor_of_extPow` in the shape of the hypothesis `Hs`. -/
theorem not_smul_of_extPow (P W : QWeyl K q) (s : ℕ) (hs : 1 ≤ s) (htc : P.coeff 0 ≠ 0)
    (hW : ExtPowAnn q P W s) (hno : ∀ (a : QRat K q) (Q : QWeyl K q), W ≠ Q * (monomial 1 1 - C a))
    (u : Gm K) : ∀ Yb Gb : QWeyl K q, ExactOrd Gb s → P = Yb * Gb → Gb • u ≠ 0 :=
  fun Yb Gb hG hfac => absurd hfac (no_rightFactor_of_extPow q P W s hs htc hW hno Yb Gb hG)

end Discharge

/-! ## (M7) -/

section M7

open Polynomial

/-- (M7) **The minimal annihilator from a certificate, one `q = g s` per order.**  Let `Â` have integral
coefficients and exact order `r` and kill `germQ f`, with `f` not eventually zero.  Suppose `ε(Â)` has degree `r`
in `L`, and every divisor of `ε(Â)` of degree strictly between `0` and `r` has its degree in `S`.  If, for every
`s ∈ S`, the value `g s` is generic, the leading coefficient of `Â` does not vanish at `q = g s`, and no right factor
of `Â_{g s}` of exact order `s` kills `f_{g s}`, then `Â` generates the annihilator ideal of `f`.  Each order is
excluded at its own `q`: (M4) is applied one `s` at a time. -/
theorem ann_eq_span_of_certificates (f : ℕ → LaurentPolynomial ℤ) (A : {A : Dq // IntCoeffs A}) (r : ℕ)
    (hr : ExactOrd A.1 r) (hAf : A.1 • germQ f = 0)
    (hf0 : ∃ᶠ N in atTop, f N ≠ 0)
    (hlc1 : (eps A).natDegree = r)
    (S : Finset ℕ)
    (hS : ∀ Dv : (RatFunc ℚ)[X], Dv ∣ eps A → 0 < Dv.natDegree → Dv.natDegree < r → Dv.natDegree ∈ S)
    (g : ℕ → ℚ) (hg : ∀ s ∈ S, QGeneric (g s)) (hlc : ∀ s ∈ S, (specAt (g s) A).coeff r ≠ 0)
    (Hs : ∀ s (hs : s ∈ S), haveI := hg s hs
      ∀ Yb Gb : Dg (g s), ExactOrd Gb s → specAt (g s) A = Yb * Gb → Gb • (fAt (g s) f : Gm ℚ) ≠ 0) :
    ann (germQ f) = Submodule.span Dq {A.1} := by
  refine ann_eq_span_of_no_rightFactor A.1 r hr hAf fun s hsr Y G hG hfac => ?_
  rcases Nat.eq_zero_or_pos s with rfl | hs0
  · exact fun hGf => hG.ne_zero (eq_zero_of_ordLT_one RatFunc.X hG.1 (germQ_ne_zero hf0) hGf)
  · obtain ⟨Dv, hDv, hdeg⟩ := rightFactor_order_dvd_eps A r s hr hlc1 Y G hG hfac
    have hsS : s ∈ S := hdeg ▸ hS Dv hDv (hdeg ▸ hs0) (hdeg ▸ hsr)
    haveI := hg s hsS
    exact no_rightFactor_of_spec (g s) f A r s hr (hlc s hsS) (Hs s hsS) Y G hG hfac

/-- `ann_eq_span_of_certificates` with `g s ∉ {0, 1, -1}` as the genericity hypothesis; `Hs` is read with the
instance `QGeneric.of_rat`. -/
theorem ann_eq_span_of_certificates' (f : ℕ → LaurentPolynomial ℤ) (A : {A : Dq // IntCoeffs A}) (r : ℕ)
    (hr : ExactOrd A.1 r) (hAf : A.1 • germQ f = 0)
    (hf0 : ∃ᶠ N in atTop, f N ≠ 0)
    (hlc1 : (eps A).natDegree = r)
    (S : Finset ℕ)
    (hS : ∀ Dv : (RatFunc ℚ)[X], Dv ∣ eps A → 0 < Dv.natDegree → Dv.natDegree < r → Dv.natDegree ∈ S)
    (g : ℕ → ℚ) (hg : ∀ s ∈ S, g s ≠ 0 ∧ g s ≠ 1 ∧ g s ≠ -1) (hlc : ∀ s ∈ S, (specAt (g s) A).coeff r ≠ 0)
    (Hs : ∀ s (hs : s ∈ S), haveI := QGeneric.of_rat (hg s hs)
      ∀ Yb Gb : Dg (g s), ExactOrd Gb s → specAt (g s) A = Yb * Gb → Gb • (fAt (g s) f : Gm ℚ) ≠ 0) :
    ann (germQ f) = Submodule.span Dq {A.1} :=
  ann_eq_span_of_certificates f A r hr hAf hf0 hlc1 S hS g (fun s hs => QGeneric.of_rat (hg s hs)) hlc Hs

/-- (M7) with a single `q = g` for every order. -/
theorem ann_eq_span_of_certificate (f : ℕ → LaurentPolynomial ℤ) (A : {A : Dq // IntCoeffs A}) (r : ℕ)
    (hr : ExactOrd A.1 r) (hAf : A.1 • germQ f = 0)
    (hf0 : ∃ᶠ N in atTop, f N ≠ 0)
    (hlc1 : (eps A).natDegree = r)
    (S : Finset ℕ)
    (hS : ∀ Dv : (RatFunc ℚ)[X], Dv ∣ eps A → 0 < Dv.natDegree → Dv.natDegree < r → Dv.natDegree ∈ S)
    (g : ℚ) [QGeneric g] (hlc : (specAt g A).coeff r ≠ 0)
    (Hs : ∀ s ∈ S, ∀ Yb Gb : Dg g, ExactOrd Gb s → specAt g A = Yb * Gb → Gb • (fAt g f : Gm ℚ) ≠ 0) :
    ann (germQ f) = Submodule.span Dq {A.1} :=
  ann_eq_span_of_certificates f A r hr hAf hf0 hlc1 S hS (fun _ => g) (fun _ _ => inferInstance)
    (fun _ _ => hlc) Hs

/-- (M7) with a single `g ∉ {0, 1, -1}` as a hypothesis, the form stated in the plan; `Hs` is read with the
instance `QGeneric.of_rat hg`. -/
theorem ann_eq_span_of_certificate' (f : ℕ → LaurentPolynomial ℤ) (A : {A : Dq // IntCoeffs A}) (r : ℕ)
    (hr : ExactOrd A.1 r) (hAf : A.1 • germQ f = 0)
    (hf0 : ∃ᶠ N in atTop, f N ≠ 0)
    (hlc1 : (eps A).natDegree = r)
    (S : Finset ℕ)
    (hS : ∀ Dv : (RatFunc ℚ)[X], Dv ∣ eps A → 0 < Dv.natDegree → Dv.natDegree < r → Dv.natDegree ∈ S)
    (g : ℚ) (hg : g ≠ 0 ∧ g ≠ 1 ∧ g ≠ -1) (hlc : (specAt g A).coeff r ≠ 0)
    (Hs : haveI := QGeneric.of_rat hg
      ∀ s ∈ S, ∀ Yb Gb : Dg g, ExactOrd Gb s → specAt g A = Yb * Gb → Gb • (fAt g f : Gm ℚ) ≠ 0) :
    ann (germQ f) = Submodule.span Dq {A.1} :=
  haveI := QGeneric.of_rat hg
  ann_eq_span_of_certificate f A r hr hAf hf0 hlc1 S hS g hlc Hs

/-- (M7) with `S` computed from a factorisation `ε(Â) = c · ∏ Pᵢ ^ mᵢ` into irreducibles over `ℚ(M)`: the subset
sums of the degrees strictly between `0` and `r`; one `q = g s` per order. -/
theorem ann_eq_span_of_factorisations (f : ℕ → LaurentPolynomial ℤ) (A : {A : Dq // IntCoeffs A}) (r : ℕ)
    (hr : ExactOrd A.1 r) (hAf : A.1 • germQ f = 0)
    (hf0 : ∃ᶠ N in atTop, f N ≠ 0)
    (hlc1 : (eps A).natDegree = r)
    (c : RatFunc ℚ) (Ps : List ((RatFunc ℚ)[X] × ℕ))
    (hfac : eps A = Polynomial.C c * (Ps.map fun pm => pm.1 ^ pm.2).prod) (hirr : ∀ pm ∈ Ps, Irreducible pm.1)
    (g : ℕ → ℚ)
    (hg : ∀ s ∈ (subsetSums (Ps.map fun pm => (pm.1.natDegree, pm.2))).filter (fun n => 0 < n ∧ n < r),
      QGeneric (g s))
    (hlc : ∀ s ∈ (subsetSums (Ps.map fun pm => (pm.1.natDegree, pm.2))).filter (fun n => 0 < n ∧ n < r),
      (specAt (g s) A).coeff r ≠ 0)
    (Hs : ∀ s (hs : s ∈ (subsetSums (Ps.map fun pm => (pm.1.natDegree, pm.2))).filter (fun n => 0 < n ∧ n < r)),
      haveI := hg s hs
      ∀ Yb Gb : Dg (g s), ExactOrd Gb s → specAt (g s) A = Yb * Gb → Gb • (fAt (g s) f : Gm ℚ) ≠ 0) :
    ann (germQ f) = Submodule.span Dq {A.1} := by
  refine ann_eq_span_of_certificates f A r hr hAf hf0 hlc1 _ ?_ g hg hlc Hs
  by_cases he : eps A = 0
  · intro Dv _ _ hDr
    rw [he, natDegree_zero] at hlc1
    omega
  · exact natDegree_dvd_mem_filter (eps A) c Ps hfac hirr he r

/-- `ann_eq_span_of_factorisations` with a single `q = g` for every order. -/
theorem ann_eq_span_of_factorisation (f : ℕ → LaurentPolynomial ℤ) (A : {A : Dq // IntCoeffs A}) (r : ℕ)
    (hr : ExactOrd A.1 r) (hAf : A.1 • germQ f = 0)
    (hf0 : ∃ᶠ N in atTop, f N ≠ 0)
    (hlc1 : (eps A).natDegree = r)
    (c : RatFunc ℚ) (Ps : List ((RatFunc ℚ)[X] × ℕ))
    (hfac : eps A = Polynomial.C c * (Ps.map fun pm => pm.1 ^ pm.2).prod) (hirr : ∀ pm ∈ Ps, Irreducible pm.1)
    (g : ℚ) [QGeneric g] (hlc : (specAt g A).coeff r ≠ 0)
    (Hs : ∀ s ∈ (subsetSums (Ps.map fun pm => (pm.1.natDegree, pm.2))).filter (fun n => 0 < n ∧ n < r),
      ∀ Yb Gb : Dg g, ExactOrd Gb s → specAt g A = Yb * Gb → Gb • (fAt g f : Gm ℚ) ≠ 0) :
    ann (germQ f) = Submodule.span Dq {A.1} :=
  ann_eq_span_of_factorisations f A r hr hAf hf0 hlc1 c Ps hfac hirr (fun _ => g) (fun _ _ => inferInstance)
    (fun _ _ => hlc) Hs

end M7

end JonesRec.Ore
