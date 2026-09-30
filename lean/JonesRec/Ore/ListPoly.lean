import JonesRec.Ore.DCurvGlue
import JonesRec.Ore.Minimal

/-!
# Operators from coefficient lists, and kernel checks of polynomial identities

The data layer for a concrete `Â` (`JonesRec/Ore/Check/K811/`).  An operator with coefficients in `ℤ[q][x]` is
stored as *rows*: row `b` (the coefficient of `E^b`) is `(jlo, cells)`, and cell `j` is `(o, l)`, the polynomial
`q^o · ∑ₖ lₖ qᵏ`, which is the coefficient of `x^(jlo + j)`.  An operator at `q = g` with coefficients in `ℤ[x]` is
a list of coefficient lists (constant term first, as `polyOfList`, `JonesRec/Ore/DCurvGlue.lean`).

**Kernel arithmetic.**  The kernel evaluates `decide +kernel` goals by reduction; big `Nat` literals are handled by
GMP, but every reduction step on a list costs about `0.1`–`0.5` ms, and schoolbook multiplication of two lists of
length `280` with lazily evaluated elements took minutes and gigabytes.  So no product of lists is ever formed.  A
polynomial identity `a b = c d + e f` in `ℤ[x]` is checked at one point `x = 2^K` (**Kronecker substitution**):
`kronCheck` compares the two values (each a product of `hornerI` values, one GMP multiplication) and checks that `2B`
is below `2^K`, where `B = max(‖a‖₁‖b‖∞, ‖c‖₁‖d‖∞ + ‖e‖₁‖f‖∞)` bounds every coefficient of both sides
(`natAbs_coeff_mul_le`); `eq_of_kron` is the injectivity of `P ↦ P(2^K)` on such polynomials.  The cost is linear in
the lengths.

**Headlines** (namespace `JonesRec.Ore.ListPoly`).
* `hornerI`, `eval_polyOfList_int`; `l1`, `linf`, `natAbs_coeff_mul_le`; `sigL` (`s · p(2x)`, `polyOfList_sigL`).
* `eq_zero_of_eval_two_pow`, `eq_of_kron`, `kronCheck`, `kronCheck_spec`.
* `rowVals y row` (the row at `q = y` as a coefficient list, computable) and `rowZ row ∈ ℤ[q][x]`, with
  `rowZ_map_eval`.  `opQ rows 0 : Dq`, `coeff_opQ`, `intCoeffs_opQ`, `coeff_specAt_opQ` (its specialisation at an
  integer `q = y` has the coefficients `rowVals y`), `coeff_eps_opQ` (`ε` has the coefficients `rowVals 1`).
* `opL g ls 0 : Dg g` from coefficient lists, `coeff_opL`.
* `exists_monic_factor_map_of_monic`: Gauss's lemma for monic divisors of a monic polynomial over an integrally closed
  domain, specialised along a ring hom (the polynomial form of `exists_monic_factor_map`, `DCurvSpec.lean`).
* `sp_coeffAt_int`, `spec_pointwise`: a pointwise recurrence over `ℚ(q)` for an operator with integral coefficients
  specialises pointwise (for every `N`, not only eventually) to `q = g`; `smul_germQ_eq_zero_of_pointwise`.
-/

namespace JonesRec.Ore.ListPoly

open Polynomial JonesRec.Ore JonesRec.Ore.DCurv

/-! ## Integer lists: evaluation and norms -/

/-- Horner evaluation over `ℤ` with core `Int` operations only (for `decide +kernel`). -/
def hornerI : List ℤ → ℤ → ℤ
  | [], _ => 0
  | c :: l, y => c + y * hornerI l y

theorem eval_polyOfList_int (l : List ℤ) (y : ℤ) : (polyOfList l).eval y = hornerI l y := by
  induction l with
  | nil => simp [polyOfList, hornerI]
  | cons c l ih => simp [polyOfList, hornerI, ih]

/-- `∑ |cᵢ|`. -/
def l1 : List ℤ → ℕ
  | [] => 0
  | c :: l => c.natAbs + l1 l

/-- `max |cᵢ|`. -/
def linf : List ℤ → ℕ
  | [] => 0
  | c :: l => max c.natAbs (linf l)

lemma natAbs_getD_le_linf (l : List ℤ) (k : ℕ) : (l.getD k 0).natAbs ≤ linf l := by
  induction l generalizing k with
  | nil => simp [linf]
  | cons c l ih =>
    cases k with
    | zero => simp [linf]
    | succ k => simp only [List.getD_cons_succ, linf]; exact le_trans (ih k) (le_max_right _ _)

lemma natAbs_coeff_le_linf (l : List ℤ) (k : ℕ) : ((polyOfList l).coeff k).natAbs ≤ linf l := by
  rw [coeff_polyOfList]; exact natAbs_getD_le_linf l k

/-- **Coefficient bound of a product**: `|(a Q)ₖ| ≤ ‖a‖₁ · B` when every coefficient of `Q` is at most `B`. -/
theorem natAbs_coeff_mul_le (a : List ℤ) (Q : ℤ[X]) (B : ℕ) (hQ : ∀ k, (Q.coeff k).natAbs ≤ B) (k : ℕ) :
    ((polyOfList a * Q).coeff k).natAbs ≤ l1 a * B := by
  induction a generalizing k with
  | nil => simp [polyOfList, l1]
  | cons c a ih =>
    rw [polyOfList, add_mul, coeff_add, mul_assoc, coeff_C_mul, l1, add_mul]
    refine le_trans (Int.natAbs_add_le _ _) (add_le_add ?_ ?_)
    · rw [Int.natAbs_mul]; exact Nat.mul_le_mul_left _ (hQ k)
    · cases k with
      | zero => simp
      | succ k => rw [Polynomial.coeff_X_mul]; exact ih k

lemma polyOfList_ne_zero {l : List ℤ} {k : ℕ} (h : l.getD k 0 ≠ 0) : polyOfList l ≠ 0 := fun h0 =>
  h (by rw [← coeff_polyOfList, h0, coeff_zero])

/-- The coefficients of `s · p(2x)` for `p = polyOfList l`. -/
def sigL (s : ℤ) : List ℤ → List ℤ
  | [] => []
  | c :: l => s * c :: sigL (2 * s) l

theorem polyOfList_sigL (s : ℤ) (l : List ℤ) :
    polyOfList (sigL s l) = C s * (polyOfList l).comp (C 2 * X) := by
  induction l generalizing s with
  | nil => simp [sigL, polyOfList]
  | cons c l ih =>
    rw [sigL, polyOfList, ih, polyOfList, add_comp, mul_comp, C_comp, X_comp]
    simp only [map_mul]
    ring

lemma polyOfList_replicate_append (n : ℕ) (l : List ℤ) :
    polyOfList (List.replicate n 0 ++ l) = X ^ n * polyOfList l := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.replicate_succ, List.cons_append, polyOfList, ih, pow_succ]; simp; ring

/-! ## Kronecker substitution -/

/-- **`P ↦ P(2^K)` is injective on small coefficients**: a polynomial whose coefficients are all below `2^K` in
absolute value and that vanishes at `2^K` is zero. -/
theorem eq_zero_of_eval_two_pow (K : ℕ) (P : ℤ[X]) (hP : ∀ k, (P.coeff k).natAbs < 2 ^ K)
    (h0 : P.eval ((2 : ℤ) ^ K) = 0) : P = 0 := by
  induction hn : P.natDegree using Nat.strong_induction_on generalizing P with
  | _ n ih =>
    have hdecomp := X_mul_divX_add P
    have he : (2 : ℤ) ^ K * P.divX.eval ((2 : ℤ) ^ K) + P.coeff 0 = 0 := by
      have := congrArg (eval ((2 : ℤ) ^ K)) hdecomp
      rwa [eval_add, eval_mul, eval_X, eval_C, h0] at this
    have hc0 : P.coeff 0 = 0 := by
      have hdvd : (2 : ℤ) ^ K ∣ P.coeff 0 := ⟨-P.divX.eval ((2 : ℤ) ^ K), by linarith⟩
      refine Int.eq_zero_of_abs_lt_dvd hdvd ?_
      have := hP 0
      rw [Int.abs_eq_natAbs]
      exact_mod_cast this
    have hd0 : P.divX.eval ((2 : ℤ) ^ K) = 0 := by
      rw [hc0, add_zero] at he
      exact (mul_eq_zero.1 he).resolve_left (pow_ne_zero _ two_ne_zero)
    by_cases hP0 : P.natDegree = 0
    · rw [eq_C_of_natDegree_eq_zero hP0, hc0, C_0]
    · have hdiv : P.divX = 0 :=
        ih P.divX.natDegree (by rw [natDegree_divX_eq_natDegree_tsub_one]; omega) P.divX
          (fun k => by rw [coeff_divX]; exact hP (k + 1)) hd0 rfl
      rw [← hdecomp, hdiv, hc0]; simp

/-- **A polynomial identity from one value**: if every coefficient of `P` and `Q` is at most `B`, `2B < 2^K` and
`P(2^K) = Q(2^K)`, then `P = Q`. -/
theorem eq_of_kron (P Q : ℤ[X]) (K B : ℕ) (hP : ∀ k, (P.coeff k).natAbs ≤ B)
    (hQ : ∀ k, (Q.coeff k).natAbs ≤ B) (hB : 2 * B < 2 ^ K) (h : P.eval ((2 : ℤ) ^ K) = Q.eval ((2 : ℤ) ^ K)) :
    P = Q := by
  rw [← sub_eq_zero]
  refine eq_zero_of_eval_two_pow K _ (fun k => ?_) (by rw [eval_sub, h, sub_self])
  rw [coeff_sub]
  have h1 := Int.natAbs_sub_le (P.coeff k) (Q.coeff k)
  have := hP k; have := hQ k
  omega

/-- The kernel check of `a b = c d + e f` in `ℤ[x]` at `x = 2^K`. -/
def kronCheck (K : ℕ) (a b c d e f : List ℤ) : Bool :=
  Nat.blt (2 * max (l1 a * linf b) (l1 c * linf d + l1 e * linf f)) (Nat.pow 2 K) &&
    (hornerI a (Int.ofNat (Nat.pow 2 K)) * hornerI b (Int.ofNat (Nat.pow 2 K)) ==
      hornerI c (Int.ofNat (Nat.pow 2 K)) * hornerI d (Int.ofNat (Nat.pow 2 K)) +
        hornerI e (Int.ofNat (Nat.pow 2 K)) * hornerI f (Int.ofNat (Nat.pow 2 K)))

theorem kronCheck_spec {K : ℕ} {a b c d e f : List ℤ} (h : kronCheck K a b c d e f = true) :
    polyOfList a * polyOfList b = polyOfList c * polyOfList d + polyOfList e * polyOfList f := by
  simp only [kronCheck, Bool.and_eq_true, Nat.blt_eq, beq_iff_eq] at h
  obtain ⟨hB, he⟩ := h
  have hy : (Int.ofNat (Nat.pow 2 K)) = (2 : ℤ) ^ K := by simp
  set B := max (l1 a * linf b) (l1 c * linf d + l1 e * linf f)
  refine eq_of_kron _ _ K B (fun k => ?_) (fun k => ?_) (by simpa using hB) ?_
  · exact le_trans (natAbs_coeff_mul_le a _ _ (natAbs_coeff_le_linf b) k) (le_max_left _ _)
  · rw [coeff_add]
    refine le_trans (Int.natAbs_add_le _ _) (le_trans (add_le_add
      (natAbs_coeff_mul_le c _ _ (natAbs_coeff_le_linf d) k)
      (natAbs_coeff_mul_le e _ _ (natAbs_coeff_le_linf f) k)) (le_max_right _ _))
  · rw [hy] at he
    simp only [eval_mul, eval_add, eval_polyOfList_int]
    exact he

/-! ## Rows: operators with coefficients in `ℤ[q][x]` -/

/-- `yᵒ` as an integer, by `Nat.pow` (kernel-accelerated). -/
def powN (y o : ℕ) : ℤ := Int.ofNat (Nat.pow y o)

/-- The value at `q = y` of the cell `(o, l)`, i.e. of `q^o · ∑ lₖ qᵏ`. -/
def cellVal (y : ℕ) (c : ℕ × List ℤ) : ℤ := powN y c.1 * hornerI c.2 y

/-- The row `(jlo, cells)` at `q = y`, as a coefficient list in `x`. -/
def rowVals (y : ℕ) (row : ℕ × List (ℕ × List ℤ)) : List ℤ :=
  List.replicate row.1 0 ++ row.2.map (cellVal y)

/-- The cell `(o, l)` as `q^o · ∑ lₖ qᵏ ∈ ℤ[q]`. -/
noncomputable def cellPoly (c : ℕ × List ℤ) : ℤ[X] := X ^ c.1 * polyOfList c.2

/-- The cells `c₀, c₁, …` as `∑ⱼ cellPoly cⱼ · xʲ ∈ ℤ[q][x]` (outer variable `x`). -/
noncomputable def rowPoly : List (ℕ × List ℤ) → ℤ[X][X]
  | [] => 0
  | c :: cs => C (cellPoly c) + X * rowPoly cs

/-- The row `(jlo, cells)` as `x^jlo · rowPoly cells ∈ ℤ[q][x]`. -/
noncomputable def rowZ (row : ℕ × List (ℕ × List ℤ)) : ℤ[X][X] := X ^ row.1 * rowPoly row.2

lemma powN_eq (y o : ℕ) : powN y o = (y : ℤ) ^ o := by simp [powN]

lemma cellPoly_eval (y : ℕ) (c : ℕ × List ℤ) : (cellPoly c).eval (y : ℤ) = cellVal y c := by
  rw [cellPoly, eval_mul, eval_pow, eval_X, eval_polyOfList_int, cellVal, powN_eq]

lemma rowPoly_map_eval (y : ℕ) (cs : List (ℕ × List ℤ)) :
    (rowPoly cs).map (evalRingHom (y : ℤ)) = polyOfList (cs.map (cellVal y)) := by
  induction cs with
  | nil => simp [rowPoly, polyOfList]
  | cons c cs ih =>
    rw [rowPoly, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, ih,
      List.map_cons, polyOfList, coe_evalRingHom, cellPoly_eval]

/-- **A row at `q = y`** is the coefficient list `rowVals y row`. -/
theorem rowZ_map_eval (y : ℕ) (row : ℕ × List (ℕ × List ℤ)) :
    (rowZ row).map (evalRingHom (y : ℤ)) = polyOfList (rowVals y row) := by
  rw [rowZ, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, rowPoly_map_eval, rowVals,
    polyOfList_replicate_append]

@[simp] lemma rowZ_nil : rowZ (0, []) = 0 := by simp [rowZ, rowPoly]

lemma ιZ_zero : ιZ 0 = 0 := by simp [ιZ]

/-- The operator `∑_b E^(k+b) · rowZ (rows b)` in `Dq`. -/
noncomputable def opQ : List (ℕ × List (ℕ × List ℤ)) → ℕ → Dq
  | [], _ => 0
  | row :: rs, k => SkewPolynomial.monomial k (ιZ (rowZ row)) + opQ rs (k + 1)

theorem coeff_opQ (rs : List (ℕ × List (ℕ × List ℤ))) (k j : ℕ) :
    (opQ rs k).coeff j = if k ≤ j then ιZ (rowZ (rs.getD (j - k) (0, []))) else 0 := by
  induction rs generalizing k with
  | nil => simp [opQ, ιZ_zero]
  | cons row rs ih =>
    rw [opQ, SkewPolynomial.coeff_add, SkewPolynomial.coeff_monomial, ih]
    by_cases hkj : k = j
    · subst hkj; simp
    · rw [if_neg hkj, zero_add]
      by_cases h1 : k + 1 ≤ j
      · rw [if_pos h1, if_pos (by omega), show j - k = (j - (k + 1)) + 1 by omega, List.getD_cons_succ]
      · rw [if_neg h1, if_neg (by omega)]

lemma coeff_opQ_zero (rs : List (ℕ × List (ℕ × List ℤ))) (j : ℕ) :
    (opQ rs 0).coeff j = ιZ (rowZ (rs.getD j (0, []))) := by
  rw [coeff_opQ, if_pos (Nat.zero_le j), Nat.sub_zero]

theorem intCoeffs_opQ (rs : List (ℕ × List (ℕ × List ℤ))) : IntCoeffs (opQ rs 0) :=
  fun j => ⟨_, coeff_opQ_zero rs j⟩

/-- `evg g (zToQ a)` at an integer point `g = y`: evaluate over `ℤ`, then cast. -/
lemma evg_zToQ (y : ℤ) (g : ℚ) (hg : (y : ℚ) = g) (a : ℤ[X][X]) :
    evg g (zToQ a) = (a.map (evalRingHom y)).map (Int.castRingHom ℚ) := by
  rw [evg_apply, zToQ, coe_mapRingHom, Polynomial.map_map, Polynomial.map_map]
  congr 1
  refine Polynomial.ringHom_ext (fun z => ?_) ?_
  · simp
  · simp [hg]

/-- **The specialisation of `opQ rows` at an integer `q = y`** has the coefficient lists `rowVals y`. -/
theorem coeff_specAt_opQ (y : ℕ) (g : ℚ) (hg : ((y : ℤ) : ℚ) = g) (rs : List (ℕ × List (ℕ × List ℤ)))
    (h : IntCoeffs (opQ rs 0)) (j : ℕ) :
    (specAt g ⟨opQ rs 0, h⟩).coeff j = QRat.ofRat g (ιZ1 (polyOfList (rowVals y (rs.getD j (0, []))))) := by
  rw [coeff_specAt_of g ⟨opQ rs 0, h⟩ (coeff_opQ_zero rs j), evg_zToQ (y : ℤ) g hg, rowZ_map_eval, ιZ1_apply]

/-- **`ε(opQ rows)`** has the coefficients `rowVals 1`. -/
theorem coeff_eps_opQ (rs : List (ℕ × List (ℕ × List ℤ))) (h : IntCoeffs (opQ rs 0)) (j : ℕ) :
    (eps ⟨opQ rs 0, h⟩).coeff j = ιZ1 (polyOfList (rowVals 1 (rs.getD j (0, [])))) := by
  rw [eps, coeff_epsHom, coeff_specAt_opQ 1 1 (by simp) rs h j, RingEquiv.symm_apply_apply]

/-! ## Operators with coefficients in `ℤ[x]` at `q = g` -/

/-- The operator `∑ᵢ E^(k+i) · polyOfList (ls i)` in `Dg g`. -/
noncomputable def opL (g : ℤ) : List (List ℤ) → ℕ → Dg (g : ℚ)
  | [], _ => 0
  | l :: ls, k => SkewPolynomial.monomial k (ιZx g (polyOfList l)) + opL g ls (k + 1)

lemma ιZx_zero (g : ℤ) : ιZx g 0 = 0 := by simp [ιZx]

theorem coeff_opL (g : ℤ) (ls : List (List ℤ)) (k j : ℕ) :
    (opL g ls k).coeff j = if k ≤ j then ιZx g (polyOfList (ls.getD (j - k) [])) else 0 := by
  induction ls generalizing k with
  | nil => simp [opL, polyOfList, ιZx_zero]
  | cons l ls ih =>
    rw [opL, SkewPolynomial.coeff_add, SkewPolynomial.coeff_monomial, ih]
    by_cases hkj : k = j
    · subst hkj; simp
    · rw [if_neg hkj, zero_add]
      by_cases h1 : k + 1 ≤ j
      · rw [if_pos h1, if_pos (by omega), show j - k = (j - (k + 1)) + 1 by omega, List.getD_cons_succ]
      · rw [if_neg h1, if_neg (by omega)]

lemma coeff_opL_zero (g : ℤ) (ls : List (List ℤ)) (j : ℕ) :
    (opL g ls 0).coeff j = ιZx g (polyOfList (ls.getD j [])) := by
  rw [coeff_opL, if_pos (Nat.zero_le j), Nat.sub_zero]

/-! ## Gauss's lemma for a monic polynomial -/

/-- **Specialisation of a monic factor of a monic polynomial.**  `P ∈ R[X]` monic over an integrally closed domain
`R` with fraction field `K`: a monic factor of degree `s` of `P` over `K` gives one of `ev P` for any ring hom
`ev : R → k` to a field. -/
theorem exists_monic_factor_map_of_monic {R K k : Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [Field K]
    [Algebra R K] [IsFractionRing R K] [Field k] (ev : R →+* k) (P : R[X]) (hP : P.Monic) {s : ℕ}
    (h : ∃ f : K[X], f.Monic ∧ f.natDegree = s ∧ f ∣ P.map (algebraMap R K)) :
    ∃ f : k[X], f.Monic ∧ f.natDegree = s ∧ f ∣ P.map ev := by
  obtain ⟨f, hfm, hfd, hdvd⟩ := h
  obtain ⟨g, hg⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd K hP hdvd
  rw [hfm.leadingCoeff, C_1, mul_one] at hg
  have hinj : Function.Injective (algebraMap R K) := IsFractionRing.injective R K
  have hgm : g.Monic := monic_of_injective hinj (hg ▸ hfm)
  have hgd : g.natDegree = s := by rw [← hfd, ← hg, natDegree_map_eq_of_injective hinj]
  have hgdvd : g ∣ P := (map_dvd_map _ hinj hgm).1 (hg ▸ hdvd)
  exact ⟨g.map ev, hgm.map ev, by rw [hgm.natDegree_map, hgd], Polynomial.map_dvd ev hgdvd⟩

/-! ## Pointwise specialisation of a recurrence -/

/-- The value at `x = qᴺ` of an integral coefficient specialises at `q ↦ g` for **every** `N`. -/
theorem sp_coeffAt_int (g : ℚ) [QGeneric g] (A : {A : Dq // IntCoeffs A}) (i N : ℕ) :
    Recon.Specialise.Sp g (coeffAt RatFunc.X A.1 i N) (coeffAt g (specAt g A) i N) := by
  obtain ⟨a, ha⟩ := A.2 i
  have e1 : coeffAt RatFunc.X A.1 i N =
      algebraMap ℚ[X] (RatFunc ℚ) ((zToQ a).eval (X ^ N)) := by
    have hr' : ((1 : ℚ[X][X]).map (algebraMap ℚ[X] (RatFunc ℚ))).eval (RatFunc.X ^ N) ≠ 0 := by simp
    rw [coeffAt, ha, ιZ_eq, RingEquiv.symm_apply_apply]
    simp only [evq]
    rw [ιq_apply, ιq_apply, eval_div_of_ne hr', eval_map_pow, eval_map_pow]
    simp
  have e2 : coeffAt g (specAt g A) i N = (evg g (zToQ a)).eval (g ^ N) := by
    rw [coeffAt, coeff_specAt_of g A ha, RingEquiv.symm_apply_apply, evq, RatFunc.eval_algebraMap]
    rfl
  rw [e1, e2, ← eval_eval_pow]
  exact Recon.Specialise.sp_poly _

/-- **A pointwise recurrence specialises pointwise.**  If `∑_{i<m} a_i(q, qᴺ) f(N+i) = 0` in `ℚ(q)` for every `N`,
then `∑_{i<m} a_i(g, gᴺ) f_g(N+i) = 0` for every `N`. -/
theorem spec_pointwise (g : ℚ) [QGeneric g] (f : ℕ → LaurentPolynomial ℤ) (A : {A : Dq // IntCoeffs A}) (m : ℕ)
    (hAf : ∀ N, ∑ i ∈ Finset.range m, coeffAt RatFunc.X A.1 i N * ofLaurent (f (N + i)) = 0) (N : ℕ) :
    ∑ i ∈ Finset.range m, coeffAt g (specAt g A) i N * fAt g f (N + i) = 0 := by
  have hsp : Recon.Specialise.Sp g (∑ i ∈ Finset.range m, coeffAt RatFunc.X A.1 i N * ofLaurent (f (N + i)))
      (∑ i ∈ Finset.range m, coeffAt g (specAt g A) i N * fAt g f (N + i)) :=
    Recon.Specialise.sp_finset_sum _ fun i _ =>
      Recon.Specialise.sp_mul (sp_coeffAt_int g A i N) (sp_fAt QGeneric.ne_zero f _)
  rw [hAf N] at hsp
  exact (Recon.Specialise.sp_unique Recon.Specialise.sp_zero hsp).symm

/-- A pointwise recurrence gives the germ statement `A • germQ f = 0`. -/
theorem smul_germQ_eq_zero_of_pointwise (f : ℕ → LaurentPolynomial ℤ) (A : Dq) (m : ℕ) (hm : OrdLT A m)
    (hAf : ∀ N, ∑ i ∈ Finset.range m, coeffAt RatFunc.X A i N * ofLaurent (f (N + i)) = 0) :
    A • germQ f = 0 := by
  rw [germQ, smul_germ_apply _ A m hm, germ_eq_zero_iff]
  exact Filter.Eventually.of_forall hAf

end JonesRec.Ore.ListPoly
