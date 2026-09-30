import JonesRec.Ore.QShift

/-!
# Germs of sequences as a module over the q-Weyl algebra

An operator `P = ∑ cᵢ(x) Eⁱ ∈ K(x)[E; x ↦ q x]` acts on a sequence `u : ℕ → K` by
`(P u)(N) = ∑ cᵢ(qᴺ) u(N + i)`: `x` acts as multiplication by `qᴺ` and `E` as the shift.  A coefficient `cᵢ ∈ K(x)`
may have poles at finitely many `qᴺ`, so the action is well defined only on germs at infinity,
`Gm K = Filter.Germ atTop K`.  There it is a module structure, provided `q` is neither zero nor a root of unity
(`QGeneric q`): then `N ↦ qᴺ` is injective and a nonzero polynomial vanishes at only finitely many `qᴺ`
(`eventually_eval_ne_zero`).

**Headlines** (namespace `JonesRec.Ore`, `[QGeneric q]`).
* `ev q : K(x) →+* Gm K`, `c ↦ (N ↦ c(qᴺ))` (`RatFunc.eval` at `qᴺ`, a junk `0` at the finitely many poles).
* `shiftG : Gm K →+* Gm K`, `u ↦ (N ↦ u(N + 1))`, and `shiftG (ev q c) = ev q (c(q x))` (`shiftG_ev`).
* `instModule : Module (QWeyl K q) (Gm K)`, built by `SkewMonoidAlgebra.liftNCRingHom` into `AddMonoid.End (Gm K)`;
  the commutation rule it asks for is `shiftG_ev`.  `monomial_smul`: `(c Eⁿ) • φ = ev q c * shiftGⁿ φ`.
* `smul_germ_apply`: for `OrdLT P m`, `P • u` is the germ of `N ↦ ∑_{i < m} P.coeff i (qᴺ) * u (N + i)`
  (`coeffAt q P i N` is `P.coeff i` evaluated at `qᴺ`).
* Torsion-freeness over `K(x)`: `C_smul_eq_zero_iff` (`C c • φ = 0 ↔ c = 0 ∨ φ = 0`) and
  `eq_zero_of_ordLT_one` (an operator of order `0` that kills a nonzero germ is `0`).
* `E_smul_injective`: `E` is injective on germs.
* The two instances used downstream: `QGeneric (X : ℚ(q))` (an instance), and `QGeneric.of_rat` for `g ∈ ℚ`,
  `g ∉ {0, 1, -1}`.

**What Mathlib supplies.**  Germs along a filter and their ring structure, `RatFunc.eval` with its conditional
additivity and multiplicativity (`RatFunc.eval_add`, `RatFunc.eval_mul`, whose hypotheses are the nonvanishing of
the denominators), `liftNCRingHom`, and the module `AddMonoid.End M` acting on `M`.
-/

namespace JonesRec.Ore

open Filter Multiplicative Polynomial

variable {K : Type*} [Field K]

/-- `q` is neither zero nor a root of unity. -/
class QGeneric (q : K) : Prop where
  ne_zero : q ≠ 0
  pow_ne_one : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1

/-- `q ∈ ℚ(q)` is generic. -/
instance qGeneric_X : QGeneric (RatFunc.X : RatFunc ℚ) := ⟨qX_ne_zero, fun _ hn => qX_pow_ne_one hn⟩

/-- `g ∈ ℚ` with `g ∉ {0, 1, -1}` is generic. -/
theorem QGeneric.of_rat {g : ℚ} (hg : g ≠ 0 ∧ g ≠ 1 ∧ g ≠ -1) : QGeneric g :=
  ⟨hg.1, fun _ hn => g_pow_ne_one hg hn⟩

/-- Germs at infinity of sequences `ℕ → K`. -/
abbrev Gm (K : Type*) := Germ (atTop : Filter ℕ) K

/-- A germ vanishes iff its sequence is eventually zero. -/
lemma germ_eq_zero_iff (u : ℕ → K) : (u : Gm K) = 0 ↔ ∀ᶠ N in atTop, u N = 0 := Germ.coe_eq

/-! ## Evaluation at `x = qᴺ` -/

section Eval

variable (q : K) [QGeneric q]

/-- `N ↦ qᴺ` is injective. -/
lemma qpow_injective : Function.Injective (fun N : ℕ => q ^ N) := by
  intro a b h
  simp only at h
  wlog hab : a ≤ b generalizing a b
  · exact (this h.symm (le_of_not_ge hab)).symm
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [pow_add] at h
  have h1 : q ^ d = 1 :=
    mul_left_cancel₀ (pow_ne_zero a (QGeneric.ne_zero (q := q))) ((mul_one _).trans h).symm
  by_contra hd
  exact QGeneric.pow_ne_one d (by omega) h1

/-- A nonzero polynomial vanishes at only finitely many `qᴺ`. -/
theorem eventually_eval_ne_zero {p : K[X]} (hp : p ≠ 0) : ∀ᶠ N in atTop, p.eval (q ^ N) ≠ 0 := by
  classical
  have hfin : {N : ℕ | p.eval (q ^ N) = 0}.Finite := by
    refine Set.Finite.subset (p.roots.toFinset.finite_toSet.preimage (qpow_injective q).injOn) ?_
    intro N hN
    simp only [Set.mem_setOf_eq] at hN
    simp [Polynomial.mem_roots hp, Polynomial.IsRoot, hN]
  rw [← Nat.cofinite_eq_atTop]
  exact hfin.eventually_cofinite_notMem

/-- `c(qᴺ)`: the value of `c ∈ K(x)` at `x = qᴺ` (`RatFunc.eval`, a junk `0` at a pole). -/
noncomputable def evq (N : ℕ) (c : RatFunc K) : K := RatFunc.eval (RingHom.id K) (q ^ N) c

/-- The denominator of `c` is eventually nonzero at `qᴺ`. -/
lemma eventually_denom (c : RatFunc K) : ∀ᶠ N in atTop, c.denom.eval (q ^ N) ≠ 0 :=
  eventually_eval_ne_zero q c.denom_ne_zero

/-- A nonzero `c` is eventually nonzero at `qᴺ`. -/
lemma eventually_evq_ne_zero {c : RatFunc K} (hc : c ≠ 0) : ∀ᶠ N in atTop, evq q N c ≠ 0 := by
  filter_upwards [eventually_eval_ne_zero q (RatFunc.num_ne_zero hc), eventually_denom q c] with N h1 h2
  exact div_ne_zero h1 h2

omit [QGeneric q] in
/-- A representation `c = p / r` with `r(a) ≠ 0` computes `RatFunc.eval` at `a`. -/
lemma eval_div_of_ne {p r : K[X]} {a : K} (hr : r.eval a ≠ 0) :
    RatFunc.eval (RingHom.id K) a (algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) r) =
      p.eval a / r.eval a := by
  set x := algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) r
  have hr0 : r ≠ 0 := by rintro rfl; simp at hr
  have hden : x.denom.eval a ≠ 0 := by
    obtain ⟨k, hk⟩ := RatFunc.denom_div_dvd p r
    intro h0; apply hr; rw [hk, eval_mul, h0, zero_mul]
  have hx := RatFunc.num_div_denom x
  have hrel : x.num * r = p * x.denom := by
    apply RatFunc.algebraMap_injective K
    have h1 : algebraMap K[X] (RatFunc K) x.denom ≠ 0 := RatFunc.algebraMap_ne_zero x.denom_ne_zero
    have h2 : algebraMap K[X] (RatFunc K) r ≠ 0 := RatFunc.algebraMap_ne_zero hr0
    rw [map_mul, map_mul, ← div_eq_div_iff h1 h2, hx]
  have := congrArg (Polynomial.eval a) hrel
  rw [eval_mul, eval_mul] at this
  simp only [RatFunc.eval, eval₂_id]
  rw [div_eq_div_iff hden hr, this]

/-- Evaluation at `x = qᴺ`, as a ring hom `K(x) →+* Gm K`. -/
noncomputable def ev : RatFunc K →+* Gm K where
  toFun c := ((fun N => evq q N c : ℕ → K) : Gm K)
  map_one' := by
    show _ = ((1 : ℕ → K) : Gm K)
    exact Germ.coe_eq.2 (Eventually.of_forall fun N => RatFunc.eval_one _ _)
  map_mul' x y := by
    rw [← Germ.coe_mul, Germ.coe_eq]
    filter_upwards [eventually_denom q x, eventually_denom q y] with N hx hy
    exact RatFunc.eval_mul _ _ hx hy
  map_zero' := by
    show _ = ((0 : ℕ → K) : Gm K)
    exact Germ.coe_eq.2 (Eventually.of_forall fun N => RatFunc.eval_zero _ _)
  map_add' x y := by
    rw [← Germ.coe_add, Germ.coe_eq]
    filter_upwards [eventually_denom q x, eventually_denom q y] with N hx hy
    exact RatFunc.eval_add _ _ hx hy

lemma ev_apply (c : RatFunc K) : ev q c = ((fun N => evq q N c : ℕ → K) : Gm K) := rfl

/-- For `c ≠ 0`, `ev q c` is not a zero divisor (it is eventually nonzero pointwise). -/
lemma ev_mul_eq_zero {c : RatFunc K} (hc : c ≠ 0) {φ : Gm K} (h : ev q c * φ = 0) : φ = 0 := by
  induction φ using Germ.inductionOn with
  | h u =>
    rw [ev_apply, ← Germ.coe_mul, germ_eq_zero_iff] at h
    rw [germ_eq_zero_iff]
    filter_upwards [h, eventually_evq_ne_zero q hc] with N h1 h2
    exact (mul_eq_zero.1 h1).resolve_left h2

end Eval

/-! ## The shift -/

section Shift

/-- The shift `u ↦ (N ↦ u (N + 1))` on germs, a ring endomorphism. -/
noncomputable def shiftG : Gm K →+* Gm K where
  toFun φ := φ.compTendsto (· + 1) (tendsto_add_atTop_nat 1)
  map_one' := rfl
  map_mul' φ ψ := Germ.inductionOn₂ φ ψ fun _ _ => rfl
  map_zero' := rfl
  map_add' φ ψ := Germ.inductionOn₂ φ ψ fun _ _ => rfl

lemma shiftG_coe (u : ℕ → K) : shiftG (u : Gm K) = ((fun N => u (N + 1) : ℕ → K) : Gm K) := rfl

lemma shiftG_iterate_coe (n : ℕ) (u : ℕ → K) :
    shiftG^[n] (u : Gm K) = ((fun N => u (N + n) : ℕ → K) : Gm K) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, shiftG_coe]
    congr 1; funext N; rw [add_right_comm, add_assoc]

/-- The shift is injective on germs. -/
theorem shiftG_injective : Function.Injective (shiftG : Gm K → Gm K) := by
  refine (injective_iff_map_eq_zero shiftG).2 fun φ h => ?_
  induction φ using Germ.inductionOn with
  | h u =>
    rw [shiftG_coe, germ_eq_zero_iff, eventually_atTop] at h
    obtain ⟨M, hM⟩ := h
    rw [germ_eq_zero_iff, eventually_atTop]
    refine ⟨M + 1, fun N hN => ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hN
    have := hM (M + k) (by omega)
    rwa [show M + k + 1 = M + 1 + k by omega] at this

variable (q : K) [QGeneric q]

/-- `(N ↦ c(q^{N+1})) = (N ↦ c(q x)(qᴺ))` eventually. -/
theorem shiftG_ev (c : RatFunc K) : shiftG (ev q c) = ev q (qShift K q c) := by
  have hq : q ≠ 0 := QGeneric.ne_zero
  rw [ev_apply, ev_apply, shiftG_coe, Germ.coe_eq]
  filter_upwards [(tendsto_add_atTop_nat 1).eventually (eventually_denom q c)] with N hN
  have hr : (c.denom.comp (Polynomial.C q * Polynomial.X)).eval (q ^ N) ≠ 0 := by
    rwa [eval_comp, eval_mul, eval_C, eval_X, ← pow_succ']
  simp only [evq]
  conv_rhs => rw [← RatFunc.num_div_denom c, map_div₀, qShift_algebraMap hq, qShift_algebraMap hq]
  rw [eval_div_of_ne hr, eval_comp, eval_comp, eval_mul, eval_C, eval_X, ← pow_succ']
  simp only [RatFunc.eval, eval₂_id]

/-- `n` shifts: `shiftGⁿ (ev q c) = ev q (c(qⁿ x))`. -/
theorem shiftG_iterate_ev (n : ℕ) (c : RatFunc K) :
    shiftG^[n] (ev q c) = ev q ((qShift K q)^[n] c) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, shiftG_ev, Function.iterate_succ_apply']

end Shift

/-! ## The module structure -/

section Module

variable (q : K) [QGeneric q]

/-- Evaluation at `x = qᴺ` on the coefficient field `QRat K q` of `QWeyl K q`. -/
noncomputable def evQ : QRat K q →+* Gm K := (ev q).comp (QRat.ofRat q).symm.toRingHom

lemma evQ_ofRat (c : RatFunc K) : evQ q (QRat.ofRat q c) = ev q c := rfl

/-- The twist of `QWeyl K q` and the shift of germs commute with evaluation. -/
theorem shiftG_iterate_evQ (n : ℕ) (x : QRat K q) :
    shiftG^[n] (evQ q x) = evQ q (ofAdd n • x) := by
  obtain ⟨c, rfl⟩ := (QRat.ofRat q).surjective x
  rw [QRat.smul_ofRat, evQ_ofRat, evQ_ofRat, shiftG_iterate_ev]

omit [QGeneric q] in
/-- Multiplication operators: `Gm K →+* AddMonoid.End (Gm K)`. -/
noncomputable def mulE : Gm K →+* AddMonoid.End (Gm K) where
  toFun a := AddMonoidHom.mulLeft a
  map_one' := by ext φ; exact one_mul φ
  map_mul' a b := by ext φ; exact mul_assoc a b φ
  map_zero' := by ext φ; exact zero_mul φ
  map_add' a b := by ext φ; exact add_mul a b φ

/-- The shift as an additive endomorphism. -/
noncomputable def shiftE : AddMonoid.End (Gm K) := (shiftG : Gm K →+* Gm K).toAddMonoidHom

lemma shiftE_pow_apply (n : ℕ) (φ : Gm K) : (shiftE ^ n : AddMonoid.End (Gm K)) φ = shiftG^[n] φ := by
  induction n generalizing φ with
  | zero => rfl
  | succ n ih => rw [pow_succ, Function.iterate_succ_apply]; exact ih (shiftG φ)

/-- The action of `QWeyl K q` on germs, as a ring hom into `AddMonoid.End (Gm K)`: `c ↦ (· * ev q c)`,
`E ↦ shiftG`. -/
noncomputable def act : QWeyl K q →+* AddMonoid.End (Gm K) :=
  SkewMonoidAlgebra.liftNCRingHom ((mulE).comp (evQ q)) (powersHom _ shiftE) (fun {x y} => by
    ext φ
    rw [powersHom_apply]
    change evQ q (y • x) * (shiftE ^ toAdd y) φ = (shiftE ^ toAdd y) (evQ q x * φ)
    rw [shiftE_pow_apply, shiftE_pow_apply, iterate_map_mul, shiftG_iterate_evQ, ofAdd_toAdd])

/-- **The germs of sequences are a module over the q-Weyl algebra.** -/
noncomputable instance instModule : Module (QWeyl K q) (Gm K) := Module.compHom (Gm K) (act q)

lemma smul_def (P : QWeyl K q) (φ : Gm K) : P • φ = act q P φ := rfl

lemma act_monomial (n : ℕ) (c : QRat K q) :
    act q (SkewPolynomial.monomial n c) = mulE (evQ q c) * shiftE ^ n := by
  rw [SkewPolynomial.monomial_def]
  exact (SkewMonoidAlgebra.liftNC_single _ _ _ _).trans (by rw [powersHom_apply, toAdd_ofAdd]; rfl)

/-- `(c Eⁿ) • φ = ev c * shiftGⁿ φ`. -/
theorem monomial_smul (n : ℕ) (c : QRat K q) (φ : Gm K) :
    (SkewPolynomial.monomial n c : QWeyl K q) • φ = evQ q c * shiftG^[n] φ := by
  rw [smul_def, act_monomial]
  change evQ q c * (shiftE ^ n) φ = _
  rw [shiftE_pow_apply]

/-- `C c • φ = ev c * φ`. -/
theorem C_smul (c : QRat K q) (φ : Gm K) : (SkewPolynomial.C c : QWeyl K q) • φ = evQ q c * φ := by
  rw [← SkewPolynomial.monomial_zero_left, monomial_smul]; rfl

/-- `E • φ = shiftG φ`. -/
theorem E_smul (φ : Gm K) : (SkewPolynomial.monomial 1 1 : QWeyl K q) • φ = shiftG φ := by
  rw [monomial_smul, map_one, one_mul]; rfl

/-- The action through the coefficients: for `OrdLT P m`, `P • φ = ∑_{i < m} ev (P.coeff i) * shiftGⁱ φ`. -/
theorem smul_eq_sum (P : QWeyl K q) (m : ℕ) (hP : OrdLT P m) (φ : Gm K) :
    P • φ = ∑ i ∈ Finset.range m, evQ q (P.coeff i) * shiftG^[i] φ := by
  induction P using SkewPolynomial.induction with
  | h0 => simp
  | ha n r Q hn hr ih =>
    have hQn : Q.coeff n = 0 := SkewPolynomial.notMem_support_iff.1 hn
    have hnm : n < m := by
      by_contra h
      have := hP n (by omega)
      rw [SkewPolynomial.coeff_add, SkewPolynomial.coeff_monomial, if_pos rfl, hQn, add_zero] at this
      exact hr this
    have hQ : OrdLT Q m := fun i hi => by
      have := hP i hi
      rwa [SkewPolynomial.coeff_add, SkewPolynomial.coeff_monomial, if_neg (by omega), zero_add] at this
    rw [add_smul, ih hQ, monomial_smul]
    simp only [SkewPolynomial.coeff_add, map_add, add_mul, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single_of_mem n (Finset.mem_range.2 hnm), SkewPolynomial.coeff_monomial, if_pos rfl]
    intro i _ hi
    rw [SkewPolynomial.coeff_monomial, if_neg (Ne.symm hi), map_zero, zero_mul]

/-- The value of the coefficient `P.coeff i` at `x = qᴺ`. -/
noncomputable def coeffAt (P : QWeyl K q) (i N : ℕ) : K := evq q N ((QRat.ofRat q).symm (P.coeff i))

/-- **The action on a sequence**: for `OrdLT P m`, `P • u` is the germ of
`N ↦ ∑_{i < m} P.coeff i (qᴺ) * u (N + i)`. -/
theorem smul_germ_apply (P : QWeyl K q) (m : ℕ) (hP : OrdLT P m) (u : ℕ → K) :
    P • (u : Gm K) = ((fun N => ∑ i ∈ Finset.range m, coeffAt q P i N * u (N + i) : ℕ → K) : Gm K) := by
  rw [smul_eq_sum q P m hP]
  have : (fun N => ∑ i ∈ Finset.range m, coeffAt q P i N * u (N + i)) =
      ∑ i ∈ Finset.range m, fun N => coeffAt q P i N * u (N + i) := by
    funext N; rw [Finset.sum_apply]
  rw [this, ← Germ.coe_coeRingHom, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change evQ q (P.coeff i) * shiftG^[i] (u : Gm K) = ((fun N => coeffAt q P i N * u (N + i) : ℕ → K) : Gm K)
  rw [shiftG_iterate_coe]
  rfl

/-- **Torsion-freeness over `K(x)`**: `C c • φ = 0` iff `c = 0` or `φ = 0`. -/
theorem C_smul_eq_zero_iff (c : QRat K q) (φ : Gm K) :
    (SkewPolynomial.C c : QWeyl K q) • φ = 0 ↔ c = 0 ∨ φ = 0 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · by_cases hc : c = 0
    · exact Or.inl hc
    · rw [C_smul] at h
      exact Or.inr (ev_mul_eq_zero q ((QRat.ofRat q).symm.map_ne_zero_iff.2 hc) h)
  · rcases h with rfl | rfl
    · rw [SkewPolynomial.C_0, zero_smul]
    · rw [smul_zero]

/-- An operator of order `0` that kills a nonzero germ is `0`. -/
theorem eq_zero_of_ordLT_one {R : QWeyl K q} (hR : OrdLT R 1) {φ : Gm K} (hφ : φ ≠ 0) (h : R • φ = 0) :
    R = 0 := by
  have hC : R = SkewPolynomial.C (R.coeff 0) := SkewPolynomial.ext fun n => by
    rw [SkewPolynomial.coeff_C]
    split_ifs with hn
    · rw [hn]
    · exact hR n (by omega)
  rw [hC] at h ⊢
  rcases (C_smul_eq_zero_iff q _ φ).1 h with h0 | h0
  · rw [h0, SkewPolynomial.C_0]
  · exact absurd h0 hφ

/-- **`E` is injective on germs.** -/
theorem E_smul_injective :
    Function.Injective fun φ : Gm K => (SkewPolynomial.monomial 1 1 : QWeyl K q) • φ := by
  intro φ ψ h
  simp only [E_smul] at h
  exact shiftG_injective h

end Module

end JonesRec.Ore
