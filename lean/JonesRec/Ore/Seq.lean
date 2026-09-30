import JonesRec.Ore.Germ
import JonesRec.Recon.Specialise

/-!
# Integral q-holonomic sequences as germs

A sequence `f : ℕ → ℤ[T, T⁻¹]` (for Jones, `f N` is a coloured Jones polynomial) enters the operator theory in two
ways.  Over `ℚ(q)` it is the germ `germQ f` of `N ↦ f N (q)` in `Gm ℚ(q)`, on which `Dq = ℚ(q)(x)[E; x ↦ q x]` acts;
`ofLaurent : ℤ[T, T⁻¹] →+* ℚ(q)` is `T ↦ q` and is injective (`ofLaurent_injective`), so nothing is lost.  At a
rational point `q = g` it is the rational sequence `fAt g f N = f N (g)`, on which `Dg g` acts.  The two are related
by the `Sp` relation of `JonesRec/Recon/Specialise.lean`: `f N (q)` specialises to `f N (g)` at every `N`
(`sp_fAt`), because `f N` has integer coefficients and no denominator.  This is the only point where integrality
enters the reduction `q ↦ g`.

**Headlines** (namespace `JonesRec.Ore`).
* `ofLaurent`, `ofLaurent_T` (`T n ↦ qⁿ`), `ofLaurent_injective`.
* `germQ f`, `germQ_ne_zero` (a sequence that is nonzero infinitely often has a nonzero germ).
* `fAt g f`, `sp_fAt`; `eval_of_sp` and `sp_of_eval` tie `Sp` to `RatFunc.eval`, the evaluation that `evq` uses.
* `germ_ne_zero_of_window`: a certificate that a germ is nonzero from finitely many values.  If `u` satisfies a
  recurrence `∑_{i ≤ r} aᵢ(N) u(N + i) = 0` for every `N ≥ N₀`, whose trailing coefficient `a₀(N)` is nonzero for
  every `N ≥ N₀`, then one value `u N ≠ 0` with `N ≥ N₀` shows `u ≠ 0` as a germ.  The recurrence has to hold
  pointwise from `N₀` on, not only eventually, and the trailing coefficient is what is needed (it propagates
  eventual vanishing downwards); the leading coefficient is not used.

**What this does not claim.**  Nothing here says that a particular recurrence holds; `germ_ne_zero_of_window`
takes it as a hypothesis.
-/

namespace JonesRec.Ore

open Filter LaurentPolynomial

/-- `T ↦ q`: an integral Laurent polynomial as an element of `ℚ(q) = RatFunc ℚ`. -/
noncomputable def ofLaurent : LaurentPolynomial ℤ →+* RatFunc ℚ :=
  LaurentPolynomial.eval₂ (Int.castRingHom (RatFunc ℚ)) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)

lemma ofLaurent_T (n : ℤ) : ofLaurent (T n) = RatFunc.X ^ n := by
  rw [ofLaurent, eval₂_T, Units.val_zpow_eq_zpow_val, Units.val_mk0]

lemma ofLaurent_C (a : ℤ) : ofLaurent (LaurentPolynomial.C a) = a := by
  rw [ofLaurent, eval₂_C, eq_intCast]

/-- On polynomials, `ofLaurent` is the inclusion `ℤ[q] ⊂ ℚ[q] ⊂ ℚ(q)`. -/
lemma ofLaurent_toLaurent (p : Polynomial ℤ) :
    ofLaurent (Polynomial.toLaurent p) = algebraMap (Polynomial ℚ) (RatFunc ℚ) (p.map (Int.castRingHom ℚ)) := by
  rw [ofLaurent, eval₂_toLaurent, Units.val_mk0]
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.eval₂_add, hp, hq, Polynomial.map_add, map_add]
  | monomial n a =>
    rw [Polynomial.eval₂_monomial, Polynomial.map_monomial, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul,
      map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X, eq_intCast, eq_intCast, map_intCast]

/-- **`ofLaurent` is injective**: an integral Laurent polynomial is determined by its value in `ℚ(q)`. -/
theorem ofLaurent_injective : Function.Injective ofLaurent := by
  refine (injective_iff_map_eq_zero ofLaurent).2 fun P hP => ?_
  obtain ⟨n, p, hp⟩ := P.exists_T_pow
  have h0 : ofLaurent (Polynomial.toLaurent p) = 0 := by rw [hp, map_mul, hP, zero_mul]
  rw [ofLaurent_toLaurent] at h0
  have h1 : p.map (Int.castRingHom ℚ) = 0 :=
    (RatFunc.algebraMap_injective ℚ) (h0.trans (map_zero _).symm)
  have h2 : p = 0 := Polynomial.map_injective _ (RingHom.injective_int (Int.castRingHom ℚ)) (by simpa using h1)
  rw [h2, map_zero] at hp
  have := congrArg (· * T (-(n : ℤ))) hp
  simp only [zero_mul, mul_assoc, ← T_add, add_neg_cancel, T_zero, mul_one] at this
  exact this.symm

/-- The germ over `ℚ(q)` of `N ↦ f N (q)`. -/
noncomputable def germQ (f : ℕ → LaurentPolynomial ℤ) : Gm (RatFunc ℚ) :=
  ((fun N => ofLaurent (f N) : ℕ → RatFunc ℚ) : Gm (RatFunc ℚ))

/-- A sequence that is nonzero infinitely often has a nonzero germ. -/
theorem germQ_ne_zero {f : ℕ → LaurentPolynomial ℤ} (hf : ∃ᶠ N in atTop, f N ≠ 0) : germQ f ≠ 0 := by
  intro h
  rw [germQ, germ_eq_zero_iff] at h
  refine hf (h.mono fun N hN => ?_)
  exact not_not.2 (ofLaurent_injective (hN.trans (map_zero _).symm))

/-- `f N (g)`, the value at `q = g` (a junk `0` at `g = 0`). -/
noncomputable def fAt (g : ℚ) (f : ℕ → LaurentPolynomial ℤ) (N : ℕ) : ℚ :=
  if hg : g = 0 then 0 else LaurentPolynomial.eval₂ (Int.castRingHom ℚ) (Units.mk0 g hg) (f N)

lemma fAt_of_ne {g : ℚ} (hg : g ≠ 0) (f : ℕ → LaurentPolynomial ℤ) (N : ℕ) :
    fAt g f N = LaurentPolynomial.eval₂ (Int.castRingHom ℚ) (Units.mk0 g hg) (f N) := by
  rw [fAt, dif_neg hg]

/-- **Integrality**: `f N (q)` specialises to `f N (g)` at `q ↦ g`, for every `N`. -/
theorem sp_fAt {g : ℚ} (hg : g ≠ 0) (f : ℕ → LaurentPolynomial ℤ) (N : ℕ) :
    Recon.Specialise.Sp g (ofLaurent (f N)) (fAt g f N) := by
  rw [fAt_of_ne hg]
  exact Recon.Specialise.sp_eval₂ hg (f N)

/-- A value given by `Sp` is the value `RatFunc.eval` computes. -/
theorem eval_of_sp {K : Type*} [Field K] {A : K} {x : RatFunc K} {a : K} (h : Recon.Specialise.Sp A x a) :
    RatFunc.eval (RingHom.id K) A x = a := by
  obtain ⟨p, r, hr, rfl, rfl⟩ := h
  exact eval_div_of_ne hr

/-- Where the reduced denominator does not vanish, `RatFunc.eval` is a specialisation. -/
theorem sp_of_eval {K : Type*} [Field K] {A : K} {x : RatFunc K} (h : x.denom.eval A ≠ 0) :
    Recon.Specialise.Sp A x (RatFunc.eval (RingHom.id K) A x) :=
  ⟨x.num, x.denom, h, (RatFunc.num_div_denom x).symm, by simp only [RatFunc.eval, Polynomial.eval₂_id]⟩

/-- **A nonzero germ from finitely many values.**  If `∑_{i ≤ r} a i N * u (N + i) = 0` for every `N ≥ N₀`, and the
trailing coefficient `a 0 N` is nonzero for every `N ≥ N₀`, then a single value `u N ≠ 0` with `N ≥ N₀` shows that
the germ of `u` is nonzero. -/
theorem germ_ne_zero_of_window {K : Type*} [Field K] (u : ℕ → K) (r N₀ : ℕ) (a : ℕ → ℕ → K)
    (hrec : ∀ N, N₀ ≤ N → ∑ i ∈ Finset.range (r + 1), a i N * u (N + i) = 0)
    (htc : ∀ N, N₀ ≤ N → a 0 N ≠ 0) (N : ℕ) (hN : N₀ ≤ N) (hu : u N ≠ 0) : (u : Gm K) ≠ 0 := by
  intro h0
  rw [germ_eq_zero_iff, eventually_atTop] at h0
  obtain ⟨M, hM⟩ := h0
  -- downward induction: `u` vanishes at every `N' ≥ N₀` with `M ≤ N' + k`
  have key : ∀ k N', N₀ ≤ N' → M ≤ N' + k → u N' = 0 := by
    intro k
    induction k with
    | zero => intro N' _ h; exact hM N' (by omega)
    | succ k ih =>
      intro N' hN' h
      have hr := hrec N' hN'
      rw [Finset.sum_range_succ'] at hr
      rw [Finset.sum_eq_zero fun i _ => by rw [ih (N' + (i + 1)) (by omega) (by omega), mul_zero],
        zero_add, add_zero] at hr
      exact (mul_eq_zero.1 hr).resolve_left (htc N' hN')
  exact hu (key M N hN (by omega))

end JonesRec.Ore
