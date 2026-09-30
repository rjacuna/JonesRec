import JonesRec.Ore.Casoratian
import JonesRec.Ore.Ann

/-!
# (M6): exterior powers and right factors of order `s`

GK Lemma 4.5 defines `∧ˢ P` through the Casoratians of `s`-tuples of solutions of `P`.  Here that becomes a
hypothesis on an operator `W`: `ExtPowAnn q P W s` says that `W` kills the Casoratian germ of every `s`-tuple of germ
solutions of `P` (this is (H∧)).  Under it, every right factor of `P` of exact order `s` (with a nonzero coefficient
at `E⁰`) produces an order-`1` right factor of `W`.  So if `W` has no order-`1` right factor, `P` has no right
factor of order `s`, whether or not it kills the sequence at hand.

* `extPow_rightFactor_casCoeff` (M6): if `P = Y * G`, `G` has exact order `s ≥ 1` and `G.coeff 0 ≠ 0`, and
  `ExtPowAnn q P W s`, then `W = Q * (E - casCoeff G s)` for some `Q`, with `casCoeff G s = (-1)^s * tc G / lc G`.
  The proof takes a fundamental system `u` of `G` past `N₀` (`exists_fundamentalSystem_germ`): its Casoratian `w`
  is a nonzero germ with `(E - casCoeff G s) • w = 0` (`cas_law`), and `W • w = 0` since solutions of `G` solve `P`.
  The germ module is torsion-free over `K(x)` (`eq_zero_of_ordLT_one`), so no nonzero operator of order `0` kills
  `w`; (M2) (`rightDvd_of_minimal`) then gives the right division.  `extPow_rightFactor` is the same statement with
  the root `a ∈ K(x)` existentially quantified, as in the plan.
* `extPowAnn_of_vec`: the certificate of (H∧).  If `P` has exact order `r ≥ s`, `W = ∑_{t < m} w_t Eᵗ`, and
  `∑_t w_t V_t = 0` in `K(x)^{C(r,s)}` for the vectors `V_t = casVec q P r s t` of `cas_expansion`
  (`V_0 = e_{[0,s)}`, `V_{t+1} = Λˢ(companion P) * σ(V_t)`), then `ExtPowAnn q P W s`.
* `not_smul_of_leftFactor_extPow` (the cofactor route, GK Thm 4.8): let `P = X * R` with `X` of exact order `1`,
  `P.coeff 0 ≠ 0` and `R • u ≠ 0`.  A right factor of `P` of exact order `s ≥ 2` that kills `u` forces a right
  factor of `R` of exact order `s - 1`; so (H∧) for `(R, s - 1)` with an operator `W` that has no order-`1` right
  factor shows that no right factor of `P` of exact order `s` kills `u`.  The ingredients: the solutions of an
  order-`1` operator form a line (`exists_const_of_order1`), and an operator of order `t` kills no `t + 1` members of
  a family with nonzero Casoratian (`cas_eq_zero_of_smul`, `eq_zero_of_smul_of_cas_ne_zero`).  For `s - 1 = 1`,
  `W = R` works (`extPowAnn_one`), and `R` has no order-`1` right factor when `P` has none
  (`no_order1_rightFactor_of_mul`).  The dual form of the route (an exterior power of the adjoint of `R`) is not
  formalised: there is no adjoint here.  The route is split in two: `exists_rightFactor_of_leftFactor` (a right
  factor of `P` of order `s` killing `u` gives `R = Q * A` with `A` of exact order `s - 1`), and then either (M6)
  as above or `not_smul_of_leftFactor_noRightFactor`, when `R` has no right factor of order `s - 1` at all (a
  d-curvature certificate, `JonesRec/Ore/DCurvGlue.lean`).

All of this holds for any field `K` and any `q` that is neither zero nor a root of unity (`QGeneric q`), in
particular for `Dg g = QWeyl ℚ g` with `g ∉ {0, 1, -1}` (`QGeneric.of_rat`).
-/

namespace JonesRec.Ore

open Filter Multiplicative Finset SkewPolynomial

variable {K : Type*} [Field K]

/-- (H∧) for `W` relative to `(P, s)`: `W` kills the Casoratian germ of every `s`-tuple of germ solutions of `P`. -/
def ExtPowAnn (q : K) [QGeneric q] (P W : QWeyl K q) (s : ℕ) : Prop :=
  ∀ u : Fin s → ℕ → K, (∀ i, P • (u i : Gm K) = 0) → W • (cas u : Gm K) = 0

variable (q : K) [QGeneric q]

omit [QGeneric q] in
/-- `E - C a` has exact order `1`. -/
lemma exactOrd_E_sub_C (a : QRat K q) :
    ExactOrd (monomial 1 1 - C a : QWeyl K q) 1 := by
  refine ⟨fun i hi => ?_, ?_⟩
  · rw [SkewPolynomial.coeff_sub, coeff_monomial, coeff_C, if_neg (by omega), if_neg (by omega), sub_zero]
  · rw [SkewPolynomial.coeff_sub, coeff_monomial, coeff_C, if_pos rfl, if_neg one_ne_zero, sub_zero]
    exact one_ne_zero

/-- (M6) **A right factor of order `s` gives an order-`1` right factor of `W`.**  If `P = Y * G` with `G` of exact
order `s ≥ 1` and `G.coeff 0 ≠ 0`, and `W` satisfies (H∧) for `(P, s)`, then `E - casCoeff G s` right-divides
`W`. -/
theorem extPow_rightFactor_casCoeff (P Y G W : QWeyl K q) (s : ℕ) (hs : 1 ≤ s) (hG : ExactOrd G s)
    (htc : G.coeff 0 ≠ 0) (hfac : P = Y * G) (hW : ExtPowAnn q P W s) :
    ∃ Q : QWeyl K q, W = Q * (monomial 1 1 - C (casCoeff q G s)) := by
  obtain ⟨u, hu, hw⟩ := exists_fundamentalSystem_germ q G s hs hG htc
  have hPu : ∀ i, P • (u i : Gm K) = 0 := fun i => by rw [hfac, mul_smul, hu i, smul_zero]
  exact rightDvd_of_minimal _ 1 (exactOrd_E_sub_C q _) (cas_law q G s hG u hu)
    (fun R hR hRw => eq_zero_of_ordLT_one q hR hw hRw) W (hW u hPu)

/-- (M6), in the plan's form: `W = Q * (E - a)` for some `a ∈ K(x)`. -/
theorem extPow_rightFactor (P Y G W : QWeyl K q) (s : ℕ) (hs : 1 ≤ s) (hG : ExactOrd G s)
    (htc : G.coeff 0 ≠ 0) (hfac : P = Y * G) (hW : ExtPowAnn q P W s) :
    ∃ a : RatFunc K, ∃ Q : QWeyl K q, W = Q * (monomial 1 1 - C (QRat.ofRat q a)) := by
  obtain ⟨Q, hQ⟩ := extPow_rightFactor_casCoeff q P Y G W s hs hG htc hfac hW
  exact ⟨(QRat.ofRat q).symm (casCoeff q G s), Q, by rw [RingEquiv.apply_symm_apply]; exact hQ⟩

/-- **The certificate of (H∧).**  If `P` has exact order `r ≥ s`, `OrdLT W m`, and
`∑_{t < m} W.coeff t * V_t = 0` coordinatewise for the vectors `V_t = casVec q P r s t`, then `W` satisfies (H∧) for
`(P, s)`. -/
theorem extPowAnn_of_vec (P W : QWeyl K q) (r s m : ℕ) (hP : ExactOrd P r) (hsr : s ≤ r) (hW : OrdLT W m)
    (hvec : ∀ I : Incr s r, ∑ t ∈ range m, W.coeff t * casVec q P r s t I = 0) : ExtPowAnn q P W s := by
  intro u hu
  rw [smul_eq_sum q W m hW]
  simp_rw [cas_expansion q P r hP hsr u hu]
  calc ∑ t ∈ range m, evQ q (W.coeff t) * ∑ J, evQ q (casVec q P r s t J) * plucker u r J
      = ∑ J, evQ q (∑ t ∈ range m, W.coeff t * casVec q P r s t J) * plucker u r J := by
        simp only [map_sum, map_mul, mul_sum, sum_mul]
        rw [sum_comm]
        exact sum_congr rfl fun J _ => sum_congr rfl fun t _ => by ring
    _ = 0 := by simp [hvec]

/-! ## The cofactor route: orders `2 … r - 2` through a left factor of order `1` -/

section Cofactor

omit [QGeneric q] in
/-- `shiftG` fixes a constant germ. -/
lemma shiftG_iterate_const (n : ℕ) (a : K) : shiftG^[n] ((a : K) : Gm K) = ((a : K) : Gm K) :=
  shiftG_iterate_coe n (fun _ => a)

/-- Operators commute with multiplication by a constant `a ∈ K`. -/
lemma smul_const_mul (P : QWeyl K q) (a : K) (φ : Gm K) :
    P • (((a : K) : Gm K) * φ) = ((a : K) : Gm K) * (P • φ) := by
  obtain ⟨m, hm⟩ := exists_ordLT P
  rw [smul_eq_sum q P m hm, smul_eq_sum q P m hm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iterate_map_mul, shiftG_iterate_const]
  ring

/-- The germ solutions of an operator of exact order `1` form a line: if `X • b = 0` with `b ≠ 0`, every germ `a`
with `X • a = 0` is a constant multiple of `b`. -/
theorem exists_const_of_order1 (X : QWeyl K q) (hX : ExactOrd X 1) (a b : Gm K) (ha : X • a = 0)
    (hb : X • b = 0) (hb0 : b ≠ 0) : ∃ c : K, a = ((c : K) : Gm K) * b := by
  induction a using Filter.Germ.inductionOn with | h α => ?_
  induction b using Filter.Germ.inductionOn with | h β => ?_
  have hlc : ∀ᶠ N in atTop, coeffAt q X 1 N ≠ 0 :=
    eventually_evq_ne_zero q ((QRat.ofRat q).symm.map_ne_zero_iff.2 hX.2)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 ((eventually_rec_of_smul q X 2 hX.1 α ha).and
    ((eventually_rec_of_smul q X 2 hX.1 β hb).and hlc))
  obtain ⟨N, hN, hβN⟩ : ∃ N, N₁ ≤ N ∧ β N ≠ 0 := by
    by_contra h
    push Not at h
    exact hb0 ((germ_eq_zero_iff β).2 (eventually_atTop.2 ⟨N₁, h⟩))
  have key : ∀ k, α (N + k) * β N = α N * β (N + k) := by
    intro k
    induction k with
    | zero => rw [add_zero, mul_comm]
    | succ k ih =>
      obtain ⟨ha', hb', hl⟩ := hN₁ (N + k) (by omega)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_zero] at ha' hb'
      apply mul_left_cancel₀ hl
      rw [← add_assoc]
      linear_combination β N * ha' - α N * hb' - coeffAt q X 0 (N + k) * ih
  refine ⟨α N / β N, ?_⟩
  change (α : Gm K) = ((fun _ => α N / β N : ℕ → K) : Gm K) * (β : Gm K)
  rw [← Germ.coe_mul, Germ.coe_eq]
  filter_upwards [eventually_ge_atTop N] with M hM
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hM
  simp only [Pi.mul_apply]
  field_simp
  exact key k

/-- **An operator of order `t` kills no `t + 1` rows of a nonzero Casoratian.**  If `T` has exact order `t` and
kills `w (ι k)` for an injective `ι : Fin (t + 1) → Fin s`, then the Casoratian germ of `w` is zero. -/
theorem cas_eq_zero_of_smul (T : QWeyl K q) (t : ℕ) (hT : ExactOrd T t) {s : ℕ} (w : Fin s → ℕ → K)
    (ι : Fin (t + 1) → Fin s) (hι : Function.Injective ι) (hw : ∀ k, T • (w (ι k) : Gm K) = 0) :
    (cas w : Gm K) = 0 := by
  classical
  have hrec : ∀ᶠ N in atTop, ∀ k, ∑ i ∈ range (t + 1), coeffAt q T i N * w (ι k) (N + i) = 0 :=
    eventually_all.2 fun k => eventually_rec_of_smul q T (t + 1) hT.1 _ (hw k)
  have hlc : ∀ᶠ N in atTop, coeffAt q T t N ≠ 0 :=
    eventually_evq_ne_zero q ((QRat.ofRat q).symm.map_ne_zero_iff.2 hT.2)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (hrec.and hlc)
  rw [germ_eq_zero_iff, eventually_atTop]
  refine ⟨N₁, fun N hN => ?_⟩
  -- the `t + 1` windows of length `t` at `N` are linearly dependent
  set v : Fin (t + 1) → Fin t → K := fun k j => w (ι k) (N + j)
  have hdep : ¬ LinearIndependent K v := fun hli => by
    have := hli.fintype_card_le_finrank
    simp at this
  obtain ⟨g, hg, k₀, hk₀⟩ := Fintype.not_linearIndependent_iff.1 hdep
  -- and the combination `z` they define vanishes from `N` on
  set z : ℕ → K := fun M => ∑ k, g k * w (ι k) M
  have hz : ∀ j, z (N + j) = 0 := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      by_cases hj : j < t
      · have := congrFun hg ⟨j, hj⟩
        simpa [v, z, Finset.sum_apply] using this
      · obtain ⟨m, rfl⟩ : ∃ m, j = m + t := ⟨j - t, by omega⟩
        obtain ⟨h1, h2⟩ := hN₁ (N + m) (by omega)
        have hsum : ∑ i ∈ range (t + 1), coeffAt q T i (N + m) * z (N + m + i) = 0 := by
          simp only [z, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_eq_zero fun k _ => ?_
          have := h1 k
          calc ∑ i ∈ range (t + 1), coeffAt q T i (N + m) * (g k * w (ι k) (N + m + i))
              = g k * ∑ i ∈ range (t + 1), coeffAt q T i (N + m) * w (ι k) (N + m + i) := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
            _ = 0 := by rw [this, mul_zero]
        rw [Finset.sum_range_succ, Finset.sum_eq_zero fun i hi => by
          rw [add_assoc, ih (m + i) (by simp at hi; omega), mul_zero], zero_add] at hsum
        rw [← add_assoc]
        exact (mul_eq_zero.1 hsum).resolve_left h2
  -- so a nonzero row vector kills the Casoratian matrix at `N`
  set b : Fin s → K := fun i => ∑ k, if ι k = i then g k else 0
  have hb : ∀ x : Fin s → K, ∑ i, b i * x i = ∑ k, g k * x (ι k) := fun x => by
    simp only [b, Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => by rw [Finset.sum_ite_eq]; simp
  have hb0 : b ≠ 0 := fun h => hk₀ (by
    have := congrFun h (ι k₀)
    simpa [b, hι.eq_iff] using this)
  have := (Matrix.exists_vecMul_eq_zero_iff (M := Matrix.of fun i j : Fin s => w i (N + j))).1
    ⟨b, hb0, funext fun j => by
      simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, Pi.zero_apply]
      rw [hb (fun i => w i (N + j))]
      exact hz j⟩
  exact this

/-- A nonzero Casoratian germ: no nonzero operator of order `< m` kills `m` distinct members of the family. -/
theorem eq_zero_of_smul_of_cas_ne_zero {s : ℕ} (w : Fin s → ℕ → K) (hcas : (cas w : Gm K) ≠ 0) {m : ℕ}
    (ι : Fin m → Fin s) (hι : Function.Injective ι) (T : QWeyl K q) (hT : OrdLT T m)
    (hTw : ∀ k, T • (w (ι k) : Gm K) = 0) : T = 0 := by
  by_contra h0
  obtain ⟨t, ht⟩ := exists_exactOrd h0
  have htm : t + 1 ≤ m := ht.lt_of_ordLT hT
  exact hcas (cas_eq_zero_of_smul q T t ht w (ι ∘ Fin.castLE htm) (hι.comp (Fin.castLE_injective htm))
    fun k => hTw _)

/-- (H∧) for `s = 1` holds with `W = P`: the Casoratian of one sequence is the sequence. -/
theorem extPowAnn_one (P : QWeyl K q) : ExtPowAnn q P P 1 := by
  intro u hu
  have : cas u = u 0 := funext fun N => by simp [cas, Matrix.det_unique]
  rw [this]
  exact hu 0


omit [QGeneric q] in
/-- An order-`1` right factor of `R` is one of `X * R`: so if `P = X * R` has none, `R` has none. -/
theorem no_order1_rightFactor_of_mul (P X R : QWeyl K q) (hPXR : P = X * R)
    (hno : ∀ (a : QRat K q) (Q : QWeyl K q), P ≠ Q * (monomial 1 1 - C a)) :
    ∀ (a : QRat K q) (Q : QWeyl K q), R ≠ Q * (monomial 1 1 - C a) :=
  fun a Q h => hno a (X * Q) (by rw [hPXR, h, mul_assoc])

/-- **A right factor of order `s` that kills `u` gives a right factor of `R` of order `s - 1`** (the first half of
the cofactor route).  Let `P = X * R` with `X` of exact order `1`, `P.coeff 0 ≠ 0` and `R • u ≠ 0`.  If `P = Y * G`
with `G` of exact order `s ≥ 2` and `G • u = 0`, then `R = Q * A` with `A` of exact order `s - 1` and
`A.coeff 0 ≠ 0`.

The proof: a fundamental system `w` of `G` solves `P`, so every `R • wᵢ` solves `X` and is `cᵢ h` for one germ `h`
(`exists_const_of_order1`).  If all `cᵢ` vanish, `R` kills a fundamental system of `G`, so `G` right-divides `R`
and `R • u = 0`.  Otherwise, with `R • w_p ≠ 0`, the `s - 1` sequences `yᵢ = wᵢ - cᵢ w_p` (`i ≠ p`) are killed by
`R` and by `G`, and `cas y = cas w ≠ 0`.  Their minimal annihilator `A` right-divides `R` and `G`, has order at least
`s - 1` (`eq_zero_of_smul_of_cas_ne_zero`) and not `s` (else `G` would divide `R`), so exactly `s - 1`. -/
theorem exists_rightFactor_of_leftFactor (P X R : QWeyl K q) (s : ℕ) (hs : 2 ≤ s) (htc : P.coeff 0 ≠ 0)
    (hX : ExactOrd X 1) (hPXR : P = X * R) (u : Gm K) (hRu : R • u ≠ 0) (Y G : QWeyl K q)
    (hG : ExactOrd G s) (hfac : P = Y * G) (hGu : G • u = 0) :
    ∃ Q A : QWeyl K q, ExactOrd A (s - 1) ∧ A.coeff 0 ≠ 0 ∧ R = Q * A := by
  classical
  obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have hGtc : G.coeff 0 ≠ 0 := fun h => htc (by rw [hfac, coeff_mul_zero, h, mul_zero])
  have hRtc : R.coeff 0 ≠ 0 := fun h => htc (by rw [hPXR, coeff_mul_zero, h, mul_zero])
  obtain ⟨w, hwG, hcas⟩ := exists_fundamentalSystem_germ q G (s' + 1) (by omega) hG hGtc
  have hXRw : ∀ i, X • (R • (w i : Gm K)) = 0 := fun i => by
    rw [← mul_smul, ← hPXR, hfac, mul_smul, hwG i, smul_zero]
  by_cases hall : ∀ i, R • (w i : Gm K) = 0
  · -- `R` kills a fundamental system of `G`, so `G` right-divides `R`
    have hmin : ∀ T : QWeyl K q, OrdLT T (s' + 1) → T • (fun i => (w i : Gm K)) = 0 → T = 0 :=
      fun T hT hTw => eq_zero_of_smul_of_cas_ne_zero q w hcas id Function.injective_id T hT fun k => congrFun hTw k
    obtain ⟨Q, hQ⟩ := rightDvd_of_minimal (f := fun i => (w i : Gm K)) G (s' + 1) hG (funext hwG) hmin R
      (funext hall)
    exact (hRu (by rw [hQ, mul_smul, hGu, smul_zero])).elim
  push Not at hall
  obtain ⟨p, hp⟩ := hall
  choose c hc using fun i => exists_const_of_order1 q X hX _ _ (hXRw i) (hXRw p) hp
  set y : Fin (s' + 1) → ℕ → K := fun i N => w i N - (if i = p then 0 else c i) * w p N with hy
  have hy_germ : ∀ i, (y i : Gm K) =
      (w i : Gm K) - (((if i = p then 0 else c i : K)) : Gm K) * (w p : Gm K) := fun i => rfl
  have hcasy : (cas y : Gm K) ≠ 0 := by
    have : cas y = cas w := funext fun N =>
      Matrix.det_eq_of_forall_row_eq_smul_add_const (fun i => -(if i = p then 0 else c i)) p (by simp)
        fun i j => by simp only [Matrix.of_apply, hy]; ring
    rwa [this]
  have hGy : ∀ i, G • (y i : Gm K) = 0 := fun i => by
    rw [hy_germ, smul_sub, smul_const_mul, hwG, hwG, mul_zero, sub_zero]
  have hRy : ∀ i, i ≠ p → R • (y i : Gm K) = 0 := fun i hi => by
    rw [hy_germ, smul_sub, smul_const_mul, if_neg hi, hc i, sub_self]
  -- the `s'` sequences `y i`, `i ≠ p`, and their minimal annihilator `A`
  set yy : Fin s' → Gm K := fun i => (y (p.succAbove i) : Gm K)
  have hRyy : R • yy = 0 := funext fun i => hRy _ (Fin.succAbove_ne p i)
  have hR0 : R ≠ 0 := by rintro rfl; exact hRu (zero_smul _ _)
  have hex : ∃ t, ∃ T : QWeyl K q, ExactOrd T t ∧ T • yy = 0 :=
    ⟨_, R, (exists_exactOrd hR0).choose_spec, hRyy⟩
  obtain ⟨A, hA, hAyy⟩ := Nat.find_spec hex
  have hmin : ∀ T : QWeyl K q, OrdLT T (Nat.find hex) → T • yy = 0 → T = 0 := fun T hT hTy => by
    by_contra h0
    obtain ⟨t', ht'⟩ := exists_exactOrd h0
    exact Nat.find_min hex (ht'.lt_of_ordLT hT) ⟨T, ht', hTy⟩
  -- `ord A ≥ s'`: the Casoratian of `y` is nonzero
  have hlow : s' ≤ Nat.find hex := by
    by_contra hlt
    push Not at hlt
    exact hA.ne_zero (eq_zero_of_smul_of_cas_ne_zero q y hcasy p.succAbove (Fin.succAbove_right_injective) A
      (hA.1.mono hlt) fun k => congrFun hAyy k)
  obtain ⟨H, hH⟩ := rightDvd_of_minimal A _ hA hAyy hmin G (funext fun i => hGy _)
  obtain ⟨Q, hQ⟩ := rightDvd_of_minimal A _ hA hAyy hmin R hRyy
  obtain ⟨hup, hHord⟩ := ExactOrd.of_mul (hH ▸ hG) hA
  -- `ord A ≠ s' + 1`: else `G` would right-divide `R`
  have hne : Nat.find hex ≠ s' + 1 := by
    intro heq
    rw [heq, Nat.sub_self] at hHord
    have hHC : H = C (H.coeff 0) := SkewPolynomial.ext fun n => by
      rw [coeff_C]
      split_ifs with hn
      · rw [hn]
      · exact hHord.1 n (by omega)
    have hAu : A • u = 0 := by
      have := hGu
      rw [hH, mul_smul, hHC] at this
      exact ((C_smul_eq_zero_iff q _ _).1 this).resolve_left hHord.2
    exact hRu (by rw [hQ, mul_smul, hAu, smul_zero])
  have hA' : ExactOrd A s' := by rwa [show Nat.find hex = s' by omega] at hA
  have hAtc : A.coeff 0 ≠ 0 := fun h0 => hRtc (by rw [hQ, coeff_mul_zero, h0, mul_zero])
  exact ⟨Q, A, hA', hAtc, hQ⟩

/-- **The cofactor route (GK Thm 4.8).**  Let `P = X * R` with `X` of exact order `1`, `P.coeff 0 ≠ 0`, and
`R • u ≠ 0`.  If a right factor `G` of `P` of exact order `s ≥ 2` killed `u`, then `R` would have a right factor of
exact order `s - 1`.  So if `W` satisfies (H∧) for `(R, s - 1)` and has no order-`1` right factor, no right factor
of `P` of exact order `s` kills `u`.

The proof: `exists_rightFactor_of_leftFactor` gives `R = Q * A` with `A` of exact order `s - 1`; (M6) for
`R = Q * A` then gives the order-`1` right factor of `W`. -/
theorem not_smul_of_leftFactor_extPow (P X R W : QWeyl K q) (s : ℕ) (hs : 2 ≤ s) (htc : P.coeff 0 ≠ 0)
    (hX : ExactOrd X 1) (hPXR : P = X * R) (u : Gm K) (hRu : R • u ≠ 0) (hW : ExtPowAnn q R W (s - 1))
    (hno : ∀ (a : QRat K q) (Q : QWeyl K q), W ≠ Q * (monomial 1 1 - C a)) :
    ∀ Yb Gb : QWeyl K q, ExactOrd Gb s → P = Yb * Gb → Gb • u ≠ 0 := by
  intro Y G hG hfac hGu
  obtain ⟨Q, A, hA, hAtc, hQ⟩ := exists_rightFactor_of_leftFactor q P X R s hs htc hX hPXR u hRu Y G hG hfac hGu
  obtain ⟨Q', hQ'⟩ := extPow_rightFactor_casCoeff q R Q A W (s - 1) (by omega) hA hAtc hQ hW
  exact hno _ Q' hQ'

/-- **The cofactor route with no right factor of `R` at all.**  Let `P = X * R` with `X` of exact order `1`,
`P.coeff 0 ≠ 0`, and `R • u ≠ 0`.  If `R` has no right factor of exact order `s - 1` (for instance by a d-curvature
certificate, `no_rightFactor_of_dcurv`, `JonesRec/Ore/DCurvGlue.lean`), then no right factor of `P` of exact order
`s ≥ 2` kills `u`. -/
theorem not_smul_of_leftFactor_noRightFactor (P X R : QWeyl K q) (s : ℕ) (hs : 2 ≤ s) (htc : P.coeff 0 ≠ 0)
    (hX : ExactOrd X 1) (hPXR : P = X * R) (u : Gm K) (hRu : R • u ≠ 0)
    (hnoR : ∀ Q A : QWeyl K q, ExactOrd A (s - 1) → R ≠ Q * A) :
    ∀ Yb Gb : QWeyl K q, ExactOrd Gb s → P = Yb * Gb → Gb • u ≠ 0 := by
  intro Y G hG hfac hGu
  obtain ⟨Q, A, hA, -, hQ⟩ := exists_rightFactor_of_leftFactor q P X R s hs htc hX hPXR u hRu Y G hG hfac hGu
  exact hnoR Q A hA hQ

end Cofactor

end JonesRec.Ore
