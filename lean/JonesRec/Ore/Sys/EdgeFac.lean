import JonesRec.Ore.Sys.Edge

/-!
# The system route: from `edge γ G ∣ edge γ P` to a degree-`k` choice of the certificate (S4)

The certificate factors the edge polynomial of `P` at each slope as `c · X^a · ∏ fᵢ^eᵢ` (monic primes `fᵢ` with
`fᵢ(0) ≠ 0`; format `roots0`/`rootsoo`, `factor`/`mult`).  A divisor is then `c' · X^b · ∏ fᵢ^tᵢ` with `tᵢ ≤ eᵢ`
(only primality is used, no distinctness), so the edge of a right factor `G` has length `∑ tᵢ deg fᵢ` and root
product `(-1)^len · tc/lc = ∏ ((-1)^(deg fᵢ) fᵢ(0))^tᵢ`.

**Headlines** (namespace `JonesRec.Ore.Sys`).
* `exists_assoc_subprod`, `subprod_data`: divisors of `c · X^a · ∏ fᵢ^eᵢ`.
* `eq_C_mul_of_associated`, `Expansion.edge_choice`, `Expansion.len_of_edge_eq`, **`Expansion.exists_choice`**: the
  edges of a right factor `G` of `P` at the certificate's slopes are sub-products `t ≤ mult` of `P`'s factorisations,
  with total degree `ord G`.
* `tauInf`, `tauOf_neg`: the twist exponent at `∞` (slopes increasing) and its relation to `Expansion.tauOf`.

Landed from the L7 pilot S4 (`EdgeFac.lean`) without change of statement.
-/

namespace JonesRec.Ore.Sys

open Polynomial

variable {K : Type*} [Field K]

/-- **A divisor of `X^a ∏ fᵢ^eᵢ`** (`fᵢ` prime) is associated to `X^b ∏ fᵢ^tᵢ` with `b ≤ a`, `tᵢ ≤ eᵢ`. -/
theorem exists_assoc_subprod {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → K[X]) (e : ι → ℕ)
    (hf : ∀ i ∈ s, Prime (f i)) (a : ℕ) {d : K[X]} (hd : d ∣ X ^ a * ∏ i ∈ s, f i ^ e i) :
    ∃ (b : ℕ) (t : ι → ℕ), b ≤ a ∧ (∀ i ∈ s, t i ≤ e i) ∧ Associated d (X ^ b * ∏ i ∈ s, f i ^ t i) := by
  induction s using Finset.induction_on generalizing d with
  | empty =>
    simp only [Finset.prod_empty, mul_one] at hd ⊢
    obtain ⟨b, hb, hass⟩ := (dvd_prime_pow prime_X a).1 hd
    exact ⟨b, fun _ => 0, hb, by simp, hass⟩
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, mul_left_comm] at hd
    obtain ⟨d₂, d₁, h₂, h₁, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd
    obtain ⟨b, t, hb, ht, hass⟩ := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) h₁
    obtain ⟨tj, htj, hass₂⟩ := (dvd_prime_pow (hf j (Finset.mem_insert_self j s)) (e j)).1 h₂
    refine ⟨b, fun i => if i = j then tj else t i, hb, fun i hi => ?_, ?_⟩
    · rcases Finset.mem_insert.1 hi with rfl | hi
      · simpa using htj
      · have : i ≠ j := fun h => hj (h ▸ hi)
        simpa [this] using ht i hi
    · rw [Finset.prod_insert hj]
      beta_reduce
      rw [if_pos rfl]
      have hrest : ∏ i ∈ s, f i ^ (if i = j then tj else t i) = ∏ i ∈ s, f i ^ t i :=
        Finset.prod_congr rfl fun i hi => by rw [if_neg (by rintro rfl; exact hj hi)]
      rw [hrest, mul_left_comm]
      exact hass₂.mul_mul hass

/-- The numerical data of `c · X^b · ∏ fᵢ^tᵢ` (`fᵢ` monic, `fᵢ(0) ≠ 0`, `c ≠ 0`). -/
theorem subprod_data {ι : Type*} (s : Finset ι) (f : ι → K[X]) (t : ι → ℕ)
    (hf : ∀ i ∈ s, (f i).Monic ∧ (f i).coeff 0 ≠ 0) {c : K} (hc : c ≠ 0) (b : ℕ) :
    (C c * X ^ b * ∏ i ∈ s, f i ^ t i).natTrailingDegree = b ∧
    (C c * X ^ b * ∏ i ∈ s, f i ^ t i).natDegree = b + ∑ i ∈ s, t i * (f i).natDegree ∧
    (C c * X ^ b * ∏ i ∈ s, f i ^ t i).trailingCoeff = c * ∏ i ∈ s, (f i).coeff 0 ^ t i ∧
    (C c * X ^ b * ∏ i ∈ s, f i ^ t i).leadingCoeff = c := by
  set Q := ∏ i ∈ s, f i ^ t i with hQ
  have hQm : Q.Monic := monic_prod_of_monic _ _ fun i hi => (hf i hi).1.pow _
  have hQ0 : Q.coeff 0 = ∏ i ∈ s, (f i).coeff 0 ^ t i := by
    rw [hQ, coeff_zero_eq_eval_zero, eval_prod]
    exact Finset.prod_congr rfl fun i _ => by rw [eval_pow, coeff_zero_eq_eval_zero]
  have hQ0ne : Q.coeff 0 ≠ 0 := by
    rw [hQ0]; exact Finset.prod_ne_zero_iff.2 fun i hi => pow_ne_zero _ (hf i hi).2
  have hQdeg : Q.natDegree = ∑ i ∈ s, t i * (f i).natDegree := by
    rw [hQ, natDegree_prod_of_monic _ _ fun i hi => (hf i hi).1.pow _]
    exact Finset.sum_congr rfl fun i hi => by rw [(hf i hi).1.natDegree_pow]
  have hCQ : C c * Q ≠ 0 := mul_ne_zero (C_ne_zero.2 hc) hQm.ne_zero
  have hCQ0 : (C c * Q).natTrailingDegree = 0 := by
    rw [natTrailingDegree_eq_zero]; right; rw [coeff_C_mul]; exact mul_ne_zero hc hQ0ne
  have e : C c * X ^ b * Q = C c * Q * X ^ b := by ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e, natTrailingDegree_mul_X_pow hCQ, hCQ0, zero_add]
  · rw [e, natDegree_mul hCQ (pow_ne_zero _ X_ne_zero), natDegree_C_mul hc, natDegree_X_pow, hQdeg, add_comm]
  · rw [e, trailingCoeff, natTrailingDegree_mul_X_pow hCQ, hCQ0, coeff_mul_X_pow, coeff_C_mul, hQ0]
  · rw [e, leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_C, hQm.leadingCoeff, leadingCoeff_X_pow, mul_one,
      mul_one]

/-- A polynomial associated to `X^b ∏ fᵢ^tᵢ` is `C c · X^b ∏ fᵢ^tᵢ` with `c ≠ 0`. -/
theorem eq_C_mul_of_associated {d Q : K[X]} (h : Associated d Q) : ∃ c : K, c ≠ 0 ∧ d = C c * Q := by
  obtain ⟨u, hu⟩ := h.symm
  obtain ⟨r, hr, hru⟩ := Polynomial.isUnit_iff.1 u.isUnit
  refine ⟨r, hr.ne_zero, ?_⟩
  rw [← hu, hru, mul_comm]

namespace Expansion

variable {F : Type*} [Field F] [MulSemiringAction (Multiplicative ℕ) F] (D : Expansion F K)

/-- **The certificate's choice at one slope.**  If the edge polynomial of `P = Y G` at `γ` is
`c · X^a · ∏ fᵢ^eᵢ` (monic primes with `fᵢ(0) ≠ 0`, `c ≠ 0`), there are `tᵢ ≤ eᵢ` with
`len γ G = ∑ tᵢ deg fᵢ` and `(-1)^len · tc/lc (edge γ G) = ∏ ((-1)^(deg fᵢ) fᵢ(0))^tᵢ`. -/
theorem edge_choice {ι : Type*} [DecidableEq ι] {Y G : SkewPolynomial F} (hY : Y ≠ 0) (hG : G ≠ 0) (γ : ℤ)
    (s : Finset ι) (f : ι → K[X]) (e : ι → ℕ)
    (hf : ∀ i ∈ s, Prime (f i) ∧ (f i).Monic ∧ (f i).coeff 0 ≠ 0) {c : K} (hc : c ≠ 0) (a : ℕ)
    (hP : D.edge γ (Y * G) = C c * X ^ a * ∏ i ∈ s, f i ^ e i) :
    ∃ t : ι → ℕ, (∀ i ∈ s, t i ≤ e i) ∧ D.len γ G = ∑ i ∈ s, t i * (f i).natDegree ∧
      (-1) ^ D.len γ G * ((D.edge γ G).trailingCoeff / (D.edge γ G).leadingCoeff) =
        ∏ i ∈ s, ((-1) ^ (f i).natDegree * (f i).coeff 0) ^ t i := by
  have hdvd : D.edge γ G ∣ X ^ a * ∏ i ∈ s, f i ^ e i := by
    have h := D.edge_dvd γ hY hG
    rw [hP, mul_assoc] at h
    exact (IsUnit.dvd_mul_left (isUnit_C.2 (Ne.isUnit hc))).1 h
  obtain ⟨b, t, -, ht, hass⟩ := exists_assoc_subprod s f e (fun i hi => (hf i hi).1) a hdvd
  obtain ⟨c', hc', heq⟩ := eq_C_mul_of_associated hass
  rw [← mul_assoc] at heq
  obtain ⟨h1, h2, h3, h4⟩ := subprod_data s f t (fun i hi => (hf i hi).2) hc' b
  have hlen : D.len γ G = ∑ i ∈ s, t i * (f i).natDegree := by
    rw [len, hi, lo, heq, h1, h2]; omega
  refine ⟨t, ht, hlen, ?_⟩
  rw [heq, h3, h4, mul_div_cancel_left₀ _ hc', hlen]
  simp_rw [mul_pow]
  rw [Finset.prod_mul_distrib, ← Finset.prod_pow_eq_pow_sum]
  congr 1
  exact Finset.prod_congr rfl fun i _ => by rw [← pow_mul, mul_comm]

omit [MulSemiringAction (Multiplicative ℕ) F] in
lemma tauOf_congr {S : Finset ℤ} {ℓ ℓ' : ℤ → ℕ} (h : ∀ s ∈ S, ℓ s = ℓ' s) : tauOf S ℓ = tauOf S ℓ' := by
  unfold tauOf
  refine Finset.sum_congr rfl fun s hs => ?_
  have h2 : ∑ γ' ∈ S.filter (s < ·), ℓ γ' = ∑ γ' ∈ S.filter (s < ·), ℓ' γ' :=
    Finset.sum_congr rfl fun x hx => h x (Finset.mem_filter.1 hx).1
  rw [h2, h s hs]

/-- The edge length of `c · X^a · ∏ fᵢ^eᵢ` (with the data hypotheses) is `∑ eᵢ deg fᵢ`. -/
theorem len_of_edge_eq {ι : Type*} {P : SkewPolynomial F} (γ : ℤ) (s : Finset ι) (f : ι → K[X]) (e : ι → ℕ)
    (hf : ∀ i ∈ s, (f i).Monic ∧ (f i).coeff 0 ≠ 0) {c : K} (hc : c ≠ 0) (a : ℕ)
    (hP : D.edge γ P = C c * X ^ a * ∏ i ∈ s, f i ^ e i) : D.len γ P = ∑ i ∈ s, e i * (f i).natDegree := by
  obtain ⟨h1, h2, -, -⟩ := subprod_data s f e hf hc a
  rw [len, hi, lo, hP, h1, h2]; omega

/-- **S4 + S5: the complete candidate choice at one end** (`D = dg0` or `dgInf`).  The certificate lists entries
`i ∈ E` with slope `γ i`, a monic prime factor `f i` (`f i (0) ≠ 0`) and a multiplicity `e i`, and the edge polynomial
of `P` at each listed slope `s` is `c s · X^(a s) · ∏_{γ i = s} f i ^ e i` with `∑ e i deg f i = ord P`.  Then a right
factor `G` of exact order `m + 1` determines a choice `t ≤ e` of total degree `m + 1` whose root product and slope sum
are the leading constant and the order of `c_G = det C_G`:

  `lead (det C_G) = ∏_i ((-1)^(deg f i) f i (0))^(t i) · λ^(tauOf S ℓ)`,  `ord (det C_G) = ∑_i γ i · t i · deg f i`,

with `S = γ(E)` and `ℓ s = ∑_{γ i = s} t i deg f i`.  This is the certificate's `phi(S)` and `gamma(S)` (format 5.3;
at `∞` with slopes negated and `λ = g⁻¹`). -/
theorem exists_choice {ι : Type*} [DecidableEq ι] {P Y G : SkewPolynomial F} {n m : ℕ} (hP : ExactOrd P n)
    (hG : ExactOrd G (m + 1)) (hfac : P = Y * G) (E : Finset ι) (γ : ι → ℤ) (f : ι → K[X]) (e : ι → ℕ)
    (hf : ∀ i ∈ E, Prime (f i) ∧ (f i).Monic ∧ (f i).coeff 0 ≠ 0) (c : ℤ → K) (a : ℤ → ℕ)
    (hc : ∀ s ∈ E.image γ, c s ≠ 0)
    (hedge : ∀ s ∈ E.image γ, D.edge s P = C (c s) * X ^ (a s) * ∏ i ∈ E.filter (γ · = s), f i ^ e i)
    (hn : ∑ i ∈ E, e i * (f i).natDegree = n) :
    ∃ t : ι → ℕ, (∀ i ∈ E, t i ≤ e i) ∧ ∑ i ∈ E, t i * (f i).natDegree = m + 1 ∧
      (∀ s ∈ E.image γ, D.len s G = ∑ i ∈ E.filter (γ · = s), t i * (f i).natDegree) ∧
      ∑ s ∈ E.image γ, D.len s G = m + 1 ∧
      D.lead (DCurv.comp G (m + 1)).det =
        (∏ i ∈ E, ((-1) ^ (f i).natDegree * (f i).coeff 0) ^ t i) *
          D.lam ^ tauOf (E.image γ) (fun s => ∑ i ∈ E.filter (γ · = s), t i * (f i).natDegree) ∧
      D.ord (DCurv.comp G (m + 1)).det = ∑ i ∈ E, γ i * ((t i * (f i).natDegree : ℕ) : ℤ) := by
  classical
  have hY : Y ≠ 0 := by rintro rfl; rw [zero_mul] at hfac; exact hP.ne_zero hfac
  have hG0 := hG.ne_zero
  set S := E.image γ with hSdef
  have hmaps : ∀ i ∈ E, γ i ∈ S := fun i hi => Finset.mem_image_of_mem γ hi
  -- the edge lengths of `P` along `S` add up to `n`
  have hS : ∑ s ∈ S, D.len s P = n := by
    rw [← hn, ← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun s hs => ?_
    exact D.len_of_edge_eq s _ f e (fun i hi => (hf i (Finset.mem_filter.1 hi).1).2) (hc s hs) (a s) (hedge s hs)
  obtain ⟨-, hSG, -, -, hlead, hord⟩ := D.rightFactor_edges hP hG hfac S hS
  -- one choice per slope
  have hch : ∀ s : ℤ, ∃ t : ι → ℕ, s ∈ S → (∀ i ∈ E.filter (γ · = s), t i ≤ e i) ∧
      D.len s G = ∑ i ∈ E.filter (γ · = s), t i * (f i).natDegree ∧
      (-1) ^ D.len s G * ((D.edge s G).trailingCoeff / (D.edge s G).leadingCoeff) =
        ∏ i ∈ E.filter (γ · = s), ((-1) ^ (f i).natDegree * (f i).coeff 0) ^ t i := by
    intro s
    by_cases hs : s ∈ S
    · obtain ⟨t, h1, h2, h3⟩ := D.edge_choice hY hG0 s (E.filter (γ · = s)) f e
        (fun i hi => hf i (Finset.mem_filter.1 hi).1) (hc s hs) (a s) (hfac ▸ hedge s hs)
      exact ⟨t, fun _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨fun _ => 0, fun h => absurd h hs⟩
  choose T hT using hch
  set t : ι → ℕ := fun i => T (γ i) i with htdef
  have hfib : ∀ s ∈ S, ∀ i ∈ E.filter (γ · = s), t i = T s i := fun s _ i hi => by
    rw [htdef]; simp only; rw [(Finset.mem_filter.1 hi).2]
  have hlen : ∀ s ∈ S, D.len s G = ∑ i ∈ E.filter (γ · = s), t i * (f i).natDegree := fun s hs => by
    rw [(hT s hs).2.1]; exact Finset.sum_congr rfl fun i hi => by rw [hfib s hs i hi]
  refine ⟨t, fun i hi => ?_, ?_, hlen, hSG, ?_, ?_⟩
  · have := (hT (γ i) (hmaps i hi)).1 i (Finset.mem_filter.2 ⟨hi, rfl⟩)
    simpa [htdef] using this
  · rw [← Finset.sum_fiberwise_of_maps_to hmaps, ← hSG]
    exact Finset.sum_congr rfl fun s hs => (hlen s hs).symm
  · rw [hlead]
    congr 1
    · rw [← Finset.prod_fiberwise_of_maps_to hmaps]
      refine Finset.prod_congr rfl fun s hs => ?_
      rw [(hT s hs).2.2]
      exact Finset.prod_congr rfl fun i hi => by rw [hfib s hs i hi]
    · exact congrArg _ (tauOf_congr hlen)
  · rw [hord, ← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [hlen s hs, Nat.cast_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2]

end Expansion

/-- `τ` at `∞` in the certificate's convention: slopes sorted increasingly, the edge at `γ` starting at
`∑_{γ' < γ} ℓ γ'`. -/
def tauInf (S : Finset ℤ) (ℓ : ℤ → ℕ) : ℤ :=
  ∑ γ ∈ S, γ * ((((∑ γ' ∈ S.filter (· < γ), ℓ γ') + ℓ γ).choose 2 : ℕ) - ((∑ γ' ∈ S.filter (· < γ), ℓ γ').choose 2 : ℕ) : ℤ)

/-- The expansion at `∞` works with the negated slopes: `tauOf (-S) ℓ(-·) = -tauInf S ℓ`, so
`(g⁻¹)^(tauOf …) = g^(tauInf …)`, the certificate's `g^τ∞`. -/
theorem tauOf_neg (S : Finset ℤ) (ℓ : ℤ → ℕ) :
    Expansion.tauOf (S.image (fun s => -s)) (fun s => ℓ (-s)) = -tauInf S ℓ := by
  have hinj : Set.InjOn (fun s : ℤ => -s) S := fun a _ b _ h => by simpa using h
  unfold Expansion.tauOf tauInf
  rw [Finset.sum_image hinj, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun γ hγ => ?_
  have hf : (S.image (fun s => -s)).filter (-γ < ·) = (S.filter (· < γ)).image (fun s => -s) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_image]; constructor
    · rintro ⟨⟨y, hy, rfl⟩, h⟩; exact ⟨y, ⟨hy, by omega⟩, rfl⟩
    · rintro ⟨y, ⟨hy, h⟩, rfl⟩; exact ⟨⟨y, hy, rfl⟩, by omega⟩
  have hinj' : Set.InjOn (fun s : ℤ => -s) (S.filter (· < γ)) := fun a _ b _ h => by simpa using h
  rw [hf, Finset.sum_image hinj']
  simp only [neg_neg]
  ring

end JonesRec.Ore.Sys
