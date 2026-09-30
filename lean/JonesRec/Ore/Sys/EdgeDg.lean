import JonesRec.Ore.Sys.EdgeFac
import JonesRec.Ore.Sys.EdgeInst
import JonesRec.Ore.Sys.Local
import JonesRec.Ore.Sys.Trop

/-!
# The system route: the interface of S4 to S6 and S8 (hull of a choice; valuations; certificate-form theorems)

* **The hull of a slope choice** (`hullN`, `hullNInf`): with the slopes of a choice sorted decreasingly (at `0`) and
  repeated `ℓ γ` times, `hullN S ℓ l = -∑_{j<l} srt[j]` is exactly the certificate's tropical `N` (format §5.4,
  `trop(gammas, at_inf = false)`); `hullNInf` is the certificate's `N` at `∞` (slopes increasing, `N ↦ -N`), and
  `hullN_neg` converts Lean's slopes at `∞` (`-γ`) to it.
* `Expansion.ord_coeff_ge_hull`: the Newton polygon of a right factor lies above the hull of its own edge lengths,
  `ord (g_l) - ord (g_k) ≥ N(l) - N(k)`: **S6's hypothesis `hN`**.
* Bridges from the Laurent expansions to the num/denom invariants (`exp0_ord_eq`, `exp0_lead_eq`, `expInf_lead_eq`,
  and `expInf_ord_eq_neg_intDegree` in `EdgeInst`), and to Mathlib's valuations (`exp0_low_iff`: the `X`-adic
  valuation; `expInf_val_le`: `RatFunc.inftyValuation`).
* **Certificate-form headlines** **`edgeData0`**, **`edgeDataInf`**: a right factor `G` of exact order `m + 1` of `P` picks
  a choice `t ≤ mult` of total degree `m + 1` from the certificate's edge factorisation of `P`, and then the order,
  the leading coefficient of `c_G = det C_G` and the hull bound on `g_l / g_k` are those of the choice, at `0` and
  at `∞` (in the certificate's slope convention there).
* **`hullN_eq_hull0`**, **`hullNInf_eq_hullInf`** (M4, new at landing): `hullN S ℓ` is `Sys/Trop.lean`'s
  kernel-computable `hull0 γs` for any list `γs` of the slopes (`γ ∈ S` repeated `ℓ γ` times, any order; stated by
  counts), and likewise at `∞`; so the certificate's dual certificates, checked against `hull0`/`hullInf`, are dual
  certificates against S4's hull.  Via `take_sum_eq_neg_hullN` (a decreasingly sorted slope list's prefix sums).
* `prime_of_linear` (M5, new at landing): a monic linear polynomial is prime (S4's `hf` for linear edge factors).

**Headlines** (namespace `JonesRec.Ore.Sys`): `loOf`, **`hullN`**, `loInf`, **`hullNInf`**, `chLen`, `exists_slot`,
`hull_diff`, `hullN_neg`, `Expansion.ord_coeff_ge_hull`, `Expansion.low_div_hull`, `exp0_ord_eq`, `exp0_lead_eq`,
`expInf_ord_eq`, `expInf_lead_eq`, `exp0_low_iff`, `expInf_val_le`, **`edgeData0`**, **`edgeDataInf`**,
**`hullN_eq_hull0`**, **`hullNInf_eq_hullInf`**, `prime_of_linear`.

Landed from the L7 pilot S4 (`EdgeDg.lean`) plus the two additions above (`import Sys.Trop` for `hull0`); the only
change to the pilot's code is that the pilot's `toRat_ne_zero'` is replaced by
`Sys/Local.lean`'s `toRat_ne_zero` (with one `have` fixing the form of a hypothesis for `omega`).
-/

namespace JonesRec.Ore.Sys

open Polynomial JonesRec.Ore JonesRec.Ore.DCurv Multiplicative WithZero

/-! ## The hull of a slope choice -/

/-- Where the edge at `γ` starts, the slopes sorted decreasingly: `∑_{γ' ∈ S, γ' > γ} ℓ γ'`. -/
def loOf (S : Finset ℤ) (ℓ : ℤ → ℕ) (γ : ℤ) : ℕ := ∑ γ' ∈ S.filter (γ < ·), ℓ γ'

/-- **The hull at `0`**: `N(l) = -∑_{j<l} srt[j]`, where `srt` lists the slopes `γ ∈ S` sorted decreasingly, each
repeated `ℓ γ` times (the certificate's `N`: `N[0] = 0`, `N[i+1] = N[i] - srt[i]`). -/
def hullN (S : Finset ℤ) (ℓ : ℤ → ℕ) (l : ℕ) : ℤ :=
  -∑ γ ∈ S, γ * ((min (l - loOf S ℓ γ) (ℓ γ) : ℕ) : ℤ)

/-- Where the edge at `γ` starts, the slopes sorted increasingly: `∑_{γ' ∈ S, γ' < γ} ℓ γ'`. -/
def loInf (S : Finset ℤ) (ℓ : ℤ → ℕ) (γ : ℤ) : ℕ := ∑ γ' ∈ S.filter (· < γ), ℓ γ'

/-- **The hull at `∞`** in the certificate's convention: `N(l) = ∑_{j<l} srt[j]` with `srt` sorted increasingly
(the certificate's `N` at `∞` after `N ↦ -N`). -/
def hullNInf (S : Finset ℤ) (ℓ : ℤ → ℕ) (l : ℕ) : ℤ :=
  ∑ γ ∈ S, γ * ((min (l - loInf S ℓ γ) (ℓ γ) : ℕ) : ℤ)

/-- The lengths along a choice `t` of the certificate entries `E` (slope `γ i`, factor `f i`). -/
def chLen {ι : Type*} (E : Finset ι) (γ : ι → ℤ) (f : ι → Polynomial ℚ) (t : ι → ℕ) (s : ℤ) : ℕ :=
  ∑ i ∈ E.filter (γ · = s), t i * (f i).natDegree

lemma loOf_congr {S : Finset ℤ} {ℓ ℓ' : ℤ → ℕ} (h : ∀ s ∈ S, ℓ s = ℓ' s) (γ : ℤ) :
    loOf S ℓ γ = loOf S ℓ' γ :=
  Finset.sum_congr rfl fun x hx => h x (Finset.mem_filter.1 hx).1

lemma hullN_congr {S : Finset ℤ} {ℓ ℓ' : ℤ → ℕ} (h : ∀ s ∈ S, ℓ s = ℓ' s) (l : ℕ) :
    hullN S ℓ l = hullN S ℓ' l := by
  unfold hullN
  rw [neg_inj]
  exact Finset.sum_congr rfl fun γ hγ => by rw [loOf_congr h γ, h γ hγ]

lemma sum_filter_le_eq {M : Type*} [AddCommMonoid M] {S : Finset ℤ} {γ : ℤ} (hγ : γ ∈ S) (f : ℤ → M) :
    ∑ x ∈ S.filter (γ ≤ ·), f x = ∑ x ∈ S.filter (γ < ·), f x + f γ := by
  have e : S.filter (γ ≤ ·) = insert γ (S.filter (γ < ·)) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_insert]; constructor
    · rintro ⟨hx, h⟩
      rcases eq_or_lt_of_le h with rfl | h
      · exact Or.inl rfl
      · exact Or.inr ⟨hx, h⟩
    · rintro (rfl | ⟨hx, h⟩)
      · exact ⟨hγ, le_rfl⟩
      · exact ⟨hx, h.le⟩
  rw [e, Finset.sum_insert (fun h => lt_irrefl γ (Finset.mem_filter.1 h).2), add_comm]

/-- `∑_S = ∑_{> γ} + (γ) + ∑_{< γ}`. -/
lemma sum_split3 {M : Type*} [AddCommMonoid M] {S : Finset ℤ} {γ : ℤ} (hγ : γ ∈ S) (f : ℤ → M) :
    ∑ x ∈ S, f x = ∑ x ∈ S.filter (γ < ·), f x + f γ + ∑ x ∈ S.filter (· < γ), f x := by
  have e : S.filter (fun x => ¬ x < γ) = S.filter (γ ≤ ·) := Finset.filter_congr fun x _ => not_lt
  rw [← sum_filter_le_eq hγ, ← e, add_comm, Finset.sum_filter_add_sum_filter_not]

lemma lo_add_eq {S : Finset ℤ} (ℓ : ℤ → ℕ) {γ : ℤ} (hγ : γ ∈ S) :
    loOf S ℓ γ + ℓ γ = ∑ x ∈ S.filter (γ ≤ ·), ℓ x := by
  rw [sum_filter_le_eq hγ]; rfl

lemma lo_add_le_sum {S : Finset ℤ} (ℓ : ℤ → ℕ) {γ : ℤ} (hγ : γ ∈ S) : loOf S ℓ γ + ℓ γ ≤ ∑ x ∈ S, ℓ x := by
  rw [lo_add_eq ℓ hγ]; exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

lemma lo_add_le_of_lt {S : Finset ℤ} (ℓ : ℤ → ℕ) {γ γ' : ℤ} (hγ : γ ∈ S) (h : γ' < γ) :
    loOf S ℓ γ + ℓ γ ≤ loOf S ℓ γ' := by
  rw [lo_add_eq ℓ hγ]
  refine Finset.sum_le_sum_of_subset fun x hx => ?_
  rw [Finset.mem_filter] at hx ⊢
  exact ⟨hx.1, lt_of_lt_of_le h hx.2⟩

/-- **The slots tile `[0, ∑ ℓ)`**: every `l < ∑ ℓ` lies in the edge of some `γ ∈ S`. -/
theorem exists_slot (ℓ : ℤ → ℕ) (S : Finset ℤ) :
    ∀ l : ℕ, l < ∑ γ ∈ S, ℓ γ → ∃ γ ∈ S, loOf S ℓ γ ≤ l ∧ l < loOf S ℓ γ + ℓ γ := by
  induction S using Finset.induction_on_max with
  | empty => intro l hl; simp at hl
  | insert c S hlt ih =>
    intro l hl
    have hcS : c ∉ S := fun h => lt_irrefl c (hlt c h)
    have hlo_c : loOf (insert c S) ℓ c = 0 := by
      unfold loOf
      refine Finset.sum_eq_zero fun x hx => ?_
      rw [Finset.mem_filter, Finset.mem_insert] at hx
      rcases hx with ⟨rfl | hx, h⟩
      · exact absurd h (lt_irrefl _)
      · exact absurd h (not_lt.2 (hlt x hx).le)
    have hlo_S : ∀ γ ∈ S, loOf (insert c S) ℓ γ = ℓ c + loOf S ℓ γ := fun γ hγ => by
      unfold loOf
      rw [Finset.filter_insert, if_pos (hlt γ hγ),
        Finset.sum_insert (fun h => hcS (Finset.mem_filter.1 h).1)]
    rw [Finset.sum_insert hcS] at hl
    by_cases hlc : l < ℓ c
    · exact ⟨c, Finset.mem_insert_self c S, by rw [hlo_c]; omega, by rw [hlo_c]; omega⟩
    · obtain ⟨γ, hγ, h1, h2⟩ := ih (l - ℓ c) (by omega)
      refine ⟨γ, Finset.mem_insert_of_mem hγ, ?_, ?_⟩ <;> rw [hlo_S γ hγ] <;> omega

/-- **The hull is the supporting line of the edge containing `l`.** -/
theorem hull_diff (S : Finset ℤ) (ℓ : ℤ → ℕ) {γs : ℤ} (hγs : γs ∈ S) {l : ℕ} (h1 : loOf S ℓ γs ≤ l)
    (h2 : l < loOf S ℓ γs + ℓ γs) (k : ℕ) (hk : ∑ γ ∈ S, ℓ γ = k) :
    hullN S ℓ l - hullN S ℓ k = γs * ((k : ℤ) - l) - ∑ γ' ∈ S.filter (· < γs), (γs - γ') * (ℓ γ' : ℤ) := by
  have hL : hullN S ℓ l - hullN S ℓ k =
      ∑ γ ∈ S, γ * ((ℓ γ : ℤ) - ((min (l - loOf S ℓ γ) (ℓ γ) : ℕ) : ℤ)) := by
    unfold hullN
    rw [neg_sub_neg, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun γ hγ => ?_
    have := lo_add_le_sum ℓ hγ
    rw [hk] at this
    rw [min_eq_right (show ℓ γ ≤ k - loOf S ℓ γ by omega)]
    ring
  have hA : ∑ γ ∈ S.filter (γs < ·), γ * ((ℓ γ : ℤ) - ((min (l - loOf S ℓ γ) (ℓ γ) : ℕ) : ℤ)) = 0 := by
    refine Finset.sum_eq_zero fun γ hγ => ?_
    obtain ⟨hγS, hlt⟩ := Finset.mem_filter.1 hγ
    have := lo_add_le_of_lt ℓ hγS hlt
    rw [min_eq_right (show ℓ γ ≤ l - loOf S ℓ γ by omega)]
    ring
  have hB : ∑ γ ∈ S.filter (· < γs), γ * ((ℓ γ : ℤ) - ((min (l - loOf S ℓ γ) (ℓ γ) : ℕ) : ℤ)) =
      ∑ γ ∈ S.filter (· < γs), γ * (ℓ γ : ℤ) := by
    refine Finset.sum_congr rfl fun γ hγ => ?_
    obtain ⟨-, hlt⟩ := Finset.mem_filter.1 hγ
    have := lo_add_le_of_lt ℓ hγs hlt
    rw [show l - loOf S ℓ γ = 0 by omega, Nat.zero_min, Nat.cast_zero, sub_zero]
  have hC : ((min (l - loOf S ℓ γs) (ℓ γs) : ℕ) : ℤ) = (l : ℤ) - loOf S ℓ γs := by
    rw [min_eq_left (show l - loOf S ℓ γs ≤ ℓ γs by omega), Nat.cast_sub h1]
  have hk' : (k : ℤ) = loOf S ℓ γs + ℓ γs + ∑ γ ∈ S.filter (· < γs), (ℓ γ : ℤ) := by
    rw [← hk, Nat.cast_sum, sum_split3 hγs, loOf, Nat.cast_sum]
  have hD : ∑ γ' ∈ S.filter (· < γs), (γs - γ') * (ℓ γ' : ℤ) =
      γs * ∑ γ' ∈ S.filter (· < γs), (ℓ γ' : ℤ) - ∑ γ' ∈ S.filter (· < γs), γ' * (ℓ γ' : ℤ) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hL, sum_split3 hγs, hA, hB, hC, hk', hD]
  ring

/-! ## The hull at `∞`: Lean's slopes `-γ` against the certificate's convention -/

lemma loOf_neg (S : Finset ℤ) (ℓ : ℤ → ℕ) (γ : ℤ) :
    loOf (S.image (fun s => -s)) (fun s => ℓ (-s)) (-γ) = loInf S ℓ γ := by
  have hf : (S.image (fun s => -s)).filter (-γ < ·) = (S.filter (· < γ)).image (fun s => -s) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_image]; constructor
    · rintro ⟨⟨y, hy, rfl⟩, h⟩; exact ⟨y, ⟨hy, by omega⟩, rfl⟩
    · rintro ⟨y, ⟨hy, h⟩, rfl⟩; exact ⟨⟨y, hy, rfl⟩, by omega⟩
  have hinj : Set.InjOn (fun s : ℤ => -s) (S.filter (· < γ)) := fun a _ b _ h => by simpa using h
  unfold loOf loInf
  rw [hf, Finset.sum_image hinj]
  simp only [neg_neg]

/-- `hullN` with Lean's slopes at `∞` (negated) is the certificate's `hullNInf`. -/
theorem hullN_neg (S : Finset ℤ) (ℓ : ℤ → ℕ) (l : ℕ) :
    hullN (S.image (fun s => -s)) (fun s => ℓ (-s)) l = hullNInf S ℓ l := by
  have hinj : Set.InjOn (fun s : ℤ => -s) S := fun a _ b _ h => by simpa using h
  unfold hullN hullNInf
  rw [Finset.sum_image hinj, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [loOf_neg]
  beta_reduce
  rw [neg_neg]
  ring

/-! ## S6's input: the Newton polygon of a right factor lies above the hull -/

namespace Expansion

variable {F K : Type*} [Field F] [Field K] [MulSemiringAction (Multiplicative ℕ) F] (D : Expansion F K)

/-- **The hull bound** (S6's `hN`): if the edges of `G` (exact order `k`) along `S` have total length `k`, then
for every `l ≤ k` with `g_l ≠ 0`, `ord (g_l) - ord (g_k) ≥ N(l) - N(k)`, `N = hullN S (len · G)`. -/
theorem ord_coeff_ge_hull {G : SkewPolynomial F} {k : ℕ} (hG : ExactOrd G k) (S : Finset ℤ)
    (hS : ∑ γ ∈ S, D.len γ G = k) {l : ℕ} (hlk : l ≤ k) (hl : G.coeff l ≠ 0) :
    hullN S (D.len · G) l - hullN S (D.len · G) k ≤ D.ord (G.coeff l) - D.ord (G.coeff k) := by
  rcases eq_or_lt_of_le hlk with rfl | hlt
  · simp
  obtain ⟨γs, hγs, h1, h2⟩ := exists_slot (D.len · G) S l (lt_of_lt_of_eq hlt hS.symm)
  have key := D.ord_coeff_ge hG S hS hγs hl
  have hd := hull_diff S (D.len · G) hγs h1 h2 k hS
  calc hullN S (D.len · G) l - hullN S (D.len · G) k = _ := hd
    _ ≤ _ := key

/-- The hull bound for the quotient `g_l / g_k` (any `l ≤ k`; trivially true at `g_l = 0`), as a `Low`. -/
theorem low_div_hull {G : SkewPolynomial F} {k : ℕ} (hG : ExactOrd G k) (S : Finset ℤ)
    (hS : ∑ γ ∈ S, D.len γ G = k) {l : ℕ} (hlk : l ≤ k) :
    D.Low (G.coeff l / G.coeff k) (hullN S (D.len · G) l - hullN S (D.len · G) k) := by
  by_cases hl : G.coeff l = 0
  · rw [hl, zero_div]; exact low_zero _
  have hk : G.coeff k ≠ 0 := hG.2
  refine (D.low_ord _).mono ?_
  rw [D.ord_div hl hk]
  exact D.ord_coeff_ge_hull hG S hS hlk hl

end Expansion

/-! ## Bridges: the expansions against num/denom and against Mathlib's valuations -/

section Bridges

variable {K : Type*} [Field K] (q : K) (hq : q ≠ 0)

lemma ofRat_num_div_denom (c : RatFunc K) :
    QRat.ofRat q c = QRat.ofRat q (algebraMap (Polynomial K) (RatFunc K) c.num) /
      QRat.ofRat q (algebraMap (Polynomial K) (RatFunc K) c.denom) := by
  rw [← map_div₀, RatFunc.num_div_denom]

lemma ofRat_poly_ne_zero {p : Polynomial K} (hp : p ≠ 0) :
    QRat.ofRat q (algebraMap (Polynomial K) (RatFunc K) p) ≠ 0 :=
  (map_ne_zero_iff _ (QRat.ofRat q).injective).2 ((map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).2 hp)

/-- At `0`, the order is `ord (num) - ord (denom)` (S8's `ord0`). -/
theorem exp0_ord_eq {c : QRat K q} (hc : c ≠ 0) :
    (exp0 q hq).ord c = (((QRat.ofRat q).symm c).num.natTrailingDegree : ℤ) -
      ((QRat.ofRat q).symm c).denom.natTrailingDegree := by
  set r := (QRat.ofRat q).symm c with hr
  have hr0 : r ≠ 0 := toRat_ne_zero hc
  have e : c = QRat.ofRat q r := by rw [hr, RingEquiv.apply_symm_apply]
  rw [e, ofRat_num_div_denom, (exp0 q hq).ord_div (ofRat_poly_ne_zero q (RatFunc.num_ne_zero hr0))
      (ofRat_poly_ne_zero q (RatFunc.denom_ne_zero r)),
    (Expansion.exp0_ord_poly q hq (RatFunc.num_ne_zero hr0)).1,
    (Expansion.exp0_ord_poly q hq (RatFunc.denom_ne_zero r)).1]

/-- At `0`, the leading coefficient is `tc (num) / tc (denom)` (S8's `lead0`). -/
theorem exp0_lead_eq (c : QRat K q) :
    (exp0 q hq).lead c = ((QRat.ofRat q).symm c).num.trailingCoeff /
      ((QRat.ofRat q).symm c).denom.trailingCoeff := by
  by_cases hc : c = 0
  · subst hc; simp
  set r := (QRat.ofRat q).symm c with hr
  have hr0 : r ≠ 0 := toRat_ne_zero hc
  have e : c = QRat.ofRat q r := by rw [hr, RingEquiv.apply_symm_apply]
  rw [e, ofRat_num_div_denom, Expansion.lead_div,
    (Expansion.exp0_ord_poly q hq (RatFunc.num_ne_zero hr0)).2,
    (Expansion.exp0_ord_poly q hq (RatFunc.denom_ne_zero r)).2]

/-- At `∞`, the order is `-intDegree` (S8's `degInf` is `intDegree`). -/
theorem expInf_ord_eq {c : QRat K q} (hc : c ≠ 0) :
    (expInf q hq).ord c = -((QRat.ofRat q).symm c).intDegree := by
  have e : c = QRat.ofRat q ((QRat.ofRat q).symm c) := by rw [RingEquiv.apply_symm_apply]
  conv_lhs => rw [e]
  exact Expansion.expInf_ord_eq_neg_intDegree q hq (toRat_ne_zero hc)

/-- At `∞`, the leading coefficient is `lc (num) / lc (denom)` (S8's `leadInf`). -/
theorem expInf_lead_eq (c : QRat K q) :
    (expInf q hq).lead c = ((QRat.ofRat q).symm c).num.leadingCoeff /
      ((QRat.ofRat q).symm c).denom.leadingCoeff := by
  by_cases hc : c = 0
  · subst hc; simp
  set r := (QRat.ofRat q).symm c with hr
  have hr0 : r ≠ 0 := toRat_ne_zero hc
  have e : c = QRat.ofRat q r := by rw [hr, RingEquiv.apply_symm_apply]
  rw [e, ofRat_num_div_denom, Expansion.lead_div,
    (Expansion.expInf_ord_poly q hq (RatFunc.num_ne_zero hr0)).2,
    (Expansion.expInf_ord_poly q hq (RatFunc.denom_ne_zero r)).2]

/-- **`Low` at `0` is the `X`-adic valuation** (S6's `v0 g = onQ g ((idealX ℚ).valuation _)`):
`Low a D ↔ v_X (a) ≤ exp (-D)`. -/
theorem exp0_low_iff (a : QRat K q) (D : ℤ) :
    (exp0 q hq).Low a D ↔ (Polynomial.idealX K).valuation (RatFunc K) ((QRat.ofRat q).symm a) ≤ exp (-D) := by
  have h := RatFunc.valuation_eq_LaurentSeries_valuation K ((QRat.ofRat q).symm a)
  rw [show (Polynomial.idealX K).valuation (RatFunc K) ((QRat.ofRat q).symm a) =
    RatFunc.polynomialValuationX K ((QRat.ofRat q).symm a) from rfl, h,
    ← LaurentSeries.valuation_def, LaurentSeries.valuation_le_iff_coeff_lt_eq_zero]
  rfl

/-- **The valuation at `∞` from an order bound** (S6's `vInf g = onQ g (inftyValuation ℚ)`):
`ord a ≥ D` (at `∞`, `ord = -deg`) gives `v_∞ (a) ≤ exp (-D)`. -/
theorem expInf_val_le [DecidableEq (RatFunc K)] {a : QRat K q} {D : ℤ} (h : (expInf q hq).Low a D) :
    RatFunc.inftyValuation K ((QRat.ofRat q).symm a) ≤ exp (-D) := by
  by_cases ha : a = 0
  · subst ha; rw [map_zero, map_zero]; exact zero_le
  have hle := Expansion.le_ord_of_low ha h
  rw [expInf_ord_eq q hq ha] at hle
  have ha' : (QRat.ofRat q).symm a ≠ 0 := toRat_ne_zero ha
  rw [RatFunc.inftyValuation_apply, RatFunc.inftyValuation_of_nonzero _ ha', exp_le_exp]
  omega

end Bridges

/-! ## The certificate-form headlines at `0` and at `∞` (over `ℚ`, `q = g`) -/

section Cert

variable {q : ℚ} (hq : q ≠ 0)

/-- **S4 + S5 at `x = 0`, certificate form.**  The certificate lists entries `i ∈ E` (`roots0`) with slope `γ i`, a
monic prime factor `f i` (`f i (0) ≠ 0`) and multiplicity `e i`; the edge polynomial of `P` at each listed slope
`s` is `c s · X^(a s) · ∏_{γ i = s} f i ^ e i`, and `∑ e i deg f i = ord P`.  A right factor `G` of exact order
`m + 1` then determines a choice `t ≤ e` of total degree `m + 1` (an `S0` of the certificate) with, for
`c_G = det C_G` written `num / denom`:
* `ord₀ c_G = gamma(S0) = ∑ γ i t i deg f i`;
* `lead₀ c_G = phi(S0) = ∏ ((-1)^(deg f i) f i (0))^(t i) · q^τ₀`, `τ₀ = tauOf` (slopes decreasing);
* S6's hull hypothesis: `v_X (g_l / g_(m+1)) ≤ exp (-(N l - N (m+1)))` for all `l ≤ m + 1`, `N = hullN` of the
  choice (the certificate's tropical `N` for `S0`). -/
theorem edgeData0 {P Y G : QWeyl ℚ q} {n m : ℕ} (hP : ExactOrd P n) (hG : ExactOrd G (m + 1))
    (hfac : P = Y * G) {ι : Type*} [DecidableEq ι] (E : Finset ι) (γ : ι → ℤ) (f : ι → Polynomial ℚ)
    (e : ι → ℕ) (hf : ∀ i ∈ E, Prime (f i) ∧ (f i).Monic ∧ (f i).coeff 0 ≠ 0) (c : ℤ → ℚ) (a : ℤ → ℕ)
    (hc : ∀ s ∈ E.image γ, c s ≠ 0)
    (hedge : ∀ s ∈ E.image γ,
      (exp0 q hq).edge s P = C (c s) * X ^ (a s) * ∏ i ∈ E.filter (γ · = s), f i ^ e i)
    (hn : ∑ i ∈ E, e i * (f i).natDegree = n) :
    ∃ t : ι → ℕ, (∀ i ∈ E, t i ≤ e i) ∧ ∑ i ∈ E, t i * (f i).natDegree = m + 1 ∧
      (((QRat.ofRat q).symm (comp G (m + 1)).det).num.natTrailingDegree : ℤ) -
          ((QRat.ofRat q).symm (comp G (m + 1)).det).denom.natTrailingDegree =
        ∑ i ∈ E, γ i * ((t i * (f i).natDegree : ℕ) : ℤ) ∧
      ((QRat.ofRat q).symm (comp G (m + 1)).det).num.trailingCoeff /
          ((QRat.ofRat q).symm (comp G (m + 1)).det).denom.trailingCoeff =
        (∏ i ∈ E, ((-1) ^ (f i).natDegree * (f i).coeff 0) ^ t i) * q ^ Expansion.tauOf (E.image γ) (chLen E γ f t) ∧
      ∀ l ≤ m + 1, (Polynomial.idealX ℚ).valuation (RatFunc ℚ) ((QRat.ofRat q).symm (G.coeff l / G.coeff (m + 1))) ≤
        exp (-(hullN (E.image γ) (chLen E γ f t) l - hullN (E.image γ) (chLen E γ f t) (m + 1))) := by
  obtain ⟨t, ht, htot, hlen, hSG, hlead, hord⟩ :=
    (exp0 q hq).exists_choice hP hG hfac E γ f e hf c a hc hedge hn
  have hcdet : (comp G (m + 1)).det ≠ 0 := by
    have h0 : G.coeff 0 ≠ 0 := ((exp0 q hq).lead_ord_det_comp hG (E.image γ) hSG).1
    rw [det_comp]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) (div_ne_zero h0 hG.2)
  refine ⟨t, ht, htot, ?_, ?_, fun l hl => ?_⟩
  · rw [← exp0_ord_eq q hq hcdet, hord]
  · rw [← exp0_lead_eq q hq, hlead]; try rfl
  · have hlow := (exp0 q hq).low_div_hull hG (E.image γ) hSG hl
    rw [hullN_congr hlen, hullN_congr hlen] at hlow
    exact (exp0_low_iff q hq _ _).1 hlow

/-- **S4 + S5 at `x = ∞`, certificate form** (slopes as in the certificate's `rootsoo`: `γ i` is the certificate's
slope, Lean's expansion in `1/x` uses `-γ i`, and `λ = q⁻¹`).  The edge polynomial of `P` in `1/x` at Lean slope
`-s` is `c s · X^(a s) · ∏_{γ i = s} f i ^ e i`, `∑ e i deg f i = ord P`.  A right factor `G` of exact order
`m + 1` determines a choice `t ≤ e` of total degree `m + 1` (an `S∞`) with:
* `deg c_G = gamma(S∞) = ∑ γ i t i deg f i` (`intDegree`);
* `lc c_G = phi(S∞) = ∏ ((-1)^(deg f i) f i (0))^(t i) · q^τ∞`, `τ∞ = tauInf` (slopes increasing);
* S6's hull hypothesis at `∞`: `v_∞ (g_l / g_(m+1)) ≤ exp (-(N l - N (m+1)))`, `N = hullNInf` of the choice. -/
theorem edgeDataInf [DecidableEq (RatFunc ℚ)] {P Y G : QWeyl ℚ q} {n m : ℕ} (hP : ExactOrd P n)
    (hG : ExactOrd G (m + 1)) (hfac : P = Y * G) {ι : Type*} [DecidableEq ι] (E : Finset ι) (γ : ι → ℤ)
    (f : ι → Polynomial ℚ) (e : ι → ℕ) (hf : ∀ i ∈ E, Prime (f i) ∧ (f i).Monic ∧ (f i).coeff 0 ≠ 0)
    (c : ℤ → ℚ) (a : ℤ → ℕ) (hc : ∀ s ∈ E.image γ, c s ≠ 0)
    (hedge : ∀ s ∈ E.image γ,
      (expInf q hq).edge (-s) P = C (c s) * X ^ (a s) * ∏ i ∈ E.filter (γ · = s), f i ^ e i)
    (hn : ∑ i ∈ E, e i * (f i).natDegree = n) :
    ∃ t : ι → ℕ, (∀ i ∈ E, t i ≤ e i) ∧ ∑ i ∈ E, t i * (f i).natDegree = m + 1 ∧
      ((QRat.ofRat q).symm (comp G (m + 1)).det).intDegree = ∑ i ∈ E, γ i * ((t i * (f i).natDegree : ℕ) : ℤ) ∧
      ((QRat.ofRat q).symm (comp G (m + 1)).det).num.leadingCoeff /
          ((QRat.ofRat q).symm (comp G (m + 1)).det).denom.leadingCoeff =
        (∏ i ∈ E, ((-1) ^ (f i).natDegree * (f i).coeff 0) ^ t i) * q ^ tauInf (E.image γ) (chLen E γ f t) ∧
      ∀ l ≤ m + 1, RatFunc.inftyValuation ℚ ((QRat.ofRat q).symm (G.coeff l / G.coeff (m + 1))) ≤
        exp (-(hullNInf (E.image γ) (chLen E γ f t) l - hullNInf (E.image γ) (chLen E γ f t) (m + 1))) := by
  set γL : ι → ℤ := fun i => -γ i with hγL
  have himg : E.image γL = (E.image γ).image (fun s => -s) := by
    rw [Finset.image_image]; try rfl
  have hfilt : ∀ s : ℤ, E.filter (γL · = s) = E.filter (γ · = -s) := fun s =>
    Finset.filter_congr fun i _ => by simp only [hγL]; constructor <;> intro h <;> omega
  have hedgeL : ∀ s ∈ E.image γL, (expInf q hq).edge s P =
      C (c (-s)) * X ^ (a (-s)) * ∏ i ∈ E.filter (γL · = s), f i ^ e i := by
    intro s hs
    have hs' : -s ∈ E.image γ := by
      rw [himg, Finset.mem_image] at hs
      obtain ⟨s', hs', rfl⟩ := hs
      rwa [neg_neg]
    rw [hfilt s, ← hedge (-s) hs', neg_neg]
  have hcL : ∀ s ∈ E.image γL, c (-s) ≠ 0 := by
    intro s hs
    rw [himg, Finset.mem_image] at hs
    obtain ⟨s', hs', rfl⟩ := hs
    rw [neg_neg]; exact hc s' hs'
  obtain ⟨t, ht, htot, hlen, hSG, hlead, hord⟩ :=
    (expInf q hq).exists_choice hP hG hfac E γL f e hf (fun s => c (-s)) (fun s => a (-s)) hcL hedgeL hn
  -- Lean's lengths along `E.image γL` are the certificate's lengths at the negated slope
  have hℓ : ∀ s ∈ E.image γL, (∑ i ∈ E.filter (γL · = s), t i * (f i).natDegree) = chLen E γ f t (-s) := by
    intro s _; rw [hfilt s]; rfl
  have hcdet : (comp G (m + 1)).det ≠ 0 := by
    have h0 : G.coeff 0 ≠ 0 := ((expInf q hq).lead_ord_det_comp hG (E.image γL) hSG).1
    rw [det_comp]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) (div_ne_zero h0 hG.2)
  refine ⟨t, ht, htot, ?_, ?_, fun l hl => ?_⟩
  · have h := hord
    rw [expInf_ord_eq q hq hcdet] at h
    have h2 : ∑ i ∈ E, γL i * ((t i * (f i).natDegree : ℕ) : ℤ) =
        -∑ i ∈ E, γ i * ((t i * (f i).natDegree : ℕ) : ℤ) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ => by simp only [hγL]; ring
    rw [h2] at h
    exact neg_inj.1 h
  · have htau : Expansion.tauOf (E.image γL)
        (fun s => ∑ i ∈ E.filter (γL · = s), t i * (f i).natDegree) = -tauInf (E.image γ) (chLen E γ f t) := by
      rw [Expansion.tauOf_congr hℓ, himg, tauOf_neg]
    rw [← expInf_lead_eq q hq, hlead, htau]
    show _ * q⁻¹ ^ (-tauInf (E.image γ) (chLen E γ f t)) = _
    rw [inv_zpow', neg_neg]
  · have hlow := (expInf q hq).low_div_hull hG (E.image γL) hSG hl
    have hN : ∀ l', hullN (E.image γL) ((expInf q hq).len · G) l' = hullNInf (E.image γ) (chLen E γ f t) l' := by
      intro l'
      rw [hullN_congr (fun s hs => (hlen s hs).trans (hℓ s hs)), himg, hullN_neg]
    rw [hN, hN] at hlow
    exact expInf_val_le q hq hlow

end Cert

/-! ## The hull of a choice is the certificate's sorted-slope hull (M4), and linear factors are prime (M5) -/

/-- A list sorted decreasingly, with entries `≤ γ₀` and `c` copies of `γ₀`, starts with those copies. -/
lemma pairwise_ge_eq_replicate_append {γ₀ : ℤ} : ∀ (c : ℕ) (L : List ℤ), L.Pairwise (· ≥ ·) →
    (∀ x ∈ L, x ≤ γ₀) → L.count γ₀ = c → L = List.replicate c γ₀ ++ L.drop c
  | 0, L, _, _, _ => by simp
  | c + 1, [], _, _, h => by simp at h
  | c + 1, x :: xs, hs, hle, h => by
    have hx : x = γ₀ := by
      have hmem : γ₀ ∈ x :: xs := List.count_pos_iff.1 (by omega)
      rcases List.mem_cons.1 hmem with h' | h'
      · exact h'.symm
      · exact le_antisymm (hle x List.mem_cons_self) ((List.pairwise_cons.1 hs).1 γ₀ h')
    subst hx
    have hxs : xs.count x = c := by rw [List.count_cons_self] at h; omega
    rw [List.replicate_succ, List.cons_append, List.drop_succ_cons,
      ← pairwise_ge_eq_replicate_append c xs (List.pairwise_cons.1 hs).2
        (fun y hy => hle y (List.mem_cons_of_mem _ hy)) hxs]

/-- **The hull as a prefix sum**: for a list sorted decreasingly with `γ` occurring `ℓ γ` times for `γ ∈ S` (and
nothing else), the sum of its first `l` entries is `-hullN S ℓ l`. -/
theorem take_sum_eq_neg_hullN (ℓ : ℤ → ℕ) (S : Finset ℤ) : ∀ L : List ℤ, L.Pairwise (· ≥ ·) →
    (∀ γ, L.count γ = if γ ∈ S then ℓ γ else 0) → ∀ l : ℕ, (L.take l).sum = -hullN S ℓ l := by
  induction S using Finset.induction_on_max with
  | empty =>
    intro L _ hc l
    have hL : L = [] := List.eq_nil_iff_forall_not_mem.2 fun x hx => by
      have h1 := hc x
      rw [if_neg (Finset.notMem_empty x)] at h1
      exact (List.count_pos_iff.2 hx).ne' h1
    subst hL
    simp [hullN]
  | insert γ₀ S' hlt ih =>
    intro L hL hc l
    have hγ₀ : γ₀ ∉ S' := fun h => lt_irrefl _ (hlt γ₀ h)
    have hle : ∀ x ∈ L, x ≤ γ₀ := by
      intro x hx
      have h1 := hc x
      have hpos := List.count_pos_iff.2 hx
      split_ifs at h1 with hxS
      · rcases Finset.mem_insert.1 hxS with rfl | h
        · exact le_rfl
        · exact (hlt x h).le
      · omega
    have hcnt : L.count γ₀ = ℓ γ₀ := by rw [hc, if_pos (Finset.mem_insert_self _ _)]
    have hsplit := pairwise_ge_eq_replicate_append (ℓ γ₀) L hL hle hcnt
    have hL' : (L.drop (ℓ γ₀)).Pairwise (· ≥ ·) := hL.sublist (List.drop_sublist _ _)
    have hc' : ∀ γ, (L.drop (ℓ γ₀)).count γ = if γ ∈ S' then ℓ γ else 0 := by
      intro γ
      have h1 := congrArg (List.count γ) hsplit
      rw [List.count_append, List.count_replicate, hc] at h1
      by_cases hγ : γ = γ₀
      · subst hγ
        rw [if_neg hγ₀]
        simp only [Finset.mem_insert_self, if_true, beq_self_eq_true] at h1
        omega
      · have hb : (γ₀ == γ) = false := beq_false_of_ne (Ne.symm hγ)
        simp only [Finset.mem_insert, hγ, false_or, hb, Bool.false_eq_true, if_false, zero_add] at h1
        exact h1.symm
    rw [hsplit, List.take_append, List.sum_append, List.take_replicate, List.sum_replicate,
      List.length_replicate, ih _ hL' hc' (l - ℓ γ₀)]
    have hlo0 : loOf (insert γ₀ S') ℓ γ₀ = 0 := Finset.sum_eq_zero fun x hx => by
      rw [Finset.mem_filter] at hx
      rcases Finset.mem_insert.1 hx.1 with rfl | h
      · exact absurd hx.2 (lt_irrefl _)
      · exact absurd hx.2 (not_lt.2 (hlt x h).le)
    have hsum : ∑ γ ∈ S', γ * ((min (l - loOf (insert γ₀ S') ℓ γ) (ℓ γ) : ℕ) : ℤ) =
        ∑ γ ∈ S', γ * ((min (l - ℓ γ₀ - loOf S' ℓ γ) (ℓ γ) : ℕ) : ℤ) := by
      refine Finset.sum_congr rfl fun γ hγ => ?_
      have h1 : loOf (insert γ₀ S') ℓ γ = ℓ γ₀ + loOf S' ℓ γ := by
        unfold loOf
        rw [Finset.filter_insert, if_pos (hlt γ hγ), Finset.sum_insert (by simp [hγ₀])]
      rw [h1, Nat.sub_add_eq]
    unfold hullN
    rw [Finset.sum_insert hγ₀, hlo0, hsum, Nat.sub_zero]
    simp only [Nat.cast_min, nsmul_eq_mul]
    ring

/-- **M4 at `0`**: S4's hull of a choice is S6's `hull0` of any list of its slopes (each `γ ∈ S` repeated `ℓ γ`
times, in any order); so a dual certificate checked against `hull0` (kernel-computable) is one against `hullN`. -/
theorem hullN_eq_hull0 (S : Finset ℤ) (ℓ : ℤ → ℕ) (γs : List ℤ)
    (hγs : ∀ γ, γs.count γ = if γ ∈ S then ℓ γ else 0) (l : ℕ) : hullN S ℓ l = hull0 γs l := by
  have h := take_sum_eq_neg_hullN ℓ S (γs.insertionSort (· ≥ ·)) (List.pairwise_insertionSort _ _)
    (fun γ => by rw [(List.perm_insertionSort _ γs).count_eq, hγs]) l
  rw [hull0, h, neg_neg]

/-- **M4 at `∞`**: `hullNInf S ℓ = hullInf γs` for any list `γs` of the slopes (in the certificate's convention). -/
theorem hullNInf_eq_hullInf (S : Finset ℤ) (ℓ : ℤ → ℕ) (γs : List ℤ)
    (hγs : ∀ γ, γs.count γ = if γ ∈ S then ℓ γ else 0) (l : ℕ) : hullNInf S ℓ l = hullInf γs l := by
  have hsort : (γs.map (fun s => -s)).insertionSort (· ≥ ·) = (γs.insertionSort (· ≤ ·)).map (fun s => -s) := by
    refine List.Perm.eq_of_pairwise (le := (· ≥ ·)) (fun a b _ _ h1 h2 => le_antisymm h2 h1)
      (List.pairwise_insertionSort _ _) ?_ ?_
    · rw [List.pairwise_map]
      exact (List.pairwise_insertionSort (· ≤ ·) γs).imp fun h => neg_le_neg h
    · exact (List.perm_insertionSort _ _).trans ((List.perm_insertionSort _ γs).map _).symm
  have hcount : ∀ γ, (γs.map (fun s => -s)).count γ =
      if γ ∈ S.image (fun s => -s) then (fun s => ℓ (-s)) γ else 0 := by
    intro γ
    rw [show γ = -(-γ) by ring, List.count_map_of_injective _ _ neg_injective, hγs]
    simp only [neg_neg, Finset.mem_image]
    congr 1
    exact propext ⟨fun h => ⟨-γ, h, neg_neg γ⟩, fun ⟨x, hx, hx'⟩ => by rw [← hx']; simpa using hx⟩
  rw [← hullN_neg, hullN_eq_hull0 _ _ _ hcount, hull0, hsort, hullInf, ← List.map_take, ← List.sum_neg, neg_neg]

/-- **M5**: a monic linear polynomial is prime (S4's hypothesis `hf` for the certificate's edge factors, all of
which are linear in the corpus). -/
theorem prime_of_linear {f : Polynomial ℚ} (hm : f.Monic) (hd : f.natDegree = 1) : Prime f :=
  hm.prime_of_degree_eq_one (Polynomial.degree_eq_iff_natDegree_eq_of_pos one_pos |>.2 hd)

end JonesRec.Ore.Sys
