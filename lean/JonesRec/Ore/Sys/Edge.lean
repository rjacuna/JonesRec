import JonesRec.Ore.Pluecker

/-!
# The system route: weighted initial forms of skew polynomials multiply (S4 + S5, abstract part)

`F` is a field with a `Multiplicative ℕ`-action (`σ = ofAdd 1 • ·`), `K` a field, and `D : Expansion F K` a
σ-compatible "Laurent expansion" `D.co : F →+ (ℤ → K)`: products of elements with terms bounded below multiply at
the bottom (`mul_low`, `mul_at`), `σ` scales the `i`-th coefficient by `λ^i` (`twist`), and a nonzero element has
an order (`exists_ord`).  Instances: the expansion at `x = 0` of `K(x)` with `λ = q`, and at `x = ∞` (in `t = 1/x`)
with `λ = q⁻¹` (`Sys/EdgeInst.lean`).

For a slope `γ ∈ ℤ` and a level `m ∈ ℤ`, `Adm γ m P` says `ord (p_b) + γ b ≥ m` for every `b`, and the weighted
initial form is `inForm γ m P = ∑_b co(p_b)(m - γ b) · λ^(γ·C(b,2)) · Xᵇ ∈ K[X]`.

**Headlines** (namespace `JonesRec.Ore.Sys`).
* **`Expansion.inForm_mul`** (C's Theorem 5, twisted edge polynomials multiply):
  `inForm γ (m + n) (Y * G) = (inForm γ m Y)(λⁿ X) · inForm γ n G`.
* `nu_mul`, **`edge_mul`**, `edge_dvd` (`edge γ G ∣ edge γ (Y G)`), `lo_mul`, `hi_mul`, `len_mul`.
* The Newton polygon: `hi_le_lo` (edges at larger slopes lie to the left), `sum_len_le` (edges at distinct slopes
  have total length `≤ ord P`), **`sum_len_rightFactor`** (if `P`'s edges along `S` have total length `ord P`, so do a
  right factor's), `lo_eq_of_tight`, `edge_of_isNu`.
* S5, **`lead_ord_det_comp`** / `det_comp_lead_ord`: for `G` of exact order `m + 1` with edges along `S` of total
  length `m + 1`, `lead (det C_G) = ∏_γ (-1)^{len γ} · tc/lc (edge γ G) · λ^{tauOf S len}` and
  `ord (det C_G) = ∑_γ γ · len γ` (`Expansion.tauOf`).
* `ord_coeff_ge`: the coefficients of `G` lie on or above its Newton polygon; `rightFactor_edges`: the edge data
  of a right factor along `P`'s slopes.

The twist `Expansion.tw`, `Expansion.tw_add` and the scaling lemmas `Expansion.natDegree_comp_C_mul_X`,
`Expansion.natTrailingDegree_comp_C_mul_X` are `protected` (they would clash under `open Expansion` with
`Sys/Trop.lean`'s `tw` and `Sys/Local.lean`'s root-level scaling lemmas).
Landed from the L7 pilot S4 (`EdgeAbs.lean`) without change of statement.
-/

namespace JonesRec.Ore.Sys

open SkewPolynomial Multiplicative JonesRec.Ore

/-- A σ-compatible expansion `F → (ℤ → K)`. -/
structure Expansion (F K : Type*) [Field F] [Field K] [MulSemiringAction (Multiplicative ℕ) F] where
  /-- The coefficient of the `i`-th power of the uniformiser. -/
  co : F →+ (ℤ → K)
  /-- The twist factor: `σ` scales the `i`-th coefficient by `lam ^ i`. -/
  lam : K
  lam_ne : lam ≠ 0
  co_one : co 1 = Pi.single 0 1
  mul_low : ∀ (a b : F) (m n : ℤ), (∀ i < m, co a i = 0) → (∀ i < n, co b i = 0) →
    ∀ i < m + n, co (a * b) i = 0
  mul_at : ∀ (a b : F) (m n : ℤ), (∀ i < m, co a i = 0) → (∀ i < n, co b i = 0) →
    co (a * b) (m + n) = co a m * co b n
  twist : ∀ (a : F) (i : ℤ), co (ofAdd (1 : ℕ) • a) i = lam ^ i * co a i
  exists_ord : ∀ a : F, a ≠ 0 → ∃ m, (∀ i < m, co a i = 0) ∧ co a m ≠ 0

namespace Expansion

variable {F K : Type*} [Field F] [Field K] [MulSemiringAction (Multiplicative ℕ) F] (D : Expansion F K)

/-! ## Scalars: bounds below, order, leading coefficient -/

/-- `a` has no terms below `m`. -/
def Low (a : F) (m : ℤ) : Prop := ∀ i < m, D.co a i = 0

variable {D}

lemma Low.mono {a : F} {m m' : ℤ} (h : D.Low a m) (hm : m' ≤ m) : D.Low a m' :=
  fun i hi => h i (lt_of_lt_of_le hi hm)

lemma low_zero (m : ℤ) : D.Low 0 m := fun i _ => by rw [map_zero]; rfl

lemma Low.mul {a b : F} {m n : ℤ} (ha : D.Low a m) (hb : D.Low b n) : D.Low (a * b) (m + n) :=
  D.mul_low a b m n ha hb

variable (D)

theorem twist_pow (k : ℕ) (a : F) (i : ℤ) :
    D.co (ofAdd k • a) i = D.lam ^ ((k : ℤ) * i) * D.co a i := by
  induction k generalizing a with
  | zero => simp
  | succ k ih =>
    rw [show (ofAdd (k + 1) : Multiplicative ℕ) = ofAdd 1 * ofAdd k by rw [← ofAdd_add, add_comm],
      mul_smul, D.twist, ih, ← mul_assoc, ← zpow_add₀ D.lam_ne]
    congr 2; push_cast; ring

variable {D}

lemma Low.smul {a : F} {m : ℤ} (h : D.Low a m) (k : ℕ) : D.Low (ofAdd k • a) m :=
  fun i hi => by rw [D.twist_pow, h i hi, mul_zero]

variable (D)

open Classical in
/-- The order of `a ≠ 0` (junk `0` at `a = 0`). -/
noncomputable def ord (a : F) : ℤ := if h : a = 0 then 0 else Classical.choose (D.exists_ord a h)

/-- The leading coefficient (the coefficient at the order; `0` at `a = 0`). -/
noncomputable def lead (a : F) : K := D.co a (D.ord a)

lemma low_ord (a : F) : D.Low a (D.ord a) := by
  by_cases h : a = 0
  · subst h; exact low_zero _
  · unfold ord; rw [dif_neg h]; exact (Classical.choose_spec (D.exists_ord a h)).1

lemma lead_ne_zero {a : F} (h : a ≠ 0) : D.lead a ≠ 0 := by
  unfold lead ord; rw [dif_neg h]; exact (Classical.choose_spec (D.exists_ord a h)).2

@[simp] lemma lead_zero : D.lead 0 = 0 := by unfold lead; rw [map_zero]; rfl

variable {D}

/-- The order is characterised by: no terms below, a nonzero term at. -/
lemma ord_eq {a : F} {m : ℤ} (hl : D.Low a m) (hm : D.co a m ≠ 0) : D.ord a = m := by
  have ha : a ≠ 0 := by rintro rfl; exact hm (by rw [map_zero]; rfl)
  rcases lt_trichotomy (D.ord a) m with h | h | h
  · exact absurd (hl _ h) (D.lead_ne_zero ha)
  · exact h
  · exact absurd (D.low_ord a m h) hm

lemma lead_eq {a : F} {m : ℤ} (hl : D.Low a m) (hm : D.co a m ≠ 0) : D.lead a = D.co a m := by
  unfold lead; rw [ord_eq hl hm]

variable (D)

theorem ord_mul {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : D.ord (a * b) = D.ord a + D.ord b := by
  refine ord_eq ((D.low_ord a).mul (D.low_ord b)) ?_
  rw [D.mul_at a b _ _ (D.low_ord a) (D.low_ord b)]
  exact mul_ne_zero (D.lead_ne_zero ha) (D.lead_ne_zero hb)

theorem lead_mul (a b : F) : D.lead (a * b) = D.lead a * D.lead b := by
  by_cases ha : a = 0
  · subst ha; simp
  by_cases hb : b = 0
  · subst hb; simp
  have h := D.mul_at a b _ _ (D.low_ord a) (D.low_ord b)
  rw [lead, D.ord_mul ha hb, h]; rfl

lemma co_one_apply (i : ℤ) : D.co 1 i = if i = 0 then 1 else 0 := by
  rw [D.co_one]; by_cases h : i = 0
  · subst h; simp
  · rw [if_neg h, Pi.single_eq_of_ne h]

theorem ord_one : D.ord 1 = 0 :=
  ord_eq (fun i hi => by rw [co_one_apply, if_neg hi.ne]) (by rw [co_one_apply, if_pos rfl]; exact one_ne_zero)

theorem lead_one : D.lead 1 = 1 := by rw [lead, ord_one, co_one_apply, if_pos rfl]

theorem ord_neg (a : F) : D.ord (-a) = D.ord a := by
  by_cases ha : a = 0
  · subst ha; simp
  refine ord_eq (fun i hi => ?_) ?_
  · rw [map_neg, Pi.neg_apply, D.low_ord a i hi, neg_zero]
  · rw [map_neg, Pi.neg_apply, neg_ne_zero]; exact D.lead_ne_zero ha

theorem lead_neg (a : F) : D.lead (-a) = -D.lead a := by
  rw [lead, ord_neg, map_neg, Pi.neg_apply]; rfl

theorem ord_inv {a : F} (ha : a ≠ 0) : D.ord a⁻¹ = -D.ord a := by
  have h := D.ord_mul ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha, ord_one] at h; omega

theorem lead_inv (a : F) : D.lead a⁻¹ = (D.lead a)⁻¹ := by
  by_cases ha : a = 0
  · subst ha; simp
  have h := D.lead_mul a a⁻¹
  rw [mul_inv_cancel₀ ha, lead_one] at h
  exact (eq_inv_of_mul_eq_one_right h.symm)

theorem ord_div {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : D.ord (a / b) = D.ord a - D.ord b := by
  rw [div_eq_mul_inv, D.ord_mul ha (inv_ne_zero hb), D.ord_inv hb]; ring

theorem lead_div (a b : F) : D.lead (a / b) = D.lead a / D.lead b := by
  rw [div_eq_mul_inv, lead_mul, lead_inv, div_eq_mul_inv]

theorem ord_smul (k : ℕ) (a : F) : D.ord (ofAdd k • a) = D.ord a := by
  by_cases ha : a = 0
  · subst ha; simp
  refine ord_eq ((D.low_ord a).smul k) ?_
  rw [D.twist_pow]; exact mul_ne_zero (zpow_ne_zero _ D.lam_ne) (D.lead_ne_zero ha)

/-- `lead (σᵏ a) = λ^(k ord a) lead a`. -/
theorem lead_smul (k : ℕ) (a : F) : D.lead (ofAdd k • a) = D.lam ^ ((k : ℤ) * D.ord a) * D.lead a := by
  rw [lead, ord_smul, D.twist_pow]; rfl

/-! ## Weighted admissibility and the initial form -/

/-- `ord (p_b) + γ b ≥ m` for every `b`. -/
def Adm (γ m : ℤ) (P : SkewPolynomial F) : Prop := ∀ b : ℕ, D.Low (P.coeff b) (m - γ * b)

/-- The classical twist `λ^(γ·C(b,2))`. -/
protected noncomputable def tw (γ : ℤ) (b : ℕ) : K := D.lam ^ (γ * (b.choose 2 : ℤ))

lemma tw_ne_zero (γ : ℤ) (b : ℕ) : D.tw γ b ≠ 0 := zpow_ne_zero _ D.lam_ne

lemma tw_succ (γ : ℤ) (b : ℕ) : D.tw γ (b + 1) = D.tw γ b * D.lam ^ (γ * b) := by
  rw [Expansion.tw, Expansion.tw, ← zpow_add₀ D.lam_ne, Nat.choose_succ_succ', Nat.choose_one_right]
  congr 1; push_cast; ring

protected lemma tw_add (γ : ℤ) (i j : ℕ) : D.tw γ (i + j) = D.tw γ i * D.tw γ j * D.lam ^ (γ * i * j) := by
  induction j with
  | zero => simp [Expansion.tw]
  | succ j ih =>
    rw [← add_assoc, tw_succ, ih, tw_succ]
    have e : D.lam ^ (γ * ↑i * ↑j) * D.lam ^ (γ * ↑(i + j)) =
        D.lam ^ (γ * ↑j) * D.lam ^ (γ * ↑i * ↑(j + 1)) := by
      rw [← zpow_add₀ D.lam_ne, ← zpow_add₀ D.lam_ne]; congr 1; push_cast; ring
    calc D.tw γ i * D.tw γ j * D.lam ^ (γ * ↑i * ↑j) * D.lam ^ (γ * ↑(i + j))
        = D.tw γ i * D.tw γ j * (D.lam ^ (γ * ↑i * ↑j) * D.lam ^ (γ * ↑(i + j))) := by ring
      _ = D.tw γ i * D.tw γ j * (D.lam ^ (γ * ↑j) * D.lam ^ (γ * ↑i * ↑(j + 1))) := by rw [e]
      _ = D.tw γ i * (D.tw γ j * D.lam ^ (γ * ↑j)) * D.lam ^ (γ * ↑i * ↑(j + 1)) := by ring

/-- **The weighted initial form** `∑_b co(p_b)(m - γ b) λ^(γ C(b,2)) Xᵇ`. -/
noncomputable def inForm (γ m : ℤ) (P : SkewPolynomial F) : Polynomial K :=
  ∑ b ∈ P.support, Polynomial.monomial b (D.co (P.coeff b) (m - γ * b) * D.tw γ b)

theorem coeff_inForm (γ m : ℤ) (P : SkewPolynomial F) (b : ℕ) :
    (D.inForm γ m P).coeff b = D.co (P.coeff b) (m - γ * b) * D.tw γ b := by
  rw [inForm, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [SkewPolynomial.notMem_support_iff.1 h, map_zero]; simp

variable {D}

theorem Adm.mul {γ m n : ℤ} {Y G : SkewPolynomial F} (hY : D.Adm γ m Y) (hG : D.Adm γ n G) :
    D.Adm γ (m + n) (Y * G) := by
  intro j i hi
  rw [coeff_mul, map_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun k hk => ?_
  have hk' : k ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  refine ((hY k).mul ((hG (j - k)).smul k)) i ?_
  rw [Nat.cast_sub hk']; linarith

theorem Adm.mono {γ m m' : ℤ} {P : SkewPolynomial F} (h : D.Adm γ m P) (hm : m' ≤ m) : D.Adm γ m' P :=
  fun b => (h b).mono (by linarith)

lemma coeff_comp_C_mul_X (p : Polynomial K) (c : K) (n : ℕ) :
    (p.comp (Polynomial.C c * Polynomial.X)).coeff n = c ^ n * p.coeff n := by
  rw [Polynomial.comp_C_mul_X_coeff, mul_comm]

/-- **Twisted edge polynomials multiply** (C's Theorem 5):
`inForm γ (m + n) (Y G) = (inForm γ m Y)(λⁿ X) · inForm γ n G`. -/
theorem inForm_mul {γ m n : ℤ} {Y G : SkewPolynomial F} (hY : D.Adm γ m Y) (hG : D.Adm γ n G) :
    D.inForm γ (m + n) (Y * G) =
      (D.inForm γ m Y).comp (Polynomial.C (D.lam ^ n) * Polynomial.X) * D.inForm γ n G := by
  ext j
  rw [coeff_inForm, Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => ((D.inForm γ m Y).comp (Polynomial.C (D.lam ^ n) * Polynomial.X)).coeff a *
        (D.inForm γ n G).coeff b),
    coeff_mul, map_sum, Finset.sum_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hij : i ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [coeff_comp_C_mul_X, coeff_inForm, coeff_inForm, Nat.add_sub_cancel_left]
  have hidx : m + n - γ * ((i + l : ℕ) : ℤ) = (m - γ * i) + (n - γ * l) := by push_cast; ring
  rw [hidx, D.mul_at _ _ _ _ (hY i) ((hG l).smul i), D.twist_pow, D.tw_add]
  have e : D.lam ^ ((i : ℤ) * (n - γ * l)) * D.lam ^ (γ * i * l) = (D.lam ^ n) ^ i := by
    rw [← zpow_add₀ D.lam_ne, ← zpow_natCast, ← zpow_mul]; congr 1; ring
  calc D.co (Y.coeff i) (m - γ * ↑i) * (D.lam ^ (↑i * (n - γ * ↑l)) * D.co (G.coeff l) (n - γ * ↑l)) *
        (D.tw γ i * D.tw γ l * D.lam ^ (γ * ↑i * ↑l))
      = (D.lam ^ (↑i * (n - γ * ↑l)) * D.lam ^ (γ * ↑i * ↑l)) *
          (D.co (Y.coeff i) (m - γ * ↑i) * D.tw γ i) * (D.co (G.coeff l) (n - γ * ↑l) * D.tw γ l) := by ring
    _ = _ := by rw [e]

/-! ## The level `ν` at which the initial form is nonzero -/

/-- `ν` is the valuation of `P` at slope `γ`: admissible at `ν`, with a nonzero initial form. -/
def IsNu (γ ν : ℤ) (P : SkewPolynomial F) : Prop := D.Adm γ ν P ∧ D.inForm γ ν P ≠ 0

lemma inForm_eq_zero_of_adm {γ m : ℤ} {P : SkewPolynomial F} (h : D.Adm γ (m + 1) P) : D.inForm γ m P = 0 := by
  ext b; rw [coeff_inForm, h b _ (by linarith)]; simp

theorem IsNu.unique {γ ν ν' : ℤ} {P : SkewPolynomial F} (h : D.IsNu γ ν P) (h' : D.IsNu γ ν' P) : ν = ν' := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact h.2 (inForm_eq_zero_of_adm (h'.1.mono (by linarith)))
  · exact h'.2 (inForm_eq_zero_of_adm (h.1.mono (by linarith)))

lemma comp_ne_zero {p : Polynomial K} (hp : p ≠ 0) {c : K} (hc : c ≠ 0) :
    p.comp (Polynomial.C c * Polynomial.X) ≠ 0 := fun h =>
  hp ((Polynomial.comp_C_mul_X_eq_zero_iff (mem_nonZeroDivisors_of_ne_zero hc)).1 h)

theorem IsNu.mul {γ m n : ℤ} {Y G : SkewPolynomial F} (hY : D.IsNu γ m Y) (hG : D.IsNu γ n G) :
    D.IsNu γ (m + n) (Y * G) :=
  ⟨hY.1.mul hG.1, by
    rw [inForm_mul hY.1 hG.1]
    exact mul_ne_zero (comp_ne_zero hY.2 (zpow_ne_zero _ D.lam_ne)) hG.2⟩

variable (D)

theorem exists_isNu (γ : ℤ) {P : SkewPolynomial F} (hP : P ≠ 0) : ∃ ν, D.IsNu γ ν P := by
  have hne : P.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, Ne, SkewPolynomial.support_eq_empty]; exact hP
  obtain ⟨b₀, hb₀, hmin⟩ := Finset.exists_min_image P.support (fun b => D.ord (P.coeff b) + γ * b) hne
  refine ⟨D.ord (P.coeff b₀) + γ * b₀, fun b i hi => ?_, fun h0 => ?_⟩
  · by_cases hb : b ∈ P.support
    · exact D.low_ord _ i (by have := hmin b hb; linarith)
    · rw [SkewPolynomial.notMem_support_iff.1 hb, map_zero]; rfl
  · have h1 := congrArg (fun p => Polynomial.coeff p b₀) h0
    simp only [coeff_inForm, Polynomial.coeff_zero, add_sub_cancel_right] at h1
    exact mul_ne_zero (D.lead_ne_zero ((SkewPolynomial.mem_support_iff).1 hb₀)) (D.tw_ne_zero γ b₀) h1

open Classical in
/-- The valuation of `P` at slope `γ` (junk `0` at `P = 0`). -/
noncomputable def nu (γ : ℤ) (P : SkewPolynomial F) : ℤ :=
  if h : P = 0 then 0 else Classical.choose (D.exists_isNu γ h)

lemma isNu_nu (γ : ℤ) {P : SkewPolynomial F} (hP : P ≠ 0) : D.IsNu γ (D.nu γ P) P := by
  unfold nu; rw [dif_neg hP]; exact Classical.choose_spec (D.exists_isNu γ hP)

/-- **The edge polynomial** of `P` at slope `γ`: the initial form at the valuation (`≠ 0` for `P ≠ 0`). -/
noncomputable def edge (γ : ℤ) (P : SkewPolynomial F) : Polynomial K := D.inForm γ (D.nu γ P) P

/-- Its lowest and highest exponents (`lo ≤ hi`), and the edge length `hi - lo`. -/
noncomputable def lo (γ : ℤ) (P : SkewPolynomial F) : ℕ := (D.edge γ P).natTrailingDegree
noncomputable def hi (γ : ℤ) (P : SkewPolynomial F) : ℕ := (D.edge γ P).natDegree
noncomputable def len (γ : ℤ) (P : SkewPolynomial F) : ℕ := D.hi γ P - D.lo γ P

lemma edge_ne_zero (γ : ℤ) {P : SkewPolynomial F} (hP : P ≠ 0) : D.edge γ P ≠ 0 := (D.isNu_nu γ hP).2

lemma lo_le_hi (γ : ℤ) (P : SkewPolynomial F) : D.lo γ P ≤ D.hi γ P :=
  Polynomial.natTrailingDegree_le_natDegree _

/-- **Multiplicativity** of the valuation and of the edge polynomial. -/
theorem nu_mul (γ : ℤ) {Y G : SkewPolynomial F} (hY : Y ≠ 0) (hG : G ≠ 0) :
    D.nu γ (Y * G) = D.nu γ Y + D.nu γ G :=
  (D.isNu_nu γ (mul_ne_zero' hY hG)).unique ((D.isNu_nu γ hY).mul (D.isNu_nu γ hG))

theorem edge_mul (γ : ℤ) {Y G : SkewPolynomial F} (hY : Y ≠ 0) (hG : G ≠ 0) :
    D.edge γ (Y * G) =
      (D.edge γ Y).comp (Polynomial.C (D.lam ^ D.nu γ G) * Polynomial.X) * D.edge γ G := by
  rw [edge, D.nu_mul γ hY hG, inForm_mul (D.isNu_nu γ hY).1 (D.isNu_nu γ hG).1]; rfl

/-- The edge polynomial of a right factor divides that of the product. -/
theorem edge_dvd (γ : ℤ) {Y G : SkewPolynomial F} (hY : Y ≠ 0) (hG : G ≠ 0) :
    D.edge γ G ∣ D.edge γ (Y * G) :=
  ⟨_, by rw [D.edge_mul γ hY hG, mul_comm]⟩

protected lemma natDegree_comp_C_mul_X (p : Polynomial K) {c : K} (hc : c ≠ 0) :
    (p.comp (Polynomial.C c * Polynomial.X)).natDegree = p.natDegree := by
  rw [Polynomial.natDegree_comp, Polynomial.natDegree_C_mul_X c hc, mul_one]

protected lemma natTrailingDegree_comp_C_mul_X (p : Polynomial K) {c : K} (hc : c ≠ 0) :
    (p.comp (Polynomial.C c * Polynomial.X)).natTrailingDegree = p.natTrailingDegree := by
  have hsupp : (p.comp (Polynomial.C c * Polynomial.X)).support = p.support := by
    ext n; simp [Polynomial.mem_support_iff, pow_ne_zero n hc]
  simp only [Polynomial.natTrailingDegree, Polynomial.trailingDegree, hsupp]

theorem hi_mul (γ : ℤ) {Y G : SkewPolynomial F} (hY : Y ≠ 0) (hG : G ≠ 0) :
    D.hi γ (Y * G) = D.hi γ Y + D.hi γ G := by
  have hc : D.lam ^ D.nu γ G ≠ 0 := zpow_ne_zero _ D.lam_ne
  rw [hi, D.edge_mul γ hY hG, Polynomial.natDegree_mul (comp_ne_zero (D.edge_ne_zero γ hY) hc)
    (D.edge_ne_zero γ hG), Expansion.natDegree_comp_C_mul_X _ hc]; rfl

theorem lo_mul (γ : ℤ) {Y G : SkewPolynomial F} (hY : Y ≠ 0) (hG : G ≠ 0) :
    D.lo γ (Y * G) = D.lo γ Y + D.lo γ G := by
  have hc : D.lam ^ D.nu γ G ≠ 0 := zpow_ne_zero _ D.lam_ne
  rw [lo, D.edge_mul γ hY hG, Polynomial.natTrailingDegree_mul (comp_ne_zero (D.edge_ne_zero γ hY) hc)
    (D.edge_ne_zero γ hG), Expansion.natTrailingDegree_comp_C_mul_X _ hc]; rfl

theorem len_mul (γ : ℤ) {Y G : SkewPolynomial F} (hY : Y ≠ 0) (hG : G ≠ 0) :
    D.len γ (Y * G) = D.len γ Y + D.len γ G := by
  have h1 := D.lo_le_hi γ Y; have h2 := D.lo_le_hi γ G
  rw [len, len, len, D.hi_mul γ hY hG, D.lo_mul γ hY hG]; omega

/-! ## Newton polygon: vertices, ordering of the edges, total length -/

variable {D}

lemma le_ord_of_low {a : F} {m : ℤ} (ha : a ≠ 0) (h : D.Low a m) : m ≤ D.ord a := by
  by_contra hlt; exact D.lead_ne_zero ha (h _ (by omega))

variable (D)

/-- At an index where the edge polynomial has a nonzero coefficient, `p_b` has order `ν - γ b` and
`lead (p_b) · λ^(γ C(b,2))` is that coefficient: a vertex of the Newton polygon. -/
theorem vertex {γ : ℤ} {P : SkewPolynomial F} (hP : P ≠ 0) {b : ℕ} (h : (D.edge γ P).coeff b ≠ 0) :
    P.coeff b ≠ 0 ∧ D.ord (P.coeff b) = D.nu γ P - γ * b ∧
      D.lead (P.coeff b) * D.tw γ b = (D.edge γ P).coeff b := by
  have hco : D.co (P.coeff b) (D.nu γ P - γ * b) ≠ 0 := by
    intro h0; apply h; rw [edge, coeff_inForm, h0, zero_mul]
  have hlow := (D.isNu_nu γ hP).1 b
  refine ⟨fun h0 => hco (by rw [h0, map_zero]; rfl), ord_eq hlow hco, ?_⟩
  rw [lead_eq hlow hco, edge, coeff_inForm]

lemma coeff_lo_ne {γ : ℤ} {P : SkewPolynomial F} (hP : P ≠ 0) : (D.edge γ P).coeff (D.lo γ P) ≠ 0 :=
  Polynomial.trailingCoeff_nonzero_iff_nonzero.2 (D.edge_ne_zero γ hP)

lemma coeff_hi_ne {γ : ℤ} {P : SkewPolynomial F} (hP : P ≠ 0) : (D.edge γ P).coeff (D.hi γ P) ≠ 0 :=
  Polynomial.leadingCoeff_ne_zero.2 (D.edge_ne_zero γ hP)

/-- **The edges are ordered** (the Newton polygon is convex): a steeper slope `γ' > γ` has its edge to the left. -/
theorem hi_le_lo {γ γ' : ℤ} (hγ : γ < γ') {P : SkewPolynomial F} (hP : P ≠ 0) : D.hi γ' P ≤ D.lo γ P := by
  obtain ⟨hb1, hb2, -⟩ := D.vertex hP (D.coeff_hi_ne (γ := γ') hP)
  obtain ⟨hc1, hc2, -⟩ := D.vertex hP (D.coeff_lo_ne (γ := γ) hP)
  have e1 := le_ord_of_low hb1 ((D.isNu_nu γ hP).1 (D.hi γ' P))
  have e2 := le_ord_of_low hc1 ((D.isNu_nu γ' hP).1 (D.lo γ P))
  rw [hb2] at e1; rw [hc2] at e2
  by_contra hlt
  have hlt' : (D.lo γ P : ℤ) < D.hi γ' P := by exact_mod_cast not_le.1 hlt
  have : (0 : ℤ) < (γ' - γ) * ((D.hi γ' P : ℤ) - D.lo γ P) := mul_pos (by linarith) (by linarith)
  nlinarith

theorem hi_le_of_ordLT {γ : ℤ} {P : SkewPolynomial F} {k : ℕ} (h : OrdLT P (k + 1)) : D.hi γ P ≤ k := by
  rw [hi, Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro N hN
  rw [edge, coeff_inForm, h N (by omega), map_zero]; simp

/-! ## Interval combinatorics (the edges tile `[0, k]`) -/

section Tiling

variable (lo hi : ℤ → ℕ) (hlh : ∀ γ, lo γ ≤ hi γ) (hord : ∀ γ γ', γ < γ' → hi γ' ≤ lo γ)
include hlh hord

/-- **Newton inequality**: edges at distinct slopes inside `[a, b]` have total length `≤ b - a`. -/
theorem sum_len_le_aux (S : Finset ℤ) :
    ∀ a b, a ≤ b → (∀ γ ∈ S, a ≤ lo γ ∧ hi γ ≤ b) → ∑ γ ∈ S, (hi γ - lo γ) + a ≤ b := by
  induction S using Finset.induction_on_max with
  | empty => intro a b hab _; simpa using hab
  | insert c S hlt ih =>
    intro a b hab hS
    have hc := hS c (Finset.mem_insert_self c S)
    have hcS : c ∉ S := fun h => lt_irrefl c (hlt c h)
    have h' := ih (hi c) b hc.2 fun γ hγ =>
      ⟨hord γ c (hlt γ hγ), (hS γ (Finset.mem_insert_of_mem hγ)).2⟩
    rw [Finset.sum_insert hcS]
    have := hlh c
    omega

/-- **Tight tiling telescopes**: if the edges inside `[a, b]` have total length `b - a` and
`f (lo γ) = r γ * f (hi γ)` on each edge, then `f a = (∏ r) * f b`. -/
theorem telescope_aux {M : Type*} [CommMonoid M] (f : ℕ → M) (r : ℤ → M)
    (hr : ∀ γ, f (lo γ) = r γ * f (hi γ)) (S : Finset ℤ) :
    ∀ a b, a ≤ b → (∀ γ ∈ S, a ≤ lo γ ∧ hi γ ≤ b) → ∑ γ ∈ S, (hi γ - lo γ) + a = b →
      f a = (∏ γ ∈ S, r γ) * f b ∧
        ∀ γ ∈ S, lo γ = a + ∑ γ' ∈ S.filter (γ < ·), (hi γ' - lo γ') := by
  induction S using Finset.induction_on_max with
  | empty => intro a b _ _ h; simp at h; subst h; simp
  | insert c S hlt ih =>
    intro a b hab hS hsum
    have hc := hS c (Finset.mem_insert_self c S)
    have hcS : c ∉ S := fun h => lt_irrefl c (hlt c h)
    have hS' : ∀ γ ∈ S, hi c ≤ lo γ ∧ hi γ ≤ b := fun γ hγ =>
      ⟨hord γ c (hlt γ hγ), (hS γ (Finset.mem_insert_of_mem hγ)).2⟩
    have hle := sum_len_le_aux lo hi hlh hord S (hi c) b hc.2 hS'
    rw [Finset.sum_insert hcS] at hsum
    have hlc := hlh c
    have hloc : lo c = a := by omega
    have hsum' : ∑ γ ∈ S, (hi γ - lo γ) + hi c = b := by omega
    obtain ⟨ih1, ih2⟩ := ih (hi c) b hc.2 hS' hsum'
    refine ⟨?_, fun γ hγ => ?_⟩
    · rw [Finset.prod_insert hcS, ← hloc, hr c, ih1, mul_assoc]
    · rcases Finset.mem_insert.1 hγ with rfl | hγ
      · have : (insert γ S).filter (γ < ·) = ∅ := by
          ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.notMem_empty, iff_false, not_and]
          rintro (rfl | hx) h
          · exact lt_irrefl _ h
          · exact lt_asymm (hlt x hx) h
        rw [this, Finset.sum_empty, hloc, add_zero]
      · have hf : (insert c S).filter (γ < ·) = insert c (S.filter (γ < ·)) := by
          rw [Finset.filter_insert, if_pos (hlt γ hγ)]
        have hcf : c ∉ S.filter (γ < ·) := fun h => hcS (Finset.mem_filter.1 h).1
        rw [hf, Finset.sum_insert hcf, ih2 γ hγ]
        omega

end Tiling

/-! ## Total edge length, and the right-factor count -/

variable {D}

lemma edges_hord {P : SkewPolynomial F} (hP : P ≠ 0) :
    ∀ γ γ', γ < γ' → D.hi γ' P ≤ D.lo γ P := fun _ _ h => D.hi_le_lo h hP

variable (D)

/-- The edges at any finite set of integer slopes have total length at most the order. -/
theorem sum_len_le {Q : SkewPolynomial F} {k : ℕ} (hQ : ExactOrd Q k) (S : Finset ℤ) :
    ∑ γ ∈ S, D.len γ Q ≤ k := by
  have h := sum_len_le_aux (D.lo · Q) (D.hi · Q) (fun γ => D.lo_le_hi γ Q) (edges_hord hQ.ne_zero) S 0 k
    (Nat.zero_le k) (fun γ _ => ⟨Nat.zero_le _, D.hi_le_of_ordLT hQ.1⟩)
  simpa [len] using h

/-- **Right factors use up exactly their order** along the slopes of `P`: if the edges of `P` at the slopes `S`
have total length `ord P`, then so do those of any right factor `G` (and they are all integral). -/
theorem sum_len_rightFactor {P Y G : SkewPolynomial F} {n k : ℕ} (hP : ExactOrd P n) (hG : ExactOrd G k)
    (hfac : P = Y * G) (S : Finset ℤ) (hS : ∑ γ ∈ S, D.len γ P = n) : ∑ γ ∈ S, D.len γ G = k := by
  obtain ⟨hkn, hY⟩ := ExactOrd.of_mul (hfac ▸ hP) hG
  have h1 := D.sum_len_le hY S
  have h2 := D.sum_len_le hG S
  have hsplit : ∑ γ ∈ S, D.len γ P = ∑ γ ∈ S, D.len γ Y + ∑ γ ∈ S, D.len γ G := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun γ _ => ?_
    rw [hfac, D.len_mul γ hY.ne_zero hG.ne_zero]
  omega

/-! ## S5: the leading constant and the order of `c_G = det C_G` from the edge polynomials -/

lemma lead_pow (a : F) (k : ℕ) : D.lead (a ^ k) = D.lead a ^ k := by
  induction k with
  | zero => simp [lead_one]
  | succ k ih => rw [pow_succ, lead_mul, ih, pow_succ]

lemma prod_zpow_eq {ι : Type*} (S : Finset ι) (e : ι → ℤ) :
    ∏ i ∈ S, D.lam ^ e i = D.lam ^ (∑ i ∈ S, e i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, zpow_add₀ D.lam_ne]

/-- One edge: `lead (p_lo) = (tc/lc) λ^(γ(C(hi,2) - C(lo,2))) lead (p_hi)` and `ord (p_lo) = γ len + ord (p_hi)`. -/
theorem edge_step (γ : ℤ) {P : SkewPolynomial F} (hP : P ≠ 0) :
    D.lead (P.coeff (D.lo γ P)) =
        ((D.edge γ P).trailingCoeff / (D.edge γ P).leadingCoeff *
          D.lam ^ (γ * (((D.hi γ P).choose 2 : ℤ) - (D.lo γ P).choose 2))) * D.lead (P.coeff (D.hi γ P)) ∧
      D.ord (P.coeff (D.lo γ P)) = γ * (D.len γ P : ℤ) + D.ord (P.coeff (D.hi γ P)) := by
  obtain ⟨-, hlo2, hlo3⟩ := D.vertex hP (D.coeff_lo_ne (γ := γ) hP)
  obtain ⟨-, hhi2, hhi3⟩ := D.vertex hP (D.coeff_hi_ne (γ := γ) hP)
  have hl := D.lo_le_hi γ P
  refine ⟨?_, ?_⟩
  · have hlc : (D.edge γ P).leadingCoeff ≠ 0 := D.coeff_hi_ne hP
    rw [Polynomial.trailingCoeff, Polynomial.leadingCoeff, ← lo, ← hi, ← hlo3, ← hhi3]
    rw [Polynomial.leadingCoeff, ← hi, ← hhi3] at hlc
    have htw : D.lam ^ (γ * (((D.hi γ P).choose 2 : ℤ) - (D.lo γ P).choose 2)) =
        D.tw γ (D.hi γ P) / D.tw γ (D.lo γ P) := by
      rw [Expansion.tw, Expansion.tw, ← zpow_sub₀ D.lam_ne, mul_sub]
    rw [htw]
    have h1 := D.tw_ne_zero γ (D.lo γ P)
    have h2 := D.tw_ne_zero γ (D.hi γ P)
    have h3 : D.lead (P.coeff (D.hi γ P)) ≠ 0 := left_ne_zero_of_mul hlc
    field_simp
  · rw [hlo2, hhi2, len, Nat.cast_sub hl]; ring

/-- **S5 at a given expansion.**  Let `G` have exact order `k = m + 1` and let the edges of `G` at the slopes `S`
have total length `k` (`sum_len_rightFactor`).  Then `g₀ ≠ 0`,
`lead (det C_G) = ∏_{γ ∈ S} (-1)^len · (tc/lc)(edge γ G) · λ^τ` with `τ = ∑ γ (C(hi,2) - C(lo,2))`, and
`ord (det C_G) = ∑ γ len`.  The edges tile `[0, k]` in decreasing order of `γ` (`lo_eq`). -/
theorem det_comp_lead_ord {G : SkewPolynomial F} {m : ℕ} (hG : ExactOrd G (m + 1)) (S : Finset ℤ)
    (hS : ∑ γ ∈ S, D.len γ G = m + 1) :
    G.coeff 0 ≠ 0 ∧
    D.lead (DCurv.comp G (m + 1)).det =
      (∏ γ ∈ S, ((-1) ^ D.len γ G * ((D.edge γ G).trailingCoeff / (D.edge γ G).leadingCoeff))) *
        D.lam ^ (∑ γ ∈ S, γ * (((D.hi γ G).choose 2 : ℤ) - (D.lo γ G).choose 2)) ∧
    D.ord (DCurv.comp G (m + 1)).det = ∑ γ ∈ S, γ * (D.len γ G : ℤ) ∧
    ∀ γ ∈ S, D.lo γ G = ∑ γ' ∈ S.filter (γ < ·), D.len γ' G := by
  have hG0 := hG.ne_zero
  have hlh := fun γ => D.lo_le_hi γ G
  have hord := edges_hord (D := D) hG0
  have hbd : ∀ γ ∈ S, 0 ≤ D.lo γ G ∧ D.hi γ G ≤ m + 1 := fun γ _ => ⟨Nat.zero_le _, D.hi_le_of_ordLT hG.1⟩
  have hsum : ∑ γ ∈ S, (D.hi γ G - D.lo γ G) + 0 = m + 1 := by simpa [len] using hS
  -- leading coefficients
  obtain ⟨hmul, hlo⟩ := telescope_aux (D.lo · G) (D.hi · G) hlh hord (fun b => D.lead (G.coeff b))
    (fun γ => (D.edge γ G).trailingCoeff / (D.edge γ G).leadingCoeff *
      D.lam ^ (γ * (((D.hi γ G).choose 2 : ℤ) - (D.lo γ G).choose 2)))
    (fun γ => (D.edge_step γ hG0).1) S 0 (m + 1) (Nat.zero_le _) hbd hsum
  -- orders (in `Multiplicative ℤ`)
  obtain ⟨hadd, -⟩ := telescope_aux (D.lo · G) (D.hi · G) hlh hord
    (fun b => Multiplicative.ofAdd (D.ord (G.coeff b))) (fun γ => Multiplicative.ofAdd (γ * (D.len γ G : ℤ)))
    (fun γ => by rw [(D.edge_step γ hG0).2, ofAdd_add]) S 0 (m + 1) (Nat.zero_le _) hbd hsum
  have hk : G.coeff (m + 1) ≠ 0 := hG.2
  have hr : ∀ γ ∈ S, (D.edge γ G).trailingCoeff / (D.edge γ G).leadingCoeff *
      D.lam ^ (γ * (((D.hi γ G).choose 2 : ℤ) - (D.lo γ G).choose 2)) ≠ 0 := fun γ _ =>
    mul_ne_zero (div_ne_zero (D.coeff_lo_ne hG0) (D.coeff_hi_ne hG0)) (zpow_ne_zero _ D.lam_ne)
  have h0 : G.coeff 0 ≠ 0 := by
    intro h0
    rw [h0, lead_zero] at hmul
    exact mul_ne_zero (Finset.prod_ne_zero_iff.2 hr) (D.lead_ne_zero hk) hmul.symm
  refine ⟨h0, ?_, ?_, fun γ hγ => by simpa [len] using hlo γ hγ⟩
  · rw [DCurv.det_comp, lead_mul, lead_pow, lead_neg, lead_one, lead_div, hmul,
      mul_div_assoc, div_self (D.lead_ne_zero hk), mul_one, Finset.prod_mul_distrib, D.prod_zpow_eq,
      Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hS]
    ring
  · rw [DCurv.det_comp, D.ord_mul (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) (div_ne_zero h0 hk),
      D.ord_div h0 hk]
    have hpow : D.ord ((-1 : F) ^ (m + 1)) = 0 := by
      rcases neg_one_pow_eq_or F (m + 1) with h | h <;> rw [h]
      · exact D.ord_one
      · rw [D.ord_neg, D.ord_one]
    have := congrArg Multiplicative.toAdd hadd
    rw [toAdd_mul, toAdd_ofAdd, toAdd_ofAdd, toAdd_prod] at this
    simp only [toAdd_ofAdd] at this
    rw [hpow, this]; ring

/-! ## Consequences for the candidate list (what Theorem 7 consumes) -/

/-- A certified valuation and initial form is the edge polynomial. -/
theorem edge_of_isNu {γ ν : ℤ} {P : SkewPolynomial F} (h : D.IsNu γ ν P) :
    D.nu γ P = ν ∧ D.edge γ P = D.inForm γ ν P := by
  have hP : P ≠ 0 := by
    rintro rfl; apply h.2; ext b; rw [coeff_inForm, SkewPolynomial.coeff_zero, map_zero]; simp
  have := (D.isNu_nu γ hP).unique h
  exact ⟨this, by rw [edge, this]⟩

/-- `τ` from the edge lengths alone: the edges tile `[0, k]` in decreasing order of `γ`, so the edge at `γ` starts
at `L γ = ∑_{γ' ∈ S, γ' > γ} ℓ γ'`. -/
def tauOf (S : Finset ℤ) (ℓ : ℤ → ℕ) : ℤ :=
  ∑ γ ∈ S, γ * ((((∑ γ' ∈ S.filter (γ < ·), ℓ γ') + ℓ γ).choose 2 : ℕ) - ((∑ γ' ∈ S.filter (γ < ·), ℓ γ').choose 2 : ℕ) : ℤ)

/-- **S5, final form.**  With `S` a finite set of slopes along which the edges of `G` (exact order `m + 1`) have
total length `m + 1`: `g₀ ≠ 0` and

  `lead (det C_G) = ∏_{γ ∈ S} (-1)^(len γ) · (tc/lc)(edge γ G) · λ^(tauOf S len)`,  `ord (det C_G) = ∑_{γ ∈ S} γ · len γ`.

`(-1)^len · tc/lc` is `(-1)^deg χ · χ(0)/lc χ` for the normalised edge polynomial `χ = edge / X^lo`, i.e. the
product of its roots. -/
theorem lead_ord_det_comp {G : SkewPolynomial F} {m : ℕ} (hG : ExactOrd G (m + 1)) (S : Finset ℤ)
    (hS : ∑ γ ∈ S, D.len γ G = m + 1) :
    G.coeff 0 ≠ 0 ∧
    D.lead (DCurv.comp G (m + 1)).det =
      (∏ γ ∈ S, ((-1) ^ D.len γ G * ((D.edge γ G).trailingCoeff / (D.edge γ G).leadingCoeff))) *
        D.lam ^ tauOf S (D.len · G) ∧
    D.ord (DCurv.comp G (m + 1)).det = ∑ γ ∈ S, γ * (D.len γ G : ℤ) := by
  obtain ⟨h0, h1, h2, h3⟩ := D.det_comp_lead_ord hG S hS
  refine ⟨h0, ?_, h2⟩
  rw [h1, tauOf]
  congr 2
  refine Finset.sum_congr rfl fun γ hγ => ?_
  have hlo := h3 γ hγ
  have hhi : D.hi γ G = D.lo γ G + D.len γ G := by have := D.lo_le_hi γ G; unfold len; omega
  rw [hhi, hlo]

/-- **Tiling.**  If the edges of `G` (exact order `k`) along the slopes `S` have total length `k`, the edge at
`γ ∈ S` starts at `∑_{γ' ∈ S, γ' > γ} len γ'`. -/
theorem lo_eq_of_tight {G : SkewPolynomial F} {k : ℕ} (hG : ExactOrd G k) (S : Finset ℤ)
    (hS : ∑ γ ∈ S, D.len γ G = k) (γ : ℤ) (hγ : γ ∈ S) :
    D.lo γ G = ∑ γ' ∈ S.filter (γ < ·), D.len γ' G := by
  obtain ⟨-, h⟩ := telescope_aux (D.lo · G) (D.hi · G) (fun γ => D.lo_le_hi γ G) (edges_hord (D := D) hG.ne_zero)
    (fun _ => (1 : K)) (fun _ => 1) (fun _ => by simp) S 0 k (Nat.zero_le _)
    (fun γ _ => ⟨Nat.zero_le _, D.hi_le_of_ordLT hG.1⟩) (by simpa [len] using hS)
  simpa [len] using h γ hγ

/-- **The Newton polygon of a right factor from its edge lengths** (the input of the tropical bound, S6): for every
slope `γ ∈ S` and every nonzero coefficient `g_l`,
`ord (g_l) - ord (g_k) ≥ γ (k - l) - ∑_{γ' ∈ S, γ' < γ} (γ - γ') ℓ γ'`. -/
theorem ord_coeff_ge {G : SkewPolynomial F} {k : ℕ} (hG : ExactOrd G k) (S : Finset ℤ)
    (hS : ∑ γ ∈ S, D.len γ G = k) {γ : ℤ} (hγ : γ ∈ S) {l : ℕ} (hl : G.coeff l ≠ 0) :
    γ * ((k : ℤ) - l) - ∑ γ' ∈ S.filter (· < γ), (γ - γ') * (D.len γ' G : ℤ) ≤
      D.ord (G.coeff l) - D.ord (G.coeff k) := by
  have hG0 := hG.ne_zero
  have hlh := fun γ => D.lo_le_hi γ G
  have hord := edges_hord (D := D) hG0
  set S' := S.filter (· < γ) with hS'
  have hsplit : ∑ γ' ∈ S, D.len γ' G =
      ∑ γ' ∈ S.filter (γ < ·), D.len γ' G + D.len γ G + ∑ γ' ∈ S', D.len γ' G := by
    have e1 := Finset.sum_filter_add_sum_filter_not S (· < γ) (fun γ' => D.len γ' G)
    have e2 := Finset.sum_filter_add_sum_filter_not (S.filter fun x => ¬ x < γ) (γ < ·) (fun γ' => D.len γ' G)
    have e3 : (S.filter fun x => ¬ x < γ).filter (γ < ·) = S.filter (γ < ·) := by
      ext x; simp only [Finset.mem_filter]; constructor
      · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩; exact ⟨⟨h1, not_lt.2 h3.le⟩, h3⟩
    have e4 : (S.filter fun x => ¬ x < γ).filter (fun x => ¬ γ < x) = {γ} := by
      ext x; simp only [Finset.mem_filter, Finset.mem_singleton]; constructor
      · rintro ⟨⟨_, h2⟩, h3⟩; omega
      · rintro rfl; exact ⟨⟨hγ, lt_irrefl _⟩, lt_irrefl _⟩
    rw [e3, e4, Finset.sum_singleton] at e2
    rw [← e1, ← e2]; ring
  have hlo := D.lo_eq_of_tight hG S hS γ hγ
  have hhi : D.hi γ G + ∑ γ' ∈ S', D.len γ' G = k := by
    have h1 : D.hi γ G = D.lo γ G + D.len γ G := by have := hlh γ; simp only [len]; omega
    rw [h1, hlo]; omega
  -- `ord (g_{hi γ}) = ord (g_k) + ∑_{γ' < γ} γ' len γ'`
  obtain ⟨hadd, -⟩ := telescope_aux (D.lo · G) (D.hi · G) hlh hord
    (fun b => Multiplicative.ofAdd (D.ord (G.coeff b))) (fun γ => Multiplicative.ofAdd (γ * (D.len γ G : ℤ)))
    (fun γ => by rw [(D.edge_step γ hG0).2, ofAdd_add]) S' (D.hi γ G) k (by omega)
    (fun γ' h' => ⟨hord γ' γ (Finset.mem_filter.1 h').2, D.hi_le_of_ordLT hG.1⟩) (by unfold len at hhi; omega)
  have hord_hi := congrArg Multiplicative.toAdd hadd
  rw [toAdd_mul, toAdd_ofAdd, toAdd_ofAdd, toAdd_prod] at hord_hi
  simp only [toAdd_ofAdd] at hord_hi
  -- the valuation at `γ` is attained at `hi γ`, and bounds `ord (g_l) + γ l`
  obtain ⟨-, hv, -⟩ := D.vertex hG0 (D.coeff_hi_ne (γ := γ) hG0)
  have hlow := le_ord_of_low hl ((D.isNu_nu γ hG0).1 l)
  have hsum : ∑ γ' ∈ S', (γ - γ') * (D.len γ' G : ℤ) =
      γ * (∑ γ' ∈ S', (D.len γ' G : ℤ)) - ∑ γ' ∈ S', γ' * (D.len γ' G : ℤ) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun _ _ => by ring
  have hk : (k : ℤ) = D.hi γ G + ∑ γ' ∈ S', (D.len γ' G : ℤ) := by rw [← hhi]; push_cast; ring
  rw [hsum, hk]
  linarith

/-- **S4 + S5 for the candidate list.**  `P = Y G` with `P` of exact order `n`, `G` of exact order `m + 1`, and `S`
a finite set of slopes along which the edges of `P` have total length `n` (checked on `P`'s data).  Then at every
slope the edge polynomial of `G` divides that of `P` (with `ν_P = ν_Y + ν_G` and the explicit cofactor), the edges
of `G` along `S` have total length `m + 1`, and the leading constant and order of `c_G = det C_G` are the root
products and slope sum of the chosen edge divisors. -/
theorem rightFactor_edges {P Y G : SkewPolynomial F} {n m : ℕ} (hP : ExactOrd P n) (hG : ExactOrd G (m + 1))
    (hfac : P = Y * G) (S : Finset ℤ) (hS : ∑ γ ∈ S, D.len γ P = n) :
    (∀ γ, D.nu γ P = D.nu γ Y + D.nu γ G ∧
      D.edge γ P = (D.edge γ Y).comp (Polynomial.C (D.lam ^ D.nu γ G) * Polynomial.X) * D.edge γ G) ∧
    ∑ γ ∈ S, D.len γ G = m + 1 ∧
    (∀ γ ∈ S, D.lo γ G = ∑ γ' ∈ S.filter (γ < ·), D.len γ' G) ∧
    G.coeff 0 ≠ 0 ∧
    D.lead (DCurv.comp G (m + 1)).det =
      (∏ γ ∈ S, ((-1) ^ D.len γ G * ((D.edge γ G).trailingCoeff / (D.edge γ G).leadingCoeff))) *
        D.lam ^ tauOf S (D.len · G) ∧
    D.ord (DCurv.comp G (m + 1)).det = ∑ γ ∈ S, γ * (D.len γ G : ℤ) := by
  have hY : Y ≠ 0 := by rintro rfl; rw [zero_mul] at hfac; exact hP.ne_zero hfac
  have hG0 := hG.ne_zero
  have hSG := D.sum_len_rightFactor hP hG hfac S hS
  obtain ⟨h0, h1, h2⟩ := D.lead_ord_det_comp hG S hSG
  exact ⟨fun γ => ⟨by rw [hfac, D.nu_mul γ hY hG0], by rw [hfac, D.edge_mul γ hY hG0]⟩, hSG,
    fun γ hγ => D.lo_eq_of_tight hG S hSG γ hγ, h0, h1, h2⟩

end Expansion

end JonesRec.Ore.Sys
