import JonesRec.Ore.Pluecker

/-!
# The system route: the tropical bound on the Plücker vector of a right factor (S6)

`F` is a field with a `Multiplicative ℕ`-action, `σ = ofAdd 1 • ·`, and `v : Valuation F ℤᵐ⁰` a valuation with
`v ∘ σ = v` (the `x`-adic valuation at `0`, or the valuation at `∞`, of `ℚ(x)` with `σ(x) = g x`:
`Sys/ValQ.lean`).  `G` has exact order `s = k + 1`, and `projMat G s n` (`Pluecker.lean`) has as
column `i` the coordinates of `Eⁱ mod D G`.  Unit C's elementary replacement of its Lemma 6 (C.md §3.5, E.md §6.5):

* column `i + 1` is `comp G s · σ(column i)` (`projMat_succ`), i.e.
  `col_{i+1}[l] = σ(col_i[l-1]) - (g_l / g_s) σ(col_i[s-1])`;
* so if `v (g_l / g_s) ≤ exp (-(N l - N s))` for every `l < s` (for `v` the `x`-adic valuation this says
  `ord₀ g_l - ord₀ g_s ≥ N l - N s`; `N` is the lower hull of `G` at `0`, determined by its slope multiset, i.e. by the
  class `S0` of Theorem 7), a table `T` of lower bounds for `ord col_i[l]` that satisfies the **min-plus recursion**
  `T (i+1) l ≤ min (T i (l-1), T i (s-1) + N l - N s)` bounds every column (`val_projMat_le`);
* the Leibniz expansion bounds every `s × s` minor, i.e. every Plücker coordinate, by the **tropical determinant**
  (`val_pl_le`), and an **integral dual certificate** of the assignment problem (`DualOK`: `u i ≤ 0`,
  `u i + w l ≤ T i l`) turns that into one number: `v (pl J) ≤ exp μ` whenever `-μ ≤ ∑ u + ∑ w`
  (`val_pl_le_exp`).  This `μ` is exactly unit C's `mu` (and at `∞` its `delta`) of `aj/mincert_check.py`
  (`trop_best`): the certificates' values are the optimum of that assignment problem, and the dual optimum is integral
  and equal to it (total unimodularity); `out/l7/S6/dual_check.py` computes the duals for all 515 cases in
  `out/mincert/` and checks them.

Everything here is characteristic-free and uses only `v (a * b) = v a * v b`, the ultrametric inequality and
`v ∘ σ = v`: no formal solutions, no Newton–Puiseux theory, no Smith forms.

`tw : WithTop ℤ → ℤᵐ⁰` (`b ↦ exp (-b)`, `⊤ ↦ 0`) turns the additive (min-plus) bounds into valuation bounds.

**Headlines** (namespace `JonesRec.Ore.Sys`): `tw`, `tStep`, `tRow`, **`val_projMat_le`**, **`val_pl_le`**,
**`DualOK`**, **`sum_ge_of_dual`**, `val_pl_le_exp`, **`val_pl_le_exp_tRow`**, `hull0`, `hullInf` (the certificate's
`N` from a slope list, kernel-computable), `hN_of_orders`; and `val_units_smul` (a unit of `ℤ` does not change a
valuation, for any value group `Γ₀`; used by `Sys/OrbitLA.lean` too).

Landed from the L7 pilot S6 (`Trop.lean`); the only change is that `val_units_smul` is stated for any linearly
ordered value group `Γ₀` instead of `ℤᵐ⁰` (it replaces the pilot's duplicate `val_units_smul'` in `OrbitLA`).
-/

namespace JonesRec.Ore.Sys

open SkewPolynomial Multiplicative JonesRec.Ore JonesRec.Ore.DCurv WithZero Finset

/-! ## `tw`: from `WithTop ℤ` (orders) to `ℤᵐ⁰` (valuations) -/

/-- `tw b = exp (-b)`, `tw ⊤ = 0`: an order `≥ b` is a valuation `≤ tw b`. -/
def tw : WithTop ℤ → ℤᵐ⁰
  | none => 0
  | some a => exp (-a)

@[simp] lemma tw_top : tw ⊤ = 0 := rfl

@[simp] lemma tw_coe (a : ℤ) : tw (a : WithTop ℤ) = exp (-a) := rfl

@[simp] lemma tw_zero : tw 0 = 1 := by
  rw [show (0 : WithTop ℤ) = ((0 : ℤ) : WithTop ℤ) from rfl, tw_coe, neg_zero, exp_zero]

lemma tw_add (a b : WithTop ℤ) : tw (a + b) = tw a * tw b := by
  induction a using WithTop.recTopCoe with
  | top => simp
  | coe a =>
    induction b using WithTop.recTopCoe with
    | top => simp
    | coe b => rw [← WithTop.coe_add, tw_coe, tw_coe, tw_coe, neg_add, exp_add]

/-- `tw` is antitone. -/
lemma tw_anti {a b : WithTop ℤ} (h : a ≤ b) : tw b ≤ tw a := by
  induction b using WithTop.recTopCoe with
  | top => simp
  | coe b =>
    induction a using WithTop.recTopCoe with
    | top => exact absurd h (by simp)
    | coe a =>
      rw [tw_coe, tw_coe, exp_le_exp, neg_le_neg_iff]
      exact WithTop.coe_le_coe.1 h

lemma tw_sum {ι : Type*} (s : Finset ι) (f : ι → WithTop ℤ) : tw (∑ i ∈ s, f i) = ∏ i ∈ s, tw (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => rw [sum_insert hj, prod_insert hj, tw_add, ih]

/-! ## The column recursion of `projMat` -/

section Columns

variable {F : Type*} [Field F] [MulSemiringAction (Multiplicative ℕ) F]

/-- `Eⁱ⁺¹ mod D G = E · (Eⁱ mod D G) mod D G`: column `i + 1` of `projMat` is `comp G s · σ(column i)`. -/
lemma projMat_succ {G : SkewPolynomial F} {s : ℕ} (hG : ExactOrd G s) {n i : ℕ} (hi : i + 1 < n) (l : Fin s) :
    projMat G s n l ⟨i + 1, hi⟩ =
      ∑ j : Fin s, comp G s l j * σF (projMat G s n j ⟨i, by omega⟩) := by
  have hX : (monomial (i + 1) (1 : F)) = SkewPolynomial.X * monomial i 1 := by
    rw [X_mul_monomial, show φ (1 : F) = 1 from map_one _]
  have h : coords G s (monomial (i + 1) (1 : F)) =
      (comp G s).mulVec (σF ∘ coords G s (monomial i (1 : F))) := by
    rw [hX, ← coords_X_mul_ofVec hG, ofVec_coords hG]
    unfold coords
    rw [rem_mul_rem hG]
  have := congrFun h l
  simp only [Matrix.mulVec, dotProduct, Function.comp_apply] at this
  exact this

/-- Column `0` of `projMat` is `e₀`. -/
lemma projMat_zero {G : SkewPolynomial F} {s : ℕ} (hG : ExactOrd G s) {n : ℕ} (hn : 0 < n) (hs : 0 < s)
    (l : Fin s) : projMat G s n l ⟨0, hn⟩ = if (l : ℕ) = 0 then 1 else 0 := by
  show coords G s (monomial 0 1) l = _
  simp only [coords, rem_of_ordLT hG (ordLT_monomial hs _), coeff_monomial]
  by_cases h : (l : ℕ) = 0
  · rw [if_pos h.symm, if_pos h]
  · rw [if_neg (fun h' => h h'.symm), if_neg h]

end Columns

/-! ## The min-plus recursion -/

/-- One min-plus step for the bounds of `ord col_i[l]`: `min (T (l-1), T (s-1) + N l - N s)`, with `T (-1) = ⊤`
(`s = k + 1`). -/
def tStep (N : ℕ → ℤ) (k : ℕ) (b : Fin (k + 1) → WithTop ℤ) (l : Fin (k + 1)) : WithTop ℤ :=
  min (if h : (l : ℕ) = 0 then ⊤ else b ⟨(l : ℕ) - 1, by have := l.isLt; omega⟩)
    (b (Fin.last k) + ((N l - N (k + 1) : ℤ) : WithTop ℤ))

/-- The table of unit C's `tropical.py` (`B`): row `0` is `e₀` (`0` at `l = 0`, `⊤` elsewhere), then `tStep`. -/
def tRow (N : ℕ → ℤ) (k : ℕ) : ℕ → Fin (k + 1) → WithTop ℤ
  | 0 => fun l => if (l : ℕ) = 0 then 0 else ⊤
  | i + 1 => tStep N k (tRow N k i)

lemma tRow_zero (N : ℕ → ℤ) (k : ℕ) : tRow N k 0 0 ≤ 0 := by simp [tRow]

lemma tRow_succ (N : ℕ → ℤ) (k i : ℕ) (l : Fin (k + 1)) : tRow N k (i + 1) l ≤ tStep N k (tRow N k i) l :=
  le_rfl

section Bound

variable {F : Type*} [Field F] [MulSemiringAction (Multiplicative ℕ) F]

/-- **The column bound.**  If `v ∘ σ = v`, `v (g_l / g_s) ≤ exp (-(N l - N s))` for every `l`, and a table `T`
satisfies `T 0 0 ≤ 0` and the min-plus recursion, then `v (col_i[l]) ≤ tw (T i l)`, i.e. `ord col_i[l] ≥ T i l`. -/
theorem val_projMat_le (v : Valuation F ℤᵐ⁰) (hv : ∀ a, v (σF a) = v a) {G : SkewPolynomial F} {k : ℕ}
    (hG : ExactOrd G (k + 1)) (n : ℕ) (N : ℕ → ℤ)
    (hN : ∀ l : Fin (k + 1), v (G.coeff l / G.coeff (k + 1)) ≤ tw ((N l - N (k + 1) : ℤ) : WithTop ℤ))
    (T : ℕ → Fin (k + 1) → WithTop ℤ) (hT0 : T 0 0 ≤ 0)
    (hT : ∀ i, i + 1 < n → ∀ l, T (i + 1) l ≤ tStep N k (T i) l) (i : ℕ) (hi : i < n) (l : Fin (k + 1)) :
    v (projMat G (k + 1) n l ⟨i, hi⟩) ≤ tw (T i l) := by
  induction i generalizing l with
  | zero =>
    rw [projMat_zero hG hi (Nat.succ_pos k)]
    split_ifs with h
    · rw [Valuation.map_one]
      have hl : l = 0 := Fin.ext h
      subst hl
      simpa using tw_anti hT0
    · rw [Valuation.map_zero]; exact zero_le
  | succ i ih =>
    refine le_trans ?_ (tw_anti (hT i hi l))
    rw [projMat_succ hG hi]
    refine Valuation.map_sum_le v fun j _ => ?_
    rw [Valuation.map_mul, hv]
    have hj := ih (by omega) j
    by_cases hlast : (j : ℕ) + 1 < k + 1
    · simp only [comp, Matrix.of_apply, if_pos hlast]
      split_ifs with hlj
      · rw [Valuation.map_one, one_mul]
        refine le_trans hj (tw_anti ?_)
        have hl0 : ¬ (l : ℕ) = 0 := by omega
        have hjl : (⟨(l : ℕ) - 1, by have := l.isLt; omega⟩ : Fin (k + 1)) = j := Fin.ext (by simp; omega)
        simp only [tStep, dif_neg hl0, hjl]
        exact min_le_left _ _
      · rw [Valuation.map_zero, zero_mul]; exact zero_le
    · have hjl : j = Fin.last k := Fin.ext (by have := j.isLt; simp; omega)
      subst hjl
      simp only [comp, Matrix.of_apply, if_neg hlast, Valuation.map_neg]
      calc v (G.coeff l / G.coeff (k + 1)) * v (projMat G (k + 1) n (Fin.last k) ⟨i, by omega⟩)
          ≤ tw ((N l - N (k + 1) : ℤ) : WithTop ℤ) * tw (T i (Fin.last k)) := mul_le_mul' (hN l) hj
        _ = tw (T i (Fin.last k) + ((N l - N (k + 1) : ℤ) : WithTop ℤ)) := by rw [tw_add, mul_comm]
        _ ≤ tw (tStep N k (T i) l) := tw_anti (min_le_right _ _)

omit [MulSemiringAction (Multiplicative ℕ) F] in
/-- A unit of `ℤ` acting on `F` does not change valuations. -/
lemma val_units_smul {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation F Γ₀) (e : ℤˣ) (a : F) :
    v (e • a) = v a := by
  rcases Int.units_eq_one_or e with rfl | rfl
  · rw [one_smul]
  · rw [Units.neg_smul, one_smul, Valuation.map_neg]

/-- **The tropical determinant bound.**  Every Plücker coordinate is bounded by the tropical determinant of the
table restricted to the rows `J`. -/
theorem val_pl_le (v : Valuation F ℤᵐ⁰) (hv : ∀ a, v (σF a) = v a) {G : SkewPolynomial F} {k : ℕ}
    (hG : ExactOrd G (k + 1)) (n : ℕ) (N : ℕ → ℤ)
    (hN : ∀ l : Fin (k + 1), v (G.coeff l / G.coeff (k + 1)) ≤ tw ((N l - N (k + 1) : ℤ) : WithTop ℤ))
    (T : ℕ → Fin (k + 1) → WithTop ℤ) (hT0 : T 0 0 ≤ 0)
    (hT : ∀ i, i + 1 < n → ∀ l, T (i + 1) l ≤ tStep N k (T i) l) (J : Incr (k + 1) n) :
    v (pl G (k + 1) n J) ≤
      Finset.univ.sup fun π : Equiv.Perm (Fin (k + 1)) => tw (∑ t, T (J.1 t) (π t)) := by
  rw [pl, Matrix.det_apply]
  refine Valuation.map_sum_le v fun π _ => ?_
  rw [val_units_smul, map_prod]
  refine le_trans ?_ (Finset.le_sup (f := fun π : Equiv.Perm (Fin (k + 1)) => tw (∑ t, T (J.1 t) (π t)))
    (Finset.mem_univ π))
  simp only [tw_sum]
  refine Finset.prod_le_prod' fun t _ => ?_
  exact val_projMat_le v hv hG n N hN T hT0 hT (J.1 t) (J.1 t).isLt (π t)

/-! ## The dual certificate of the assignment problem -/

/-- Integral dual potentials for `min_{J, π} ∑_t T (J t) (π t)` (a matching of all `k + 1` columns into distinct
rows `< n`): `u i ≤ 0` on rows, and `u i + w l ≤ T i l` everywhere. -/
def DualOK (T : ℕ → Fin (k + 1) → WithTop ℤ) (n : ℕ) (u : Fin n → ℤ) (w : Fin (k + 1) → ℤ) : Prop :=
  (∀ i, u i ≤ 0) ∧ ∀ (i : Fin n) (l : Fin (k + 1)), (((u i + w l : ℤ)) : WithTop ℤ) ≤ T i l

instance (T : ℕ → Fin (k + 1) → WithTop ℤ) (n : ℕ) (u : Fin n → ℤ) (w : Fin (k + 1) → ℤ) :
    Decidable (DualOK T n u w) := by unfold DualOK; infer_instance

/-- Weak duality: every matching costs at least `∑ u + ∑ w`. -/
theorem sum_ge_of_dual {T : ℕ → Fin (k + 1) → WithTop ℤ} {n : ℕ} {u : Fin n → ℤ} {w : Fin (k + 1) → ℤ}
    (hd : DualOK T n u w) (J : Incr (k + 1) n) (π : Equiv.Perm (Fin (k + 1))) :
    (((∑ i, u i + ∑ l, w l : ℤ)) : WithTop ℤ) ≤ ∑ t, T (J.1 t) (π t) := by
  classical
  calc (((∑ i, u i + ∑ l, w l : ℤ)) : WithTop ℤ)
      ≤ (((∑ t, (u (J.1 t) + w (π t)) : ℤ)) : WithTop ℤ) := by
        rw [WithTop.coe_le_coe, sum_add_distrib, Equiv.sum_comp π w]
        refine add_le_add_left ?_ _
        rw [← Finset.sum_image (f := u) (g := J.1) (s := univ) fun a _ b _ h => J.2.injective h]
        rw [← Finset.sum_sdiff (Finset.subset_univ (Finset.image J.1 univ))]
        have : ∑ x ∈ univ \ Finset.image J.1 univ, u x ≤ 0 := Finset.sum_nonpos fun i _ => hd.1 i
        linarith
    _ = ∑ t, (((u (J.1 t) + w (π t) : ℤ)) : WithTop ℤ) := WithTop.coe_sum _ _
    _ ≤ ∑ t, T (J.1 t) (π t) := Finset.sum_le_sum fun t _ => hd.2 (J.1 t) (π t)

/-- **The headline of S6.**  Under the hull hypothesis `hN`, a min-plus table `T` and an integral dual certificate
`(u, w)` with `-μ ≤ ∑ u + ∑ w`, every Plücker coordinate of the right factor `G` satisfies `v (pl J) ≤ exp μ`; for
the `x`-adic valuation: `ord₀ (pl J) ≥ -μ`; for the valuation at `∞`: `deg (pl J) ≤ μ` (unit C's `delta`). -/
theorem val_pl_le_exp (v : Valuation F ℤᵐ⁰) (hv : ∀ a, v (σF a) = v a) {G : SkewPolynomial F} {k : ℕ}
    (hG : ExactOrd G (k + 1)) (n : ℕ) (N : ℕ → ℤ)
    (hN : ∀ l : Fin (k + 1), v (G.coeff l / G.coeff (k + 1)) ≤ tw ((N l - N (k + 1) : ℤ) : WithTop ℤ))
    (T : ℕ → Fin (k + 1) → WithTop ℤ) (hT0 : T 0 0 ≤ 0)
    (hT : ∀ i, i + 1 < n → ∀ l, T (i + 1) l ≤ tStep N k (T i) l)
    (u : Fin n → ℤ) (w : Fin (k + 1) → ℤ) (hd : DualOK T n u w) (μ : ℤ) (hμ : -μ ≤ ∑ i, u i + ∑ l, w l)
    (J : Incr (k + 1) n) : v (pl G (k + 1) n J) ≤ exp μ := by
  refine le_trans (val_pl_le v hv hG n N hN T hT0 hT J) (Finset.sup_le fun π _ => ?_)
  have h := tw_anti (le_trans (WithTop.coe_le_coe.2 hμ) (sum_ge_of_dual hd J π))
  rwa [tw_coe, neg_neg] at h

/-- The same with unit C's own table `tRow` (row `0` = `e₀`, then `tStep`): only the dual certificate is data. -/
theorem val_pl_le_exp_tRow (v : Valuation F ℤᵐ⁰) (hv : ∀ a, v (σF a) = v a) {G : SkewPolynomial F} {k : ℕ}
    (hG : ExactOrd G (k + 1)) (n : ℕ) (N : ℕ → ℤ)
    (hN : ∀ l : Fin (k + 1), v (G.coeff l / G.coeff (k + 1)) ≤ tw ((N l - N (k + 1) : ℤ) : WithTop ℤ))
    (u : Fin n → ℤ) (w : Fin (k + 1) → ℤ) (hd : DualOK (tRow N k) n u w) (μ : ℤ)
    (hμ : -μ ≤ ∑ i, u i + ∑ l, w l) (J : Incr (k + 1) n) : v (pl G (k + 1) n J) ≤ exp μ :=
  val_pl_le_exp v hv hG n N hN (tRow N k) (tRow_zero N k) (fun i _ l => tRow_succ N k i l) u w hd μ hμ J

end Bound

/-! ## The hulls of a slope multiset (the certificate's `N`) -/

/-- The lower hull at `0` from a slope multiset: `N i = -(γ_(0) + … + γ_(i-1))` with the slopes sorted decreasingly
(`aj/mincert_check.py`, `trop_best`, `at_inf = False`). -/
def hull0 (γs : List ℤ) (i : ℕ) : ℤ := -((γs.insertionSort (· ≥ ·)).take i).sum

/-- At `∞`: `N i = γ_(0) + … + γ_(i-1)` with the slopes sorted increasingly (`trop_best`, `at_inf = True`, after the
sign flip). -/
def hullInf (γs : List ℤ) (i : ℕ) : ℤ := ((γs.insertionSort (· ≤ ·)).take i).sum

/-- **The hull hypothesis from orders** (the interface to S4): if `v (g_l) ≤ exp (-A l)` for every `l ≤ s`,
`v (g_s) = exp (-A s)` exactly, and `A l - A s ≥ N l - N s` (for the `x`-adic valuation: `ord₀ g_l ≥ A l`, equality at
`l = s`, and `A` lies on or above the hull `N` normalised at `s`), then `hN` holds. -/
theorem hN_of_orders {F : Type*} [Field F] (v : Valuation F ℤᵐ⁰) {G : SkewPolynomial F} {k : ℕ}
    (N A : ℕ → ℤ) (hA : ∀ l : Fin (k + 1), v (G.coeff l) ≤ exp (-A l))
    (hs : v (G.coeff (k + 1)) = exp (-A (k + 1))) (hNA : ∀ l : Fin (k + 1), N l - N (k + 1) ≤ A l - A (k + 1))
    (l : Fin (k + 1)) : v (G.coeff l / G.coeff (k + 1)) ≤ tw ((N l - N (k + 1) : ℤ) : WithTop ℤ) := by
  rw [map_div₀, hs, tw_coe, div_eq_mul_inv, ← exp_neg, neg_neg]
  calc v (G.coeff l) * exp (A (k + 1)) ≤ exp (-A l) * exp (A (k + 1)) := mul_le_mul_left (hA l) _
    _ = exp (-(A l - A (k + 1))) := by rw [← exp_add]; congr 1; ring
    _ ≤ exp (-(N l - N (k + 1))) := exp_le_exp.2 (neg_le_neg (hNA l))

end JonesRec.Ore.Sys
