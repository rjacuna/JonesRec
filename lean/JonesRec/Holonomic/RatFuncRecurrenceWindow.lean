import JonesRec.Ore.RecurrenceBounds
import JonesRec.Ore.ZeroWindow
import JonesRec.Holonomic.PolynomialOreAction
import Mathlib.FieldTheory.RatFunc.Degree

/-! Quantitative zero windows for polynomial Ore coefficients over ℚ(A),
with Q acting by A^(-4N). Rational-degree separation derives regularity;
the source must separately supply the recurrence order/degree budgets. -/
namespace JonesRec.Holonomic.RatFuncRecurrenceWindow
open Polynomial
noncomputable section
abbrev F := RatFunc ℚ

def q : F := RatFunc.X ^ (-4 : ℤ)

theorem q_ne_zero : q ≠ 0 := zpow_ne_zero _ RatFunc.X_ne_zero

theorem degree_pow (a : F) (ha : a ≠ 0) (n : ℕ) :
    (a^n).intDegree = (n : ℤ)*a.intDegree := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, RatFunc.intDegree_mul (pow_ne_zero n ha) ha, ih]
    push_cast
    ring

theorem degree_q : q.intDegree = -4 := by
  change ((RatFunc.X : F)^(-4 : ℤ)).intDegree = -4
  rw [show (-4 : ℤ) = -(4 : ℕ) by rfl, zpow_neg, zpow_natCast, RatFunc.intDegree_inv,
    degree_pow RatFunc.X RatFunc.X_ne_zero]
  simp

/-- Degree of a nonzero finite sum is at most the greatest allowed degree.
The nonzero premise is essential because intDegree(0) is defined as zero. -/
theorem degree_sum_le {ι : Type*} (S : Finset ι) (f : ι → F) (B : ℤ)
    (hb : ∀ i ∈ S, f i ≠ 0 → (f i).intDegree ≤ B) (hz : ∑ i ∈ S, f i ≠ 0) :
    (∑ i ∈ S, f i).intDegree ≤ B := by
  classical
  induction S using Finset.induction_on with
  | empty => simp at hz
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi] at hz ⊢
    by_cases hf : f i = 0
    · rw [hf,zero_add] at hz ⊢
      exact ih (fun j hj => hb j (Finset.mem_insert_of_mem hj)) hz
    by_cases hs : ∑ j ∈ S, f j = 0
    · rw [hs,add_zero]
      exact hb i (Finset.mem_insert_self i S) hf
    exact (RatFunc.intDegree_add_le hs hz).trans (max_le
      (hb i (Finset.mem_insert_self i S) hf)
      (ih (fun j hj => hb j (Finset.mem_insert_of_mem hj)) hs))

/-- A unique strictly largest rational degree cannot cancel in a finite sum. -/
theorem sum_ne_zero_of_dominant {ι : Type*} (S : Finset ι) (f : ι → F) (i : ι)
    (hi : i ∈ S) (hfi : f i ≠ 0)
    (hd : ∀ j ∈ S, j ≠ i → f j ≠ 0 → (f j).intDegree < (f i).intDegree) :
    ∑ j ∈ S, f j ≠ 0 := by
  classical
  intro hz
  have he : f i = -(∑ j ∈ S.erase i, f j) := by
    have hsum := Finset.sum_erase_add S f hi
    rw [hz] at hsum
    exact eq_neg_of_add_eq_zero_right hsum
  have hs : ∑ j ∈ S.erase i, f j ≠ 0 := by
    intro h
    exact hfi (by simpa [h] using he)
  have hb := degree_sum_le (S.erase i) f ((f i).intDegree-1)
    (fun j hj hfj => by
      have h := hd j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj) hfj
      omega) hs
  have he' := congrArg RatFunc.intDegree he
  rw [RatFunc.intDegree_neg] at he'
  omega

/-- A concrete rational coefficient height: numerator and denominator degrees
are bounded separately, without needing common-denominator construction. -/
def CoeffBounds (P : Polynomial F) (numBound denBound : ℕ) : Prop :=
  ∀ i ∈ P.support, (P.coeff i).num.natDegree ≤ numBound ∧
    (P.coeff i).denom.natDegree ≤ denBound

theorem coefficient_degree_bounds (P : Polynomial F) (U V : ℕ) (h : CoeffBounds P U V)
    (i : ℕ) (hi : i ∈ P.support) :
    -(V : ℤ) ≤ (P.coeff i).intDegree ∧ (P.coeff i).intDegree ≤ (U : ℤ) := by
  obtain ⟨hn,hd⟩ := h i hi
  unfold RatFunc.intDegree
  omega

/-- For Q=A^(-4N), successive Q powers are separated by 4N in degree.
Once 4N exceeds numerator+denominator degree budgets, the least supported
Q power is a unique dominating term. -/
theorem eval_ne_zero (P : Polynomial F) (hP : P ≠ 0) (U V n : ℕ)
    (hb : CoeffBounds P U V) (hn : U+V < 4*n) : P.eval (q^n) ≠ 0 := by
  classical
  have hs : P.support.Nonempty := Polynomial.support_nonempty.mpr hP
  let i := P.support.min' hs
  have hi : i ∈ P.support := Finset.min'_mem P.support hs
  have hc : P.coeff i ≠ 0 := Polynomial.mem_support_iff.mp hi
  rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
  apply sum_ne_zero_of_dominant P.support (fun j => P.coeff j * (q^n)^j) i hi
  · exact mul_ne_zero hc (pow_ne_zero i (pow_ne_zero n q_ne_zero))
  · intro j hj hji hfj
    have hij : i < j := lt_of_le_of_ne (Finset.min'_le P.support j hj) (Ne.symm hji)
    have hcj : P.coeff j ≠ 0 := Polynomial.mem_support_iff.mp hj
    rw [RatFunc.intDegree_mul hcj (pow_ne_zero j (pow_ne_zero n q_ne_zero)),
      RatFunc.intDegree_mul hc (pow_ne_zero i (pow_ne_zero n q_ne_zero))]
    simp only [degree_pow (q^n) (pow_ne_zero n q_ne_zero), degree_pow q q_ne_zero, degree_q]
    obtain ⟨hlo,hup⟩ := coefficient_degree_bounds P U V hb i hi
    obtain ⟨hlo',hup'⟩ := coefficient_degree_bounds P U V hb j hj
    have hgap : (4 : ℤ)*n ≤ 4*n*((j : ℤ)-i) := by
      have hj' : (1 : ℤ) ≤ (j : ℤ)-i := by omega
      nlinarith
    have hn' : (U : ℤ)+V < 4*n := by exact_mod_cast hn
    nlinarith

/-- Intrinsic heights for an explicitly supplied rational-coefficient
polynomial. Source-derived quantitative budgets may replace these maxima. -/
def numeratorBound (P : Polynomial F) : ℕ :=
  P.support.sup (fun i => (P.coeff i).num.natDegree)
def denominatorBound (P : Polynomial F) : ℕ :=
  P.support.sup (fun i => (P.coeff i).denom.natDegree)

theorem coefficient_bounds_self (P : Polynomial F) :
    CoeffBounds P (numeratorBound P) (denominatorBound P) := by
  intro i hi
  exact ⟨Finset.le_sup (f := fun i => (P.coeff i).num.natDegree) hi,
    Finset.le_sup (f := fun i => (P.coeff i).denom.natDegree) hi⟩

def regularFrom (U V : ℕ) : ℕ := (U+V)/4+1

def cutoff (onset U V order : ℕ) : ℕ := max onset (regularFrom U V) + order

theorem eval_ne_zero_from (P : Polynomial F) (hP : P ≠ 0) (U V n : ℕ)
    (hb : CoeffBounds P U V) (hn : regularFrom U V ≤ n) : P.eval (q^n) ≠ 0 :=
  eval_ne_zero P hP U V n hb (by unfold regularFrom at hn; omega)

/-- An existential recurrence with quantitative coefficient bounds, supplied
by source elimination. Neither the recurrence itself nor any zero-value
claim is an input to the executable cutoff function. -/
def HasRecurrenceBounds (u : ℕ → F) (onset U V order : ℕ) : Prop :=
  ∃ r ≤ order, ∃ a : ℕ → Polynomial F,
    a r ≠ 0 ∧ CoeffBounds (a r) U V ∧
    (∀ n, onset ≤ n → ∑ i ∈ Finset.range (r+1), (a i).eval (q^n) * u (n+i) = 0)

/-- Source elimination may give a bounded nonzero coefficient family without
identifying its last nonzero E coefficient. Select that index only inside
the proof; the numerical window still uses the supplied order bound. -/
theorem bounds_of_nonzero_family (u : ℕ → F) (onset U V order : ℕ)
    (a : ℕ → Polynomial F)
    (ha : ∃ i ≤ order, a i ≠ 0)
    (hb : ∀ i ≤ order, CoeffBounds (a i) U V)
    (hrec : ∀ n, onset ≤ n →
      ∑ i ∈ Finset.range (order+1), (a i).eval (q^n) * u (n+i) = 0) :
    HasRecurrenceBounds u onset U V order := by
  classical
  let S := (Finset.range (order+1)).filter (fun i => a i ≠ 0)
  have hs : S.Nonempty := by
    obtain ⟨i,hi,hai⟩ := ha
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hai⟩⟩
  let r := S.max' hs
  have hrm := Finset.mem_filter.mp (S.max'_mem hs)
  have hr : r ≤ order := by have := Finset.mem_range.mp hrm.1; omega
  refine ⟨r,hr,a,hrm.2,hb r hr,?_⟩
  intro n hn
  have he : (∑ i ∈ Finset.range (r+1), (a i).eval (q^n) * u (n+i)) =
      ∑ i ∈ Finset.range (order+1), (a i).eval (q^n) * u (n+i) := by
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro i hi hir
    have hai : a i = 0 := by
      by_contra hai
      have his : i ∈ S := Finset.mem_filter.mpr ⟨hi,hai⟩
      have hle : i ≤ r := S.le_max' i his
      exact hir (Finset.mem_range.mpr (by omega))
    simp [hai]
  rw [he]
  exact hrec n hn

theorem regularity_of_bounds {u : ℕ → F} {onset U V order : ℕ}
    (h : HasRecurrenceBounds u onset U V order) :
    JonesRec.Ore.HasRecurrenceBounds u onset ((U+V)/4) order := by
  obtain ⟨r,hr,a,ha,hb,hrec⟩ := h
  refine ⟨r,hr,fun i n => (a i).eval (q^n),hrec,?_⟩
  intro n hn
  exact eval_ne_zero_from (a r) ha U V n hb (by unfold regularFrom; omega)

/-- Sufficient prefix length, including all indices before the singularity
bound and before the recurrence's onset. Order zero is supported. -/
theorem zero_of_windows {u : ℕ → F} {onset U V order : ℕ}
    (h : HasRecurrenceBounds u onset U V order)
    (hw : ∀ n < cutoff onset U V order, u n = 0) : ∀ n, u n = 0 := by
  exact JonesRec.Ore.zero_of_recurrence_bounds (regularity_of_bounds h) hw

theorem zero_iff_windows {u : ℕ → F} {onset U V order : ℕ}
    (h : HasRecurrenceBounds u onset U V order) :
    (∀ n, u n = 0) ↔ (∀ n < cutoff onset U V order, u n = 0) :=
  ⟨fun hu n _ => hu n, zero_of_windows h⟩

/-- The bridge for a guessed polynomial Ore operator at the Jones/Habiro
parameter q=A^(-4). Its quantitative residual bounds must be derived from
the sequence presentation; this theorem does not manufacture those bounds. -/
theorem operator_annihilates_iff_windows
    (f : ℕ → F) (G : PolynomialOreAction.Op (K := F) q)
    (onset U V order : ℕ)
    (h : HasRecurrenceBounds (PolynomialOreAction.act q q_ne_zero G f) onset U V order) :
    (∀ n, PolynomialOreAction.act q q_ne_zero G f n = 0) ↔
      (∀ n < cutoff onset U V order, PolynomialOreAction.act q q_ne_zero G f n = 0) :=
  zero_iff_windows h

#print axioms zero_of_windows
#print axioms operator_annihilates_iff_windows
#print axioms eval_ne_zero
end
end JonesRec.Holonomic.RatFuncRecurrenceWindow
