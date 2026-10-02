import JonesRec.Recon.SparseHornerPolynomial
import JonesRec.Recon.PolynomialCircuit
import Mathlib.Tactic.FinCases

/-! Sparse symbolic coefficient data and the separating polynomial map.
An identity after packing is lifted only within a proved degree box. -/
namespace JonesRec.Recon.SparseBivariateCircuit
open PolynomialCircuit
abbrev Variables := Fin 2

noncomputable def inner {R : Type*} [CommSemiring R] :
    List (ℕ × R) → MvPolynomial Variables R
  | [] => 0
  | (n,a)::rest => MvPolynomial.C a * MvPolynomial.X 0 ^ n + inner rest

noncomputable def denote {R : Type*} [CommSemiring R] :
    List (ℕ × List (ℕ × R)) → MvPolynomial Variables R
  | [] => 0
  | (n,l)::rest => inner l * MvPolynomial.X 1 ^ n + denote rest

theorem pack_inner (L : ℕ) (l : List (ℕ × ℤ)) :
    pack 2 L (inner l) = SparseHornerPolynomial.denote l := by
  induction l with
  | nil => simp [inner, SparseHornerPolynomial.denote]
  | cons p rest ih =>
    rcases p with ⟨n,a⟩
    simp only [inner, map_add, map_mul, map_pow, pack_C, pack_X, ih,
      SparseHornerPolynomial.denote]
    simp only [Fin.val_zero, pow_zero, pow_one]
    rw [Polynomial.C_mul_X_pow_eq_monomial]

theorem pack_denote (L : ℕ) (g : List (ℕ × List (ℕ × ℤ))) :
    pack 2 L (denote g) = SparseHornerPolynomial.nestedDenote (L+1) g := by
  induction g with
  | nil => simp [denote, SparseHornerPolynomial.nestedDenote,
      SparseHornerPolynomial.denote]
  | cons p rest ih =>
    rcases p with ⟨n,l⟩
    simp only [denote, map_add, map_mul, map_pow, pack_inner, pack_X, ih]
    rw [SparseHornerPolynomial.nestedDenote_cons]
    simp

theorem pack_eval {r : ℕ} (L : ℕ) (P : Fin r → MvPolynomial Variables ℤ)
    (e : Expr r) : pack 2 L (eval P e) = eval (fun j => pack 2 L (P j)) e := by
  induction e with
  | int c => simp [eval]
  | var j => rfl
  | add a b ha hb => simp only [eval, map_add, ha, hb]
  | mul a b ha hb => simp only [eval, map_mul, ha, hb]
  | pow a n ha => simp only [eval, map_pow, ha]

theorem inner_degree_zero_le {R : Type*} [CommSemiring R] [Nontrivial R]
    (l : List (ℕ × R)) (D : ℕ) (h : ∀ p ∈ l, p.1 ≤ D) :
    (inner l).degreeOf 0 ≤ D := by
  induction l with
  | nil => simp [inner]
  | cons p rest ih =>
    rcases p with ⟨n,a⟩
    apply (MvPolynomial.degreeOf_add_le 0 _ _).trans
    apply max_le
    · apply (MvPolynomial.degreeOf_mul_le 0 _ _).trans
      have hn := h (n,a) (by simp)
      simpa only [MvPolynomial.degreeOf_C, MvPolynomial.degreeOf_X_self_pow,
        Nat.zero_add] using hn
    · exact ih (fun p hp => h p (by simp [hp]))

theorem inner_degree_one {R : Type*} [CommSemiring R] [Nontrivial R]
    (l : List (ℕ × R)) : (inner l).degreeOf 1 = 0 := by
  apply Nat.eq_zero_of_le_zero
  induction l with
  | nil => simp [inner]
  | cons p rest ih =>
    rcases p with ⟨n,a⟩
    apply (MvPolynomial.degreeOf_add_le 1 _ _).trans
    apply max_le
    · apply (MvPolynomial.degreeOf_mul_le 1 _ _).trans
      simp only [MvPolynomial.degreeOf_C,
        MvPolynomial.degreeOf_X_pow_of_ne n (by decide : (1 : Variables) ≠ 0),
        Nat.add_zero, Nat.le_refl]
    · exact ih

theorem degree_zero_le {R : Type*} [CommSemiring R] [Nontrivial R]
    (g : List (ℕ × List (ℕ × R))) (D : ℕ)
    (h : ∀ p ∈ g, ∀ a ∈ p.2, a.1 ≤ D) : (denote g).degreeOf 0 ≤ D := by
  induction g with
  | nil => simp [denote]
  | cons p rest ih =>
    rcases p with ⟨n,l⟩
    apply (MvPolynomial.degreeOf_add_le 0 _ _).trans
    apply max_le
    · apply (MvPolynomial.degreeOf_mul_le 0 _ _).trans
      have hl := inner_degree_zero_le l D (h (n,l) (by simp))
      simpa only [MvPolynomial.degreeOf_X_pow_of_ne n
        (by decide : (0 : Variables) ≠ 1), Nat.add_zero] using hl
    · exact ih (fun p hp => h p (by simp [hp]))

theorem degree_one_le {R : Type*} [CommSemiring R] [Nontrivial R]
    (g : List (ℕ × List (ℕ × R))) (D : ℕ)
    (h : ∀ p ∈ g, p.1 ≤ D) : (denote g).degreeOf 1 ≤ D := by
  induction g with
  | nil => simp [denote]
  | cons p rest ih =>
    rcases p with ⟨n,l⟩
    apply (MvPolynomial.degreeOf_add_le 1 _ _).trans
    apply max_le
    · apply (MvPolynomial.degreeOf_mul_le 1 _ _).trans
      have hn := h (n,l) (by simp)
      simpa only [inner_degree_one, MvPolynomial.degreeOf_X_self_pow,
        Nat.zero_add] using hn
    · exact ih (fun p hp => h p (by simp [hp]))

/-- A checked budget uses the actual exponent lists, not producer statistics. -/
def boxCheck {R : Type*} (W H : ℕ) (g : List (ℕ × List (ℕ × R))) : Bool :=
  g.all (fun p => decide (p.1 ≤ H) && p.2.all (fun a => decide (a.1 ≤ W)))

theorem degrees_of_boxCheck {R : Type*} [CommSemiring R] [Nontrivial R]
    (W H : ℕ) (g : List (ℕ × List (ℕ × R))) (h : boxCheck W H g = true) :
    (denote g).degreeOf 0 ≤ W ∧ (denote g).degreeOf 1 ≤ H := by
  have hg : ∀ p ∈ g, p.1 ≤ H ∧ ∀ a ∈ p.2, a.1 ≤ W := by
    simpa only [boxCheck, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] using h
  exact ⟨degree_zero_le g W (fun p hp => (hg p hp).2),
    degree_one_le g H (fun p hp => (hg p hp).1)⟩

def innerValue {R : Type*} [CommRing R] (W : R) : List (ℕ × ℤ) → R
  | [] => 0
  | (n,a)::rest => (a : R) * W^n + innerValue W rest

def value {R : Type*} [CommRing R] (W H : R) : List (ℕ × List (ℕ × ℤ)) → R
  | [] => 0
  | (n,l)::rest => innerValue W l * H^n + value W H rest

theorem eval_inner {R : Type*} [CommRing R] (W H : R) (l : List (ℕ × ℤ)) :
    MvPolynomial.eval₂ (Int.castRingHom R) ![W,H] (inner l) = innerValue W l := by
  induction l with
  | nil => simp [inner, innerValue]
  | cons p rest ih =>
    rcases p with ⟨n,a⟩
    simp only [inner, innerValue, MvPolynomial.eval₂_add,
      MvPolynomial.eval₂_mul, MvPolynomial.eval₂_pow, MvPolynomial.eval₂_C,
      MvPolynomial.eval₂_X, ih]
    rfl

theorem eval_denote {R : Type*} [CommRing R] (W H : R)
    (g : List (ℕ × List (ℕ × ℤ))) :
    MvPolynomial.eval₂ (Int.castRingHom R) ![W,H] (denote g) = value W H g := by
  induction g with
  | nil => simp [denote, value]
  | cons p rest ih =>
    rcases p with ⟨n,l⟩
    simp [denote, value, eval_inner, ih]

theorem map_eval {r : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (P : Fin r → R) (e : Expr r) :
    f (eval P e) = eval (fun j => f (P j)) e := by
  induction e with
  | int c => simp [eval]
  | var j => rfl
  | add a b ha hb => simp only [eval, map_add, ha, hb]
  | mul a b ha hb => simp only [eval, map_mul, ha, hb]
  | pow a n ha => simp only [eval, map_pow, ha]

def degreeBudget {r : ℕ} (ds : Fin r → ℕ) : Expr r → ℕ
  | .int _ => 0
  | .var j => ds j
  | .add a b => max (degreeBudget ds a) (degreeBudget ds b)
  | .mul a b => degreeBudget ds a + degreeBudget ds b
  | .pow a n => n * degreeBudget ds a

theorem eval_degree_le {r : ℕ} (P : Fin r → MvPolynomial Variables ℤ)
    (e : Expr r) (i : Variables) (ds : Fin r → ℕ)
    (h : ∀ j, (P j).degreeOf i ≤ ds j) :
    (eval P e).degreeOf i ≤ degreeBudget ds e := by
  induction e with
  | int c =>
    change (MvPolynomial.C c).degreeOf i ≤ 0
    rw [MvPolynomial.degreeOf_C]
  | var j => exact h j
  | add a b ha hb =>
    exact (MvPolynomial.degreeOf_add_le i _ _).trans (max_le_max ha hb)
  | mul a b ha hb =>
    exact (MvPolynomial.degreeOf_mul_le i _ _).trans (Nat.add_le_add ha hb)
  | pow a n ha =>
    exact (MvPolynomial.degreeOf_pow_le i _ _).trans (Nat.mul_le_mul_left n ha)

theorem zero_of_packed {r : ℕ} (g : Fin r → List (ℕ × List (ℕ × ℤ)))
    (e : Expr r) (L : ℕ) (hL : 0 < L) (ds : Fin r → Variables → ℕ)
    (hleaf : ∀ j i, (denote (g j)).degreeOf i ≤ ds j i)
    (hbox : ∀ i, degreeBudget (fun j => ds j i) e < L)
    (hpacked : eval (fun j => SparseHornerPolynomial.nestedDenote (L+1) (g j)) e = 0) :
    eval (fun j => denote (g j)) e = 0 := by
  apply eq_zero_of_pack _ L hL
  · intro s hs i
    exact ((MvPolynomial.le_degreeOf_of_mem_support i hs).trans
      (eval_degree_le _ e i _ (fun j => hleaf j i))).trans_lt (hbox i)
  · rw [pack_eval]
    simpa only [pack_denote] using hpacked

theorem value_zero_of_symbolic_zero {r : ℕ}
    (g : Fin r → List (ℕ × List (ℕ × ℤ))) (e : Expr r)
    (hz : eval (fun j => denote (g j)) e = 0)
    {R : Type*} [CommRing R] (W H : R) : eval (fun j => value W H (g j)) e = 0 := by
  have h := congrArg (MvPolynomial.eval₂Hom (Int.castRingHom R) ![W,H]) hz
  rw [map_eval, map_zero] at h
  change eval (fun j => MvPolynomial.eval₂ (Int.castRingHom R) ![W,H]
    (denote (g j))) e = 0 at h
  simpa only [eval_denote] using h

end JonesRec.Recon.SparseBivariateCircuit
