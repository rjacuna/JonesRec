import JonesRec.Holonomic.Component3LeafProduct811
import Mathlib.Algebra.Polynomial.BigOperators

/-! Exact finite polynomial source profiles for the producer's infinity and
omitted-pole branches. Residues mean numerator evaluation over an exact
(X-root) quotient; no analytic limit or presumed partial fraction is used. -/
namespace JonesRec.Holonomic.Component3LeafBranches811
open Polynomial
noncomputable section
variable {K ι : Type*} [Field K] [DecidableEq ι]
def num (s : Finset ι) (a : ι → K) (c : K) : K[X] :=
  C c*∏ i ∈ s, (1-C (a i)*X)
def den (s : Finset ι) (a : ι → K) : K[X] := ∏ i ∈ s, (C (a i)-X)
def quotient (s : Finset ι) (a : ι → K) (j : ι) : K[X] :=
  -(∏ i ∈ s.erase j, (C (a i)-X))

theorem eval_ratio (s : Finset ι) (a : ι → K) (c y : K) :
    (num s a c).eval y/(den s a).eval y = c*∏ i ∈ s, (1-a i*y)/(a i-y) := by
  simp only [num,den,eval_mul,eval_C,eval_prod,eval_sub,eval_one,eval_X,
    Finset.prod_div_distrib]
  ring

theorem quotient_identity (s : Finset ι) (a : ι → K) (j : ι) (hj : j ∈ s) :
    (X-C (a j))*quotient s a j = den s a := by
  unfold quotient den
  rw [← Finset.mul_prod_erase s (fun i => C (a i)-X) hj]
  ring

theorem quotient_eval_ne (s : Finset ι) (a : ι → K) (j : ι)
    (hinj : Function.Injective a) : (quotient s a j).eval (a j) ≠ 0 := by
  simp only [quotient,eval_neg,eval_prod,eval_sub,eval_C,eval_X,neg_ne_zero]
  apply Finset.prod_ne_zero_iff.mpr
  intro i hi
  apply sub_ne_zero.mpr
  intro h
  exact (Finset.mem_erase.mp hi).1 (hinj h)

/-- The minus sign comes from the retained factor (alpha-Y), not (Y-alpha). -/
theorem residue_formula (s : Finset ι) (a : ι → K) (c : K) (j : ι) (hj : j ∈ s) :
    (num s a c).eval (a j)/(quotient s a j).eval (a j) =
      c*(-(1-(a j)^2))*∏ i ∈ s.erase j, (1-a i*a j)/(a i-a j) := by
  simp only [num,quotient,eval_mul,eval_C,eval_prod,eval_sub,eval_one,eval_X,eval_neg]
  rw [← Finset.mul_prod_erase s (fun i => 1-a i*a j) hj]
  rw [Finset.prod_div_distrib]
  ring

/-- Exact form of the producer's loop: replace one factor by -(1-alpha²). -/
theorem omitted_loop (s : Finset ι) (a : ι → K) (c : K) (j : ι) (hj : j ∈ s) :
    (num s a c).eval (a j)/(quotient s a j).eval (a j) =
      c*∏ i ∈ s, if i=j then -(1-(a i)^2) else (1-a i*a j)/(a i-a j) := by
  rw [residue_formula s a c j hj,
    ← Finset.mul_prod_erase s (fun i => if i=j then -(1-(a i)^2) else (1-a i*a j)/(a i-a j)) hj]
  simp only [if_pos rfl,mul_assoc]
  congr 2
  apply Finset.prod_congr rfl
  intro i hi
  rw [if_neg (Finset.mem_erase.mp hi).1]

private theorem numerator_factor_leading (a : K) (ha : a ≠ 0) :
    (1-C a*X : K[X]).leadingCoeff = -a := by
  have hm : (C a*C a⁻¹ : K[X]) = 1 := by
    rw [← C_mul,mul_inv_cancel₀ ha,map_one]
  have he : (1-C a*X : K[X]) = C (-a)*(X-C a⁻¹) := by
    rw [map_neg]
    linear_combination -hm
  rw [he,leadingCoeff_mul,leadingCoeff_C,leadingCoeff_X_sub_C,mul_one]

private theorem denominator_factor_leading (a : K) :
    (C a-X : K[X]).leadingCoeff = -1 := by
  rw [show (C a-X : K[X]) = -(X-C a) by ring,leadingCoeff_neg,leadingCoeff_X_sub_C]

/-- Infinity branch is a ratio of polynomial leading coefficients. -/
theorem infinity_formula (s : Finset ι) (a : ι → K) (c : K)
    (ha : ∀ i ∈ s, a i ≠ 0) :
    (num s a c).leadingCoeff/(den s a).leadingCoeff = c*∏ i ∈ s, a i := by
  simp only [num,den,leadingCoeff_mul,leadingCoeff_C,leadingCoeff_prod,
    denominator_factor_leading]
  have hn : (∏ i ∈ s, (1-C (a i)*X).leadingCoeff) = ∏ i ∈ s, -a i := by
    apply Finset.prod_congr rfl
    intro i hi
    exact numerator_factor_leading _ (ha i hi)
  rw [hn]
  have hp : (∏ i ∈ s, -a i) = (∏ _i ∈ s, (-1 : K))*(∏ i ∈ s, a i) := by
    rw [← Finset.prod_mul_distrib]
    simp only [neg_one_mul]
  rw [hp]
  have hd : (∏ _i ∈ s, (-1 : K)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (by simp)
  field_simp [hd]

open Component3LeafProduct811
/-- Index j here is producer index i=j+2. -/
def alpha (v N : K) (j : ℕ) := v^(2*j+4)*N^2

theorem alpha_ne_zero (v N : K) (hv : v ≠ 0) (hN : N ≠ 0) (j : ℕ) :
    alpha v N j ≠ 0 := mul_ne_zero (pow_ne_zero _ hv) (pow_ne_zero _ hN)

theorem alpha_injective (v N : K) [Ore.QGeneric v] (hN : N ≠ 0) :
    Function.Injective (alpha v N) := by
  intro i j h
  have he := mul_right_cancel₀ (pow_ne_zero 2 hN) h
  have hi := Ore.qpow_injective v he
  omega

def sourceScalar (v N : K) (r : ℕ) := prefactor v N r*(qFactor v N r/qFactor v N 0)

/-- Polynomial fraction bound directly to the verified original top product. -/
theorem source_ratio (v N Y : K) (hv : v ≠ 0) (hN : N ≠ 0) (r : ℕ)
    (hq : ∀ j ≤ r, qFactor v N j ≠ 0) :
    (num (Finset.range r) (alpha v N) (sourceScalar v N r)).eval Y /
      (den (Finset.range r) (alpha v N)).eval Y =
      ∏ j ∈ Finset.range r, Component3LeafColor811.step v N (v^j) Y := by
  rw [eval_ratio,product_formula v N Y hv hN r hq]
  rfl
/-- Pole numbered i=j+2 in the producer, with 2 ≤ i ≤ r+1. -/
theorem producer_pole (v N : K) (r j : ℕ) (hj : j < r) :
    2 ≤ j+2 ∧ j+2 ≤ r+1 ∧ alpha v N j = v^(2*(j+2))*N^2 := by
  refine ⟨by omega,by omega,?_⟩
  unfold alpha
  congr 2

/-- Exact omitted-factor branch with a proved simple-pole quotient, and its
binding to the original step product. Distinctness is derived from QGeneric. -/
theorem source_residue_profile (v N : K) [Ore.QGeneric v] (hN : N ≠ 0)
    (r j : ℕ) (hj : j < r) (hq : ∀ t ≤ r, qFactor v N t ≠ 0) :
    (X-C (alpha v N j))*quotient (Finset.range r) (alpha v N) j =
      den (Finset.range r) (alpha v N) ∧
    (quotient (Finset.range r) (alpha v N) j).eval (alpha v N j) ≠ 0 ∧
    (num (Finset.range r) (alpha v N) (sourceScalar v N r)).eval (alpha v N j) /
      (quotient (Finset.range r) (alpha v N) j).eval (alpha v N j) =
      sourceScalar v N r*(∏ i ∈ Finset.range r,
        if i=j then -(1-(alpha v N i)^2)
        else (1-alpha v N i*alpha v N j)/(alpha v N i-alpha v N j)) ∧
    ∀ Y, (num (Finset.range r) (alpha v N) (sourceScalar v N r)).eval Y /
      (den (Finset.range r) (alpha v N)).eval Y =
      ∏ i ∈ Finset.range r, Component3LeafColor811.step v N (v^i) Y := by
  refine ⟨quotient_identity _ _ _ (Finset.mem_range.mpr hj),
    quotient_eval_ne _ _ _ (alpha_injective v N hN),
    omitted_loop _ _ _ _ (Finset.mem_range.mpr hj),?_⟩
  intro Y
  exact source_ratio v N Y Ore.QGeneric.ne_zero hN r hq

/-- The producer's infinity branch replaces every point factor by alpha_i. -/
theorem source_infinity (v N : K) (hv : v ≠ 0) (hN : N ≠ 0) (r : ℕ) :
    (num (Finset.range r) (alpha v N) (sourceScalar v N r)).leadingCoeff /
      (den (Finset.range r) (alpha v N)).leadingCoeff =
      sourceScalar v N r*∏ i ∈ Finset.range r, alpha v N i :=
  infinity_formula _ _ _ (fun i _ => alpha_ne_zero v N hv hN i)

/-- On the actual lattice, the regular-value branch has no point-factor poles
through the next incident-index layer. All q-only cancellation guards also hold. -/
theorem lattice_guards (v : K) [Ore.QGeneric v] (n k r : ℕ) (hk : k ≤ n+1) :
    Function.Injective (alpha v (v^n)) ∧
    (∀ i, alpha v (v^n) i ≠ 0) ∧
    (∀ i ∈ Finset.range r, alpha v (v^n) i-v^(2*k) ≠ 0) ∧
    (∀ i ≤ r, qFactor v (v^n) i ≠ 0) := by
  have hv : v ≠ 0 := Ore.QGeneric.ne_zero
  exact ⟨alpha_injective v _ (pow_ne_zero _ hv),
    alpha_ne_zero v _ hv (pow_ne_zero _ hv),
    fun i _ => lattice_point_denominator_ne v n k i hk,
    fun i _ => lattice_qFactor_ne v n i⟩

end
end JonesRec.Holonomic.Component3LeafBranches811
