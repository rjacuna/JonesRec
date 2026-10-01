import JonesRec.Ore.Sys.FactorSpaceCover
import JonesRec.Ore.PolyAction

/-! Exact finite coefficient-space realization of factor rectangles. The
class-cover premise remains explicit; this module does not certify a knot's
orbit/edge completeness data. Residual exclusion here uses germ semantics,
so a lone finite nonzero value is not silently accepted as germ exclusion. -/
namespace JonesRec.Ore.Sys
open Polynomial SkewPolynomial
variable {K : Type*} [Field K] {q : K}
noncomputable section

abbrev RectangleLabels (k d : ℕ) := Fin (k+1) × Fin (d+1)

def rectangleRow {k d : ℕ} (c : RectangleLabels k d → K) (i : Fin (k+1)) : K[X] :=
  by classical exact Polynomial.ofFn (d+1) (fun j => c (i,j))

/-- Canonical polynomial-coefficient operator represented by the rectangle. -/
def rectangleOperator (q : K) {k d : ℕ} (c : RectangleLabels k d → K) : QWeyl K q :=
  ∑ i : Fin (k+1), SkewPolynomial.monomial i.val (ιQ q (rectangleRow c i))

/-- Its finite scalar residual family, with Q F(N)=q^N F(N). -/
def rectangleResidual (q : K) {k d : ℕ} (c : RectangleLabels k d → K)
    (f : ℕ → K) (N : ℕ) : K :=
  ∑ i : Fin (k+1), ∑ j : Fin (d+1), c (i,j)*(q^N)^j.val*f (N+i.val)

private lemma rectangle_coeff_sum {ι : Type*} (I : Finset ι) (p : ι → QWeyl K q) (j : ℕ) :
    (∑ i ∈ I, p i).coeff j = ∑ i ∈ I, (p i).coeff j := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih => simp only [Finset.sum_insert hi,SkewPolynomial.coeff_add,ih]

lemma rectangleOperator_coeff {k d : ℕ} (c : RectangleLabels k d → K) (i : Fin (k+1)) :
    (rectangleOperator q c).coeff i.val = ιQ q (rectangleRow c i) := by
  classical
  rw [rectangleOperator,rectangle_coeff_sum]
  simp only [SkewPolynomial.coeff_monomial]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    exact if_neg (fun h => hji (Fin.ext h))
  · simp

lemma rectangleOperator_ordLT {k d : ℕ} (c : RectangleLabels k d → K) :
    OrdLT (rectangleOperator q c) (k+1) := by
  intro j hj
  rw [rectangleOperator,rectangle_coeff_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [SkewPolynomial.coeff_monomial,if_neg (by have := i.isLt; omega)]

/-- No coefficient vector is lost by the operator encoding. -/
theorem rectangleOperator_ne_zero_iff {k d : ℕ} (c : RectangleLabels k d → K) :
    rectangleOperator q c ≠ 0 ↔ ∃ ij, c ij ≠ 0 := by
  classical
  constructor
  · intro h
    by_contra hz
    push Not at hz
    apply h
    simp [rectangleOperator,rectangleRow,Polynomial.ofFn_eq_sum_monomial,hz]
  · rintro ⟨⟨i,j⟩,hij⟩ hz
    have hh := congrArg (fun G : QWeyl K q => G.coeff i.val) hz
    rw [rectangleOperator_coeff,SkewPolynomial.coeff_zero] at hh
    have hr : rectangleRow c i = 0 := ιQ_injective q (hh.trans (map_zero _).symm)
    have hc := congrArg (fun p : K[X] => p.coeff j.val) hr
    simp only [rectangleRow,Polynomial.ofFn_coeff_eq_val_of_lt _ j.isLt,Polynomial.coeff_zero] at hc
    exact hij hc

/-- Every covered operator is exactly represented, including its nonzeroness. -/
theorem InFactorRectangle.exists_coefficients {G : QWeyl K q} {k d : ℕ}
    (h : InFactorRectangle G k d) (hG : G ≠ 0) :
    ∃ c : RectangleLabels k d → K, (∃ ij, c ij ≠ 0) ∧ rectangleOperator q c = G := by
  classical
  choose p hpD hp using h.2
  let c : RectangleLabels k d → K := fun ij => (p ij.1.val).coeff ij.2.val
  have hrow : ∀ i, rectangleRow c i = p i.val := by
    intro i
    ext j
    by_cases hj : j < d+1
    · simp only [rectangleRow,Polynomial.ofFn_coeff_eq_val_of_lt _ hj,c]
    · rw [rectangleRow,Polynomial.ofFn_coeff_eq_zero_of_ge _ (by omega),
        Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hpD i.val) (by omega))]
  have he : rectangleOperator q c = G := by
    apply SkewPolynomial.ext_iff.mpr
    intro j
    by_cases hj : j < k+1
    · have hh := rectangleOperator_coeff (q:=q) c ⟨j,hj⟩
      rw [hrow,←hp j] at hh
      exact hh
    · rw [rectangleOperator_ordLT c j (by omega),h.1 j (by omega)]
  exact ⟨c,(rectangleOperator_ne_zero_iff (q:=q) c).mp (by simpa only [he] using hG),he⟩

lemma rectangleRow_eval {k d : ℕ} (c : RectangleLabels k d → K)
    (i : Fin (k+1)) (x : K) :
    (rectangleRow c i).eval x = ∑ j : Fin (d+1), c (i,j)*x^j.val := by
  classical
  rw [rectangleRow,Polynomial.ofFn_eq_sum_monomial,Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_monomial]

/-- The representation uses the advertised monomial basis Q^j E^i. -/
theorem rectangleOperator_eq_basis {k d : ℕ} (c : RectangleLabels k d → K) :
    rectangleOperator q c = ∑ i : Fin (k+1), ∑ j : Fin (d+1),
      SkewPolynomial.monomial i.val (ιQ q (Polynomial.monomial j.val (c (i,j)))) := by
  simp only [rectangleOperator,rectangleRow,Polynomial.ofFn_eq_sum_monomial,map_sum]

/-- Exact action equivalence, proved rather than assumed. -/
theorem rectangleOperator_smul (q : K) [QGeneric q] {k d : ℕ}
    (c : RectangleLabels k d → K) (f : ℕ → K) :
    rectangleOperator q c • (f : Gm K) = ((rectangleResidual q c f : ℕ → K) : Gm K) := by
  rw [smul_germ_apply q _ (k+1) (rectangleOperator_ordLT c)]
  congr 1
  funext N
  rw [←Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  have he : coeffAt q (rectangleOperator q c) i.val N = (rectangleRow c i).eval (q^N) := by
    rw [coeffAt,rectangleOperator_coeff,ιQ_apply,RingEquiv.symm_apply_apply]
    simp [evq,RatFunc.eval_algebraMap]
  change coeffAt q (rectangleOperator q c) i.val N*f (N+i.val) = _
  rw [he,rectangleRow_eval,Finset.sum_mul]

/-- A rectangle family exclusion excludes every nonzero covered operator. -/
theorem not_annihilates_of_rectangle (q : K) [QGeneric q] {k d : ℕ}
    (f : ℕ → K)
    (hexclude : ∀ c : RectangleLabels k d → K, (∃ ij, c ij ≠ 0) →
      ((rectangleResidual q c f : ℕ → K) : Gm K) ≠ 0)
    {G : QWeyl K q} (hrect : InFactorRectangle G k d) (hG : G ≠ 0) :
    G • (f : Gm K) ≠ 0 := by
  obtain ⟨c,hc,rfl⟩ := hrect.exists_coefficients hG
  rw [rectangleOperator_smul]
  exact hexclude c hc

/-- Complete class coverage plus finite-family exclusion rules out an
annihilating right factor. Coverage and exclusion are both explicit. -/
theorem no_annihilating_right_factor_of_rectangle_cover
    (q : K) [QGeneric q] (P : QWeyl K q) (k : ℕ) (f : ℕ → K)
    {ι : Type*} (classes : Set ι) (degree : ι → ℕ)
    (hcover : ∀ Y G : QWeyl K q, ExactOrd G k → P=Y*G →
      ∃ i ∈ classes, ∃ b : QRat K q, b ≠ 0 ∧ InFactorRectangle (SkewPolynomial.C b*G) k (degree i))
    (hexclude : ∀ i ∈ classes, ∀ c : RectangleLabels k (degree i) → K,
      (∃ ij, c ij ≠ 0) → ((rectangleResidual q c f : ℕ → K) : Gm K) ≠ 0) :
    ∀ Y G : QWeyl K q, ExactOrd G k → P=Y*G → G • (f : Gm K) ≠ 0 := by
  intro Y G hG hfac hkill
  obtain ⟨i,hi,b,hb,hrect⟩ := hcover Y G hG hfac
  have hBn : SkewPolynomial.C b*G ≠ 0 := mul_ne_zero (by simpa using hb) hG.ne_zero
  have hnot := not_annihilates_of_rectangle q f (hexclude i hi) hrect hBn
  apply hnot
  rw [mul_smul,hkill,smul_zero]

end
end JonesRec.Ore.Sys
#print axioms JonesRec.Ore.Sys.InFactorRectangle.exists_coefficients
#print axioms JonesRec.Ore.Sys.rectangleOperator_smul
#print axioms JonesRec.Ore.Sys.no_annihilating_right_factor_of_rectangle_cover
