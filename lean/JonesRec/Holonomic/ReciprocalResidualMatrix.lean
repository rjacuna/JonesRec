import JonesRec.Holonomic.ReciprocalBaseRelation
import JonesRec.Holonomic.BoxRelationCompiler
import JonesRec.Ore.PolynomialQShift
import JonesRec.Ore.BasePolynomialMatrixClosure

/-! Bounded matrices for a guessed operator applied to the actual source.
The shift box includes the E-order of G; Q-shifts of G contribute to base degree.
-/
namespace JonesRec.Holonomic.ReciprocalProduct
open Polynomial
noncomputable section
variable {α : Type*} {r d : ℕ}

def coefficientQDegree (p : ℚ[X][X]) : ℕ :=
  p.support.sup (fun k => (p.coeff k).natDegree)

def operatorBaseDegree (g : Fin (d+1) → ℚ[X][X]) : ℕ :=
  Finset.univ.sup (fun h => (g h).natDegree)

def operatorQDegree (g : Fin (d+1) → ℚ[X][X]) : ℕ :=
  Finset.univ.sup (fun h => coefficientQDegree (g h))

lemma coefficient_degree_le (p : ℚ[X][X]) (k : ℕ) :
    (p.coeff k).natDegree ≤ coefficientQDegree p := by
  classical
  by_cases hk : k ∈ p.support
  · exact Finset.le_sup (f := fun k => (p.coeff k).natDegree) hk
  · simp [Polynomial.notMem_support_iff.mp hk]

abbrev ResidualLabels (I : Finset α) (a : α → AffineIndex (r+1)) (d : ℕ) :=
  BoxRelationCompiler.Labels r (slopeComplexity I a) (slopeComplexity I a*d)

def residualBox (I : Finset α) (a : α → AffineIndex (r+1)) (d : ℕ) : Fin (r+1) → ℕ :=
  Fin.cons (BoxRelationCompiler.externalSize r (slopeComplexity I a)+d)
    (fun _ => BoxRelationCompiler.internalSize r (slopeComplexity I a) (slopeComplexity I a*d))

def residualShift (I : Finset α) (a : α → AffineIndex (r+1))
    (i : ResidualLabels I a d) (h : Fin (d+1)) : Index (r+1) :=
  Fin.cons ((i.1.val+h.val : ℕ) : ℤ) (fun j => ((i.2 j).val : ℤ))

lemma residualShift_mem_box (I : Finset α) (a : α → AffineIndex (r+1))
    (i : ResidualLabels I a d) (h : Fin (d+1)) :
    ∀ j, 0 ≤ residualShift I a i h j ∧
      residualShift I a i h j ≤ (residualBox I a d j : ℤ) := by
  intro j
  refine Fin.cases ?_ (fun j => ?_) j
  · simp only [residualShift, residualBox, Fin.cons_zero]
    have := i.1.isLt; have := h.isLt
    constructor <;> omega
  · simp only [residualShift, residualBox, Fin.cons_succ]
    have := (i.2 j).isLt
    constructor <;> omega

def residualColumn (I : Finset α) (a : α → AffineIndex (r+1))
    (g : Fin (d+1) → ℚ[X][X]) (i : ResidualLabels I a d) :
    Polynomial (MvPolynomial (Fin r) ℚ[X]) :=
  ∑ h, (JonesRec.Ore.polynomialQShift i.1.val (g h)).map MvPolynomial.C *
    (basePolynomial I a (residualBox I a d) (residualShift I a i h)).map rationalSplit

def residualColumnDegree (I : Finset α) (a : α → AffineIndex (r+1))
    (g : Fin (d+1) → ℚ[X][X]) : ℕ :=
  operatorBaseDegree g + BoxRelationCompiler.externalSize r (slopeComplexity I a)*operatorQDegree g +
    2*(baseRadius I a (residualBox I a d)).toNat

def residualRelationBound (I : Finset α) (a : α → AffineIndex (r+1))
    (g : Fin (d+1) → ℚ[X][X]) : ℕ :=
  (BoxRelationCompiler.externalSize r (slopeComplexity I a) *
    BoxRelationCompiler.internalSize r (slopeComplexity I a) (slopeComplexity I a*d)^r) *
      residualColumnDegree I a g

lemma residualColumn_degree (I : Finset α) (a : α → AffineIndex (r+1))
    (g : Fin (d+1) → ℚ[X][X]) (i : ResidualLabels I a d) :
    (residualColumn I a g i).natDegree ≤ residualColumnDegree I a g := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro h hh
  apply Polynomial.natDegree_mul_le.trans
  apply Nat.add_le_add
  · apply Polynomial.natDegree_map_le.trans
    apply (JonesRec.Ore.polynomialQShift_degree i.1.val (g h)
      (operatorBaseDegree g) (operatorQDegree g) (Finset.le_sup (f := fun h => (g h).natDegree) (Finset.mem_univ h))
      (fun k => (coefficient_degree_le (g h) k).trans (Finset.le_sup (f := fun h => coefficientQDegree (g h)) (Finset.mem_univ h)))).trans
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_of_lt i.1.isLt)) _
  · exact Polynomial.natDegree_map_le.trans (basePolynomial_degree I a _ _)

lemma residual_affine_budget (I : Finset α) (a : α → AffineIndex (r+1)) (d : ℕ)
    (j : Fin (r+1)) :
    (∑ t ∈ I, ((a t).shiftUpper (residualBox I a d)-
        (a t).shiftLower (residualBox I a d)).toNat * (2*((a t).coeff j).natAbs)) ≤
      BoxRelationCompiler.budget r (slopeComplexity I a) (slopeComplexity I a*d) := by
  simp only [width_nat]
  let H := BoxRelationCompiler.externalSize r (slopeComplexity I a)+
    BoxRelationCompiler.internalSize r (slopeComplexity I a) (slopeComplexity I a*d)+d
  have hbound : ∀ l, residualBox I a d l ≤ H := by
    intro l
    refine Fin.cases ?_ (fun _ => ?_) l <;> simp [residualBox,H] <;> omega
  have heq : BoxRelationCompiler.budget r (slopeComplexity I a) (slopeComplexity I a*d) =
      slopeComplexity I a*H := by simp [BoxRelationCompiler.budget,H]; ring
  rw [heq,slopeComplexity,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro t ht
  have hw := Finset.sum_le_sum (s := Finset.univ)
    (fun l _ => Nat.mul_le_mul_left (((a t).coeff l).natAbs) (hbound l))
  rw [← Finset.sum_mul] at hw
  have hj : ((a t).coeff j).natAbs ≤ ∑ l, ((a t).coeff l).natAbs :=
    Finset.single_le_sum (f := fun l => ((a t).coeff l).natAbs)
      (fun l _ => Nat.zero_le _) (Finset.mem_univ j)
  calc
    _ ≤ ((∑ l, ((a t).coeff l).natAbs)*H)*(2*(∑ l, ((a t).coeff l).natAbs)) :=
      Nat.mul_le_mul hw (Nat.mul_le_mul_left 2 hj)
    _ = _ := by ring

lemma residualColumn_support (I : Finset α) (a : α → AffineIndex (r+1))
    (g : Fin (d+1) → ℚ[X][X]) (i : ResidualLabels I a d) (k : ℕ) :
    ((residualColumn I a g i).coeff k).support ⊆
      monomialBox r (BoxRelationCompiler.budget r (slopeComplexity I a) (slopeComplexity I a*d)) := by
  apply JonesRec.Ore.BasePolynomialMatrix.support_scalar_sum
  intro h hh l e he
  rw [Polynomial.coeff_map] at he
  obtain ⟨z,hz⟩ := ExternalVariable.support_split
    (MvPolynomial.map (Int.castRingHom ℚ)
      ((basePolynomial I a (residualBox I a d) (residualShift I a i h)).coeff l)) e he
  have hsource := MvPolynomial.support_map_subset _ _ hz
  apply mem_monomialBox
  intro j
  have h := basePolynomial_support I a (residualBox I a d) (residualShift I a i h)
    (residualShift_mem_box I a i h) l (e.cons z) hsource j.succ
  simpa using h.trans (residual_affine_budget I a d j.succ)

theorem exists_bounded_residual_matrix_relation (I : Finset α) (a : α → AffineIndex (r+1))
    (g : Fin (d+1) → ℚ[X][X]) :
    ∃ c : ResidualLabels I a d → ℚ[X][X], (∃ i, c i ≠ 0) ∧
      (∀ i, (c i).natDegree ≤ residualRelationBound I a g) ∧
      ∑ i, (c i).map MvPolynomial.C * residualColumn I a g i = 0 := by
  classical
  have hc : Fintype.card (ResidualLabels I a d) =
      BoxRelationCompiler.externalSize r (slopeComplexity I a) *
        BoxRelationCompiler.internalSize r (slopeComplexity I a) (slopeComplexity I a*d)^r := by
    simp only [ResidualLabels,BoxRelationCompiler.Labels,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin]
  have hcard : (monomialBox r (BoxRelationCompiler.budget r (slopeComplexity I a)
      (slopeComplexity I a*d))).card < Fintype.card (ResidualLabels I a d) := by
    rw [hc]
    apply lt_of_le_of_lt (monomialBox_card_le _ _)
    simpa [ResidualLabels,BoxRelationCompiler.Labels,BoxRelationCompiler.budget,
      BoxRelationCompiler.externalSize,BoxRelationCompiler.internalSize,externalCount,internalCount,
      Fintype.card_prod,Fintype.card_fun,Fintype.card_fin] using
      rectangular_count r (slopeComplexity I a) (slopeComplexity I a) (slopeComplexity I a*d)
  have h := JonesRec.Ore.BasePolynomialMatrix.exists_bounded_relation
    (algebraMap ℚ[X][X] (FractionRing ℚ[X][X])) (IsFractionRing.injective _ _)
    (residualColumn I a g)
    (monomialBox r (BoxRelationCompiler.budget r (slopeComplexity I a) (slopeComplexity I a*d)))
    (residualColumn_support I a g) hcard (residualColumnDegree I a g) (residualColumn_degree I a g)
  simpa [residualRelationBound,ResidualLabels,BoxRelationCompiler.Labels] using h

end
end JonesRec.Holonomic.ReciprocalProduct
