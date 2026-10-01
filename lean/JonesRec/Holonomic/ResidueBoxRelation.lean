import JonesRec.Holonomic.ExternalResidue
import JonesRec.Holonomic.BoxPolynomialRelation

namespace JonesRec.Holonomic.ResidueBoxRelation
open MvPolynomial
variable {K : Type*} [Field K] {r : ℕ}

def externalSize (M r A : ℕ) := M*(A+1)^r+1
def internalSize (M r A C : ℕ) := A*externalSize M r A+C+1
abbrev Labels (M r A C : ℕ) := Fin (externalSize M r A) × (Fin r → Fin (internalSize M r A C))
def box (M r A C : ℕ) : Fin (r+1) → ℕ :=
  Fin.cons (externalSize M r A) (fun _ => internalSize M r A C)
def shift (M r A C : ℕ) (i : Labels M r A C) : Index (r+1) :=
  Fin.cons (i.1.val : ℤ) (fun j => ((i.2 j).val : ℤ))
def budget (M r A C : ℕ) := A*externalSize M r A+A*internalSize M r A C+C

lemma shift_mem_box (M A C : ℕ) (i : Labels M r A C) : ∀ j,
    0 ≤ shift M r A C i j ∧ shift M r A C i j ≤ (box M r A C j : ℤ) := by
  intro j
  refine Fin.cases ?_ (fun j => ?_) j
  · simp only [shift, box, Fin.cons_zero]
    exact ⟨Int.natCast_nonneg _, by exact_mod_cast Nat.le_of_lt i.1.isLt⟩
  · simp only [shift, box, Fin.cons_succ]
    exact ⟨Int.natCast_nonneg _, by exact_mod_cast Nat.le_of_lt (i.2 j).isLt⟩

lemma count (M r A C : ℕ) :
    M*(budget M r A C+1)^r < externalSize M r A * internalSize M r A C ^ r := by
  have he : budget M r A C+1 = (A+1)*internalSize M r A C := by
    simp only [budget, internalSize]
    ring
  rw [he, mul_pow, ← mul_assoc]
  apply Nat.mul_lt_mul_of_pos_right
  · simp [externalSize]
  · exact pow_pos (by simp [internalSize]) _

theorem exists_family_relation {ι ψ σ : Type*} [Fintype ι] [Fintype ψ]
    (p : ψ → ι → MvPolynomial σ (Polynomial K)) (S : Finset (σ →₀ ℕ))
    (hs : ∀ rho i, (p rho i).support ⊆ S)
    (hcard : Fintype.card ψ * S.card < Fintype.card ι) :
    ∃ c : ι → Polynomial K, (∃ i, c i ≠ 0) ∧ ∀ rho, ∑ i, c i • p rho i = 0 := by
  classical
  let mat : Matrix (ψ × S) ι (Polynomial K) := fun row i => coeff row.2.val (p row.1 i)
  let w := (Finset.univ : Finset ((ψ × S) × ι)).sup (fun ij => (mat ij.1 ij.2).natDegree)
  obtain ⟨c, hc, _, hm⟩ := JonesRec.Ore.exists_bounded_kernel_of_card
    (algebraMap (Polynomial K) (RatFunc K)) (RatFunc.algebraMap_injective K)
    mat (by simpa using hcard) w (fun row i => Finset.le_sup
      (f := fun ij => (mat ij.1 ij.2).natDegree) (Finset.mem_univ (row,i)))
  refine ⟨c, hc, ?_⟩
  intro rho
  apply MvPolynomial.ext
  intro e
  by_cases he : e ∈ S
  · simpa only [mat, coeff_sum, coeff_smul, coeff_zero, smul_eq_mul, mul_comm] using hm (rho, ⟨e,he⟩)
  · have hz : ∀ i, coeff e (p rho i) = 0 := fun i =>
      notMem_support_iff.mp (fun h => he (hs rho i h))
    simp only [coeff_sum, coeff_smul, coeff_zero, smul_eq_mul, hz, mul_zero, Finset.sum_const_zero]

/- Group external exponents modulo M, then solve one finite polynomial
matrix over K[Q^M]. The extra basis has exactly M elements. -/

theorem exists_component_relation (M A C : ℕ)
    (num : (Fin (r+1) → ℕ) → Index (r+1) → MvPolynomial (Fin (r+1)) K)
    (hdegree : ∀ b s, (∀ j, 0 ≤ s j ∧ s j ≤ (b j : ℤ)) → ∀ H,
      (∀ j, b j ≤ H) → ∀ j, (num b s).degreeOf j ≤ A*H+C) :
    ∃ c : Labels M r A C → Polynomial K, (∃ i, c i ≠ 0) ∧
      ∀ rho : Fin M, ∑ i, c i • ExternalResidue.component M rho
        (num (box M r A C) (shift M r A C i)) = 0 := by
  classical
  let D := budget M r A C
  let S := monomialBox r D
  let p := fun (rho : Fin M) (i : Labels M r A C) =>
    ExternalResidue.component M rho (num (box M r A C) (shift M r A C i))
  have hd : ∀ i j, (num (box M r A C) (shift M r A C i)).degreeOf j ≤ D := by
    intro i j
    have h := hdegree _ _ (shift_mem_box M A C i)
      (externalSize M r A + internalSize M r A C)
      (fun j => Fin.cases (by simp [box]) (fun _ => by simp [box]) j) j
    simpa [D, budget, Nat.mul_add] using h
  have hs : ∀ rho i, (p rho i).support ⊆ S := by
    intro rho i e he
    apply mem_monomialBox
    intro j
    exact (le_degreeOf_of_mem_support j he).trans
      ((ExternalResidue.degree_component _ _ _ j).trans (hd i j.succ))
  apply exists_family_relation p S hs
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun]
  exact (Nat.mul_le_mul_left M (monomialBox_card_le r D)).trans_lt (count M r A C)

theorem eval_relation {ι : Type*} [Fintype ι] (M : ℕ) (hM : 0 < M)
    (p : ι → MvPolynomial (Fin (r+1)) K) (c : ι → Polynomial K)
    (hrel : ∀ rho : Fin M, ∑ i, c i • ExternalResidue.component M rho (p i) = 0)
    (x : K) (y : Fin r → K) :
    ∑ i, (c i).eval (x^M) * eval (Fin.cons x y) (p i) = 0 := by
  have he : ∀ rho : Fin M, ∑ i, (c i).eval (x^M) *
      eval₂ (Polynomial.evalRingHom (x^M)) y (ExternalResidue.component M rho (p i)) = 0 := by
    intro rho
    have hh := congrArg (eval₂Hom (Polynomial.evalRingHom (x^M)) y) (hrel rho)
    simpa only [map_sum, MvPolynomial.smul_eq_C_mul, map_mul, eval₂Hom_C,
      coe_eval₂Hom, Polynomial.coe_evalRingHom, map_zero] using hh
  simp_rw [ExternalResidue.eval_components M hM, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro rho _
  have hh := congrArg (fun z : K => x^rho.val*z) (he rho)
  rw [Finset.mul_sum, mul_zero] at hh
  convert hh using 1
  apply Finset.sum_congr rfl
  intro i _
  ring

end JonesRec.Holonomic.ResidueBoxRelation
#print axioms JonesRec.Holonomic.ResidueBoxRelation.exists_component_relation
#print axioms JonesRec.Holonomic.ResidueBoxRelation.eval_relation
