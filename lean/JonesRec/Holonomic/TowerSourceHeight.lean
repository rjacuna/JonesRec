import JonesRec.Holonomic.TowerBoundedKernel

/-! A finite coefficient budget for the actual mixed-source matrix. It
examines shifted source numerators, never a scalar recurrence for the sum. -/
namespace JonesRec.Holonomic.TowerSourceHeight
open MvPolynomial Polynomial
set_option maxHeartbeats 2000000
noncomputable section
variable {K : Type*} [Field K] {r t : ℕ}

abbrev Rows (M r A C : ℕ) :=
  Fin M × (monomialBox r (ResidueBoxRelation.budget M r A C))

def entries (M A C : ℕ)
    (num : (Fin (r+1) → ℕ) → Index (r+1) → MvPolynomial (Fin (r+1)) (TowerBaseHeight.field K t))
    (z : Rows M r A C × ResidueBoxRelation.Labels M r A C) : Polynomial (TowerBaseHeight.field K t) :=
  coeff z.1.2.val (ExternalResidue.component M z.1.1
    (num (ResidueBoxRelation.box M r A C) (ResidueBoxRelation.shift M r A C z.2)))

def height (M A C : ℕ)
    (num : (Fin (r+1) → ℕ) → Index (r+1) → MvPolynomial (Fin (r+1)) (TowerBaseHeight.field K t)) :=
  (Finset.univ : Finset ((Rows M r A C × ResidueBoxRelation.Labels M r A C) ×
    Fin (ResidueBoxRelation.budget M r A C+1))).sup
      (fun z => TowerBaseHeight.intrinsic t ((entries M A C num z.1).coeff z.2.val))

theorem entry_height (M A C : ℕ)
    (num : (Fin (r+1) → ℕ) → Index (r+1) → MvPolynomial (Fin (r+1)) (TowerBaseHeight.field K t))
    (z : Rows M r A C × ResidueBoxRelation.Labels M r A C)
    (j : Fin (ResidueBoxRelation.budget M r A C+1)) :
    TowerBaseHeight.Bounded t (TowerBaseHeight.embedding t) ((entries M A C num z).coeff j.val) (height M A C num) := by
  classical
  apply TowerBaseHeight.mono (TowerBaseHeight.bounded_intrinsic t _)
  unfold height
  exact Finset.le_sup_of_le (Finset.mem_univ (z,j)) le_rfl


def clearingBudget (M A C : ℕ)
    (num : (Fin (r+1) → ℕ) → Index (r+1) → MvPolynomial (Fin (r+1)) (TowerBaseHeight.field K t)) :=
  Fintype.card (Rows M r A C × ResidueBoxRelation.Labels M r A C)*
    (ResidueBoxRelation.budget M r A C+1)*height M A C num

def relationQBudget (M r A C : ℕ) :=
  Fintype.card (ResidueBoxRelation.Labels M r A C)*ResidueBoxRelation.budget M r A C

def relationHeightBudget (M A C : ℕ)
    (num : (Fin (r+1) → ℕ) → Index (r+1) → MvPolynomial (Fin (r+1)) (TowerBaseHeight.field K t)) :=
  Fintype.card (ResidueBoxRelation.Labels M r A C)*
    (relationQBudget M r A C+1)*clearingBudget M A C num

/-- Simultaneous external-Q and quantum-parameter coefficient bounds for
the actual source relation, obtained without computing its kernel vector. -/
theorem bounded_component_relation (M A C : ℕ)
    (num : (Fin (r+1) → ℕ) → Index (r+1) → MvPolynomial (Fin (r+1)) (TowerBaseHeight.field K t))
    (hdegree : ∀ b s, (∀ j, 0 ≤ s j ∧ s j ≤ (b j : ℤ)) → ∀ H,
      (∀ j, b j ≤ H) → ∀ j, (num b s).degreeOf j ≤ A*H+C) :
    ∃ c : ResidueBoxRelation.Labels M r A C → Polynomial (TowerBaseHeight.field K t),
      (∃ i, c i ≠ 0) ∧
      (∀ i, (c i).natDegree ≤ relationQBudget M r A C) ∧
      (∀ i j, TowerBaseHeight.Bounded t (TowerBaseHeight.embedding t) ((c i).coeff j) (relationHeightBudget M A C num)) ∧
      ∀ rho : Fin M, ∑ i, c i • ExternalResidue.component M rho
        (num (ResidueBoxRelation.box M r A C) (ResidueBoxRelation.shift M r A C i)) = 0 := by
  classical
  have hcard : Fintype.card (Rows M r A C) <
      Fintype.card (ResidueBoxRelation.Labels M r A C) := by
    simp only [Rows,ResidueBoxRelation.Labels,Fintype.card_prod,Fintype.card_fin,
      Fintype.card_fun,Fintype.card_coe]
    exact (Nat.mul_le_mul_left M (monomialBox_card_le r _)).trans_lt
      (ResidueBoxRelation.count M r A C)
  have hD : ∀ z, (entries M A C num z).natDegree ≤ ResidueBoxRelation.budget M r A C := by
    intro z
    apply (ExternalResidue.component_coeff_degree M z.1.1 _ _).trans
    have h := hdegree _ _ (ResidueBoxRelation.shift_mem_box M A C z.2)
      (ResidueBoxRelation.externalSize M r A+ResidueBoxRelation.internalSize M r A C)
      (fun j => Fin.cases (by simp [ResidueBoxRelation.box])
        (fun _ => by simp [ResidueBoxRelation.box]) j) 0
    simpa [ResidueBoxRelation.budget,Nat.mul_add] using h
  obtain ⟨c,hc,hcq,hch,hrel⟩ := TowerBoundedKernel.exists_bounded_kernel
    (TowerBaseHeight.embedding (K:=K) t) (TowerBaseHeight.embedding_injective t)
    (fun row i => entries M A C num (row,i)) hcard _ _
    (fun row i => hD (row,i)) (fun row i j => entry_height M A C num (row,i) j)
  refine ⟨c,hc,hcq,?_,?_⟩
  · intro i j
    simpa only [relationHeightBudget,relationQBudget,clearingBudget,Fintype.card_prod,
      Nat.mul_assoc] using hch i j
  · intro rho
    apply MvPolynomial.ext
    intro e
    by_cases he : e ∈ monomialBox r (ResidueBoxRelation.budget M r A C)
    · simpa only [MvPolynomial.coeff_sum,MvPolynomial.coeff_smul,MvPolynomial.coeff_zero,
        smul_eq_mul,entries,mul_comm] using hrel (rho,⟨e,he⟩)
    · have hz (i : ResidueBoxRelation.Labels M r A C) :
          coeff e (ExternalResidue.component M rho (num (ResidueBoxRelation.box M r A C)
            (ResidueBoxRelation.shift M r A C i))) = 0 := by
        apply MvPolynomial.notMem_support_iff.mp
        intro hm
        apply he
        apply mem_monomialBox
        intro j
        apply (le_degreeOf_of_mem_support j hm).trans
        apply (ExternalResidue.degree_component M rho _ j).trans
        have h := hdegree _ _ (ResidueBoxRelation.shift_mem_box M A C i)
          (ResidueBoxRelation.externalSize M r A+ResidueBoxRelation.internalSize M r A C)
          (fun j => Fin.cases (by simp [ResidueBoxRelation.box])
            (fun _ => by simp [ResidueBoxRelation.box]) j) j.succ
        simpa [ResidueBoxRelation.budget,Nat.mul_add] using h
      simp only [MvPolynomial.coeff_sum,MvPolynomial.coeff_smul,MvPolynomial.coeff_zero,smul_eq_mul,hz,mul_zero,Finset.sum_const_zero]

end
end JonesRec.Holonomic.TowerSourceHeight

#print axioms JonesRec.Holonomic.TowerSourceHeight.bounded_component_relation
