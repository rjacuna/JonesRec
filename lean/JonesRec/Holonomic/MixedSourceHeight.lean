import JonesRec.Holonomic.RatFuncHeight
import JonesRec.Holonomic.MixedRecurrenceBounds
import JonesRec.Holonomic.MixedCoefficientHeight

/-! A finite coefficient budget for the actual mixed-source matrix. It
examines shifted source numerators, never a scalar recurrence for the sum. -/
namespace JonesRec.Holonomic.MixedSourceHeight
open MvPolynomial Polynomial
set_option maxHeartbeats 2000000
noncomputable section
variable {K : Type*} [Field K] {r : ℕ}

abbrev Rows (M r A C : ℕ) :=
  Fin M × (monomialBox r (ResidueBoxRelation.budget M r A C))

def entries (M A C : ℕ)
    (num : (Fin (r+1) → ℕ) → Index (r+1) → MvPolynomial (Fin (r+1)) (RatFunc K))
    (z : Rows M r A C × ResidueBoxRelation.Labels M r A C) : Polynomial (RatFunc K) :=
  coeff z.1.2.val (ExternalResidue.component M z.1.1
    (num (ResidueBoxRelation.box M r A C) (ResidueBoxRelation.shift M r A C z.2)))

def height (M A C : ℕ)
    (num : (Fin (r+1) → ℕ) → Index (r+1) → MvPolynomial (Fin (r+1)) (RatFunc K)) :=
  (Finset.univ : Finset ((Rows M r A C × ResidueBoxRelation.Labels M r A C) ×
    Fin (ResidueBoxRelation.budget M r A C+1))).sup
      (fun z => RatFuncHeight.intrinsic ((entries M A C num z.1).coeff z.2.val))

theorem entry_height (M A C : ℕ)
    (num : (Fin (r+1) → ℕ) → Index (r+1) → MvPolynomial (Fin (r+1)) (RatFunc K))
    (z : Rows M r A C × ResidueBoxRelation.Labels M r A C)
    (j : Fin (ResidueBoxRelation.budget M r A C+1)) :
    RatFuncHeight.Bounded ((entries M A C num z).coeff j.val) (height M A C num) := by
  classical
  apply RatFuncHeight.mono (RatFuncHeight.bounded_intrinsic _)
  unfold height
  exact Finset.le_sup_of_le (Finset.mem_univ (z,j)) le_rfl


def clearingBudget (M A C : ℕ)
    (num : (Fin (r+1) → ℕ) → Index (r+1) → MvPolynomial (Fin (r+1)) (RatFunc K)) :=
  Fintype.card (Rows M r A C × ResidueBoxRelation.Labels M r A C)*
    (ResidueBoxRelation.budget M r A C+1)*height M A C num

/-- One common A-denominator clears all actual residue-matrix entries;
both polynomial degrees are bounded by finite data from the input source. -/
theorem cleared_entries (M A C : ℕ)
    (num : (Fin (r+1) → ℕ) → Index (r+1) → MvPolynomial (Fin (r+1)) (RatFunc K))
    (hdegree : ∀ b s, (∀ j, 0 ≤ s j ∧ s j ≤ (b j : ℤ)) → ∀ H,
      (∀ j, b j ≤ H) → ∀ j, (num b s).degreeOf j ≤ A*H+C) :
    ∃ d : Polynomial K, d ≠ 0 ∧ d.natDegree ≤ clearingBudget M A C num ∧
      ∃ p : (Rows M r A C × ResidueBoxRelation.Labels M r A C) → Polynomial (Polynomial K),
        (∀ z, (p z).natDegree ≤ ResidueBoxRelation.budget M r A C) ∧
        (∀ z j, ((p z).coeff j).natDegree ≤ clearingBudget M A C num) ∧
        ∀ z, (p z).map (algebraMap (Polynomial K) (RatFunc K)) =
          Polynomial.C (algebraMap (Polynomial K) (RatFunc K) d)*entries M A C num z := by
  classical
  apply RatFuncHeight.clear_polynomial_family _ _ _ ?_ (entry_height M A C num)
  intro z
  apply (ExternalResidue.component_coeff_degree M z.1.1 _ _).trans
  have h := hdegree _ _ (ResidueBoxRelation.shift_mem_box M A C z.2)
    (ResidueBoxRelation.externalSize M r A+ResidueBoxRelation.internalSize M r A C)
    (fun j => Fin.cases (by simp [ResidueBoxRelation.box])
      (fun _ => by simp [ResidueBoxRelation.box]) j) 0
  simpa [ResidueBoxRelation.budget,Nat.mul_add] using h

def relationQBudget (M r A C : ℕ) :=
  Fintype.card (ResidueBoxRelation.Labels M r A C)*ResidueBoxRelation.budget M r A C

def relationHeightBudget (M A C : ℕ)
    (num : (Fin (r+1) → ℕ) → Index (r+1) → MvPolynomial (Fin (r+1)) (RatFunc K)) :=
  Fintype.card (ResidueBoxRelation.Labels M r A C)*
    (relationQBudget M r A C+1)*clearingBudget M A C num

/-- Simultaneous external-Q and quantum-parameter coefficient bounds for
the actual source relation, obtained without computing its kernel vector. -/
theorem bounded_component_relation (M A C : ℕ)
    (num : (Fin (r+1) → ℕ) → Index (r+1) → MvPolynomial (Fin (r+1)) (RatFunc K))
    (hdegree : ∀ b s, (∀ j, 0 ≤ s j ∧ s j ≤ (b j : ℤ)) → ∀ H,
      (∀ j, b j ≤ H) → ∀ j, (num b s).degreeOf j ≤ A*H+C) :
    ∃ c : ResidueBoxRelation.Labels M r A C → Polynomial (RatFunc K),
      (∃ i, c i ≠ 0) ∧
      (∀ i, (c i).natDegree ≤ relationQBudget M r A C) ∧
      (∀ i j, RatFuncHeight.Bounded ((c i).coeff j) (relationHeightBudget M A C num)) ∧
      ∀ rho : Fin M, ∑ i, c i • ExternalResidue.component M rho
        (num (ResidueBoxRelation.box M r A C) (ResidueBoxRelation.shift M r A C i)) = 0 := by
  classical
  obtain ⟨d,hd,_,p,hp,hH,hmap⟩ := cleared_entries M A C num hdegree
  have hcard : Fintype.card (Rows M r A C) <
      Fintype.card (ResidueBoxRelation.Labels M r A C) := by
    simp only [Rows,ResidueBoxRelation.Labels,Fintype.card_prod,Fintype.card_fin,
      Fintype.card_fun,Fintype.card_coe]
    exact (Nat.mul_le_mul_left M (monomialBox_card_le r _)).trans_lt
      (ResidueBoxRelation.count M r A C)
  obtain ⟨c,hc,hcq,hch,hrel⟩ := JonesRec.Ore.exists_bidegree_bounded_kernel
    (algebraMap (Polynomial K) (RatFunc K)) (RatFunc.algebraMap_injective K)
    (fun row i => p (row,i)) hcard _ _ (fun row i => hp (row,i))
    (fun row i j => hH (row,i) j)
  let cm := fun i => (c i).map (algebraMap (Polynomial K) (RatFunc K))
  refine ⟨cm,?_,?_,?_,?_⟩
  · obtain ⟨i,hi⟩ := hc
    exact ⟨i,fun hz => hi (Polynomial.map_injective (algebraMap (Polynomial K) (RatFunc K))
      (RatFunc.algebraMap_injective K) (by simpa only [Polynomial.map_zero] using hz))⟩
  · intro i
    exact Polynomial.natDegree_map_le.trans (hcq i)
  · intro i j
    rw [show (cm i).coeff j = algebraMap (Polynomial K) (RatFunc K) ((c i).coeff j)
      from Polynomial.coeff_map _ _]
    exact RatFuncHeight.mono (RatFuncHeight.polynomial _) (hch i j)
  · intro rho
    apply MvPolynomial.ext
    intro e
    by_cases he : e ∈ monomialBox r (ResidueBoxRelation.budget M r A C)
    · have hh := congrArg (Polynomial.mapRingHom (algebraMap (Polynomial K) (RatFunc K)))
        (hrel (rho,⟨e,he⟩))
      simp only [map_sum,map_mul,map_zero,Polynomial.coe_mapRingHom,hmap] at hh
      have hf : Polynomial.C (algebraMap (Polynomial K) (RatFunc K) d) ≠ 0 :=
        Polynomial.C_ne_zero.mpr (RatFunc.algebraMap_ne_zero hd)
      have hz : ∑ i, entries M A C num ((rho,⟨e,he⟩),i)*cm i = 0 := by
        apply (mul_eq_zero.mp (show Polynomial.C (algebraMap (Polynomial K) (RatFunc K) d)*
          (∑ i, entries M A C num ((rho,⟨e,he⟩),i)*cm i) = 0 from by
          simpa only [Finset.mul_sum,mul_assoc,cm] using hh)).resolve_left hf
      simpa only [MvPolynomial.coeff_sum,MvPolynomial.coeff_smul,MvPolynomial.coeff_zero,smul_eq_mul,entries,mul_comm] using hz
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
end JonesRec.Holonomic.MixedSourceHeight

#print axioms JonesRec.Holonomic.MixedSourceHeight.cleared_entries
#print axioms JonesRec.Holonomic.MixedSourceHeight.bounded_component_relation
