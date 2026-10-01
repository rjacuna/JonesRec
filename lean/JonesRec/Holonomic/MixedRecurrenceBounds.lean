import JonesRec.Holonomic.MixedBasePowerRelation

/-! External-variable coefficient budgets for the mixed-source induction.
Distinguished quantum-parameter heights and boundary closure are separate. -/
namespace JonesRec.Holonomic.ExternalResidue
open MvPolynomial
variable {K : Type*} [Field K] {r : ℕ}
theorem component_coeff_degree (M : ℕ) (rho : Fin M)
    (p : MvPolynomial (Fin (r+1)) K) (e : Fin r →₀ ℕ) :
    (coeff e (component M rho p)).natDegree ≤ p.degreeOf 0 := by
  classical
  simp only [component, coeff_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro d hd
  split_ifs
  · rw [coeff_monomial]
    split_ifs
    · exact (Polynomial.natDegree_monomial_le _).trans
        ((Nat.div_le_self _ _).trans (le_degreeOf_of_mem_support 0 hd))
    · simp
  · simp
end JonesRec.Holonomic.ExternalResidue

namespace JonesRec.Holonomic.ResidueBoxRelation
open MvPolynomial
variable {K : Type*} [Field K] {r : ℕ}
/-- Retain the degree estimate discarded by qualitative family extraction. -/
theorem exists_bounded_family_relation {ι ψ σ : Type*} [Fintype ι] [Fintype ψ]
    (p : ψ → ι → MvPolynomial σ (Polynomial K)) (S : Finset (σ →₀ ℕ))
    (hs : ∀ rho i, (p rho i).support ⊆ S)
    (hcard : Fintype.card ψ * S.card < Fintype.card ι)
    (w : ℕ) (hw : ∀ rho i e, (coeff e (p rho i)).natDegree ≤ w) :
    ∃ c : ι → Polynomial K, (∃ i, c i ≠ 0) ∧
      (∀ i, (c i).natDegree ≤ Fintype.card ι*w) ∧
      ∀ rho, ∑ i, c i • p rho i = 0 := by
  classical
  let mat : Matrix (ψ × S) ι (Polynomial K) := fun row i => coeff row.2.val (p row.1 i)
  obtain ⟨c,hc,hd,hm⟩ := JonesRec.Ore.exists_bounded_kernel_of_card
    (algebraMap (Polynomial K) (RatFunc K)) (RatFunc.algebraMap_injective K)
    mat (by simpa using hcard) w (fun row i => hw row.1 i row.2.val)
  refine ⟨c,hc,hd,?_⟩
  intro rho
  apply MvPolynomial.ext
  intro e
  by_cases he : e ∈ S
  · simpa only [mat, coeff_sum, coeff_smul, coeff_zero, smul_eq_mul, mul_comm] using hm (rho,⟨e,he⟩)
  · have hz : ∀ i, coeff e (p rho i) = 0 := fun i =>
      notMem_support_iff.mp (fun h => he (hs rho i h))
    simp only [coeff_sum,coeff_smul,coeff_zero,smul_eq_mul,hz,mul_zero,Finset.sum_const_zero]

def coefficientBudget (M r A C : ℕ) : ℕ :=
  (externalSize M r A * internalSize M r A C ^ r) * budget M r A C

theorem exists_bounded_component_relation (M A C : ℕ)
    (num : (Fin (r+1) → ℕ) → Index (r+1) → MvPolynomial (Fin (r+1)) K)
    (hdegree : ∀ b s, (∀ j, 0 ≤ s j ∧ s j ≤ (b j : ℤ)) → ∀ H,
      (∀ j, b j ≤ H) → ∀ j, (num b s).degreeOf j ≤ A*H+C) :
    ∃ c : Labels M r A C → Polynomial K, (∃ i, c i ≠ 0) ∧
      (∀ i, (c i).natDegree ≤ coefficientBudget M r A C) ∧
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
    simpa [D,budget,Nat.mul_add] using h
  have hs : ∀ rho i, (p rho i).support ⊆ S := by
    intro rho i e he
    apply mem_monomialBox
    intro j
    exact (le_degreeOf_of_mem_support j he).trans
      ((ExternalResidue.degree_component _ _ _ j).trans (hd i j.succ))
  obtain ⟨c,hc,hb,hr⟩ := exists_bounded_family_relation p S hs (by
    simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_fun]
    exact (Nat.mul_le_mul_left M (monomialBox_card_le r D)).trans_lt (count M r A C))
    D (fun rho i e => (ExternalResidue.component_coeff_degree M rho _ e).trans (hd i 0))
  refine ⟨c,hc,?_,hr⟩
  simpa only [coefficientBudget,Labels,Fintype.card_prod,Fintype.card_fin,Fintype.card_fun,D] using hb
end JonesRec.Holonomic.ResidueBoxRelation
#print axioms JonesRec.Holonomic.ResidueBoxRelation.exists_bounded_component_relation

namespace JonesRec.Holonomic.MixedFactorialRelation
open MvPolynomial
variable {K α β : Type*} [Field K] [DecidableEq α] {r : ℕ}

/-- Nonzero k-free inhomogeneous relation from the presentation alone.
The RHS is a concrete finite boundary expansion, not an assumed recurrence. -/
theorem exists_bounded_kFree_relation_basePower (M : ℕ) (hM : 0 < M) (v : K) (hv : v ≠ 0) (hd : v-v⁻¹ ≠ 0)
    (hq : ∀ m : ℤ, 0 ≤ m → QSeries.qn v (m+1) ≠ 0)
    (p : MvPolynomial (Fin (r+1)) K) (u : Fin (r+1) → K) (hu : ∀ j, u j ≠ 0)
    (g : QuadraticIndex (r+1)) (I : Finset α) (a : α → AffineIndex (r+1))
    (J : Finset β) (b : β → AffineIndex (r+1)) :
    let A := complexity g I a J b
    let C := PolynomialPrefactor.prefactorDegree p
    ∃ c : ResidueBoxRelation.Labels M r A C → Polynomial K, (∃ i, c i ≠ 0) ∧
      (∀ i, (c i).natDegree ≤ ResidueBoxRelation.coefficientBudget M r A C) ∧
      ∀ n : Index (r+1),
        (∑ i, (c i).eval ((v^M) ^ n 0) * source v p u g I a J b (n + ResidueBoxRelation.shift M r A C i)) =
        ∑ i, (c i).eval ((v^M) ^ n 0) * correction v p u g I a J b
          (ResidueBoxRelation.box M r A C) n (ResidueBoxRelation.shift M r A C i) := by
  classical
  dsimp only
  let A := complexity g I a J b
  let C := PolynomialPrefactor.prefactorDegree p
  obtain ⟨c, hc, hb, hp⟩ := ResidueBoxRelation.exists_bounded_component_relation M A C
    (numerator v p u g I a J b) (numerator_degree_uniform v p u g I a J b)
  refine ⟨c, hc, hb, ?_⟩
  intro n
  have he := ResidueBoxRelation.eval_relation M hM
    (fun i => numerator v p u g I a J b (ResidueBoxRelation.box M r A C)
      (ResidueBoxRelation.shift M r A C i)) c hp (v ^ n 0) (fun j => v ^ n j.succ)
  have hvect : Fin.cons (v ^ n 0) (fun j => v ^ n j.succ) = (fun j => v ^ n j) := by
    funext j; refine Fin.cases rfl (fun _ => rfl) j
  have hpower : (v ^ n 0)^M = (v^M)^(n 0) := by
    rw [← zpow_natCast, ← zpow_mul, ← zpow_natCast, ← zpow_mul]
    congr 1
    ring
  rw [hvect, hpower] at he
  have hz := congrArg (fun z : K => z * envelope v u g I a J b (ResidueBoxRelation.box M r A C) n) he
  rw [Finset.sum_mul, zero_mul] at hz
  have hzero : clearing v g I a J b (ResidueBoxRelation.box M r A C) n *
      (∑ i, (c i).eval ((v^M) ^ n 0) *
        (source v p u g I a J b (n + ResidueBoxRelation.shift M r A C i) -
          correction v p u g I a J b (ResidueBoxRelation.box M r A C) n
            (ResidueBoxRelation.shift M r A C i))) = 0 := by
    rw [Finset.mul_sum]
    convert hz using 1
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_assoc, numerator_source v hv hd hq p u hu g I a J b _ n _
      (ResidueBoxRelation.shift_mem_box M A C i)]
    ring
  have hzero' := (mul_eq_zero.mp hzero).resolve_left (clearing_ne_zero v hv hd g I a J b _ n)
  simpa only [mul_sub, Finset.sum_sub_distrib, sub_eq_zero] using hzero'

end JonesRec.Holonomic.MixedFactorialRelation

#print axioms JonesRec.Holonomic.MixedFactorialRelation.exists_bounded_kFree_relation_basePower
