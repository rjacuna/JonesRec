import JonesRec.Holonomic.TowerOreWeights
import JonesRec.Holonomic.ResidueRecurrence

/-! Explicit recurrence budgets for positive-modulus residue reassembly. -/
namespace JonesRec.Holonomic.TowerOre
open Polynomial SkewPolynomial JonesRec.Ore PolynomialOreAction
noncomputable section
variable {K F : Type*} [Field K] [Field F] {r : ℕ}
  {φ : PolyTower.ring K[X] r →+* F} {q : F}

def interlaceBudget (B M : ℕ) (b : RecurrenceBudget) : RecurrenceBudget where
  onset := M*b.onset
  order := M*b.order
  qDegree := b.qDegree
  height := (b.order+1)*(b.height+M*b.qDegree*B)

theorem HasRecurrenceBudget.interlace
    (hq : q ≠ 0) (hbase : TowerBaseHeight.Bounded r φ q B)
    (M : ℕ) (hM : 0 < M) (rho : Fin M) {f : ℕ → F} {b : RecurrenceBudget}
    (hf : HasRecurrenceBudget φ (q^M) (pow_ne_zero M hq) f b) :
    HasRecurrenceBudget φ q hq (PolynomialOreAction.interlace M rho f)
      (interlaceBudget B M b) := by
  classical
  obtain ⟨P,hP,hPo,hPD,hPH,hPf⟩ := hf
  let c : Fin (b.order+1) → F[X] := fun i =>
    (QPolynomial.ofPoly (q^M)).symm (P.coeff i.val)
  have hc : ∃ i, c i ≠ 0 := by
    by_contra h
    push Not at h
    apply hP
    rw [eq_ofCoefficients_of_ordLT P (b.order+1) hPo,ofCoefficients]
    apply Finset.sum_eq_zero
    intro i _
    change SkewPolynomial.monomial i.val (QPolynomial.ofPoly (q^M) (c i)) = 0
    rw [h i,map_zero]
    exact map_zero _
  let z : Fin (b.order+1) → F[X] := fun i =>
    (c i).comp (Polynomial.C (q⁻¹^rho.val)*Polynomial.X)
  have hzD : ∀ i, (z i).natDegree ≤ b.qDegree := by
    intro i
    apply Polynomial.natDegree_comp_le.trans
    have hX : (Polynomial.C (q⁻¹^rho.val)*Polynomial.X : F[X]).natDegree ≤ 1 :=
      Polynomial.natDegree_C_mul_le _ _ |>.trans Polynomial.natDegree_X_le
    exact (Nat.mul_le_mul_left (c i).natDegree hX).trans (by simpa using hPD i.val)
  have hzH : ∀ i k, TowerBaseHeight.Bounded r φ ((z i).coeff k)
      (b.height+M*b.qDegree*B) := by
    intro i k
    rw [show (z i).coeff k = (c i).coeff k*(q⁻¹^rho.val)^k from Polynomial.comp_C_mul_X_coeff]
    by_cases hk : k ≤ b.qDegree
    · have hh := TowerBaseHeight.mul (hPH i.val k)
        (TowerBaseHeight.pow (TowerBaseHeight.pow (TowerBaseHeight.inv hbase) rho.val) k)
      exact TowerBaseHeight.mono hh (Nat.add_le_add_left (by
        calc
          k*(rho.val*B) = (rho.val*k)*B := by ring
          _ ≤ (M*b.qDegree)*B := Nat.mul_le_mul_right B
            (Nat.mul_le_mul (Nat.le_of_lt rho.isLt) hk)) b.height)
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hPD i.val) (by omega)),zero_mul]
      exact TowerBaseHeight.mono (TowerBaseHeight.zero r φ) (Nat.zero_le _)
  refine ⟨residueOperator q M rho c,residueOperator_ne_zero q hq M hM rho c hc,?_,?_,?_,?_⟩
  · intro j hj
    rw [residueOperator,coefficient_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [SkewPolynomial.coeff_monomial,if_neg]
    have hi := Nat.mul_le_mul_left M (Nat.le_of_lt_succ i.isLt)
    dsimp [interlaceBudget] at hj
    omega
  · intro j
    rw [residueOperator,coefficient_sum,map_sum]
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro i _
    rw [SkewPolynomial.coeff_monomial]
    split_ifs
    · simpa only [RingEquiv.symm_apply_apply,z,interlaceBudget] using hzD i
    · simp
  · intro j k
    rw [residueOperator,coefficient_sum,map_sum,Polynomial.finsetSum_coeff]
    have hh := TowerBaseHeight.sum Finset.univ
      (fun i : Fin (b.order+1) =>
        (((QPolynomial.ofPoly q).symm ((SkewPolynomial.monomial (M*i.val)
          (QPolynomial.ofPoly q (z i))).coeff j)).coeff k))
      (fun _ => b.height+M*b.qDegree*B) (by
        intro i _
        rw [SkewPolynomial.coeff_monomial]
        split_ifs
        · simpa only [RingEquiv.symm_apply_apply] using hzH i k
        · simpa only [map_zero,Polynomial.coeff_zero] using
            TowerBaseHeight.mono (TowerBaseHeight.zero r φ) (Nat.zero_le _))
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,interlaceBudget] using hh
  · intro n hn
    rw [act_residueOperator]
    simp_rw [interlace_shift M hM]
    by_cases hr : n%M=rho.val
    · simp only [if_pos hr]
      have hn' : n = M*(n/M)+rho.val := by have := Nat.mod_add_div n M; omega
      have he : q⁻¹^rho.val*q^n=(q^M)^(n/M) := by
        nth_rw 1 [hn']
        rw [pow_add,pow_mul,inv_pow]
        rw [mul_comm ((q^M)^(n/M)),←mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ hq),one_mul]
      rw [he,←act_ofCoefficients (q^M) (pow_ne_zero M hq),←eq_ofCoefficients_of_ordLT P (b.order+1) hPo]
      apply hPf
      exact (Nat.le_div_iff_mul_le hM).mpr (by simpa only [interlaceBudget,Nat.mul_comm] using hn)
    · simp [hr]

/-- Quantitative residue reassembly, including heterogeneous source-derived
budgets for the individual residue recipes. -/
theorem HasRecurrenceBudget.of_residues
    (hφ : Function.Injective φ) (hq : q ≠ 0)
    (hbase : TowerBaseHeight.Bounded r φ q B)
    (M : ℕ) (hM : 0 < M) (f : ℕ → F) (b : Fin M → RecurrenceBudget)
    (hf : ∀ rho, HasRecurrenceBudget φ (q^M) (pow_ne_zero M hq)
      (fun n => f (M*n+rho.val)) (b rho)) :
    HasRecurrenceBudget φ q hq f
      ((RecurrenceBudget.sup Finset.univ (fun rho => interlaceBudget B M (b rho))).finiteSum B M) := by
  classical
  have hs := HasRecurrenceBudget.finset_sum_variable hφ hq hbase Finset.univ
    (fun rho : Fin M => PolynomialOreAction.interlace M rho (fun n => f (M*n+rho.val)))
    (fun rho => interlaceBudget B M (b rho))
    (fun rho _ => (hf rho).interlace hq hbase M hM rho)
  have he : (∑ rho : Fin M, PolynomialOreAction.interlace M rho (fun n => f (M*n+rho.val))) = f := by
    funext n
    rw [Finset.sum_apply,Finset.sum_eq_single ⟨n%M,Nat.mod_lt n hM⟩]
    · simp [PolynomialOreAction.interlace,Nat.mod_add_div,Nat.add_comm]
    · intro rho _ hr
      simp only [PolynomialOreAction.interlace]
      rw [if_neg]
      intro h
      exact hr (Fin.ext h.symm)
    · simp
  simpa only [he,Finset.card_univ,Fintype.card_fin] using hs

end
end JonesRec.Holonomic.TowerOre

#print axioms JonesRec.Holonomic.TowerOre.HasRecurrenceBudget.of_residues
