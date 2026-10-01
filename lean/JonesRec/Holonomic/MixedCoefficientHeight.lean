import JonesRec.Holonomic.MixedRecurrenceBounds

namespace JonesRec.Ore
open Polynomial Matrix
noncomputable section

theorem exists_bounded_kernel_of_not_independent
    {R K α β : Type*} [CommRing R] [Field K] [Fintype α] [Fintype β]
    (f : R[X] →+* K) (hf : Function.Injective f) (A : Matrix α β R[X])
    (hn : ¬ LinearIndependent K (fun j i => f (A i j)))
    (w : ℕ) (hA : ∀ i j, (A i j).natDegree ≤ w) :
    ∃ c : β → R[X], (∃ j, c j ≠ 0) ∧
      (∀ j, (c j).natDegree ≤ Fintype.card β * w) ∧
      ∀ i, ∑ j, A i j * c j = 0 := by
  classical
  let v : β → α → K := fun j i => f (A i j)
  change ¬ LinearIndependent K v at hn
  rw [linearIndependent_iff_notMem_span] at hn
  push Not at hn
  obtain ⟨j, hj⟩ := hn
  let γ := {k : β // k ≠ j}
  have hsp : v j ∈ Submodule.span K (Set.range (fun k : γ => v k.val)) := by
    have he : v '' (Set.univ \ {j}) = Set.range (fun k : γ => v k.val) := by
      ext x
      constructor
      · rintro ⟨k, hk, rfl⟩
        exact ⟨⟨k, by simpa using hk⟩, rfl⟩
      · rintro ⟨k, rfl⟩
        exact ⟨k.val, by simpa using k.property, rfl⟩
    rwa [he] at hj
  obtain ⟨p, c, hp, hpd, hcd, hrel⟩ := exists_bounded_relation_of_mem_span
    f hf (fun i (k : γ) => A i k.val) (fun i => A i j) hsp w
    (fun i k => hA i k.val) (fun i => hA i j)
  have hcγ : Fintype.card γ ≤ Fintype.card β :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  have hbudget := Nat.mul_le_mul_right w hcγ
  let c' : β → R[X] := fun k => (if k = j then p else 0) +
    ∑ l : γ, if l.val = k then c l else 0
  refine ⟨c', ⟨j, ?_⟩, ?_, ?_⟩
  · have hz : (∑ l : γ, if l.val = j then c l else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro l _
      exact if_neg l.property
    simpa [c', hz] using hp
  · intro k
    apply (Polynomial.natDegree_add_le _ _).trans
    apply max_le
    · split_ifs
      · exact hpd.trans hbudget
      · simp
    · apply Polynomial.natDegree_sum_le_of_forall_le
      intro l _
      split_ifs
      · exact (hcd l).trans hbudget
      · simp
  · intro i
    have heq : (∑ k, A i k * c' k) = p * A i j + ∑ l : γ, A i l.val * c l := by
      simp only [c', mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      rw [Finset.sum_comm]
      simp [mul_ite, mul_comm]
    rw [heq]
    exact hrel i


/-- A nontrivial rational-coefficient relation between polynomial vectors can
be replaced by one with bounded polynomial coefficients in the distinguished
parameter. The outer polynomial variable is retained, not specialized. -/
theorem exists_parameter_bounded_relation
    {R K α β : Type*} [CommRing R] [Field K] [Fintype α] [Fintype β]
    (f : R[X] →+* K) (hf : Function.Injective f)
    (p : β → α → Polynomial R[X]) (D w : ℕ)
    (hp : ∀ j i, (p j i).natDegree ≤ D)
    (hw : ∀ j i n, ((p j i).coeff n).natDegree ≤ w)
    (c : β → K) (hc : ∃ j, c j ≠ 0)
    (hrel : ∀ i, ∑ j, Polynomial.C (c j) * (p j i).map f = 0) :
    ∃ z : β → R[X], (∃ j, z j ≠ 0) ∧
      (∀ j, (z j).natDegree ≤ Fintype.card β*w) ∧
      ∀ i, ∑ j, Polynomial.C (z j) * p j i = 0 := by
  classical
  let mat : Matrix (α × Fin (D+1)) β R[X] := fun row j => (p j row.1).coeff row.2.val
  have hdep : ¬ LinearIndependent K (fun j row => f (mat row j)) := by
    apply Fintype.not_linearIndependent_iff.mpr
    refine ⟨c,?_,hc⟩
    funext row
    have hh := congrArg (fun P : K[X] => P.coeff row.2.val) (hrel row.1)
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,
      Polynomial.finsetSum_coeff,Polynomial.coeff_C_mul,Polynomial.coeff_map,
      Polynomial.coeff_zero,mat] using hh
  obtain ⟨z,hz,hzd,hzr⟩ := exists_bounded_kernel_of_not_independent
    f hf mat hdep w (fun row j => hw j row.1 row.2.val)
  refine ⟨z,hz,hzd,?_⟩
  intro i
  apply Polynomial.ext
  intro n
  by_cases hn : n ≤ D
  · have hh := hzr (i,⟨n,by omega⟩)
    simpa only [Polynomial.finsetSum_coeff,Polynomial.coeff_C_mul,
      Polynomial.coeff_zero,mat,Polynomial.coeff_mul_C,mul_comm] using hh
  · have hh : ∀ j, (p j i).coeff n = 0 := fun j =>
      Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hp j i) (by omega))
    simp only [Polynomial.finsetSum_coeff,Polynomial.coeff_C_mul,
      hh,mul_zero,Finset.sum_const_zero,Polynomial.coeff_zero]

/-- Simultaneous external-variable and distinguished-parameter budgets, from
strict dimension counting alone. No annihilator or selected kernel vector is
an input. The two coefficient rings remain separate throughout the proof. -/
theorem exists_bidegree_bounded_kernel
    {R K α β : Type*} [CommRing R] [Field K] [Fintype α] [Fintype β]
    (f : R[X] →+* K) (hf : Function.Injective f)
    (p : Matrix α β (Polynomial R[X]))
    (hcard : Fintype.card α < Fintype.card β) (D w : ℕ)
    (hp : ∀ i j, (p i j).natDegree ≤ D)
    (hw : ∀ i j n, ((p i j).coeff n).natDegree ≤ w) :
    ∃ z : β → Polynomial R[X], (∃ j, z j ≠ 0) ∧
      (∀ j, (z j).natDegree ≤ Fintype.card β*D) ∧
      (∀ j n, ((z j).coeff n).natDegree ≤
        (Fintype.card β*(Fintype.card β*D+1))*w) ∧
      ∀ i, ∑ j, p i j*z j = 0 := by
  classical
  let t := Fintype.card β*D
  let pm : Matrix α β K[X] := fun i j => (p i j).map f
  obtain ⟨c,hc,hcd,hcr⟩ := exists_bounded_kernel_of_card
    (algebraMap K[X] (RatFunc K)) (RatFunc.algebraMap_injective K) pm hcard D
    (fun i j => (Polynomial.natDegree_map_le).trans (hp i j))
  let pe : (β × Fin (t+1)) → α → Polynomial R[X] := fun j i => X^j.2.val*p i j.1
  let ce : (β × Fin (t+1)) → K := fun j => (c j.1).coeff j.2.val
  have hce : ∃ j, ce j ≠ 0 := by
    obtain ⟨j,hj⟩ := hc
    refine ⟨(j,⟨(c j).natDegree,by have := hcd j; dsimp [t]; omega⟩),?_⟩
    simpa only [ce,Polynomial.coeff_natDegree] using Polynomial.leadingCoeff_ne_zero.mpr hj
  have hceq (j : β) : c j = ∑ k : Fin (t+1), Polynomial.C ((c j).coeff k.val)*X^k.val := by
    have hh := Polynomial.as_sum_range_C_mul_X_pow' (c j) (by have := hcd j; change (c j).natDegree < t+1; dsimp [t]; omega)
    simpa only [← Fin.sum_univ_eq_sum_range] using hh
  have hcer : ∀ i, ∑ j, Polynomial.C (ce j)*(pe j i).map f = 0 := by
    intro i
    rw [Fintype.sum_prod_type]
    calc
      _ = ∑ j, pm i j*c j := by
        apply Finset.sum_congr rfl
        intro j _
        rw [hceq j]
        simp only [ce,pe,pm,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,
          Finset.mul_sum,mul_assoc,mul_comm,mul_left_comm]
      _ = 0 := hcr i
  have hped : ∀ j i, (pe j i).natDegree ≤ t+D := by
    intro j i
    dsimp only [pe]
    apply (Polynomial.natDegree_mul_le).trans
    have hh := hp i j.1
    have hx : (X^j.2.val : Polynomial R[X]).natDegree ≤ j.2.val := by
      apply Polynomial.natDegree_pow_le.trans
      have hh := Polynomial.natDegree_X_le (R := R[X])
      nlinarith
    have hk := j.2.isLt
    omega
  have hpew : ∀ j i n, ((pe j i).coeff n).natDegree ≤ w := by
    intro j i n
    dsimp only [pe]
    rw [Polynomial.coeff_X_pow_mul']
    split_ifs
    · exact hw i j.1 _
    · simp
  obtain ⟨b,hb,hbd,hbr⟩ := exists_parameter_bounded_relation f hf pe (t+D) w hped hpew ce hce hcer
  let z : β → Polynomial R[X] := fun j => ∑ k : Fin (t+1), Polynomial.monomial k.val (b (j,k))
  have zcoeff (j : β) (k : Fin (t+1)) : (z j).coeff k.val = b (j,k) := by
    simp only [z,Polynomial.finsetSum_coeff,Polynomial.coeff_monomial]
    rw [Finset.sum_eq_single k]
    · simp
    · intro l _ hl
      exact if_neg (fun he => hl (Fin.ext he))
    · simp
  refine ⟨z,?_,?_,?_,?_⟩
  · obtain ⟨⟨j,k⟩,hk⟩ := hb
    refine ⟨j,?_⟩
    intro hz
    have hh := zcoeff j k
    rw [hz,Polynomial.coeff_zero] at hh
    exact hk hh.symm
  · intro j
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro k _
    exact (Polynomial.natDegree_monomial_le _).trans (by have := k.isLt; dsimp [t] at *; omega)
  · intro j n
    by_cases hn : n < t+1
    · rw [zcoeff j ⟨n,hn⟩]
      simpa only [Fintype.card_prod,Fintype.card_fin,t] using hbd (j,⟨n,hn⟩)
    · have hz : (z j).coeff n = 0 := by
        simp only [z,Polynomial.finsetSum_coeff,Polynomial.coeff_monomial]
        apply Finset.sum_eq_zero
        intro k _
        exact if_neg (by have := k.isLt; omega)
      rw [hz]
      simp
  · intro i
    have hh := hbr i
    simpa only [z,pe,Fintype.sum_prod_type,Finset.mul_sum,
      ← Polynomial.C_mul_X_pow_eq_monomial,mul_assoc,mul_comm,mul_left_comm] using hh

/-- Simultaneous degree bounds for all external residue components. This is
the finite coefficient matrix consumed by mixed source compilation. -/
theorem exists_bidegree_bounded_family_relation
    {R K ι ψ σ : Type*} [CommRing R] [Field K] [Fintype ι] [Fintype ψ]
    (f : R[X] →+* K) (hf : Function.Injective f)
    (p : ψ → ι → MvPolynomial σ (Polynomial R[X])) (S : Finset (σ →₀ ℕ))
    (hs : ∀ rho i, (p rho i).support ⊆ S)
    (hcard : Fintype.card ψ*S.card < Fintype.card ι) (D w : ℕ)
    (hp : ∀ rho i e, (MvPolynomial.coeff e (p rho i)).natDegree ≤ D)
    (hw : ∀ rho i e n, ((MvPolynomial.coeff e (p rho i)).coeff n).natDegree ≤ w) :
    ∃ c : ι → Polynomial R[X], (∃ i, c i ≠ 0) ∧
      (∀ i, (c i).natDegree ≤ Fintype.card ι*D) ∧
      (∀ i n, ((c i).coeff n).natDegree ≤
        (Fintype.card ι*(Fintype.card ι*D+1))*w) ∧
      ∀ rho, ∑ i, c i • p rho i = 0 := by
  classical
  let mat : Matrix (ψ × S) ι (Polynomial R[X]) :=
    fun row i => MvPolynomial.coeff row.2.val (p row.1 i)
  obtain ⟨c,hc,hd,hheight,hm⟩ := exists_bidegree_bounded_kernel f hf mat
    (by simpa using hcard) D w
    (fun row i => hp row.1 i row.2.val)
    (fun row i n => hw row.1 i row.2.val n)
  refine ⟨c,hc,hd,hheight,?_⟩
  intro rho
  apply MvPolynomial.ext
  intro e
  by_cases he : e ∈ S
  · simpa only [mat,MvPolynomial.coeff_sum,MvPolynomial.coeff_smul,
      MvPolynomial.coeff_zero,smul_eq_mul,mul_comm] using hm (rho,⟨e,he⟩)
  · have hz : ∀ i, MvPolynomial.coeff e (p rho i) = 0 := fun i =>
      MvPolynomial.notMem_support_iff.mp (fun h => he (hs rho i h))
    simp only [MvPolynomial.coeff_sum,MvPolynomial.coeff_smul,
      MvPolynomial.coeff_zero,smul_eq_mul,hz,mul_zero,Finset.sum_const_zero]

end
end JonesRec.Ore
#print axioms JonesRec.Ore.exists_bidegree_bounded_kernel
#print axioms JonesRec.Ore.exists_bidegree_bounded_family_relation
