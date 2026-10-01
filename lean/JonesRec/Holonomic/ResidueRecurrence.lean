import JonesRec.Holonomic.PolynomialOreClosure

/-! Closure under finite residue interlacing with polynomial coefficients.
An operator on one residue subsequence is lifted by E↦E^M and Q↦q^-r Q.
It annihilates the zero-extended interlace at every index. -/
namespace JonesRec.Holonomic.PolynomialOreAction
open SkewPolynomial
variable {K : Type*} [Field K]

noncomputable def interlace (M : ℕ) (r : Fin M) (f : ℕ → K) (n : ℕ) : K :=
  if n % M = r.val then f (n / M) else 0

lemma interlace_shift (M : ℕ) (hM : 0 < M) (r : Fin M) (f : ℕ → K) (n j : ℕ) :
    interlace M r f (n+M*j) = if n%M=r.val then f (n/M+j) else 0 := by
  simp only [interlace, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ hM]

noncomputable def residueOperator (q : K) (M : ℕ) (r : Fin M) {d : ℕ}
    (c : Fin d → Polynomial K) : Op q :=
  ∑ i, monomial (M*i.val) (QPolynomial.ofPoly q ((c i).comp (Polynomial.C (q⁻¹ ^ r.val) * Polynomial.X)))

lemma scale_comp_ne_zero (q : K) (hq : q ≠ 0) (r : ℕ) (p : Polynomial K) (hp : p ≠ 0) :
    p.comp (Polynomial.C (q⁻¹ ^ r) * Polynomial.X) ≠ 0 := by
  exact (JonesRec.Ore.polyShift K (q⁻¹ ^ r) (pow_ne_zero _ (inv_ne_zero hq))).map_ne_zero_iff.mpr hp

theorem residueOperator_ne_zero (q : K) (hq : q ≠ 0) (M : ℕ) (hM : 0 < M)
    (r : Fin M) {d : ℕ} (c : Fin d → Polynomial K) (hc : ∃ i, c i ≠ 0) :
    residueOperator q M r c ≠ 0 := by
  classical
  obtain ⟨i, hi⟩ := hc
  intro hz
  have hh := congrArg (fun z : Op q => z.coeff (M*i.val)) hz
  rw [residueOperator, coefficient_sum, coeff_zero, Finset.sum_eq_single i] at hh
  · rw [coeff_monomial, if_pos rfl] at hh
    exact scale_comp_ne_zero q hq r.val (c i) hi ((QPolynomial.ofPoly q).map_eq_zero_iff.mp hh)
  · intro j _ hji
    rw [coeff_monomial, if_neg]
    intro he
    exact hji (Fin.ext (Nat.eq_of_mul_eq_mul_left hM he))
  · simp

theorem act_residueOperator (q : K) (hq : q ≠ 0) (M : ℕ) (r : Fin M) {d : ℕ}
    (c : Fin d → Polynomial K) (f : ℕ → K) (n : ℕ) :
    act q hq (residueOperator q M r c) f n =
      ∑ i, (c i).eval (q⁻¹ ^ r.val * q^n) * f (n+M*i.val) := by
  rw [residueOperator, map_sum]
  let ev : AddMonoid.End (ℕ → K) →+ K :=
    { toFun := fun z => z f n, map_zero' := rfl, map_add' := fun _ _ => rfl }
  change ev (∑ i, _) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [show ev (act q hq (monomial (M*i.val)
      (QPolynomial.ofPoly q ((c i).comp (Polynomial.C (q⁻¹ ^ r.val)*Polynomial.X))))) = _ from
      act_monomial q hq _ _ f n]
  simp only [QPolynomial.eval_ofPoly, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]

theorem hasRecurrence_interlace_of_coefficients (q : K) (hq : q ≠ 0)
    (M : ℕ) (hM : 0 < M) (r : Fin M) {d : ℕ}
    (c : Fin d → Polynomial K) (hc : ∃ i, c i ≠ 0) (f : ℕ → K)
    (hrec : ∀ n, ∑ i, (c i).eval ((q^M)^n) * f (n+i.val) = 0) :
    HasRecurrence q hq (interlace M r f) := by
  refine ⟨residueOperator q M r c, residueOperator_ne_zero q hq M hM r c hc, ?_⟩
  funext n
  rw [act_residueOperator]
  simp_rw [interlace_shift M hM]
  by_cases hr : n%M=r.val
  · simp only [if_pos hr]
    have hn : n = M*(n/M)+r.val := by have := Nat.mod_add_div n M; omega
    have he : q⁻¹ ^ r.val * q^n = (q^M)^(n/M) := by
      nth_rw 1 [hn]
      rw [pow_add, pow_mul, inv_pow]
      rw [mul_comm ((q^M)^(n/M)), ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hq), one_mul]
    rw [he]
    exact hrec (n/M)
  · simp [hr]

/-- Finite residue recurrences imply a recurrence for the interlaced sequence.
No recurrence for the original sequence is supplied. -/
theorem hasRecurrence_of_residue_coefficients (q : K) (hq : q ≠ 0)
    (M : ℕ) (hM : 0 < M) (f : ℕ → K)
    (d : Fin M → ℕ) (c : (r : Fin M) → Fin (d r) → Polynomial K)
    (hc : ∀ r, ∃ i, c r i ≠ 0)
    (hrec : ∀ r n, ∑ i, (c r i).eval ((q^M)^n) * f (M*(n+i.val)+r.val) = 0) :
    HasRecurrence q hq f := by
  have hs := hasRecurrence_sum q hq Finset.univ
    (fun r : Fin M => interlace M r (fun n => f (M*n+r.val)))
    (fun r _ => hasRecurrence_interlace_of_coefficients q hq M hM r (c r) (hc r)
      (fun n => f (M*n+r.val)) (hrec r))
  have he : (∑ r : Fin M, interlace M r (fun n => f (M*n+r.val))) = f := by
    funext n
    rw [Finset.sum_apply, Finset.sum_eq_single ⟨n%M, Nat.mod_lt n hM⟩]
    · simp [interlace, Nat.mod_add_div, Nat.add_comm]
    · intro r _ hr
      simp only [interlace]
      rw [if_neg]
      intro h
      exact hr (Fin.ext h.symm)
    · simp
  rwa [he] at hs

/-- Recover a finite coefficient recurrence from an operator acting on the
full sequence. This keeps the induction interface independent of a chosen
operator representation. -/
theorem coefficients_of_hasRecurrence (q : K) (hq : q ≠ 0) (f : ℕ → K)
    (hf : HasRecurrence q hq f) :
    ∃ d : ℕ, ∃ c : Fin d → Polynomial K, (∃ i, c i ≠ 0) ∧
      ∀ n, ∑ i, (c i).eval (q^n) * f (n+i.val) = 0 := by
  classical
  obtain ⟨P, hP, hPf⟩ := hf
  obtain ⟨m, hm⟩ := JonesRec.Ore.exists_exactOrd hP
  let c : Fin (m+1) → Polynomial K := fun i => (QPolynomial.ofPoly q).symm (P.coeff i.val)
  have he : ofCoefficients q c = P := by
    apply SkewPolynomial.ext_iff.mpr
    intro j
    by_cases hj : j < m+1
    · have hh := coefficient_sum_fin_monomial (q := q) (m+1)
        (fun i => QPolynomial.ofPoly q (c i)) ⟨j,hj⟩
      simpa only [ofCoefficients, c, RingEquiv.apply_symm_apply] using hh
    · rw [ofCoefficients, coefficient_sum, hm.1 j (by omega)]
      apply Finset.sum_eq_zero
      intro i _
      rw [coeff_monomial, if_neg (by have := i.isLt; omega)]
  refine ⟨m+1, c, ⟨⟨m, Nat.lt_succ_self m⟩, ?_⟩, ?_⟩
  · exact (QPolynomial.ofPoly q).symm.map_ne_zero_iff.mpr hm.2
  · intro n
    rw [← act_ofCoefficients q hq c f n, he, hPf]
    rfl

theorem hasRecurrence_interlace (q : K) (hq : q ≠ 0) (M : ℕ) (hM : 0 < M)
    (r : Fin M) (f : ℕ → K)
    (hf : HasRecurrence (q^M) (pow_ne_zero _ hq) f) :
    HasRecurrence q hq (interlace M r f) := by
  obtain ⟨d, c, hc, hrec⟩ := coefficients_of_hasRecurrence (q^M) (pow_ne_zero _ hq) f hf
  exact hasRecurrence_interlace_of_coefficients q hq M hM r c hc f hrec

/-- All-index closure under finite residue interlacing, stated solely using
actual recurrence existence of the residue subsequences. -/
theorem hasRecurrence_of_residues (q : K) (hq : q ≠ 0) (M : ℕ) (hM : 0 < M)
    (f : ℕ → K)
    (hf : ∀ r : Fin M, HasRecurrence (q^M) (pow_ne_zero _ hq) (fun n => f (M*n+r.val))) :
    HasRecurrence q hq f := by
  classical
  have hx := fun r => coefficients_of_hasRecurrence (q^M) (pow_ne_zero _ hq)
    (fun n => f (M*n+r.val)) (hf r)
  choose d c hc hr using hx
  exact hasRecurrence_of_residue_coefficients q hq M hM f d c hc hr

end JonesRec.Holonomic.PolynomialOreAction
#print axioms JonesRec.Holonomic.PolynomialOreAction.hasRecurrence_of_residue_coefficients

#print axioms JonesRec.Holonomic.PolynomialOreAction.hasRecurrence_of_residues
