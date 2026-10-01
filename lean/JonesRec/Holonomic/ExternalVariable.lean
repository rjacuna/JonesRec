import JonesRec.Holonomic.ReciprocalProduct

/-! Separate the external color coordinate from internal summation variables.
Coefficients remain polynomials in Q, so Q=q^n is a total evaluation map. -/
namespace JonesRec.Holonomic.ExternalVariable
open MvPolynomial
variable {K : Type*} [Field K] {r : ℕ}

noncomputable def split : MvPolynomial (Fin (r+1)) K →+*
    MvPolynomial (Fin r) (Polynomial K) :=
  eval₂Hom (C.comp Polynomial.C)
    (Fin.cases (C Polynomial.X) (fun j => X j))

noncomputable def external : (Polynomial K) →+* MvPolynomial (Fin (r+1)) K :=
  Polynomial.eval₂RingHom C (X 0)

noncomputable def unsplit : MvPolynomial (Fin r) (Polynomial K) →+*
    MvPolynomial (Fin (r+1)) K := eval₂Hom external (fun j => X j.succ)

@[simp] theorem split_C (c : K) : split (r := r) (C c) = C (Polynomial.C c) := by
  simp [split]

@[simp] theorem split_X_zero : split (K := K) (r := r) (X 0) = C Polynomial.X := by
  simp [split]

@[simp] theorem split_X_succ (j : Fin r) : split (K := K) (X j.succ) = X j := by
  simp [split]

@[simp] theorem unsplit_split (p : MvPolynomial (Fin (r+1)) K) : unsplit (split p) = p := by
  have hh : (unsplit (K := K) (r := r)).comp split = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [split, unsplit, external]
    · intro j
      refine Fin.cases ?_ (fun j => ?_) j
      · simp [split, unsplit, external]
      · simp [split, unsplit, external]
  exact DFunLike.congr_fun hh p

theorem split_monomial (e : Fin (r+1) →₀ ℕ) (c : K) :
    split (monomial e c) = monomial e.tail (Polynomial.monomial (e 0) c) := by
  simp only [split, coe_eval₂Hom, eval₂_monomial, RingHom.comp_apply,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_succ,
    Fin.cases_zero, Fin.cases_succ]
  rw [monomial_eq, ← Polynomial.C_mul_X_pow_eq_monomial]
  simp only [map_mul, map_pow, mul_assoc]
  congr 1
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp [Finsupp.tail_apply]

/-- Coefficients are preserved exactly, with the first exponent moved into
the coefficient polynomial. -/
theorem coeff_split (p : MvPolynomial (Fin (r+1)) K) (e : Fin r →₀ ℕ) (k : ℕ) :
    (MvPolynomial.coeff e (split p)).coeff k = MvPolynomial.coeff (e.cons k) p := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, coeff_add, Polynomial.coeff_add, hp, hq]
  | monomial d c =>
    rw [split_monomial]
    simp only [coeff_monomial]
    by_cases h : d.tail = e
    · subst e
      by_cases hk : d 0 = k
      · subst k
        simp
      · have hd : d ≠ d.tail.cons k := by
          intro he
          have := DFunLike.congr_fun he 0
          exact hk (by simpa using this)
        simp [Polynomial.coeff_monomial, hk, hd]
    · have hd : d ≠ e.cons k := by
        intro he
        subst d
        simp at h
      simp [h, hd]

theorem support_split (p : MvPolynomial (Fin (r+1)) K) (e : Fin r →₀ ℕ)
    (he : e ∈ (split p).support) : ∃ k, e.cons k ∈ p.support := by
  have hn := MvPolynomial.mem_support_iff.mp he
  have hex : ∃ k, (MvPolynomial.coeff e (split p)).coeff k ≠ 0 := by
    by_contra hh
    apply hn
    ext k
    simp only [Polynomial.coeff_zero]
    by_contra hk
    exact hh ⟨k, hk⟩
  obtain ⟨k, hk⟩ := hex
  exact ⟨k, MvPolynomial.mem_support_iff.mpr (by rwa [coeff_split] at hk)⟩

theorem split_degree (p : MvPolynomial (Fin (r+1)) K) (j : Fin r) :
    (split p).degreeOf j ≤ p.degreeOf j.succ := by
  rw [degreeOf_eq_sup, Finset.sup_le_iff]
  intro e he
  obtain ⟨k, hk⟩ := support_split p e he
  simpa using MvPolynomial.le_degreeOf_of_mem_support j.succ hk

theorem split_coeff_degree (p : MvPolynomial (Fin (r+1)) K) (e : Fin r →₀ ℕ) :
    (MvPolynomial.coeff e (split p)).natDegree ≤ p.degreeOf 0 := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  rw [coeff_split]
  apply MvPolynomial.notMem_support_iff.mp
  exact MvPolynomial.notMem_support_of_degreeOf_lt 0 (by simpa using hk)

/-- Evaluation commutes with separating the external variable. -/
theorem eval_split (p : MvPolynomial (Fin (r+1)) K) (q : K) (x : Fin r → K) :
    eval₂Hom (Polynomial.evalRingHom q) x (split p) = eval (Fin.cons q x) p := by
  have hh : (eval₂Hom (Polynomial.evalRingHom q) x).comp split = eval (Fin.cons q x) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [split]
    · intro j
      refine Fin.cases ?_ (fun j => ?_) j <;> simp [split]
  exact DFunLike.congr_fun hh p

@[simp] theorem split_external (p : Polynomial K) : split (r := r) (external p) = C p := by
  have hh : (split (K := K) (r := r)).comp external = C := by
    apply Polynomial.ringHom_ext
    · intro c
      simp [split, external]
    · simp [split, external]
  exact DFunLike.congr_fun hh p

theorem external_injective : Function.Injective (external (K := K) (r := r)) := by
  intro p q h
  have hh := congrArg (split (r := r)) h
  simpa using hh

@[simp] theorem unsplit_C (p : Polynomial K) : unsplit (r := r) (C p) = external p := by
  simp [unsplit]

theorem eval_external (p : Polynomial K) (x : Fin (r+1) → K) :
    eval x (external p) = p.eval (x 0) := by
  have hh : (eval x).comp external = Polynomial.evalRingHom (x 0) := by
    apply Polynomial.ringHom_ext
    · intro c
      simp [external]
    · simp [external]
  exact DFunLike.congr_fun hh p

end JonesRec.Holonomic.ExternalVariable
