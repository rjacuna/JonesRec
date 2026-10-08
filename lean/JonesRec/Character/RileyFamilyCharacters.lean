import JonesRec.Character.RileyFamilyRepresentation

/-!
# Irreducibility and conjugacy in the normalized Riley family

These theorems classify the normalized matrix pairs, over any field. A
normal-form theorem for arbitrary representations is a separate step.
-/
namespace JonesRec.Character.Riley

/-- The usual invariant-line obstruction, expressed without choosing a line. -/
def HasCommonEigenvector {K : Type*} [Field K] (A B : Mat K) : Prop :=
  ∃ (v : Fin 2 → K), v ≠ 0 ∧ ∃ a b : K, A.mulVec v = a • v ∧ B.mulVec v = b • v

/-- Conjugacy of ordered pairs, with the conjugating matrix invertible. -/
def PairConjugate {K : Type*} [Field K] (A B A' B' : Mat K) : Prop :=
  ∃ P : (Mat K)ˣ, (P : Mat K) * A * (↑P⁻¹ : Mat K) = A' ∧
    (P : Mat K) * B * (↑P⁻¹ : Mat K) = B'

theorem diagonal_commutator_det {K : Type*} [Field K] (s t u : K) :
    (upperDiagonal s t * lowerDiagonal s t u -
      lowerDiagonal s t u * upperDiagonal s t).det = u * ((s-t)^2-u) := by
  simp [upperDiagonal, lowerDiagonal, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  ring

theorem diagonal_common_eigenvector_iff {K : Type*} [Field K] (s t u : K) :
    HasCommonEigenvector (upperDiagonal s t) (lowerDiagonal s t u) ↔
      u = 0 ∨ u = (s-t)^2 := by
  constructor
  · rintro ⟨v,hv,a,b,ha,hb⟩
    have hc : (upperDiagonal s t * lowerDiagonal s t u -
        lowerDiagonal s t u * upperDiagonal s t).mulVec v = 0 := by
      rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        hb, ha, Matrix.mulVec_smul, Matrix.mulVec_smul, ha, hb]
      simp [smul_smul, mul_comm]
    have hd := Matrix.exists_mulVec_eq_zero_iff.mp ⟨v,hv,hc⟩
    rw [diagonal_commutator_det, mul_eq_zero] at hd
    exact hd.imp id (fun h => (sub_eq_zero.mp h).symm)
  · rintro (rfl | rfl)
    · refine ⟨![1,0], ?_, s, s, ?_, ?_⟩
      · intro h; have := congrFun h 0; simpa using this
      all_goals ext i; fin_cases i <;>
        simp [upperDiagonal, lowerDiagonal, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · refine ⟨![1,t-s], ?_, t, s, ?_, ?_⟩
      · intro h; have := congrFun h 0; simpa using this
      all_goals ext i; fin_cases i <;>
        simp [upperDiagonal, lowerDiagonal, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

theorem diagonal_no_common_eigenvector_iff {K : Type*} [Field K] (s t u : K) :
    ¬ HasCommonEigenvector (upperDiagonal s t) (lowerDiagonal s t u) ↔
      u ≠ 0 ∧ u ≠ (s-t)^2 := by
  rw [diagonal_common_eigenvector_iff, not_or]

def eigenvalueSwap {K : Type*} [Field K] (s t u : K) : Mat K :=
  !![u,s-t;u*(s-t),u]

theorem eigenvalueSwap_det {K : Type*} [Field K] (s t u : K) :
    (eigenvalueSwap s t u).det = u * (u-(s-t)^2) := by
  simp [eigenvalueSwap, Matrix.det_fin_two]; ring

theorem eigenvalueSwap_upper {K : Type*} [Field K] (s t u : K) :
    eigenvalueSwap s t u * upperDiagonal s t = upperDiagonal t s * eigenvalueSwap s t u := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [eigenvalueSwap, upperDiagonal, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem eigenvalueSwap_lower {K : Type*} [Field K] (s t u : K) :
    eigenvalueSwap s t u * lowerDiagonal s t u = lowerDiagonal t s u * eigenvalueSwap s t u := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [eigenvalueSwap, lowerDiagonal, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem diagonal_swap_conjugate {K : Type*} [Field K] (s t u : K)
    (hu : u ≠ 0) (hd : u ≠ (s-t)^2) :
    PairConjugate (upperDiagonal s t) (lowerDiagonal s t u)
      (upperDiagonal t s) (lowerDiagonal t s u) := by
  have hp : IsUnit (eigenvalueSwap s t u) := by
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    rw [eigenvalueSwap_det]
    exact isUnit_iff_ne_zero.mpr (mul_ne_zero hu (sub_ne_zero.mpr hd))
  obtain ⟨P,hP⟩ := hp
  refine ⟨P, ?_, ?_⟩
  · calc
      _ = (upperDiagonal t s * (P : Mat K)) * (↑P⁻¹ : Mat K) := by
        rw [hP, eigenvalueSwap_upper]
      _ = _ := by simp [mul_assoc]
  · calc
      _ = (lowerDiagonal t s u * (P : Mat K)) * (↑P⁻¹ : Mat K) := by
        rw [hP, eigenvalueSwap_lower]
      _ = _ := by simp [mul_assoc]

theorem diagonal_trace {K : Type*} [Field K] (s t : K) :
    Matrix.trace (upperDiagonal s t) = s+t := by
  simp [upperDiagonal, Matrix.trace, Fin.sum_univ_two]

theorem diagonal_product_trace {K : Type*} [Field K] (s t u : K) :
    Matrix.trace (upperDiagonal s t * lowerDiagonal s t u) = s^2+t^2-u := by
  simp [upperDiagonal, lowerDiagonal, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]
  ring

theorem parameter_from_traces {K : Type*} [Field K] (s t u : K) (hst : s*t=1) :
    u = (Matrix.trace (upperDiagonal s t))^2 -
      Matrix.trace (upperDiagonal s t * lowerDiagonal s t u) - 2 := by
  rw [diagonal_trace, diagonal_product_trace]
  linear_combination -2 * hst

theorem traces_of_pairConjugate {K : Type*} [Field K] {A B A' B' : Mat K}
    (h : PairConjugate A B A' B') :
    Matrix.trace A = Matrix.trace A' ∧ Matrix.trace (A*B) = Matrix.trace (A'*B') := by
  obtain ⟨P,ha,hb⟩ := h
  constructor
  · rw [← ha, Matrix.trace_units_conj]
  · have hab : (P : Mat K) * (A*B) * (↑P⁻¹ : Mat K) = A'*B' := by
      rw [← ha, ← hb]
      simp [mul_assoc]
    rw [← hab, Matrix.trace_units_conj]

/-- On the irreducible normalized family the two trace coordinates classify
ordered matrix pairs up to invertible conjugation. -/
theorem diagonal_conjugacy_iff_traces {K : Type*} [Field K] (s t u s' t' u' : K)
    (hst : s*t=1) (hst' : s'*t'=1) (hu : u ≠ 0) (hd : u ≠ (s-t)^2) :
    PairConjugate (upperDiagonal s t) (lowerDiagonal s t u)
      (upperDiagonal s' t') (lowerDiagonal s' t' u') ↔
      s+t=s'+t' ∧ s^2+t^2-u=s'^2+t'^2-u' := by
  constructor
  · intro h
    simpa only [diagonal_trace, diagonal_product_trace] using traces_of_pairConjugate h
  · rintro ⟨htr,hprod⟩
    have he : u = u' := by
      have hsquares : s^2+t^2=s'^2+t'^2 := by
        linear_combination (s+t+s'+t') * htr - 2*hst + 2*hst'
      linear_combination hsquares-hprod
    subst u'
    have hroot : (s'-s)*(s'-t)=0 := by
      linear_combination -s'*htr+hst-hst'
    rcases mul_eq_zero.mp hroot with h | h
    · have hs : s'=s := sub_eq_zero.mp h
      subst s'
      have ht : t=t' := add_left_cancel htr
      subst t'
      exact ⟨1, by simp, by simp⟩
    · have hs : s'=t := sub_eq_zero.mp h
      subst s'
      have ht : s=t' := by linear_combination htr
      subst t'
      exact diagonal_swap_conjugate s t u hu hd

end JonesRec.Character.Riley

#print axioms JonesRec.Character.Riley.diagonal_common_eigenvector_iff
#print axioms JonesRec.Character.Riley.diagonal_conjugacy_iff_traces
