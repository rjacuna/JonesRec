import JonesRec.Character.QuotientMultiplicity

/-! Relating multiplication in a polynomial quotient to a resultant. -/

namespace JonesRec.Character

set_option maxHeartbeats 1000000

open Polynomial

noncomputable section
variable {K : Type*} [Field K]

def quotientMatrix (f : K[X]) (hf : f.Monic) (ψ : K[X]) :
    Matrix (Fin f.natDegree) (Fin f.natDegree) K :=
  LinearMap.toMatrix (AdjoinRoot.powerBasis' hf).basis (AdjoinRoot.powerBasis' hf).basis
    (Algebra.lmul K (AdjoinRoot f) (AdjoinRoot.mk f ψ))

theorem quotientMatrix_entry (f : K[X]) (hf : f.Monic) (ψ : K[X])
    (i j : Fin f.natDegree) :
    quotientMatrix f hf ψ i j = ((ψ * X^(j : ℕ)) %ₘ f).coeff i := by
  rw [quotientMatrix, LinearMap.toMatrix_apply]
  rw [(AdjoinRoot.powerBasis' hf).basis_eq_pow]
  change (AdjoinRoot.powerBasisAux' hf).repr
    (AdjoinRoot.mk f ψ * (AdjoinRoot.root f)^(j : ℕ)) i = _
  rw [← AdjoinRoot.mk_X, ← map_pow, ← map_mul]
  rfl

theorem quotientMatrix_charpoly (f : K[X]) (hf : f.Monic) (ψ : K[X]) :
    (quotientMatrix f hf ψ).charpoly = quotientCharpoly f hf ψ := by
  letI := hf.finite_adjoinRoot
  exact LinearMap.charpoly_toMatrix _ _

theorem quotientCharpoly_map {L : Type*} [Field L] (φ : K →+* L)
    (f : K[X]) (hf : f.Monic) (ψ : K[X]) :
    quotientCharpoly (f.map φ) (hf.map φ) (ψ.map φ) =
      (quotientCharpoly f hf ψ).map φ := by
  classical
  have hd : (f.map φ).natDegree = f.natDegree := natDegree_map φ
  let e := finCongr hd
  have hm : Matrix.reindex e e (quotientMatrix (f.map φ) (hf.map φ) (ψ.map φ)) =
      (quotientMatrix f hf ψ).map φ := by
    ext i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, quotientMatrix_entry, Matrix.map_apply]
    change ((ψ.map φ * X^(j : ℕ)) %ₘ f.map φ).coeff (i : ℕ) =
      φ (((ψ * X^(j : ℕ)) %ₘ f).coeff (i : ℕ))
    have h := map_modByMonic (p := ψ * X^(j : ℕ)) φ hf
    rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X] at h
    simpa only [coeff_map] using congrArg (fun p : L[X] => p.coeff (i : ℕ)) h.symm
  rw [← quotientMatrix_charpoly, ← quotientMatrix_charpoly,
    ← Matrix.charpoly_map, ← hm, Matrix.charpoly_reindex]

theorem quotientCharpoly_linear (r : K) (ψ : K[X]) :
    quotientCharpoly (X-C r) (monic_X_sub_C r) ψ = X-C (ψ.eval r) := by
  classical
  have hm : quotientMatrix (X-C r) (monic_X_sub_C r) ψ =
      Matrix.diagonal (fun _ => ψ.eval r) := by
    ext i j
    have hi : (i : ℕ) = 0 := by have := i.isLt; simp at this; omega
    have hj : (j : ℕ) = 0 := by have := j.isLt; simp at this; omega
    have hij : i = j := Fin.ext (hi.trans hj.symm)
    rw [quotientMatrix_entry]
    simp [hj, hij, modByMonic_X_sub_C_eq_C_eval]
  rw [← quotientMatrix_charpoly, hm, Matrix.charpoly_diagonal]
  simp

theorem quotientCharpoly_roots_prod (s : Multiset K) (ψ : K[X]) :
    quotientCharpoly ((s.map (fun r => X-C r)).prod)
      (monic_multisetProd_X_sub_C s) ψ =
      (s.map (fun r => X-C (ψ.eval r))).prod := by
  induction s using Multiset.induction_on with
  | empty => simp [quotientCharpoly_one]
  | @cons r s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    rw [quotientCharpoly_mul _ _ (monic_X_sub_C r) (monic_multisetProd_X_sub_C s),
      quotientCharpoly_linear, ih]

theorem quotientCharpoly_of_splits (f : K[X]) (hf : f.Monic) (hs : f.Splits) (ψ : K[X]) :
    quotientCharpoly f hf ψ = (f.roots.map (fun r => X-C (ψ.eval r))).prod := by
  simpa only [← hs.eq_prod_roots_of_monic hf] using quotientCharpoly_roots_prod f.roots ψ

/-- The second variable is the characteristic-polynomial variable; the
outer polynomial variable is eliminated by the resultant. -/
def imageResultant (f ψ : K[X]) : K[X] :=
  (f.map C).resultant (C X - ψ.map C) f.natDegree ψ.natDegree

theorem imageResultant_eval (f ψ : K[X]) (t : K) :
    (imageResultant f ψ).eval t = f.resultant (C t-ψ) f.natDegree ψ.natDegree := by
  change (evalRingHom t) ((f.map C).resultant (C X-ψ.map C) f.natDegree ψ.natDegree) = _
  have he (p : K[X]) : (p.map C).map (evalRingHom t) = p := by
    ext i
    simp only [coeff_map, coe_evalRingHom, eval_C]
  rw [← resultant_map_map]
  rw [Polynomial.map_sub, Polynomial.map_C, he, he]
  rw [coe_evalRingHom, Polynomial.eval_X]

theorem imageResultant_map {L : Type*} [Field L] (φ : K →+* L) (f ψ : K[X]) :
    imageResultant (f.map φ) (ψ.map φ) = (imageResultant f ψ).map φ := by
  unfold imageResultant
  rw [natDegree_map φ, natDegree_map φ]
  change _ = (mapRingHom φ) ((f.map C).resultant (C X-ψ.map C) f.natDegree ψ.natDegree)
  rw [← resultant_map_map]
  have hc : (C : L →+* L[X]).comp φ = (mapRingHom φ).comp (C : K →+* K[X]) := by
    ext x
    simp
  congr 1 <;> simp only [Polynomial.map_map, Polynomial.map_sub, Polynomial.map_C,
    coe_mapRingHom, Polynomial.map_X, hc]

theorem quotientCharpoly_eq_resultant_of_splits [Infinite K]
    (f : K[X]) (hf : f.Monic) (hs : f.Splits) (ψ : K[X]) :
    quotientCharpoly f hf ψ = imageResultant f ψ := by
  apply Polynomial.funext
  intro t
  rw [quotientCharpoly_of_splits f hf hs, imageResultant_eval,
    resultant_eq_prod_eval _ _ _ (by
      exact (natDegree_sub_le _ _).trans (by simp)) hs, hf.leadingCoeff, one_pow, one_mul]
  simp [eval_multiset_prod, Multiset.map_map]

theorem quotientCharpoly_eq_resultant (f : K[X]) (hf : f.Monic) (ψ : K[X]) :
    quotientCharpoly f hf ψ = imageResultant f ψ := by
  let φ := algebraMap K (AlgebraicClosure K)
  apply (Polynomial.map_injective φ φ.injective)
  rw [← quotientCharpoly_map φ, ← imageResultant_map φ]
  exact quotientCharpoly_eq_resultant_of_splits _ (hf.map φ) (IsAlgClosed.splits _) _

theorem quotientCharpoly_resultant_factors {ι : Type*} (s : Finset ι)
    (f : ι → K[X]) (hf : ∀ i, (f i).Monic) (e : ι → ℕ) (ψ : K[X]) :
    quotientCharpoly (∏ i ∈ s, (f i)^(e i))
      (monic_prod_of_monic s _ (fun i _ => (hf i).pow (e i))) ψ =
      ∏ i ∈ s, (imageResultant (f i) ψ)^(e i) := by
  rw [quotientCharpoly_prod s _ (fun i => (hf i).pow (e i))]
  apply Finset.prod_congr rfl
  intro i _
  rw [quotientCharpoly_pow _ (hf i), quotientCharpoly_eq_resultant]

open scoped IntermediateField in
theorem resultant_factors_eq_minpoly_powers {ι : Type*} (s : Finset ι)
    (f : ι → K[X]) (hf : ∀ i, (f i).Monic)
    [∀ i, Fact (Irreducible (f i))] (e : ι → ℕ) (ψ : K[X]) :
    (∏ i ∈ s, (imageResultant (f i) ψ)^(e i)) =
      ∏ i ∈ s, (minpoly K (AdjoinRoot.mk (f i) ψ)) ^
        (e i * Module.finrank K⟮AdjoinRoot.mk (f i) ψ⟯ (AdjoinRoot (f i))) := by
  rw [← quotientCharpoly_resultant_factors s f hf e ψ]
  exact quotientCharpoly_factorization s f hf e ψ

end
end JonesRec.Character

#print axioms JonesRec.Character.quotientCharpoly_map
#print axioms JonesRec.Character.quotientCharpoly_eq_resultant
#print axioms JonesRec.Character.quotientCharpoly_resultant_factors
#print axioms JonesRec.Character.resultant_factors_eq_minpoly_powers
