import JonesRec.Character.IntegralSmith

/-!
# From an integral Smith certificate to its presented abelian group

The matrix cokernel is identified with the product of the cyclic invariant
factors. Identifying this cokernel with a branched cover remains topological.
-/

namespace JonesRec.Character.IntegralSmith

open Matrix

abbrev Cokernel {n : ℕ} (A : Mat n) := (Fin n → ℤ) ⧸ LinearMap.range A.mulVecLin

def matrixEquiv {n : ℕ} (U Ui : Mat n) (hU : U * Ui = 1) :
    (Fin n → ℤ) ≃ₗ[ℤ] (Fin n → ℤ) where
  __ := U.mulVecLin
  invFun := Ui.mulVec
  left_inv x := by
    change Ui *ᵥ (U *ᵥ x) = x
    rw [Matrix.mulVec_mulVec, mul_eq_one_comm.mp hU, Matrix.one_mulVec]
  right_inv x := by
    change U *ᵥ (Ui *ᵥ x) = x
    rw [Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]

theorem range_transform {n : ℕ} (A U V Ui Vi : Mat n) (d : Fin n → ℤ)
    (hU : U * Ui = 1) (hV : V * Vi = 1) (hD : U * A * V = Matrix.diagonal d) :
    (LinearMap.range A.mulVecLin).map (matrixEquiv U Ui hU).toLinearMap =
      LinearMap.range (Matrix.diagonal d).mulVecLin := by
  have hv : LinearMap.range V.mulVecLin = ⊤ :=
    LinearMap.range_eq_top.mpr (matrixEquiv V Vi hV).surjective
  rw [← hD, Matrix.mulVecLin_mul, LinearMap.range_comp_of_range_eq_top _ hv,
    Matrix.mulVecLin_mul, LinearMap.range_comp]
  rfl

theorem diagonal_range {n : ℕ} (d : Fin n → ℤ) :
    LinearMap.range (Matrix.diagonal d).mulVecLin =
      Submodule.pi Set.univ (fun i => (Ideal.span {d i} : Ideal ℤ)) := by
  ext v
  constructor
  · rintro ⟨x, rfl⟩
    simp only [Submodule.mem_pi, Set.mem_univ, forall_true_left,
      Ideal.mem_span_singleton, Matrix.mulVecLin_apply, Matrix.mulVec_diagonal]
    intro i
    exact dvd_mul_right _ _
  · intro hv
    simp only [Submodule.mem_pi, Set.mem_univ, forall_true_left, Ideal.mem_span_singleton] at hv
    choose x hx using hv
    refine ⟨x, ?_⟩
    ext i
    simpa only [Matrix.mulVecLin_apply, Matrix.mulVec_diagonal] using (hx i).symm

/-- Explicit Smith data construct an isomorphism, not just a determinant identity. -/
noncomputable def cokernelEquiv {n : ℕ} (A U V Ui Vi : Mat n) (d : Fin n → ℤ)
    (hU : U * Ui = 1) (hV : V * Vi = 1) (hD : U * A * V = Matrix.diagonal d) :
    Cokernel A ≃+ (∀ i, ZMod (d i).natAbs) :=
  ((Submodule.Quotient.equiv _ _ (matrixEquiv U Ui hU)
      (range_transform A U V Ui Vi d hU hV hD)).trans
    ((Submodule.quotEquivOfEq _ _ (diagonal_range d)).trans
      (Submodule.quotientPi (fun i => (Ideal.span {d i} : Ideal ℤ))))).toAddEquiv.trans
    (AddEquiv.piCongrRight fun i => (Int.quotientSpanEquivZMod (d i)).toAddEquiv)

theorem cokernel_card {n : ℕ} (A U V Ui Vi : Mat n) (d : Fin n → ℤ)
    (hU : U * Ui = 1) (hV : V * Vi = 1) (hD : U * A * V = Matrix.diagonal d) :
    Nat.card (Cokernel A) = ∏ i, (d i).natAbs := by
  rw [Nat.card_congr (cokernelEquiv A U V Ui Vi d hU hV hD).toEquiv, Nat.card_pi]
  simp only [Nat.card_zmod]

theorem cyclic_of_single_factor {n : ℕ} (d : Fin n → ℤ) (j : Fin n)
    (h : ∀ i, i ≠ j → (d i).natAbs = 1) :
    IsAddCyclic (∀ i, ZMod (d i).natAbs) := by
  apply isAddCyclic_of_injective (Pi.evalAddMonoidHom (fun i => ZMod (d i).natAbs) j)
  intro x y hxy
  ext i
  by_cases hi : i = j
  · subst i
    exact hxy
  · have hs : Subsingleton (ZMod (d i).natAbs) := by
      rw [h i hi]
      infer_instance
    exact @Subsingleton.elim _ hs _ _

end JonesRec.Character.IntegralSmith

#print axioms JonesRec.Character.IntegralSmith.cokernelEquiv

#print axioms JonesRec.Character.IntegralSmith.cokernel_card
