import Mathlib

/-!
# Checkable integral Smith forms

Explicit inverse matrices certify that both changes of basis are unimodular.
The result concerns an integer presentation matrix. The identification of
`coker(V + Vᵀ)` with branched-cover homology is a separate topological theorem.
-/

namespace JonesRec.Character.IntegralSmith

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℤ

def HasSmithForm {n : ℕ} (A : Mat n) (d : Fin n → ℤ) : Prop :=
  ∃ U V : Mat n, IsUnit U.det ∧ IsUnit V.det ∧
    U * A * V = Matrix.diagonal d ∧
    (∀ i, 0 < d i) ∧ (∀ i j, i ≤ j → d i ∣ d j)

theorem of_inverse_witnesses {n : ℕ} (A U V Ui Vi : Mat n) (d : Fin n → ℤ)
    (hU : U * Ui = 1) (hV : V * Vi = 1)
    (hD : U * A * V = Matrix.diagonal d)
    (hpos : ∀ i, 0 < d i) (hdiv : ∀ i j, i ≤ j → d i ∣ d j) :
    HasSmithForm A d :=
  ⟨U, V, Matrix.isUnit_det_of_right_inverse hU,
    Matrix.isUnit_det_of_right_inverse hV, hD, hpos, hdiv⟩

end JonesRec.Character.IntegralSmith
