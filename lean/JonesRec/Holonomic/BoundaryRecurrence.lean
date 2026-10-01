import JonesRec.Holonomic.ExternalBoundary
import JonesRec.Holonomic.PolynomialOreClosure

namespace JonesRec.Holonomic.PolynomialOreAction
variable {K : Type*} [Field K] {r : ℕ}

theorem hasRecurrence_of_finiteSupport (q : K) (hq : q ≠ 0)
    (F : ℕ → K) (hF : Function.HasFiniteSupport F) : HasRecurrence q hq F := by
  obtain ⟨p,hp,h⟩ := exists_exceptional_annihilator q F hF
  apply hasRecurrence_of_coefficients q hq (fun _ : Fin 1 => p)
    ⟨0,hp⟩ F
  intro n
  simpa using h n

/-- The external-only boundary case in mixed-source induction has an
all-index polynomial Ore recurrence, derived from its actual support. -/
theorem external_atom_hasRecurrence (q v : K) (hq : q ≠ 0)
    (a : AffineIndex (r+1)) (hi : ∀ j : Fin r, a.coeff j.succ = 0)
    (he : a.coeff 0 ≠ 0) (lower offset : ℤ) (hl : lower ≤ offset)
    (w : ℕ → Index r → K) : HasRecurrence q hq
      (fun n => ∑ᶠ k : Index r, w n k *
        numeratorDefect v (a.eval (Fin.cons (n:ℤ) k)) lower offset) := by
  obtain ⟨p,hp,h⟩ := external_atom_boundary_annihilator q v a hi he lower offset hl w
  apply hasRecurrence_of_coefficients q hq (fun _ : Fin 1 => p) ⟨0,hp⟩
  intro n
  simpa using h n

end JonesRec.Holonomic.PolynomialOreAction

#print axioms JonesRec.Holonomic.PolynomialOreAction.external_atom_hasRecurrence
