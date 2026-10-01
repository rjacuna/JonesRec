import JonesRec.Holonomic.FactorialRecipe
import JonesRec.Holonomic.AffineResidue

/-! Concrete mixed-source recipes for admissible engine factors after
residue refinement. All half-label divisions become affine forms. -/
namespace JonesRec.Holonomic.PlatResidueRecipe
open FactorialRecipe PlatMixedFactors
noncomputable section
variable {K : Type*} [Field K] {r : ℕ}

def sub (a b : AffineIndex r) : AffineIndex r :=
  ⟨a.constant-b.constant, fun i => a.coeff i-b.coeff i⟩
@[simp] theorem sub_eval (a b : AffineIndex r) (x : Index r) :
    (sub a b).eval x = a.eval x-b.eval x := by
  simp [sub, AffineIndex.eval, AffineIndex.linear, sub_mul, Finset.sum_sub_distrib]
  ring

def halfResidue (a : AffineIndex r) (ρ : Index r) : AffineIndex r :=
  ⟨a.eval ρ / 2,a.coeff⟩

theorem halfResidue_eval (a : AffineIndex r) (ρ x : Index r) :
    (halfResidue a ρ).eval x = a.eval (AffineIndex.residuePoint 2 ρ x) / 2 := by
  rw [AffineIndex.eval_residuePoint]
  change a.eval ρ / 2 + a.linear x = (a.eval ρ + 2*a.linear x)/2
  omega

def thetaRecipe (a b c : AffineIndex r) (ρ : Index r) : Data r :=
  FactorialRecipe.theta (halfResidue (sub (add a b) c) ρ)
    (halfResidue (sub (add b c) a) ρ) (halfResidue (sub (add a c) b) ρ)

def thetaInvRecipe (a b c : AffineIndex r) (ρ : Index r) : Data r :=
  FactorialRecipe.thetaInv (halfResidue (sub (add a b) c) ρ)
    (halfResidue (sub (add b c) a) ρ) (halfResidue (sub (add a c) b) ρ)

theorem halfM_residue (a b c : AffineIndex r) (ρ x : Index r)
    (ha : 0 ≤ a.eval (AffineIndex.residuePoint 2 ρ x))
    (hb : 0 ≤ b.eval (AffineIndex.residuePoint 2 ρ x))
    (hc : 0 ≤ c.eval (AffineIndex.residuePoint 2 ρ x)) :
    halfM (a.eval (AffineIndex.residuePoint 2 ρ x)).toNat
      (b.eval (AffineIndex.residuePoint 2 ρ x)).toNat
      (c.eval (AffineIndex.residuePoint 2 ρ x)).toNat =
      (halfResidue (sub (add a b) c) ρ).eval x := by
  rw [halfResidue_eval]
  simp only [halfM, Int.toNat_of_nonneg ha, Int.toNat_of_nonneg hb,
    Int.toNat_of_nonneg hc, sub_eval, add_eval]

/-- This constructs a mixed-source presentation of the actual theta,
with admissibility discharged by the source's explicit lattice guard. -/
theorem theta_compiled_actual (A : K) (a b c : AffineIndex r) (ρ x : Index r)
    (ha : 0 ≤ a.eval (AffineIndex.residuePoint 2 ρ x))
    (hb : 0 ≤ b.eval (AffineIndex.residuePoint 2 ρ x))
    (hc : 0 ≤ c.eval (AffineIndex.residuePoint 2 ρ x))
    (hadm : Engine.adm (a.eval (AffineIndex.residuePoint 2 ρ x)).toNat
      (b.eval (AffineIndex.residuePoint 2 ρ x)).toNat
      (c.eval (AffineIndex.residuePoint 2 ρ x)).toNat = true) :
    compiled (A^2) (thetaRecipe a b c ρ) x =
      Engine.theta A (a.eval (AffineIndex.residuePoint 2 ρ x)).toNat
        (b.eval (AffineIndex.residuePoint 2 ρ x)).toNat
        (c.eval (AffineIndex.residuePoint 2 ρ x)).toNat := by
  rw [theta_eq_mixed A _ _ _ hadm]
  simp only [thetaRecipe, FactorialRecipe.theta_compiled, thetaMixed,
    halfM_residue a b c ρ x ha hb hc, halfM_residue b c a ρ x hb hc ha,
    halfM_residue a c b ρ x ha hc hb]

theorem thetaInv_compiled_actual (A : K) (a b c : AffineIndex r) (ρ x : Index r)
    (ha : 0 ≤ a.eval (AffineIndex.residuePoint 2 ρ x))
    (hb : 0 ≤ b.eval (AffineIndex.residuePoint 2 ρ x))
    (hc : 0 ≤ c.eval (AffineIndex.residuePoint 2 ρ x))
    (hadm : Engine.adm (a.eval (AffineIndex.residuePoint 2 ρ x)).toNat
      (b.eval (AffineIndex.residuePoint 2 ρ x)).toNat
      (c.eval (AffineIndex.residuePoint 2 ρ x)).toNat = true) :
    compiled (A^2) (thetaInvRecipe a b c ρ) x =
      (Engine.theta A (a.eval (AffineIndex.residuePoint 2 ρ x)).toNat
        (b.eval (AffineIndex.residuePoint 2 ρ x)).toNat
        (c.eval (AffineIndex.residuePoint 2 ρ x)).toNat)⁻¹ := by
  rw [theta_inv_eq_mixed A _ _ _ hadm]
  simp only [thetaInvRecipe, FactorialRecipe.thetaInv_compiled, thetaInvMixed,
    halfM_residue a b c ρ x ha hb hc, halfM_residue b c a ρ x hb hc ha,
    halfM_residue a c b ρ x ha hc hb]

#print axioms theta_compiled_actual
#print axioms thetaInv_compiled_actual
#print axioms halfResidue_eval
end
end JonesRec.Holonomic.PlatResidueRecipe
