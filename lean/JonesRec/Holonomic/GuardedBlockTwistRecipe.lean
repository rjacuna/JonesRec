import JonesRec.Holonomic.BlockFactorRecipe
import JonesRec.Holonomic.AdmissibleRecipe
import JonesRec.Holonomic.TwistRecipe
import JonesRec.Holonomic.RecipeSubstitution

namespace JonesRec.Holonomic.GuardedBlockTwistRecipe
open FactorialRecipe PlatResidueRecipe RecoupleRecipe AdmissibleRecipe
noncomputable section
variable {K : Type*} [Field K] {r : ℕ}

def blockAtoms (a n z y y' e : AffineIndex r) (ρ : Index r) : List (AffineIndex r) :=
  atoms a n y ρ ++ atoms y n z ρ ++ atoms a n y' ρ ++
    atoms y' n z ρ ++ atoms a e z ρ ++ atoms n n e ρ

abbrev blockDomain (a n z y y' e : ℤ) : Prop :=
  domain a n y ∧ domain y n z ∧ domain a n y' ∧
    domain y' n z ∧ domain a e z ∧ domain n n e

theorem blockAtoms_iff (a n z y y' e : AffineIndex r) (ρ x : Index r) :
    (∀ t ∈ blockAtoms a n z y y' e ρ, 0 ≤ t.eval x) ↔
      blockDomain (a.eval (AffineIndex.residuePoint 2 ρ x))
        (n.eval (AffineIndex.residuePoint 2 ρ x)) (z.eval (AffineIndex.residuePoint 2 ρ x))
        (y.eval (AffineIndex.residuePoint 2 ρ x)) (y'.eval (AffineIndex.residuePoint 2 ρ x))
        (e.eval (AffineIndex.residuePoint 2 ρ x)) := by
  simp only [blockAtoms, blockDomain, List.mem_append, or_imp, forall_and, atoms_iff,
    and_assoc]

def factorialPart (a n z y y' e s t : AffineIndex r) (ρ : Index r) : Data r :=
  mul (inequalities (blockAtoms a n z y y' e ρ))
    (BlockFactorRecipe.recipe a n z y y' e s t ρ)

def blockValue (A : K) (a n z y y' e : ℕ) (s t : ℤ) : K :=
  PlatProperAtoms.recoupleProperSummand A a n y n z e s *
    Engine.Plat.wE A a n z e *
    PlatProperAtoms.recoupleProperSummand A a n y' n z e t *
    Engine.Plat.dY A a n z y'

theorem factorialPart_compiled (A : K)
    (hq : ∀ m : ℤ, 0 ≤ m → QSeries.qn (A^2) (m+1) ≠ 0)
    (a n z y y' e s t : AffineIndex r) (ρ x : Index r) :
    compiled (A^2) (factorialPart a n z y y' e s t ρ) x =
      if blockDomain (a.eval (AffineIndex.residuePoint 2 ρ x))
          (n.eval (AffineIndex.residuePoint 2 ρ x)) (z.eval (AffineIndex.residuePoint 2 ρ x))
          (y.eval (AffineIndex.residuePoint 2 ρ x)) (y'.eval (AffineIndex.residuePoint 2 ρ x))
          (e.eval (AffineIndex.residuePoint 2 ρ x))
      then blockValue A (BlockFactorRecipe.natAt a ρ x) (BlockFactorRecipe.natAt n ρ x)
        (BlockFactorRecipe.natAt z ρ x) (BlockFactorRecipe.natAt y ρ x)
        (BlockFactorRecipe.natAt y' ρ x) (BlockFactorRecipe.natAt e ρ x) (s.eval x) (t.eval x)
      else 0 := by
  rw [factorialPart, guarded_compiled (A^2) hq]
  simp only [blockAtoms_iff]
  split_ifs with h
  · rcases h with ⟨h1,h2,h3,h4,h5,h6⟩
    apply BlockFactorRecipe.recipe_compiled A (fun m => hq m (by omega))
    · exact h1.1
    · exact h1.2.1
    · exact h2.2.2.1
    · exact h1.2.2.1
    · exact h3.2.2.1
    · exact h5.2.1
    · exact domain_adm _ _ _ h1
    · exact domain_adm _ _ _ h2
    · exact domain_adm _ _ _ h3
    · exact domain_adm _ _ _ h4
    · exact domain_adm _ _ _ h5
    · exact domain_adm _ _ _ h6
  · rfl

def twistM (n e : AffineIndex r) (ρ : Index r) : AffineIndex r :=
  halfResidue (sub (add n n) e) ρ
def twistH (n e : AffineIndex r) (ρ : Index r) : AffineIndex r :=
  halfResidue (sub (add n e) n) ρ

def fullData (a n z y y' e s t : AffineIndex r) (ρ σ : Index r) : Data r :=
  mul (RecipeSubstitution.substitute (factorialPart a n z y y' e s t ρ)
    (fun i => residue (⟨0,fun j => if i=j then 1 else 0⟩ : AffineIndex r) σ))
    (TwistRecipe.sign (residue (twistM n e ρ) σ))

def fullPhase (n e : AffineIndex r) (ρ σ : Index r) (pos : Bool) : QuadraticIndex r :=
  TwistRecipe.phase (residue (twistM n e ρ) σ)
    (residue (twistH n e ρ) σ) (residue (twistH n e ρ) σ) pos

theorem fullPhase_even (n e : AffineIndex r) (ρ σ : Index r) (pos : Bool) :
    ∀ i j, 2 ∣ (fullPhase n e ρ σ pos).matrix i j :=
  TwistRecipe.phase_even _ _ _ pos
    (fun i => dvd_mul_right 2 ((twistM n e ρ).coeff i))
    (fun i => dvd_mul_right 2 ((twistH n e ρ).coeff i))

theorem residueCoordinates_eval (σ x : Index r) :
    (fun i => (residue (⟨0,fun j => if i=j then 1 else 0⟩ : AffineIndex r) σ).eval x) =
      AffineIndex.residuePoint 2 σ x := by
  funext i
  simp [residue, AffineIndex.eval, AffineIndex.linear, AffineIndex.residuePoint]

/-- Complete crossing factorials and the actual twist, with no local
admissibility hypotheses. Two residue refinements make every half-label and
the A-valued quadratic phase compatible with the A² factorial grammar. -/
theorem full_compiled (A : K) (hA : A ≠ 0)
    (hq : ∀ m : ℤ, 0 ≤ m → QSeries.qn (A^2) (m+1) ≠ 0)
    (a n z y y' e s t : AffineIndex r) (ρ σ x : Index r) (pos : Bool) :
    let w := AffineIndex.residuePoint 2 σ x
    PhasedFactorialRecipe.compiled A (fullData a n z y y' e s t ρ σ)
      (fullPhase n e ρ σ pos) x =
      if blockDomain (a.eval (AffineIndex.residuePoint 2 ρ w))
          (n.eval (AffineIndex.residuePoint 2 ρ w)) (z.eval (AffineIndex.residuePoint 2 ρ w))
          (y.eval (AffineIndex.residuePoint 2 ρ w)) (y'.eval (AffineIndex.residuePoint 2 ρ w))
          (e.eval (AffineIndex.residuePoint 2 ρ w))
      then blockValue A (BlockFactorRecipe.natAt a ρ w) (BlockFactorRecipe.natAt n ρ w)
        (BlockFactorRecipe.natAt z ρ w) (BlockFactorRecipe.natAt y ρ w)
        (BlockFactorRecipe.natAt y' ρ w) (BlockFactorRecipe.natAt e ρ w) (s.eval w) (t.eval w) *
        Engine.twist A (BlockFactorRecipe.natAt n ρ w) (BlockFactorRecipe.natAt n ρ w)
          (BlockFactorRecipe.natAt e ρ w) pos
      else 0 := by
  dsimp only
  let w := AffineIndex.residuePoint 2 σ x
  let m := residue (twistM n e ρ) σ
  let h := residue (twistH n e ρ) σ
  have hprod : PhasedFactorialRecipe.compiled A (fullData a n z y y' e s t ρ σ)
      (fullPhase n e ρ σ pos) x =
      compiled (A^2) (factorialPart a n z y y' e s t ρ) w *
        PhasedFactorialRecipe.compiled A (TwistRecipe.sign m)
          (TwistRecipe.phase m h h pos) x := by
    rw [PhasedFactorialRecipe.compiled_eq A hA _ _ (fullPhase_even n e ρ σ pos),
      fullData, mul_value]
    rw [← compiled_eq_value (A^2), RecipeSubstitution.compiled_substitute,
      residueCoordinates_eval]
    rw [PhasedFactorialRecipe.compiled_eq A hA _ _
      (TwistRecipe.phase_even m h h pos
        (fun i => dvd_mul_right 2 ((twistM n e ρ).coeff i))
        (fun i => dvd_mul_right 2 ((twistH n e ρ).coeff i)))]
    exact mul_assoc _ _ _
  rw [hprod, factorialPart_compiled A hq]
  split_ifs with hd
  · have h6 := hd.2.2.2.2.2
    have hmval : m.eval x =
        (n.eval (AffineIndex.residuePoint 2 ρ w) +
          n.eval (AffineIndex.residuePoint 2 ρ w) - e.eval (AffineIndex.residuePoint 2 ρ w))/2 := by
      simp only [m, residue_eval, twistM, halfResidue_eval, sub_eval, add_eval, w]
    have hhval : h.eval x = e.eval (AffineIndex.residuePoint 2 ρ w)/2 := by
      simp only [h, residue_eval, twistH, halfResidue_eval, sub_eval, add_eval, w]
      congr 1
      ring
    have hmnonneg : 0 ≤ m.eval x := by rw [hmval]; unfold domain at h6; omega
    have hhnonneg : 0 ≤ h.eval x := by rw [hhval]; unfold domain at h6; omega
    rw [TwistRecipe.compiled_actual A hA m h h pos x
      (fun i => dvd_mul_right 2 ((twistM n e ρ).coeff i))
      (fun i => dvd_mul_right 2 ((twistH n e ρ).coeff i)) hmnonneg hhnonneg hhnonneg]
    have hmn : (m.eval x).toNat + (h.eval x).toNat = BlockFactorRecipe.natAt n ρ w := by
      simp only [BlockFactorRecipe.natAt]
      rw [hmval,hhval]
      unfold domain at h6
      omega
    have hhe : (h.eval x).toNat + (h.eval x).toNat = BlockFactorRecipe.natAt e ρ w := by
      simp only [BlockFactorRecipe.natAt]
      rw [hhval]
      unfold domain at h6
      omega
    rw [hmn,hhe]
  · exact zero_mul _

end
end JonesRec.Holonomic.GuardedBlockTwistRecipe

#print axioms JonesRec.Holonomic.GuardedBlockTwistRecipe.factorialPart_compiled
#print axioms JonesRec.Holonomic.GuardedBlockTwistRecipe.full_compiled
