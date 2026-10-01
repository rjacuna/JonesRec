import JonesRec.Holonomic.CupRecipe
import JonesRec.Holonomic.AffineGuardRecipe

/-! Actual fusion admissibility as concrete mixed factorial atom lists.
Residue refinement makes parity constant on each class; triangle and label
constraints become affine nonnegativity atoms. -/
namespace JonesRec.Holonomic.AdmissibleRecipe
open FactorialRecipe PlatResidueRecipe RecoupleRecipe
noncomputable section
variable {K : Type*} [Field K] {r : ℕ}

def atoms (a b c : AffineIndex r) (ρ : Index r) : List (AffineIndex r) :=
  [residue a ρ,residue b ρ,residue c ρ,
   residue (sub (add a b) c) ρ,residue (sub (add b c) a) ρ,residue (sub (add a c) b) ρ,
   constant (if ((add (add a b) c).eval ρ)%2=0 then 0 else -1)]

abbrev domain (a b c : ℤ) : Prop :=
  0≤a ∧ 0≤b ∧ 0≤c ∧ (a+b+c)%2=0 ∧ a≤b+c ∧ b≤a+c ∧ c≤a+b

theorem atoms_iff (a b c : AffineIndex r) (ρ x : Index r) :
    (∀ t ∈ atoms a b c ρ, 0 ≤ t.eval x) ↔
      domain (a.eval (AffineIndex.residuePoint 2 ρ x))
        (b.eval (AffineIndex.residuePoint 2 ρ x)) (c.eval (AffineIndex.residuePoint 2 ρ x)) := by
  have he := AffineIndex.eval_residuePoint (add (add a b) c) 2 ρ x
  simp only [add_eval] at he
  unfold atoms domain
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, residue_eval, sub_eval, add_eval, constant_eval]
  split_ifs <;> omega

theorem domain_adm (a b c : ℤ) (h : domain a b c) :
    Engine.adm a.toNat b.toNat c.toNat = true := by
  rw [Engine.adm_iff]
  unfold domain at h
  omega

def cup (n a b k : AffineIndex r) (ρ : Index r) : Data r :=
  mul (inequalities (atoms a n b ρ ++ atoms b n a ρ)) (CupRecipe.recipe n a b k ρ)

/-- The constructed recipe includes the actual cup support guards. Its
identity holds globally, without asking the caller to prove admissibility. -/
theorem cup_compiled (A : K)
    (hq : ∀ m : ℤ, 0 ≤ m → QSeries.qn (A^2) (m+1) ≠ 0)
    (n a b k : AffineIndex r) (ρ x : Index r) :
    compiled (A^2) (cup n a b k ρ) x =
      if domain (a.eval (AffineIndex.residuePoint 2 ρ x))
          (n.eval (AffineIndex.residuePoint 2 ρ x)) (b.eval (AffineIndex.residuePoint 2 ρ x)) ∧
        domain (b.eval (AffineIndex.residuePoint 2 ρ x))
          (n.eval (AffineIndex.residuePoint 2 ρ x)) (a.eval (AffineIndex.residuePoint 2 ρ x))
      then PlatProperFlat.cupSlotSummand A (n.eval (AffineIndex.residuePoint 2 ρ x)).toNat
        ((a.eval (AffineIndex.residuePoint 2 ρ x)).toNat,
         (b.eval (AffineIndex.residuePoint 2 ρ x)).toNat) (k.eval x)
      else 0 := by
  rw [cup, guarded_compiled (A^2) hq]
  have he : (∀ t ∈ atoms a n b ρ ++ atoms b n a ρ, 0 ≤ t.eval x) ↔
      domain (a.eval (AffineIndex.residuePoint 2 ρ x))
          (n.eval (AffineIndex.residuePoint 2 ρ x)) (b.eval (AffineIndex.residuePoint 2 ρ x)) ∧
        domain (b.eval (AffineIndex.residuePoint 2 ρ x))
          (n.eval (AffineIndex.residuePoint 2 ρ x)) (a.eval (AffineIndex.residuePoint 2 ρ x)) := by
    simp only [List.mem_append, or_imp, forall_and, atoms_iff]
  simp only [he]
  split_ifs with hd
  · apply CupRecipe.recipe_compiled A
    · intro m
      exact hq m (by omega)
    · exact hd.1.2.1
    · exact hd.1.1
    · exact hd.1.2.2.1
    · exact domain_adm _ _ _ hd.1
    · exact domain_adm _ _ _ hd.2
  · rfl

#print axioms atoms_iff
#print axioms cup_compiled
end
end JonesRec.Holonomic.AdmissibleRecipe
