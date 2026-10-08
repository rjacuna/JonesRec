import JonesRec.Character.CompanionCertificate

/-!
A concrete ring on which specialization is defined, and a sufficient
companion-form condition that preserves the minimal polynomial. This is an
algebraic criterion; no Jones module is identified with this model here.
-/

namespace JonesRec.Character
open Polynomial

variable {K : Type*} [Field K]

/-- Exactly the polynomial denominators nonzero at the specialization point. -/
def regularDenominators (a : K) : Submonoid K[X] where
  carrier := {p | p.eval a ≠ 0}
  one_mem' := by simp
  mul_mem' := by intro p q hp hq; simpa using mul_ne_zero hp hq

abbrev RegularAt (a : K) := Localization (regularDenominators a)

/-- Evaluation extends to this localization by its universal property. -/
noncomputable def specialize (a : K) : RegularAt a →+* K :=
  IsLocalization.lift (M := regularDenominators a) (S := RegularAt a)
    (g := evalRingHom a) (fun y => isUnit_iff_ne_zero.mpr y.property)

@[simp] theorem specialize_polynomial (a : K) (p : K[X]) :
    specialize a (algebraMap K[X] (RegularAt a) p) = p.eval a := by
  apply IsLocalization.lift_eq

theorem specialize_charpoly (a : K) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι (RegularAt a)) :
    (A.map (specialize a)).charpoly = A.charpoly.map (specialize a) :=
  Matrix.charpoly_map A (specialize a)

/-- A companion matrix also has the defining polynomial as its minimum
polynomial, even when that polynomial has repeated factors. -/
theorem minpoly_eq_of_companion {n : ℕ} (f : K[X]) (hf : f.Monic)
    (hd : f.natDegree = n) (A : Matrix (Fin n) (Fin n) K)
    (hA : ∀ i j, A i j = if (j : ℕ) + 1 = n then -f.coeff i
      else if (i : ℕ) = (j : ℕ) + 1 then 1 else 0) : minpoly K A = f := by
  subst n
  let pb := AdjoinRoot.powerBasis hf.ne_zero
  let m : AdjoinRoot f →ₐ[K] Matrix (Fin f.natDegree) (Fin f.natDegree) K :=
    Algebra.leftMulMatrix pb.basis
  have hmin : minpoly K pb.gen = f := by
    simpa [pb, AdjoinRoot.minpoly_root, hf.leadingCoeff] using
      AdjoinRoot.minpoly_powerBasis_gen_of_monic hf
  have hm : m pb.gen = A := by
    change Algebra.leftMulMatrix pb.basis pb.gen = A
    rw [pb.leftMulMatrix]
    ext i j
    rw [hA]
    simp only [Matrix.of_apply, PowerBasis.minpolyGen_eq, hmin]
    rfl
  have h := minpoly.algHom_eq m
    (Algebra.leftMulMatrix_injective pb.basis) pb.gen
  rwa [hm, hmin] at h

/-- Companion form over the regular model survives specialization, so its
characteristic and minimal polynomials agree after specialization. -/
theorem specialize_companion (a : K) {n : ℕ} (f : (RegularAt a)[X])
    (hf : f.Monic) (hd : f.natDegree = n)
    (A : Matrix (Fin n) (Fin n) (RegularAt a))
    (hA : ∀ i j, A i j = if (j : ℕ) + 1 = n then -f.coeff i
      else if (i : ℕ) = (j : ℕ) + 1 then 1 else 0) :
    (A.map (specialize a)).charpoly = f.map (specialize a) ∧
      minpoly K (A.map (specialize a)) = f.map (specialize a) := by
  have hm : (f.map (specialize a)).Monic := hf.map _
  have hdeg : (f.map (specialize a)).natDegree = n := (hf.natDegree_map _).trans hd
  have hentry : ∀ i j, (A.map (specialize a)) i j =
      if (j : ℕ) + 1 = n then -(f.map (specialize a)).coeff i
      else if (i : ℕ) = (j : ℕ) + 1 then 1 else 0 := by
    intro i j
    simp only [Matrix.map_apply, hA, coeff_map]
    split_ifs <;> simp
  exact ⟨Riley.charpoly_eq_of_companion _ hm hdeg _ hentry,
    minpoly_eq_of_companion _ hm hdeg _ hentry⟩

end JonesRec.Character

#print axioms JonesRec.Character.specialize_polynomial
#print axioms JonesRec.Character.specialize_charpoly
#print axioms JonesRec.Character.specialize_companion
