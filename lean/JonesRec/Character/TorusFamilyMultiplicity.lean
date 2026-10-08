import JonesRec.Character.TorusFamilyCharacters
import JonesRec.Character.TorusMultiplicity

/-! The actual longitude norm and minimum polynomial for every nontrivial
positive odd two-strand torus knot trace algebra. -/
namespace JonesRec.Character.TorusTrace
open Polynomial Riley Presentations

abbrev FamilyAlgebra (K : Type*) [Field K] (n : ℕ) := AdjoinRoot (equation K n)

noncomputable instance familyAlgebra_finite (K : Type*) [Field K] (n : ℕ) :
    Module.Finite K (FamilyAlgebra K n) := (equation_monic_degree n).1.finite_adjoinRoot

instance familyAlgebra_reduced (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    IsReduced (FamilyAlgebra K n) :=
  (Ideal.isRadical_iff_quotient_reduced _).mp
    (isRadical_iff_span_singleton.mp (equation_separable n).squarefree.isRadical)

theorem familyAlgebra_rank (K : Type*) [Field K] (n : ℕ) :
    Module.finrank K (FamilyAlgebra K n)=n := by
  calc
    _ = (equation K n).natDegree := (AdjoinRoot.powerBasis' (equation_monic_degree n).1).finrank
    _ = n := (equation_monic_degree n).2

noncomputable def familyMeridian {K : Type*} [Field K] (s : Kˣ) (n : ℕ) : (FamilyAlgebra K n)ˣ :=
  Units.map (algebraMap K (FamilyAlgebra K n)) s

noncomputable def familyParameter {K : Type*} [Field K] (s : Kˣ) (n : ℕ) : FamilyAlgebra K n :=
  (familyMeridian s n : FamilyAlgebra K n)^2 +
    (↑(familyMeridian s n)⁻¹ : FamilyAlgebra K n)^2-AdjoinRoot.root (equation K n)

noncomputable def familyLongitude {K : Type*} [Field K] (s : Kˣ) (n : ℕ) : FamilyAlgebra K n :=
  ((wordValue (upperDiagonalSL (familyMeridian s n))
    (lowerDiagonalSL (familyMeridian s n) (familyParameter s n))
    (peripheralWord (2*n+1) 1) : SL2 (FamilyAlgebra K n)) : Mat (FamilyAlgebra K n)) 0 0

theorem equation_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (n : ℕ) :
    (equation R n).map f=equation S n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [equation]
  | one => simp [equation]
  | more n ih0 ih1 => simp [equation,ih0,ih1]

theorem family_pair_trace {K : Type*} [Field K] (s : Kˣ) (n : ℕ) :
    Matrix.trace
      (upperDiagonal (familyMeridian s n : FamilyAlgebra K n) (↑(familyMeridian s n)⁻¹) *
       lowerDiagonal (familyMeridian s n : FamilyAlgebra K n) (↑(familyMeridian s n)⁻¹)
         (familyParameter s n)) = AdjoinRoot.root (equation K n) := by
  simp [familyParameter,upperDiagonal,lowerDiagonal,Matrix.trace,Fin.sum_univ_two]
  ring

theorem family_trace_equation {K : Type*} [Field K] (n : ℕ) :
    (equation (FamilyAlgebra K n) n).eval (AdjoinRoot.root (equation K n))=0 := by
  have he := AdjoinRoot.eval₂_root (equation K n)
  rwa [←eval_map,equation_map] at he

noncomputable def universalFamilyRepresentation {K : Type*} [Field K] (s : Kˣ) (n : ℕ) :
    SchubertGroup (2*n+1) 1 →* SL2 (FamilyAlgebra K n) :=
  torus_representation (upperDiagonalSL (familyMeridian s n))
    (lowerDiagonalSL (familyMeridian s n) (familyParameter s n)) n
    (by simp [upperDiagonalSL,lowerDiagonalSL,upperDiagonal,lowerDiagonal,Matrix.trace,Fin.sum_univ_two])
    (by
      change (equation (FamilyAlgebra K n) n).eval
        (Matrix.trace (upperDiagonal (familyMeridian s n : FamilyAlgebra K n) (↑(familyMeridian s n)⁻¹) *
          lowerDiagonal (familyMeridian s n : FamilyAlgebra K n) (↑(familyMeridian s n)⁻¹) (familyParameter s n)))=0
      rw [family_pair_trace]; exact family_trace_equation n)

theorem familyLongitude_eq {K : Type*} [Field K] (s : Kˣ) (n : ℕ) :
    familyLongitude s n=algebraMap K (FamilyAlgebra K n) (-(↑s⁻¹:K)^(4*n+2)) := by
  rw [familyLongitude,torus_longitude_entry _ _ n
    (by rw [family_pair_trace]; exact family_trace_equation n)]
  change -(algebraMap K (FamilyAlgebra K n) (↑s⁻¹:K))^(4*n+2) =
    algebraMap K (FamilyAlgebra K n) (-(↑s⁻¹:K)^(4*n+2))
  simp only [map_neg,map_pow]

theorem universalFamily_longitude {K : Type*} [Field K] (s : Kˣ) (n : ℕ) :
    ((universalFamilyRepresentation s n (peripheralElement (2*n+1) 1) :
      SL2 (FamilyAlgebra K n)) : Mat (FamilyAlgebra K n)) 0 0 =
        algebraMap K (FamilyAlgebra K n) (-(↑s⁻¹:K)^(4*n+2)) := by
  rw [universalFamilyRepresentation,torus_representation,schubertHom_peripheral]
  exact familyLongitude_eq s n

/-- For K=C(M), the norm is (L+M^(-4n-2))^n, although the algebra is reduced
in characteristic zero. Its minimum polynomial has degree one. -/
theorem familyLongitude_multiplicity {K : Type*} [Field K] (s : Kˣ) (n : ℕ) (hn : 0<n) :
    (Algebra.lmul K (FamilyAlgebra K n) (familyLongitude s n)).charpoly =
      (X-C (-(↑s⁻¹:K)^(4*n+2)))^n ∧
    minpoly K (Algebra.lmul K (FamilyAlgebra K n) (familyLongitude s n)) =
      X-C (-(↑s⁻¹:K)^(4*n+2)) ∧
    imageResultant (equation K n) (C (-(↑s⁻¹:K)^(4*n+2))) =
      (X-C (-(↑s⁻¹:K)^(4*n+2)))^n := by
  rw [familyLongitude_eq]
  have hm := (equation_monic_degree (R:=K) n).1
  have hd := (equation_monic_degree (R:=K) n).2
  have hc := quotientCharpoly_constant (equation K n) hm (-(↑s⁻¹:K)^(4*n+2))
  rw [hd] at hc
  refine ⟨hc,?_,?_⟩
  · exact quotient_minpoly_constant _ hm (by simpa only [hd] using hn) _
  · rw [←quotientCharpoly_eq_resultant _ hm,hc]


theorem familyLongitude_adjoin {K : Type*} [Field K] (s : Kˣ) (n : ℕ) :
    Algebra.adjoin K ({familyLongitude s n} : Set (FamilyAlgebra K n))=⊥ := by
  apply le_antisymm _ bot_le
  apply Algebra.adjoin_le
  rintro a (rfl : a=familyLongitude s n)
  rw [familyLongitude_eq]
  exact Subalgebra.algebraMap_mem _ _

theorem familyLongitude_not_generator {K : Type*} [Field K] (s : Kˣ) (n : ℕ) (hn : 1<n) :
    Algebra.adjoin K ({familyLongitude s n} : Set (FamilyAlgebra K n)) ≠ ⊤ := by
  letI := AdjoinRoot.nontrivial (equation K n) (by
    rw [degree_eq_natDegree (equation_monic_degree n).1.ne_zero,(equation_monic_degree n).2]
    exact_mod_cast (by omega : n ≠ 0))
  rw [familyLongitude_adjoin]
  intro h
  have he := Subalgebra.bot_eq_top_iff_finrank_eq_one.mp h
  rw [familyAlgebra_rank] at he
  omega

end JonesRec.Character.TorusTrace
#print axioms JonesRec.Character.TorusTrace.familyAlgebra_reduced
#print axioms JonesRec.Character.TorusTrace.familyLongitude_multiplicity

#print axioms JonesRec.Character.TorusTrace.universalFamily_longitude
#print axioms JonesRec.Character.TorusTrace.familyLongitude_not_generator
