import JonesRec.Holonomic.MixedSourceSubstitution
import JonesRec.Holonomic.AffinePositiveResidue
import JonesRec.Holonomic.LatticeResidue
import JonesRec.Holonomic.ResidueRecurrence

/-! Affine boundary elimination with positive residue modulus and signed slope.
Unlike rounded quotient sampling, each retained residue class becomes an exact
integer-affine substitution into the original mixed-factorial source. -/
namespace JonesRec.Holonomic.AffineIndex
variable {r : ℕ}

def residueAffine (D : ℕ) (ρ : Index r) (i : Fin r) : AffineIndex r :=
  ⟨ρ i, fun j => if i=j then (D:ℤ) else 0⟩

@[simp] theorem residueAffine_eval (D : ℕ) (ρ n : Index r) (i : Fin r) :
    (residueAffine D ρ i).eval n = residuePoint (D:ℤ) ρ n i := by
  simp [residueAffine,residuePoint,eval,linear]

/-- Embed the remaining lattice coordinates and the eliminated coordinate
into the full source. The last coordinate has a signed arbitrary slope. -/
def boundaryEmbedding (a : AffineIndex r) (s t : ℤ) (D : ℕ) (ρ : Index r) :
    Fin (r+1) → AffineIndex r :=
  Fin.snoc (residueAffine D ρ) (a.boundaryQuotientModulus s (D:ℤ) t ρ)

theorem boundaryEmbedding_eval (a : AffineIndex r) (s t : ℤ) (D : ℕ)
    (hs : s ≠ 0) (hD : s ∣ (D:ℤ)) (ρ n : Index r)
    (hd : s ∣ t-a.eval ρ) :
    (fun i => (boundaryEmbedding a s t D ρ i).eval n) =
      Fin.snoc (residuePoint (D:ℤ) ρ n)
        ((t-a.eval (residuePoint (D:ℤ) ρ n))/s) := by
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp [boundaryEmbedding, boundaryQuotientModulus_eval a s (D:ℤ) t ρ n hs hD hd]
  · simp [boundaryEmbedding]

end JonesRec.Holonomic.AffineIndex
#print axioms JonesRec.Holonomic.AffineIndex.boundaryEmbedding_eval

namespace JonesRec.Holonomic
open AffineIndex PolynomialOreAction
variable {K : Type*} [Field K] {r : ℕ}
noncomputable section

def guardedBoundarySlice (W : Seq (r+2) K) (a : AffineIndex (r+1))
    (s t : ℤ) (n : ℕ) (k : Index r) : K :=
  if s ∣ t-a.eval (Fin.cons (n:ℤ) k) then
    W (Fin.snoc (Fin.cons (n:ℤ) k) ((t-a.eval (Fin.cons (n:ℤ) k))/s)) else 0

lemma residuePoint_injective (D : ℕ) (hD : 0 < D) (ρ : Index r) :
    Function.Injective (residuePoint (D:ℤ) ρ) := by
  intro a b hab
  funext i
  have he := congrFun hab i
  simp only [residuePoint] at he
  have hd : (D:ℤ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hD
  exact mul_left_cancel₀ hd (by omega : (D:ℤ)*a i=(D:ℤ)*b i)

/-- Boundary-rank reduction. Its only recurrence premise is the universal
lower-dimensional affine-source induction hypothesis. Finite support belongs
to the actual guarded boundary, not the detached weight. -/
theorem guardedBoundarySum_hasRecurrence
    (v : K) (hv : v ≠ 0) (M : ℕ) (hM : 0 < M)
    (W : Seq (r+2) K) (a : AffineIndex (r+1)) (s t : ℤ) (hs : s ≠ 0)
    (hfinite : ∀ n : ℕ, Function.HasFiniteSupport (guardedBoundarySlice W a s t n))
    (hsub : ∀ (b : Fin (r+2) → AffineIndex (r+1)) (L : ℕ), 0 < L →
      (∀ n : ℕ, Function.HasFiniteSupport (fun k : Index r =>
        W (fun i => (b i).eval (Fin.cons (n:ℤ) k)))) →
      HasRecurrence (v^L) (pow_ne_zero L hv)
        (fun n : ℕ => ∑ᶠ k : Index r, W (fun i => (b i).eval (Fin.cons (n:ℤ) k)))) :
    HasRecurrence (v^M) (pow_ne_zero M hv)
      (fun n => ∑ᶠ k, guardedBoundarySlice W a s t n k) := by
  classical
  let D := s.natAbs
  have hD : 0 < D := Int.natAbs_pos.mpr hs
  have hds : s ∣ (D:ℤ) := Int.dvd_natAbs.mpr (dvd_refl s)
  letI : NeZero D := ⟨Nat.ne_of_gt hD⟩
  apply hasRecurrence_of_residues (v^M) (pow_ne_zero M hv) D hD
  intro ρ0
  let H : (Fin r → Fin D) → ℕ → K := fun ρ n =>
    ∑ᶠ k : Index r, guardedBoundarySlice W a s t (D*n+ρ0.val)
      (residuePoint (D:ℤ) (fun i => (ρ i:ℤ)) k)
  have heq : (fun n : ℕ => ∑ᶠ k, guardedBoundarySlice W a s t (D*n+ρ0.val) k) =
      ∑ ρ : Fin r → Fin D, H ρ := by
    funext n
    simpa only [H, Finset.sum_apply] using
      finsum_lattice_residues r D _ (hfinite (D*n+ρ0.val))
  rw [heq]
  apply hasRecurrence_sum
  intro ρ _
  let ρ' : Index (r+1) := Fin.cons (ρ0.val:ℤ) (fun i => (ρ i:ℤ))
  have hcons (n : ℕ) (k : Index r) :
      Fin.cons ((D*n+ρ0.val:ℕ):ℤ) (residuePoint (D:ℤ) (fun i => (ρ i:ℤ)) k) =
      residuePoint (D:ℤ) ρ' (Fin.cons (n:ℤ) k) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [residuePoint,ρ',Nat.cast_add,Nat.cast_mul,add_comm]
    · rfl
  by_cases hg : s ∣ t-a.eval ρ'
  · let b := boundaryEmbedding a s t D ρ'
    have hpoint (n : ℕ) (k : Index r) :
        guardedBoundarySlice W a s t (D*n+ρ0.val)
          (residuePoint (D:ℤ) (fun i => (ρ i:ℤ)) k) =
          W (fun i => (b i).eval (Fin.cons (n:ℤ) k)) := by
      simp only [guardedBoundarySlice,hcons]
      rw [if_pos ((boundary_dvd_modulus_residue a s (D:ℤ) t ρ' _ hds).mpr hg)]
      rw [boundaryEmbedding_eval a s t D hs hds ρ' _ hg]
    have hf : ∀ n : ℕ, Function.HasFiniteSupport (fun k : Index r =>
        W (fun i => (b i).eval (Fin.cons (n:ℤ) k))) := by
      intro n
      have hh := (hfinite (D*n+ρ0.val)).fun_comp_of_injective
        (residuePoint_injective D hD (fun i => (ρ i:ℤ)))
      simpa only [Function.comp_def,hpoint] using hh
    have hh := hsub b (M*D) (Nat.mul_pos hM hD) hf
    have hH : H ρ = (fun n : ℕ => ∑ᶠ k : Index r,
        W (fun i => (b i).eval (Fin.cons (n:ℤ) k))) := by
      funext n
      simp only [H,hpoint]
    rw [hH]
    simpa only [pow_mul] using hh
  · have hz : H ρ = 0 := by
      funext n
      simp only [H,guardedBoundarySlice,hcons]
      have hd (k : Index r) : ¬ s ∣ t-a.eval (residuePoint (D:ℤ) ρ' (Fin.cons (n:ℤ) k)) :=
        fun h => hg ((boundary_dvd_modulus_residue a s (D:ℤ) t ρ' _ hds).mp h)
      simp [hd]
    rw [hz]
    exact ⟨1,one_ne_zero,by exact map_zero _⟩

end
end JonesRec.Holonomic
#print axioms JonesRec.Holonomic.guardedBoundarySum_hasRecurrence

namespace JonesRec.Holonomic.MixedFactorialRelation
open PolynomialOreAction
variable {K α β : Type*} [Field K] [DecidableEq α] {r : ℕ}
noncomputable section

/-- Instantiation of boundary-rank transport on the actual mixed grammar.
The universal premise is precisely the lower-dimensional induction statement;
affine pullback semantics and nonzero geometric bases are proved here. -/
theorem guardedBoundarySum_hasRecurrence_of_lowerDimension
    (v : K) (hv : v ≠ 0) (M : ℕ) (hM : 0 < M)
    (p : MvPolynomial (Fin (r+2)) K) (u : Fin (r+2) → K) (hu : ∀ i, u i ≠ 0)
    (g : QuadraticIndex (r+2)) (I : Finset α) (a : α → AffineIndex (r+2))
    (J : Finset β) (b : β → AffineIndex (r+2))
    (c : AffineIndex (r+1)) (s t : ℤ) (hs : s ≠ 0)
    (hfinite : ∀ n : ℕ, Function.HasFiniteSupport
      (guardedBoundarySlice (source v p u g I a J b) c s t n))
    (hIH : ∀ (L : ℕ), 0 < L →
      ∀ (p' : MvPolynomial (Fin (r+1)) K) (u' : Fin (r+1) → K),
      (∀ i, u' i ≠ 0) → ∀ (g' : QuadraticIndex (r+1))
      (I' : Finset α) (a' : α → AffineIndex (r+1))
      (J' : Finset β) (b' : β → AffineIndex (r+1)),
      (∀ n : ℕ, Function.HasFiniteSupport (fun k : Index r =>
        source v p' u' g' I' a' J' b' (Fin.cons (n:ℤ) k))) →
      HasRecurrence (v^L) (pow_ne_zero L hv)
        (fun n => ∑ᶠ k : Index r, source v p' u' g' I' a' J' b' (Fin.cons (n:ℤ) k))) :
    HasRecurrence (v^M) (pow_ne_zero M hv)
      (fun n => ∑ᶠ k, guardedBoundarySlice (source v p u g I a J b) c s t n k) := by
  apply JonesRec.Holonomic.guardedBoundarySum_hasRecurrence v hv M hM _ c s t hs hfinite
  intro e L hL hf
  have he (n : Index (r+1)) :=
    MixedSourceSubstitution.source_substitute v hv p u hu g I a J b e n
  have hf' : ∀ n : ℕ, Function.HasFiniteSupport (fun k : Index r =>
      source v (MixedSourceSubstitution.prefactor v p u e)
        (MixedSourceSubstitution.adjustedBases v p u e) (g.substitute e)
        I (fun i => (a i).substitute e) J (fun i => (b i).substitute e)
        (Fin.cons (n:ℤ) k)) := by
    intro n
    simpa only [he] using hf n
  have hh := hIH L hL (MixedSourceSubstitution.prefactor v p u e)
    (MixedSourceSubstitution.adjustedBases v p u e)
    (MixedSourceSubstitution.adjustedBases_ne_zero v hv p u hu e)
    (g.substitute e) I (fun i => (a i).substitute e)
    J (fun i => (b i).substitute e) hf'
  simpa only [he] using hh

end
end JonesRec.Holonomic.MixedFactorialRelation
#print axioms JonesRec.Holonomic.MixedFactorialRelation.guardedBoundarySum_hasRecurrence_of_lowerDimension
