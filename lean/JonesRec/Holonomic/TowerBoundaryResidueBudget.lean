import JonesRec.Holonomic.TowerOreResidues
import JonesRec.Holonomic.BoundaryResidueSubstitution

namespace JonesRec.Holonomic.QuantitativeBoundary
open Polynomial AffineIndex PolynomialOreAction
noncomputable section
variable {K F : Type*} [Field K] [Field F] {r h : ℕ}
  {φ : PolyTower.ring K[X] h →+* F}

def classBudget (a : AffineIndex (r+1)) (s t : ℤ)
    (bsub : (Fin (r+2) → AffineIndex (r+1)) → RecurrenceBudget)
    (rho0 : Fin s.natAbs) (rho : Fin r → Fin s.natAbs) : RecurrenceBudget :=
  let rep : Index (r+1) := Fin.cons (rho0.val:ℤ) (fun i => (rho i:ℤ))
  if s ∣ t-a.eval rep then bsub (boundaryEmbedding a s t s.natAbs rep) else .zero

def guardedBudget (B : ℕ) (a : AffineIndex (r+1)) (s t : ℤ)
    (bsub : (Fin (r+2) → AffineIndex (r+1)) → RecurrenceBudget) : RecurrenceBudget :=
  let D := s.natAbs
  let inner := fun rho0 => (RecurrenceBudget.sup Finset.univ
    (fun rho => classBudget a s t bsub rho0 rho)).finiteSum (D*B) (D^r)
  (RecurrenceBudget.sup Finset.univ (fun rho0 => TowerOre.interlaceBudget B D (inner rho0))).finiteSum B D

/-- Exact signed-slope boundary elimination with numeric budgets built only
from the finite set of lower-dimensional affine source recipes. -/
theorem guardedBoundarySum_hasBudget
    (hφ : Function.Injective φ) (v : F) (hv : v ≠ 0) (M : ℕ) (hM : 0 < M)
    (hbase : TowerBaseHeight.Bounded h φ (v^M) B)
    (W : Seq (r+2) F) (a : AffineIndex (r+1)) (s t : ℤ) (hs : s ≠ 0)
    (hfinite : ∀ n : ℕ, Function.HasFiniteSupport (guardedBoundarySlice W a s t n))
    (bsub : (Fin (r+2) → AffineIndex (r+1)) → RecurrenceBudget)
    (hsub : ∀ (b : Fin (r+2) → AffineIndex (r+1)),
      (∀ n : ℕ, Function.HasFiniteSupport (fun k : Index r =>
        W (fun i => (b i).eval (Fin.cons (n:ℤ) k)))) →
      TowerOre.HasRecurrenceBudget φ (v^(M*s.natAbs)) (pow_ne_zero _ hv)
        (fun n : ℕ => ∑ᶠ k : Index r, W (fun i => (b i).eval (Fin.cons (n:ℤ) k))) (bsub b)) :
    TowerOre.HasRecurrenceBudget φ (v^M) (pow_ne_zero M hv)
      (fun n => ∑ᶠ k, guardedBoundarySlice W a s t n k) (guardedBudget B a s t bsub) := by
  classical
  let D := s.natAbs
  have hD : 0 < D := Int.natAbs_pos.mpr hs
  have hds : s ∣ (D:ℤ) := Int.dvd_natAbs.mpr (dvd_refl s)
  letI : NeZero D := ⟨Nat.ne_of_gt hD⟩
  change TowerOre.HasRecurrenceBudget φ (v^M) _ _
    ((RecurrenceBudget.sup Finset.univ (fun rho0 => TowerOre.interlaceBudget B D
      ((RecurrenceBudget.sup Finset.univ (fun rho => classBudget a s t bsub rho0 rho)).finiteSum (D*B) (D^r)))).finiteSum B D)
  apply TowerOre.HasRecurrenceBudget.of_residues hφ (pow_ne_zero M hv) hbase D hD
    _ (fun rho0 => (RecurrenceBudget.sup Finset.univ (fun rho => classBudget a s t bsub rho0 rho)).finiteSum (D*B) (D^r))
  intro ρ0
  let H : (Fin r → Fin D) → ℕ → F := fun ρ n =>
    ∑ᶠ k : Index r, guardedBoundarySlice W a s t (D*n+ρ0.val)
      (residuePoint (D:ℤ) (fun i => (ρ i:ℤ)) k)
  have heq : (fun n : ℕ => ∑ᶠ k, guardedBoundarySlice W a s t (D*n+ρ0.val) k) =
      ∑ ρ : Fin r → Fin D, H ρ := by
    funext n
    simpa only [H, Finset.sum_apply] using
      finsum_lattice_residues r D _ (hfinite (D*n+ρ0.val))
  rw [heq]
  have hcard : Fintype.card (Fin r → Fin D) = D^r := by simp
  rw [←hcard]
  apply TowerOre.HasRecurrenceBudget.finset_sum_variable hφ _ (TowerBaseHeight.pow hbase D)
    Finset.univ H (fun rho => classBudget a s t bsub ρ0 rho)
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
    have hh := hsub b hf
    have hH : H ρ = (fun n : ℕ => ∑ᶠ k : Index r,
        W (fun i => (b i).eval (Fin.cons (n:ℤ) k))) := by
      funext n
      simp only [H,hpoint]
    rw [hH]
    have hb : classBudget a s t bsub ρ0 ρ = bsub b := by
      change (if s ∣ t-a.eval ρ' then bsub b else RecurrenceBudget.zero) = bsub b
      rw [if_pos hg]
    rw [hb]
    simpa only [D,pow_mul] using hh
  · have hz : H ρ = 0 := by
      funext n
      simp only [H,guardedBoundarySlice,hcons]
      have hd (k : Index r) : ¬ s ∣ t-a.eval (residuePoint (D:ℤ) ρ' (Fin.cons (n:ℤ) k)) :=
        fun h => hg ((boundary_dvd_modulus_residue a s (D:ℤ) t ρ' _ hds).mp h)
      simp [hd]
    rw [hz]
    have hb : classBudget a s t bsub ρ0 ρ = RecurrenceBudget.zero := by
      change (if s ∣ t-a.eval ρ' then _ else RecurrenceBudget.zero) = RecurrenceBudget.zero
      rw [if_neg hg]
    rw [hb]
    exact TowerOre.zero_hasRecurrenceBudget (φ:=φ) (pow_ne_zero D (pow_ne_zero M hv))


end
end JonesRec.Holonomic.QuantitativeBoundary
