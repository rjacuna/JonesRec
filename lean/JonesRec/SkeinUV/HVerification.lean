import JonesRec.Ore.StateSequenceCore
import JonesRec.Ore.ZeroWindowCore
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Soundness of the finite-state H verification certificate. Orbit identities
and the independently computed initial residuals are premises to be discharged
by the corresponding exact computation; H annihilation is the conclusion.
No cancellation of an arbitrary left Ore factor is assumed. -/
namespace JonesRec.SkeinUV.HVerification
open Matrix
noncomputable section
variable {K : Type*} [Field K] {n : ℕ}

def residual (order : ℕ) (coeff : ℕ → ℕ → K) (C : ℕ → K) (N : ℕ) : K :=
  ∑ i ∈ Finset.range (order+1), coeff i N * C (N+i)

def residualRow (order : ℕ) (coeff : ℕ → ℕ → K)
    (rows : ℕ → ℕ → Fin n → K) (N : ℕ) : Fin n → K :=
  ∑ i ∈ Finset.range (order+1), coeff i N • rows i N

theorem residualRow_represents (M : ℕ → Matrix (Fin n) (Fin n) K)
    (initial : Fin n → K) (readout : ℕ → Fin n → K)
    (rows : ℕ → ℕ → Fin n → K) (order : ℕ) (coeff : ℕ → ℕ → K)
    (hzero : ∀ N, rows 0 N = readout N)
    (hstep : ∀ i < order, ∀ N, rows i (N+1) ᵥ* M N = rows (i+1) N) (N : ℕ) :
    Ore.StateSequence.output M initial (residualRow order coeff rows) N =
      residual order coeff (Ore.StateSequence.output M initial readout) N := by
  unfold Ore.StateSequence.output residualRow residual
  rw [sum_dotProduct]
  apply Finset.sum_congr rfl
  intro i hi
  rw [smul_dotProduct, smul_eq_mul]
  exact congrArg (fun x => coeff i N*x)
    (Ore.StateSequence.row_represents M initial readout rows order hzero hstep i
      (by have := Finset.mem_range.mp hi; omega) N)

theorem certificate_sound (M : ℕ → Matrix (Fin n) (Fin n) K)
    (initial : Fin n → K) (readout : ℕ → Fin n → K)
    (rows : ℕ → ℕ → Fin n → K) (order : ℕ) (coeff : ℕ → ℕ → K)
    (hzero : ∀ N, rows 0 N = readout N)
    (hstep : ∀ i < order, ∀ N, rows i (N+1) ᵥ* M N = rows (i+1) N)
    (multiplierOrder : ℕ) (multiplier : ℕ → ℕ → K)
    (orbit : ℕ → ℕ → Fin n → K)
    (horbitZero : ∀ N, orbit 0 N = residualRow order coeff rows N)
    (horbitStep : ∀ i < multiplierOrder, ∀ N,
      orbit i (N+1) ᵥ* M N = orbit (i+1) N)
    (hrelation : ∀ N, ∑ i ∈ Finset.range (multiplierOrder+1), multiplier i N • orbit i N = 0)
    (hleading : ∀ N, multiplier multiplierOrder N ≠ 0)
    (hinitial : ∀ j < multiplierOrder,
      residual order coeff (Ore.StateSequence.output M initial readout) j = 0) :
    ∀ N, residual order coeff (Ore.StateSequence.output M initial readout) N = 0 := by
  have hobs := residualRow_represents M initial readout rows order coeff hzero hstep
  have hrec := Ore.StateSequence.recurrence M initial (residualRow order coeff rows)
    orbit multiplierOrder multiplier horbitZero horbitStep hrelation
  have hrec' : ∀ N, ∑ i ∈ Finset.range (multiplierOrder+1), multiplier i N *
      residual order coeff (Ore.StateSequence.output M initial readout) (N+i) = 0 := by
    intro N
    simpa only [hobs] using hrec N
  intro N
  exact Ore.zero_tail_of_window _ multiplierOrder 0 multiplier (fun N _ => hrec' N)
    (fun N _ => hleading N) (by simpa using hinitial) N (Nat.zero_le N)

/-- A finite state space guarantees a nontrivial dependence among n+1 rows. -/
theorem finite_orbit_dependence (rows : Fin (n+1) → Fin n → K) :
    ∃ coeff : Fin (n+1) → K,
      (∑ i, coeff i • rows i = 0) ∧ ∃ i, coeff i ≠ 0 := by
  have h : ¬ LinearIndependent K rows := by
    intro h
    have hc := h.fintype_card_le_finrank
    simp at hc
  exact Fintype.not_linearIndependent_iff.mp h

end
end JonesRec.SkeinUV.HVerification
#print axioms JonesRec.SkeinUV.HVerification.certificate_sound
#print axioms JonesRec.SkeinUV.HVerification.finite_orbit_dependence
