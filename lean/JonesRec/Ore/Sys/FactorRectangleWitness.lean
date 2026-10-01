import JonesRec.Ore.Sys.FactorRectangleAction
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-! Finite late residual witnesses imply germ exclusion only when an actual
residual recurrence and a regular trailing coefficient justify backward
propagation. A nonzero finite sample alone is not enough. The recurrence is
an identity for the residual sequence, not a premise that the residual is zero. -/
namespace JonesRec.Ore.Sys
open Polynomial Matrix
variable {K : Type*} [Field K]
noncomputable section

/-- A recurrence propagates hypothetical eventual vanishing back to the
witness index. Therefore one sufficiently late nonzero value excludes a germ. -/
theorem residual_germ_ne_zero_of_late_witness
    (u : ℕ → K) (d onset : ℕ) (a : ℕ → ℕ → K)
    (hrec : ∀ n, onset ≤ n →
      ∑ i ∈ Finset.range (d+1), a i n*u (n+i)=0)
    (htrail : ∀ n, onset ≤ n → a 0 n ≠ 0)
    (N : ℕ) (hN : onset ≤ N) (hvalue : u N ≠ 0) : (u : Gm K) ≠ 0 :=
  germ_ne_zero_of_window u d onset a hrec htrail N hN hvalue

/-- Rectangular finite matrices may be verified by any sound kernel checker;
only its exact trivial-kernel theorem is used here. -/
theorem nonzero_sample_of_trivial_kernel {ι ρ : Type*} [Fintype ι] [Fintype ρ]
    (A : Matrix ρ ι K) (hker : ∀ c, A.mulVec c=0 → c=0)
    (c : ι → K) (hc : ∃ i, c i ≠ 0) : ∃ row, (A.mulVec c) row ≠ 0 := by
  by_contra hz
  push Not at hz
  have hc0 := hker c (funext hz)
  obtain ⟨i,hi⟩ := hc
  exact hi (congrFun hc0 i)

/-- A square determinant certificate is one concrete source of the required
trivial-kernel theorem. Rectangular certificates can use a selected minor. -/
theorem trivial_kernel_of_det_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι K) (hdet : A.det ≠ 0) :
    ∀ c, A.mulVec c=0 → c=0 := by
  intro c hc
  by_contra hn
  exact hdet ((Matrix.exists_mulVec_eq_zero_iff (M:=A)).mp ⟨c,hn,hc⟩)

/-- Finite sample independence upgrades to germ independence when every
nonzero combination has a known recurrence with regular trailing coefficient.
The onsets may depend on the combination; every sampled row must be late
for that combination. -/
theorem family_germ_exclusion_of_samples
    {ι ρ : Type*} [Fintype ι] [Fintype ρ]
    (residual : (ι → K) → ℕ → K) (N : ρ → ℕ) (A : Matrix ρ ι K)
    (hA : ∀ c row, (A.mulVec c) row = residual c (N row))
    (hker : ∀ c, A.mulVec c=0 → c=0)
    (d onset : (ι → K) → ℕ) (a : (ι → K) → ℕ → ℕ → K)
    (hrec : ∀ c, (∃ i, c i ≠ 0) → ∀ n, onset c ≤ n →
      ∑ i ∈ Finset.range (d c+1), a c i n*residual c (n+i)=0)
    (htrail : ∀ c, (∃ i, c i ≠ 0) → ∀ n, onset c ≤ n → a c 0 n ≠ 0)
    (hlate : ∀ c, (∃ i, c i ≠ 0) → ∀ row, onset c ≤ N row) :
    ∀ c, (∃ i, c i ≠ 0) → ((residual c : ℕ → K) : Gm K) ≠ 0 := by
  intro c hc
  obtain ⟨row,hrow⟩ := nonzero_sample_of_trivial_kernel A hker c hc
  apply residual_germ_ne_zero_of_late_witness (residual c) (d c) (onset c) (a c)
    (hrec c hc) (htrail c hc) (N row) (hlate c hc row)
  rwa [←hA c row]

/-- The exact matrix consumed by a finite rectangle sample certificate. -/
def rectangleSampleMatrix (q : K) {k d : ℕ} {ρ : Type*}
    (f : ℕ → K) (N : ρ → ℕ) : Matrix ρ (RectangleLabels k d) K :=
  fun row ij => (q^(N row))^ij.2.val*f (N row+ij.1.val)

lemma rectangleSampleMatrix_mulVec (q : K) {k d : ℕ} {ρ : Type*}
    (f : ℕ → K) (N : ρ → ℕ) (c : RectangleLabels k d → K) (row : ρ) :
    (rectangleSampleMatrix q f N).mulVec c row = rectangleResidual q c f (N row) := by
  classical
  simp only [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,rectangleSampleMatrix,
    rectangleResidual,mul_assoc,mul_comm]

/-- A finite rectangle certificate plus residual propagation data supplies
exactly the germ-exclusion premise of the complete factor-class cover. -/
theorem rectangle_germ_exclusion_of_samples
    (q : K) {k d : ℕ} {ρ : Type*} [Fintype ρ] (f : ℕ → K) (N : ρ → ℕ)
    (hker : ∀ c : RectangleLabels k d → K,
      (rectangleSampleMatrix q f N).mulVec c=0 → c=0)
    (order onset : (RectangleLabels k d → K) → ℕ)
    (a : (RectangleLabels k d → K) → ℕ → ℕ → K)
    (hrec : ∀ c, (∃ ij, c ij ≠ 0) → ∀ n, onset c ≤ n →
      ∑ i ∈ Finset.range (order c+1), a c i n*rectangleResidual q c f (n+i)=0)
    (htrail : ∀ c, (∃ ij, c ij ≠ 0) → ∀ n, onset c ≤ n → a c 0 n ≠ 0)
    (hlate : ∀ c, (∃ ij, c ij ≠ 0) → ∀ row, onset c ≤ N row) :
    ∀ c : RectangleLabels k d → K, (∃ ij, c ij ≠ 0) →
      ((rectangleResidual q c f : ℕ → K) : Gm K) ≠ 0 :=
  family_germ_exclusion_of_samples (fun c => rectangleResidual q c f) N
    (rectangleSampleMatrix q f N) (rectangleSampleMatrix_mulVec q f N)
    hker order onset a hrec htrail hlate

end
end JonesRec.Ore.Sys
#print axioms JonesRec.Ore.Sys.residual_germ_ne_zero_of_late_witness
#print axioms JonesRec.Ore.Sys.rectangle_germ_exclusion_of_samples
