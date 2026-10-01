import JonesRec.Ore.PointwiseMinimalLocalization
import JonesRec.Ore.Sys.FactorRectangleWitness

/-! End-to-end library composition for pointwise E-order minimality.
A concrete application must provide the complete factor-class cover and the
actual finite matrix and residual-propagation certificates. This theorem does
not assert that those data have been assembled for any particular knot. -/
namespace JonesRec.Ore.Sys
open JonesRec.Holonomic JonesRec.Holonomic.PolynomialOreAction
variable {K : Type*} [Field K]
noncomputable section

/-- Exact data needed to exclude a polynomial factor rectangle. Matrix
nondegeneracy is finite; the residual recurrence and trailing regularity
justify upgrading late sample witnesses to exclusion of eventual annihilation.
No field asserts that a residual is zero or that its germ is nonzero. -/
structure RectangleCertificate (q : K) (f : ℕ → K) (k d : ℕ) where
  sampleCount : ℕ
  sampleIndex : Fin sampleCount → ℕ
  residualOrder : (RectangleLabels k d → K) → ℕ
  residualOnset : (RectangleLabels k d → K) → ℕ
  residualCoefficient : (RectangleLabels k d → K) → ℕ → ℕ → K
  matrixKernel : ∀ c : RectangleLabels k d → K,
    (rectangleSampleMatrix q f sampleIndex).mulVec c=0 → c=0
  recurrence : ∀ c, (∃ ij, c ij ≠ 0) → ∀ n, residualOnset c ≤ n →
    ∑ i ∈ Finset.range (residualOrder c+1),
      residualCoefficient c i n*rectangleResidual q c f (n+i)=0
  trailingRegular : ∀ c, (∃ ij, c ij ≠ 0) → ∀ n, residualOnset c ≤ n →
    residualCoefficient c 0 n ≠ 0
  samplesLate : ∀ c, (∃ ij, c ij ≠ 0) → ∀ row, residualOnset c ≤ sampleIndex row

/-- Certificate soundness is the previously proved finite-sample propagation
bridge, not an additional input to the end-to-end theorem. -/
theorem RectangleCertificate.excludes (q : K) (f : ℕ → K) (k d : ℕ)
    (cert : RectangleCertificate q f k d) :
    ∀ c : RectangleLabels k d → K, (∃ ij, c ij ≠ 0) →
      ((rectangleResidual q c f : ℕ → K) : Gm K) ≠ 0 :=
  rectangle_germ_exclusion_of_samples q f cert.sampleIndex cert.matrixKernel
    cert.residualOrder cert.residualOnset cert.residualCoefficient
    cert.recurrence cert.trailingRegular cert.samplesLate

/-- Complete class coverage, verified finite sample matrices, and actual
residual propagation prove minimality of the proposed all-index annihilator.
The input P is canonical, and every lower factor order includes order zero.
Polynomial coefficient localization and all action identities are proved in
the imported bridges; no pointwise/germ equivalence is assumed. -/
theorem minimal_of_rectangle_certificates
    (q : K) [QGeneric q] (hq : q ≠ 0) (f : ℕ → K) (P : Op q) (r : ℕ)
    (horder : ExactOrd P r) (hann : PointwiseMinimal.AnnAll q hq f P)
    (classCount : ℕ → ℕ) (degree : ∀ s, Fin (classCount s) → ℕ)
    (hcover : ∀ s < r, ∀ Y G : QWeyl K q, ExactOrd G s →
      PointwiseMinimal.localize q hq P=Y*G →
      ∃ i : Fin (classCount s), ∃ b : QRat K q, b ≠ 0 ∧
        InFactorRectangle (SkewPolynomial.C b*G) s (degree s i))
    (certificates : ∀ s, s < r → ∀ i : Fin (classCount s),
      RectangleCertificate q f s (degree s i)) :
    PointwiseMinimal.Minimal q hq f P r := by
  apply PointwiseMinimal.minimal_of_localized_right_factor_exclusion q hq f P r horder hann
  intro s hs
  apply no_annihilating_right_factor_of_rectangle_cover q
    (PointwiseMinimal.localize q hq P) s f Set.univ (degree s)
  · intro Y G hG hfac
    obtain ⟨i,b,hb,hrect⟩ := hcover s hs Y G hG hfac
    exact ⟨i,Set.mem_univ _,b,hb,hrect⟩
  · intro i _
    exact (certificates s hs i).excludes q f s (degree s i)

end
end JonesRec.Ore.Sys
#print axioms JonesRec.Ore.Sys.RectangleCertificate.excludes
#print axioms JonesRec.Ore.Sys.minimal_of_rectangle_certificates
