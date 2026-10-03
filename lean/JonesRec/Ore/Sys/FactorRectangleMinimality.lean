import JonesRec.Ore.Sys.FactorRectangleAction
import JonesRec.Ore.PointwiseMinimalLocalization

/-! Kernel-only assembly for conditional pointwise minimality from complete
class-indexed rectangle covers. A finite nonzero sample is not accepted as a
germ exclusion: every nonzero coefficient vector must have a nonzero residual
germ. This prevents finite-prefix annihilators from escaping the factor cover.

The proposed operator's all-index annihilation is an explicit premise. This
module does not certify a reconstructed operator from a knot presentation. -/
namespace JonesRec.Ore.Sys
open JonesRec.Holonomic JonesRec.Holonomic.PolynomialOreAction
open JonesRec.Ore.PointwiseMinimal SkewPolynomial
variable {K : Type*} [Field K]
noncomputable section

/-- Every smaller order, including zero, is covered and excluded. Classes may
have arbitrary parameter dimension; exclusion quantifies over the whole
coefficient rectangle, not its basis vectors or sampled factors. -/
theorem pointwise_minimal_of_complete_rectangle_cover
    (q : K) [QGeneric q] (hq : q ≠ 0) (f : ℕ → K) (P : Op q) (r : ℕ)
    (horder : ExactOrd P r) (hann : AnnAll q hq f P)
    {ι : Type*} (classes : ℕ → Set ι) (degree : ℕ → ι → ℕ)
    (hcover : ∀ k < r, ∀ Y G : QWeyl K q, ExactOrd G k →
      localize q hq P = Y * G → ∃ i ∈ classes k,
      ∃ b : QRat K q, b ≠ 0 ∧ InFactorRectangle (C b * G) k (degree k i))
    (hexclude : ∀ k < r, ∀ i ∈ classes k,
      ∀ c : RectangleLabels k (degree k i) → K, (∃ ij, c ij ≠ 0) →
      ((rectangleResidual q c f : ℕ → K) : Gm K) ≠ 0) :
    Minimal q hq f P r := by
  apply minimal_of_localized_right_factor_exclusion q hq f P r horder hann
  intro k hk
  exact no_annihilating_right_factor_of_rectangle_cover q
    (localize q hq P) k f (classes k) (degree k) (hcover k hk) (hexclude k hk)

end
end JonesRec.Ore.Sys
#print axioms JonesRec.Ore.Sys.pointwise_minimal_of_complete_rectangle_cover
