import JonesRec.SkeinUV.DiagramFusion

/-! Certified affine coefficients for the complete production fusion proof.
Entries contain labels, interval and regularity evidence, not a claimed
coefficient equality. The full Racah theorem supplies that equality. -/
namespace JonesRec.SkeinUV.FusionSequence
open JonesRec.TLC
noncomputable section
variable {K : Type*} [Field K]

/-- One source-pinned affine Racah call evaluated at the chosen chamber point. -/
structure AffineEntry (av bv : ℤ) (x b y c z e : ℕ) where
  input : AffineRacah.Input
  interval : AffineRacah.Bounds input
  hx : AffineRacah.natAt input.a av bv = x
  hb : AffineRacah.natAt input.b av bv = b
  hy : AffineRacah.natAt input.i av bv = y
  hc : AffineRacah.natAt input.c av bv = c
  hz : AffineRacah.natAt input.d av bv = z
  he : AffineRacah.natAt input.j av bv = e
  evenFaces : input.EvenFaces
  nonnegative : ∀ l ∈ input.colors, 0 ≤ l.evaluate av bv
  chamber : interval.Chamber av bv
  sourceLeft : AffineRacah.TriangleAt input.a input.b input.i av bv
  sourceRight : AffineRacah.TriangleAt input.c input.d input.i av bv
  targetLeft : AffineRacah.TriangleAt input.a input.d input.j av bv
  targetRight : AffineRacah.TriangleAt input.b input.c input.j av bv
  parity : ∀ p ∈ AffineRacah.programs input interval, p.parity.SignAccepted
  balanced : ∀ p ∈ AffineRacah.programs input interval, AffineRat.Balanced p.facts
  orders : ∀ p ∈ AffineRacah.programs input interval,
    ∀ l ∈ p.facts.support, 0 ≤ l.evaluate av bv

namespace AffineEntry

def value {av bv : ℤ} {x b y c z e : ℕ} (entry : AffineEntry av bv x b y c z e)
    (A : Kˣ) : K := AffineRacah.value entry.input entry.interval A (A^av) (A^bv)

theorem native {av bv : ℤ} {x b y c z e : ℕ} (entry : AffineEntry av bv x b y c z e)
    (A : Kˣ) (hq : ∀ n, quantumFactorial A n ≠ 0)
    (hden : (A:K)^2-(A:K)^(-2:ℤ) ≠ 0)
    (hf : ∀ n : ℕ, 1 ≤ n → JonesRec.SkeinUV.balanced A n ≠ 0)
    (T : TLCat K) (hδ : T.δ ≠ 0)
    (hδA : T.δ = -((A:K)^(2:ℤ)+(A:K)^(-2:ℤ)))
    (hΔ : ∀ n, JW.Δ T.δ n ≠ 0) :
    entry.value A = FuseLocal.nativeCoefficient T hδ x b y c z e := by
  have h := AffineRacah.value_eq_native entry.input entry.interval av bv A
    entry.evenFaces entry.nonnegative entry.chamber entry.sourceLeft entry.sourceRight
    entry.targetLeft entry.targetRight hq hden entry.parity entry.balanced entry.orders hf T hδ hδA hΔ
  simpa only [value, entry.hx, entry.hb, entry.hy, entry.hc, entry.hz, entry.he] using h

end AffineEntry

/-- A finite implementation table can be extended outside its queried keys
with the already-proved integer formula. On every supplied key this uses the
actual specialized affine sum, so no global infinite table is required. -/
def affineCoefficient (A : Kˣ) (av bv : ℤ)
    (table : ∀ x b y c z e, Option (AffineEntry av bv x b y c z e))
    (x b y c z e : ℕ) : K :=
  match table x b y c z e with
  | some entry => entry.value A
  | none => IntegerRecoupling.runtimeRecouple (A:K) x b y c z e

/-- A recorded production query uses its affine expression exactly. -/
theorem affineCoefficient_hit (A : Kˣ) (av bv : ℤ)
    (table : ∀ x b y c z e, Option (AffineEntry av bv x b y c z e))
    (x b y c z e : ℕ) (entry : AffineEntry av bv x b y c z e)
    (h : table x b y c z e = some entry) :
    affineCoefficient A av bv table x b y c z e = entry.value A := by
  simp [affineCoefficient,h]

theorem affine_coefficients (A : Kˣ) (av bv : ℤ)
    (table : ∀ x b y c z e, Option (AffineEntry av bv x b y c z e))
    (hq : ∀ n, quantumFactorial A n ≠ 0)
    (hden : (A:K)^2-(A:K)^(-2:ℤ) ≠ 0)
    (hf : ∀ n : ℕ, 1 ≤ n → JonesRec.SkeinUV.balanced A n ≠ 0)
    (T : TLCat K) (hδ : T.δ ≠ 0)
    (hδA : T.δ = -((A:K)^(2:ℤ)+(A:K)^(-2:ℤ)))
    (hΔ : ∀ n, JW.Δ T.δ n ≠ 0) :
    Coefficients T hδ (affineCoefficient A av bv table) := by
  classical
  intro x b y c z e hxy hyz hbc hxe
  cases ht : table x b y c z e with
  | none =>
    simp only [affineCoefficient, ht]
    exact runtime_coefficients T hδ (A:K) (Units.ne_zero A)
      (by simpa only [zpow_ofNat] using hden) hδA hΔ x b y c z e hxy hyz hbc hxe
  | some entry =>
    simp only [affineCoefficient, ht]
    exact entry.native A hq hden hf T hδ hδA hΔ

end
end JonesRec.SkeinUV.FusionSequence
#print axioms JonesRec.SkeinUV.FusionSequence.affine_coefficients
