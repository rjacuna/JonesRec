import JonesRec.SkeinUV.AffineExport
import JonesRec.SkeinUV.AffineFusion

/-! Strict lookup for certified affine production coefficients. Missing data
returns `none`; there is no integer-formula fallback in this interface. -/
namespace JonesRec.SkeinUV.FusionSequence
open RationalReplay RationalReplay.Wire
noncomputable section
variable {K : Type*} [Field K]

structure ExportEntry (av bv : ℤ) (x b y c z e : ℕ) extends AffineEntry av bv x b y c z e where
  certificate : Certificate
  checked : certificate.checkAgainst (AffineExpression.racah input interval)=true

namespace ExportEntry

def report {av bv : ℤ} {x b y c z e : ℕ} (entry : ExportEntry av bv x b y c z e)
    (f : ℚ →+* K) (A : Kˣ) : K :=
  entry.certificate.report.decode.eval (evalPoly f A (A^av) (A^bv))

theorem native {av bv : ℤ} {x b y c z e : ℕ} (entry : ExportEntry av bv x b y c z e)
    (f : ℚ →+* K) (A : Kˣ)
    (hr : entry.certificate.RegularAt (evalPoly f A (A^av) (A^bv)))
    (hq : ∀ n, quantumFactorial A n ≠ 0)
    (hden : (A:K)^2-(A:K)^(-2:ℤ) ≠ 0)
    (hf : ∀ n : ℕ, 1 ≤ n → balanced A n ≠ 0)
    (T : TLC.TLCat K) (hδ : T.δ ≠ 0)
    (hδA : T.δ = -((A:K)^(2:ℤ)+(A:K)^(-2:ℤ)))
    (hΔ : ∀ n, JW.Δ T.δ n ≠ 0) :
    entry.report f A = FuseLocal.nativeCoefficient T hδ x b y c z e := by
  have h := AffineExport.checked_racah entry.certificate entry.input entry.interval
    f A (A^av) (A^bv) entry.checked hr
  exact h.trans (entry.toAffineEntry.native A hq hden hf T hδ hδA hΔ)
end ExportEntry

def exportedCoefficient (f : ℚ →+* K) (A : Kˣ) (av bv : ℤ)
    (table : ∀ x b y c z e, Option (ExportEntry av bv x b y c z e))
    (x b y c z e : ℕ) : Option K :=
  (table x b y c z e).map (fun entry => entry.report f A)

theorem exportedCoefficient_missing (f : ℚ →+* K) (A : Kˣ) (av bv : ℤ)
    (table : ∀ x b y c z e, Option (ExportEntry av bv x b y c z e))
    (x b y c z e : ℕ) (h : table x b y c z e=none) :
    exportedCoefficient f A av bv table x b y c z e=none := by
  simp [exportedCoefficient,h]

theorem exportedCoefficient_hit (f : ℚ →+* K) (A : Kˣ) (av bv : ℤ)
    (table : ∀ x b y c z e, Option (ExportEntry av bv x b y c z e))
    (x b y c z e : ℕ) (entry : ExportEntry av bv x b y c z e)
    (h : table x b y c z e=some entry) :
    exportedCoefficient f A av bv table x b y c z e=some (entry.report f A) := by
  simp [exportedCoefficient,h]

end
end JonesRec.SkeinUV.FusionSequence
#print axioms JonesRec.SkeinUV.FusionSequence.ExportEntry.native
