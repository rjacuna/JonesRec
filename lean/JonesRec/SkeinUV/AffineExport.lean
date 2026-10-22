import JonesRec.SkeinUV.AffineCertificate

/-! Producer-facing export theorems. Successful finite checks bind the actual
reported rational function to independently reconstructed source formulas.
Poles are explicitly excluded at specialization, including poles of reported
intermediates; removable singularities are not silently assigned a value. -/
namespace JonesRec.SkeinUV.AffineNorm
@[ext] theorem Program.ext {p q : Program} (hf : p.facts=q.facts) (hp : p.parity=q.parity) : p=q := by
  cases p; cases q; cases hf; cases hp; rfl
end JonesRec.SkeinUV.AffineNorm

namespace JonesRec.SkeinUV.AffineExport
open RationalReplay RationalReplay.Wire
variable {K : Type*} [Field K]

theorem checked_counter (c : Certificate) (p : AffineNorm.Program)
    (f : ℚ →+* K) (A u v : Kˣ)
    (hc : c.checkAgainst (AffineExpression.counter p)=true)
    (hr : c.RegularAt (evalPoly f A u v)) :
    c.report.decode.eval (evalPoly f A u v)=p.generic A u v := by
  rw [c.checked_expression _ _ hc hr,AffineExpression.eval_counter]

theorem checked_racah (c : Certificate) (s : AffineRacah.Input) (r : AffineRacah.Bounds s)
    (f : ℚ →+* K) (A u v : Kˣ)
    (hc : c.checkAgainst (AffineExpression.racah s r)=true)
    (hr : c.RegularAt (evalPoly f A u v)) :
    c.report.decode.eval (evalPoly f A u v)=AffineRacah.value s r A u v := by
  rw [c.checked_expression _ _ hc hr,AffineExpression.eval_racah]

/-- Composing the finite export check with the native recoupling theorem
introduces no premise equating the reported value to a desired coefficient. -/
theorem checked_native (c : Certificate) (s : AffineRacah.Input) (r : AffineRacah.Bounds s)
    (f : ℚ →+* K) (a b : ℤ) (A : Kˣ)
    (hc : c.checkAgainst (AffineExpression.racah s r)=true)
    (hr : c.RegularAt (evalPoly f A (A^a) (A^b)))
    (he : s.EvenFaces) (hn : ∀ l ∈ s.colors, 0 ≤ l.evaluate a b)
    (hch : r.Chamber a b)
    (ht1 : AffineRacah.TriangleAt s.a s.b s.i a b)
    (ht2 : AffineRacah.TriangleAt s.c s.d s.i a b)
    (ht3 : AffineRacah.TriangleAt s.a s.d s.j a b)
    (ht4 : AffineRacah.TriangleAt s.b s.c s.j a b)
    (hq : ∀ n, quantumFactorial A n ≠ 0)
    (hden : (A:K)^2-(A:K)^(-2:ℤ) ≠ 0)
    (hpar : ∀ p ∈ AffineRacah.programs s r, p.parity.SignAccepted)
    (hbal : ∀ p ∈ AffineRacah.programs s r, AffineRat.Balanced p.facts)
    (horders : ∀ p ∈ AffineRacah.programs s r, ∀ l ∈ p.facts.support, 0 ≤ l.evaluate a b)
    (hf : ∀ n : ℕ, 1 ≤ n → balanced A n ≠ 0)
    (T : TLC.TLCat K) (hδ : T.δ ≠ 0)
    (hδA : T.δ = -((A:K)^(2:ℤ)+(A:K)^(-2:ℤ)))
    (hΔ : ∀ n, JW.Δ T.δ n ≠ 0) :
    c.report.decode.eval (evalPoly f A (A^a) (A^b)) =
      FuseLocal.nativeCoefficient T hδ
        (AffineRacah.natAt s.a a b) (AffineRacah.natAt s.b a b) (AffineRacah.natAt s.i a b)
        (AffineRacah.natAt s.c a b) (AffineRacah.natAt s.d a b) (AffineRacah.natAt s.j a b) := by
  rw [checked_racah c s r f A (A^a) (A^b) hc hr]
  exact AffineRacah.value_eq_native s r a b A he hn hch ht1 ht2 ht3 ht4 hq hden
    hpar hbal horders hf T hδ hδA hΔ

end JonesRec.SkeinUV.AffineExport
#print axioms JonesRec.SkeinUV.AffineExport.checked_native
