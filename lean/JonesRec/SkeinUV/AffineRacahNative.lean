import JonesRec.SkeinUV.AffineRacahGuards
import JonesRec.SkeinUV.FuseLocalScalar

/-! Full affine Racah sum linked to the native TL recoupling coefficient. -/
namespace JonesRec.SkeinUV.AffineRacah
variable {K : Type*} [Field K]

theorem value_eq_native (s : Input) (r : Bounds s) (a b : ℤ) (A : Kˣ)
    (he : s.EvenFaces) (hn : ∀ l ∈ s.colors, 0 ≤ l.evaluate a b)
    (hch : r.Chamber a b)
    (ht1 : TriangleAt s.a s.b s.i a b) (ht2 : TriangleAt s.c s.d s.i a b)
    (ht3 : TriangleAt s.a s.d s.j a b) (ht4 : TriangleAt s.b s.c s.j a b)
    (hq : ∀ n, quantumFactorial A n ≠ 0)
    (hden : (A:K)^2-(A:K)^(-2:ℤ) ≠ 0)
    (hpar : ∀ p ∈ programs s r, p.parity.SignAccepted)
    (hbal : ∀ p ∈ programs s r, AffineRat.Balanced p.facts)
    (horders : ∀ p ∈ programs s r, ∀ l ∈ p.facts.support, 0 ≤ l.evaluate a b)
    (hf : ∀ n : ℕ, 1 ≤ n → balanced A n ≠ 0)
    (T : TLC.TLCat K) (hδ : T.δ ≠ 0)
    (hδA : T.δ = -((A:K)^(2:ℤ)+(A:K)^(-2:ℤ)))
    (hΔ : ∀ n, JW.Δ T.δ n ≠ 0) :
    value s r A (A^a) (A^b) = FuseLocal.nativeCoefficient T hδ
      (natAt s.a a b) (natAt s.b a b) (natAt s.i a b)
      (natAt s.c a b) (natAt s.d a b) (natAt s.j a b) := by
  classical
  rw [value_specialize s r a b A he hn hch ht1 ht2 ht3 ht4 hq hden hpar hbal horders hf]
  apply Eq.symm
  apply FuseLocal.nativeCoefficient_eq_engine T hδ (A:K) (Units.ne_zero A)
    (by simpa only [zpow_ofNat] using hden) hδA hΔ
  all_goals
    dsimp only [TLC.TLCat.Adm]
    rw [← Engine.adm_iff]
  · exact triangle_adm _ _ _ a b ht1
  · exact triangle_adm _ _ _ a b ht2
  · exact triangle_adm _ _ _ a b ht3
  · exact triangle_adm _ _ _ a b ht4

end JonesRec.SkeinUV.AffineRacah
#print axioms JonesRec.SkeinUV.AffineRacah.value_eq_native
