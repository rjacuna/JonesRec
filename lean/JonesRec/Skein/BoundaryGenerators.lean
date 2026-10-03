import JonesRec.Skein.BoundaryChannel
import JonesRec.TL.BraidRep

/-! Actual first- and last-pair loops on the three-cable boundary model.
The geometric names X/Y for a particular exterior must be bound separately.
These loop diagrams retain all fusion channels. -/
namespace JonesRec.Skein
open JonesRec.TLC
universe u
variable {K : Type*} [Field K]

noncomputable def firstPairLoop (T : TLCat.{u} K) (A : K) (n : ℕ) :
    T.End (n + n + n) := T.wrn n (bareEncircling T A (n + n))

/-- Actual first-pair loop eigenvalue on the y-tree, derived from genuine
loop-through-fusion geometry. No diagonality assumption is supplied. -/
theorem firstPairLoop_vY (T : TLCat.{u} K) (D : TLCat.Dagger T)
    (A : K) (hA : A ≠ 0) (h4 : A ^ (2 : ℤ) - A ^ (-2 : ℤ) ≠ 0)
    (hδ : TLCat.HδB T A) (hδ0 : T.δ ≠ 0) (n j c : ℕ)
    (hΔ : ∀ k ≤ c + 1, JW.Δ T.δ k ≠ 0)
    (hq : ∀ i, 1 ≤ i → i ≤ c + 2 → Engine.qint A i ≠ 0) :
    T.comp (firstPairLoop T A n) (T.vY n n j c) =
      (-Engine.casimir A c) • T.vY n n j c := by
  unfold firstPairLoop TLCat.vY
  rw [← T.comp_assoc, ← T.wrn_comp,
    bareEncircling_Vg T D A hA h4 hδ hδ0 n n c hΔ hq,
    T.wrn_smul, T.comp_smul_left]

/-- The framed conjugated-pair loop: both crossings are retained explicitly,
so no preferred-longitude/framing conversion is hidden in this definition. -/
noncomputable def braidedPairLoop (T : TLCat.{u} K) (hδ0 : T.δ ≠ 0)
    (A : K) (n : ℕ) : T.End (n + n + n) :=
  T.comp (T.cross A n (-1))
    (T.comp (lastPairLoop T hδ0 A n) (T.cross A n 1))

#print axioms firstPairLoop_vY
end JonesRec.Skein
