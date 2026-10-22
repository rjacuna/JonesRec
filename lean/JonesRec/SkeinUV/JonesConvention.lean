import JonesRec.TL.KLJonesIndep

/-! Reuse the existing certified Jones engine and its framing convention.

`TLCat.jonesP_eq_klJonesP_any` already identifies the engine with the framed,
quantum-dimension-normalized categorical invariant, for every valid plat.
No knot number, preferred handedness or preselected output polynomial occurs
here. A different valid input describes its own invariant. An additional
integer framing multiplies both interpretations by the same coloured twist.

The coloured twist is `(-1)^n A^(n^2+2n)`. This should not be confused with
the fundamental-strand factor `(-A^3)` in the uncoloured U/V source diagrams.
This file does not certify an external interpreter or its tuple indexing.
-/
namespace JonesRec.SkeinUV.JonesConvention
open JonesRec.TLC JonesRec.Engine.Plat
noncomputable section
universe u
variable {K : Type*} [Field K]

/-- The coloured twist already used by the Jones engine, as a unit. -/
def twist (A : Kˣ) (n : ℕ) : Kˣ := (-1)^n*A^(n^2+2*n)

/-- The existing normalization, displayed with the categorical bracket.
This is an application of the certified engine theorem, not a literature
assumption or a new per-knot normalization check. -/
theorem engine_bracket (T : TLCat.{u} K) (A : Kˣ)
    (hδ : T.δ = -((A:K)^(2:ℤ)+(A:K)^(-2:ℤ)))
    (P : JonesRec.Engine.Plat) (hP : IsPlat P) (n : ℕ)
    (hq : ∀ k, 1≤k → k≤2*P.b*n+2 → Engine.qint (A:K) k≠0) :
    EngineP.jones (A:K) P n =
      ((twist A n)^(-platWrithe P):Kˣ) * T.platBracket (A:K) n P / JW.Δ T.δ n := by
  rw [T.jonesP_eq_klJonesP_any (A:K) (Units.ne_zero A) hδ P hP n hq]
  simp only [TLCat.klJonesP,twist,Units.val_zpow_eq_zpow_val,
    Units.val_mul,Units.val_pow_eq_pow_val,Units.val_neg,Units.val_one]

/-- An arbitrary additional framing uses the same convention on the engine
and categorical sides. The input plat, including its handedness, is arbitrary. -/
theorem engine_framed (T : TLCat.{u} K) (A : Kˣ)
    (hδ : T.δ = -((A:K)^(2:ℤ)+(A:K)^(-2:ℤ)))
    (P : JonesRec.Engine.Plat) (hP : IsPlat P) (n : ℕ)
    (hq : ∀ k, 1≤k → k≤2*P.b*n+2 → Engine.qint (A:K) k≠0)
    (framing : ℤ) :
    (((twist A n)^framing:Kˣ):K) * EngineP.jones (A:K) P n =
      (((twist A n)^framing:Kˣ):K) * T.klJonesP (A:K) n P := by
  rw [T.jonesP_eq_klJonesP_any (A:K) (Units.ne_zero A) hδ P hP n hq]

end
end JonesRec.SkeinUV.JonesConvention
#print axioms JonesRec.SkeinUV.JonesConvention.engine_bracket
#print axioms JonesRec.SkeinUV.JonesConvention.engine_framed
