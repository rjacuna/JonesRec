import JonesRec.TL.Complete.Lift
import JonesRec.TL.MatchDagger

/-!
# Completeness, part 4: the dagger comes for free

Every TL-functor `Φ` out of `matchCat δ` intertwines the mirror of diagrams (`matchDagger`, `TL/MatchDagger.lean`)
with any dagger `D` of its target (`map_dagger`): `D.dag ∘ Φ` and `Φ.op ∘ mirror` are two TL-functors
`matchCat δ → T.opCat` (`Dagger.toFun`, `TLFun.op`, `TLFun.comp`), and two TL-functors out of `matchCat δ` are equal
(`TLFun.eq_of_gen`, `gen_eq_top`). In particular `lift` does (`lift_dagger`).

**Sources.** From this project: `TLFun`, `TLFun.op`, `TLFun.comp`, `Dagger.toFun`, `TLFun.eq_on_gen`
(`TL/Fun.lean`); `Dagger` (`TL/Dagger.lean`); `matchDagger` (`TL/MatchDagger.lean`); `lift`
(`TL/Complete/Lift.lean`).
-/

namespace JonesRec.TLC.Match

universe u
variable {K : Type*} [Field K]

/-- **Every TL-functor out of `matchCat δ` intertwines the mirror with any dagger of the target.** -/
theorem map_dagger {δ : K} {T : TLCat.{u} K} (Φ : TLFun (matchCat δ) T) (D : TLCat.Dagger T) {n m : ℕ}
    (x : (matchCat δ).Hom n m) : D.dag (Φ.F n m x) = Φ.F m n ((matchDagger δ).dag x) :=
  TLFun.eq_on_gen (D.toFun.comp Φ) (Φ.op.comp (matchDagger δ).toFun) (by rw [gen_eq_top]; trivial)

/-- `lift` intertwines the mirror of diagrams with any dagger of the target. -/
theorem lift_dagger {δ : K} {T : TLCat.{u} K} (hT : T.δ = δ) (D : TLCat.Dagger T) {n m : ℕ}
    (x : (matchCat δ).Hom n m) : D.dag ((lift hT).F n m x) = (lift hT).F m n ((matchDagger δ).dag x) :=
  map_dagger (lift hT) D x

end JonesRec.TLC.Match
