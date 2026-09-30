import JonesRec.Ore.ListPoly
import JonesRec.Ore.Check.K811.RData
import JonesRec.Ore.Check.K811.Row07

/-!
# `Â(8_11)`, row 7: the kernel checks (generated)

* `kron07`: `D · a_7 = c₀ · r_7 + c₁ · r_6(2x)` in `ℤ[x]`, where `a_7` is row 7 of `Â` at `q = 2`
  (`rowVals 2 row07`), checked at `x = 2^Kexp` with the coefficient bound (`ListPoly.kronCheck_spec`).
* `eps07`: the value of row 7 at `q = 1`, `M = 3`, mod `13` (the `ε` certificate, `EpsCert.lean`).
-/

namespace JonesRec.Ore.Check.K811

open JonesRec.Ore.ListPoly

theorem kron07 : kronCheck Kexp Dl (rowVals 2 row07) c0l (Rl 7) c1l (sigL 1 (Rs 7)) = true := by
  decide +kernel

theorem eps07 : hornerI (rowVals 1 row07) 3 % 13 = 7 := by
  decide +kernel

end JonesRec.Ore.Check.K811
