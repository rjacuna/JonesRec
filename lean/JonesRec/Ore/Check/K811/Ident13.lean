import JonesRec.Ore.ListPoly
import JonesRec.Ore.Check.K811.RData
import JonesRec.Ore.Check.K811.Row13

/-!
# `Â(8_11)`, row 13: the kernel checks (generated)

* `kron13`: `D · a_13 = c₀ · r_13 + c₁ · r_12(2x)` in `ℤ[x]`, where `a_13` is row 13 of `Â` at `q = 2`
  (`rowVals 2 row13`), checked at `x = 2^Kexp` with the coefficient bound (`ListPoly.kronCheck_spec`).
* `eps13`: the value of row 13 at `q = 1`, `M = 3`, mod `13` (the `ε` certificate, `EpsCert.lean`).
-/

namespace JonesRec.Ore.Check.K811

open JonesRec.Ore.ListPoly

theorem kron13 : kronCheck Kexp Dl (rowVals 2 row13) c0l (Rl 13) c1l (sigL 1 (Rs 13)) = true := by
  decide +kernel

theorem eps13 : hornerI (rowVals 1 row13) 3 % 13 = 2 := by
  decide +kernel

end JonesRec.Ore.Check.K811
