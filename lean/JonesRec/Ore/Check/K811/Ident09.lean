import JonesRec.Ore.ListPoly
import JonesRec.Ore.Check.K811.RData
import JonesRec.Ore.Check.K811.Row09

/-!
# `Â(8_11)`, row 9: the kernel checks (generated)

* `kron09`: `D · a_9 = c₀ · r_9 + c₁ · r_8(2x)` in `ℤ[x]`, where `a_9` is row 9 of `Â` at `q = 2`
  (`rowVals 2 row09`), checked at `x = 2^Kexp` with the coefficient bound (`ListPoly.kronCheck_spec`).
* `eps09`: the value of row 9 at `q = 1`, `M = 3`, mod `13` (the `ε` certificate, `EpsCert.lean`).
-/

namespace JonesRec.Ore.Check.K811

open JonesRec.Ore.ListPoly

theorem kron09 : kronCheck Kexp Dl (rowVals 2 row09) c0l (Rl 9) c1l (sigL 1 (Rs 9)) = true := by
  decide +kernel

theorem eps09 : hornerI (rowVals 1 row09) 3 % 13 = 11 := by
  decide +kernel

end JonesRec.Ore.Check.K811
