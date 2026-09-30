import JonesRec.Ore.ListPoly
import JonesRec.Ore.Check.K811.RData
import JonesRec.Ore.Check.K811.Row00

/-!
# `Â(8_11)`, row 0: the kernel checks (generated)

* `kron00`: `D · a_0 = c₀ · r_0 + c₁ · r_-1(2x)` in `ℤ[x]`, where `a_0` is row 0 of `Â` at `q = 2`
  (`rowVals 2 row00`), checked at `x = 2^Kexp` with the coefficient bound (`ListPoly.kronCheck_spec`).
* `eps00`: the value of row 0 at `q = 1`, `M = 3`, mod `13` (the `ε` certificate, `EpsCert.lean`).
-/

namespace JonesRec.Ore.Check.K811

open JonesRec.Ore.ListPoly

theorem kron00 : kronCheck Kexp Dl (rowVals 2 row00) c0l (Rl 0) c1l (sigL 1 (Rs 0)) = true := by
  decide +kernel

theorem eps00 : hornerI (rowVals 1 row00) 3 % 13 = 11 := by
  decide +kernel

end JonesRec.Ore.Check.K811
