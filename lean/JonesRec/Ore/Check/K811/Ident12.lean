import JonesRec.Ore.ListPoly
import JonesRec.Ore.Check.K811.RData
import JonesRec.Ore.Check.K811.Row12

/-!
# `Â(8_11)`, row 12: the kernel checks (generated)

* `kron12`: `D · a_12 = c₀ · r_12 + c₁ · r_11(2x)` in `ℤ[x]`, where `a_12` is row 12 of `Â` at `q = 2`
  (`rowVals 2 row12`), checked at `x = 2^Kexp` with the coefficient bound (`ListPoly.kronCheck_spec`).
* `eps12`: the value of row 12 at `q = 1`, `M = 3`, mod `13` (the `ε` certificate, `EpsCert.lean`).
-/

namespace JonesRec.Ore.Check.K811

open JonesRec.Ore.ListPoly

theorem kron12 : kronCheck Kexp Dl (rowVals 2 row12) c0l (Rl 12) c1l (sigL 1 (Rs 12)) = true := by
  decide +kernel

theorem eps12 : hornerI (rowVals 1 row12) 3 % 13 = 9 := by
  decide +kernel

end JonesRec.Ore.Check.K811
