import JonesRec.Ore.ListPoly
import JonesRec.Ore.Check.K811.RData
import JonesRec.Ore.Check.K811.Row02

/-!
# `Â(8_11)`, row 2: the kernel checks (generated)

* `kron02`: `D · a_2 = c₀ · r_2 + c₁ · r_1(2x)` in `ℤ[x]`, where `a_2` is row 2 of `Â` at `q = 2`
  (`rowVals 2 row02`), checked at `x = 2^Kexp` with the coefficient bound (`ListPoly.kronCheck_spec`).
* `eps02`: the value of row 2 at `q = 1`, `M = 3`, mod `13` (the `ε` certificate, `EpsCert.lean`).
-/

namespace JonesRec.Ore.Check.K811

open JonesRec.Ore.ListPoly

theorem kron02 : kronCheck Kexp Dl (rowVals 2 row02) c0l (Rl 2) c1l (sigL 1 (Rs 2)) = true := by
  decide +kernel

theorem eps02 : hornerI (rowVals 1 row02) 3 % 13 = 6 := by
  decide +kernel

end JonesRec.Ore.Check.K811
