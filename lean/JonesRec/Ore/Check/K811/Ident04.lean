import JonesRec.Ore.ListPoly
import JonesRec.Ore.Check.K811.RData
import JonesRec.Ore.Check.K811.Row04

/-!
# `Â(8_11)`, row 4: the kernel checks (generated)

* `kron04`: `D · a_4 = c₀ · r_4 + c₁ · r_3(2x)` in `ℤ[x]`, where `a_4` is row 4 of `Â` at `q = 2`
  (`rowVals 2 row04`), checked at `x = 2^Kexp` with the coefficient bound (`ListPoly.kronCheck_spec`).
* `eps04`: the value of row 4 at `q = 1`, `M = 3`, mod `13` (the `ε` certificate, `EpsCert.lean`).
-/

namespace JonesRec.Ore.Check.K811

open JonesRec.Ore.ListPoly

theorem kron04 : kronCheck Kexp Dl (rowVals 2 row04) c0l (Rl 4) c1l (sigL 1 (Rs 4)) = true := by
  decide +kernel

theorem eps04 : hornerI (rowVals 1 row04) 3 % 13 = 3 := by
  decide +kernel

end JonesRec.Ore.Check.K811
