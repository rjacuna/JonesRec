import JonesRec.Ore.ListPoly
import JonesRec.Ore.Check.K811.RData
import JonesRec.Ore.Check.K811.Row06

/-!
# `Â(8_11)`, row 6: the kernel checks (generated)

* `kron06`: `D · a_6 = c₀ · r_6 + c₁ · r_5(2x)` in `ℤ[x]`, where `a_6` is row 6 of `Â` at `q = 2`
  (`rowVals 2 row06`), checked at `x = 2^Kexp` with the coefficient bound (`ListPoly.kronCheck_spec`).
* `eps06`: the value of row 6 at `q = 1`, `M = 3`, mod `13` (the `ε` certificate, `EpsCert.lean`).
-/

namespace JonesRec.Ore.Check.K811

open JonesRec.Ore.ListPoly

theorem kron06 : kronCheck Kexp Dl (rowVals 2 row06) c0l (Rl 6) c1l (sigL 1 (Rs 6)) = true := by
  decide +kernel

theorem eps06 : hornerI (rowVals 1 row06) 3 % 13 = 6 := by
  decide +kernel

end JonesRec.Ore.Check.K811
