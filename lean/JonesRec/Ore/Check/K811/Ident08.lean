import JonesRec.Ore.ListPoly
import JonesRec.Ore.Check.K811.RData
import JonesRec.Ore.Check.K811.Row08

/-!
# `Â(8_11)`, row 8: the kernel checks (generated)

* `kron08`: `D · a_8 = c₀ · r_8 + c₁ · r_7(2x)` in `ℤ[x]`, where `a_8` is row 8 of `Â` at `q = 2`
  (`rowVals 2 row08`), checked at `x = 2^Kexp` with the coefficient bound (`ListPoly.kronCheck_spec`).
* `eps08`: the value of row 8 at `q = 1`, `M = 3`, mod `13` (the `ε` certificate, `EpsCert.lean`).
-/

namespace JonesRec.Ore.Check.K811

open JonesRec.Ore.ListPoly

theorem kron08 : kronCheck Kexp Dl (rowVals 2 row08) c0l (Rl 8) c1l (sigL 1 (Rs 8)) = true := by
  decide +kernel

theorem eps08 : hornerI (rowVals 1 row08) 3 % 13 = 2 := by
  decide +kernel

end JonesRec.Ore.Check.K811
