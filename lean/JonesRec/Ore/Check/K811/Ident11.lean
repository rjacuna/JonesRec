import JonesRec.Ore.ListPoly
import JonesRec.Ore.Check.K811.RData
import JonesRec.Ore.Check.K811.Row11

/-!
# `Â(8_11)`, row 11: the kernel checks (generated)

* `kron11`: `D · a_11 = c₀ · r_11 + c₁ · r_10(2x)` in `ℤ[x]`, where `a_11` is row 11 of `Â` at `q = 2`
  (`rowVals 2 row11`), checked at `x = 2^Kexp` with the coefficient bound (`ListPoly.kronCheck_spec`).
* `eps11`: the value of row 11 at `q = 1`, `M = 3`, mod `13` (the `ε` certificate, `EpsCert.lean`).
-/

namespace JonesRec.Ore.Check.K811

open JonesRec.Ore.ListPoly

theorem kron11 : kronCheck Kexp Dl (rowVals 2 row11) c0l (Rl 11) c1l (sigL 1 (Rs 11)) = true := by
  decide +kernel

theorem eps11 : hornerI (rowVals 1 row11) 3 % 13 = 3 := by
  decide +kernel

end JonesRec.Ore.Check.K811
