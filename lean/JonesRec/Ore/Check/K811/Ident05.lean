import JonesRec.Ore.ListPoly
import JonesRec.Ore.Check.K811.RData
import JonesRec.Ore.Check.K811.Row05

/-!
# `Â(8_11)`, row 5: the kernel checks (generated)

* `kron05`: `D · a_5 = c₀ · r_5 + c₁ · r_4(2x)` in `ℤ[x]`, where `a_5` is row 5 of `Â` at `q = 2`
  (`rowVals 2 row05`), checked at `x = 2^Kexp` with the coefficient bound (`ListPoly.kronCheck_spec`).
* `eps05`: the value of row 5 at `q = 1`, `M = 3`, mod `13` (the `ε` certificate, `EpsCert.lean`).
-/

namespace JonesRec.Ore.Check.K811

open JonesRec.Ore.ListPoly

theorem kron05 : kronCheck Kexp Dl (rowVals 2 row05) c0l (Rl 5) c1l (sigL 1 (Rs 5)) = true := by
  decide +kernel

theorem eps05 : hornerI (rowVals 1 row05) 3 % 13 = 10 := by
  decide +kernel

end JonesRec.Ore.Check.K811
