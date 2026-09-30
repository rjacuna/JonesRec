import JonesRec.Ore.ListPoly
import JonesRec.Ore.Check.K811.RData
import JonesRec.Ore.Check.K811.Row01

/-!
# `Â(8_11)`, row 1: the kernel checks (generated)

* `kron01`: `D · a_1 = c₀ · r_1 + c₁ · r_0(2x)` in `ℤ[x]`, where `a_1` is row 1 of `Â` at `q = 2`
  (`rowVals 2 row01`), checked at `x = 2^Kexp` with the coefficient bound (`ListPoly.kronCheck_spec`).
* `eps01`: the value of row 1 at `q = 1`, `M = 3`, mod `13` (the `ε` certificate, `EpsCert.lean`).
-/

namespace JonesRec.Ore.Check.K811

open JonesRec.Ore.ListPoly

theorem kron01 : kronCheck Kexp Dl (rowVals 2 row01) c0l (Rl 1) c1l (sigL 1 (Rs 1)) = true := by
  decide +kernel

theorem eps01 : hornerI (rowVals 1 row01) 3 % 13 = 3 := by
  decide +kernel

end JonesRec.Ore.Check.K811
