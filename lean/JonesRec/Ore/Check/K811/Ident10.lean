import JonesRec.Ore.ListPoly
import JonesRec.Ore.Check.K811.RData
import JonesRec.Ore.Check.K811.Row10

/-!
# `Â(8_11)`, row 10: the kernel checks (generated)

* `kron10`: `D · a_10 = c₀ · r_10 + c₁ · r_9(2x)` in `ℤ[x]`, where `a_10` is row 10 of `Â` at `q = 2`
  (`rowVals 2 row10`), checked at `x = 2^Kexp` with the coefficient bound (`ListPoly.kronCheck_spec`).
* `eps10`: the value of row 10 at `q = 1`, `M = 3`, mod `13` (the `ε` certificate, `EpsCert.lean`).
-/

namespace JonesRec.Ore.Check.K811

open JonesRec.Ore.ListPoly

theorem kron10 : kronCheck Kexp Dl (rowVals 2 row10) c0l (Rl 10) c1l (sigL 1 (Rs 10)) = true := by
  decide +kernel

theorem eps10 : hornerI (rowVals 1 row10) 3 % 13 = 2 := by
  decide +kernel

end JonesRec.Ore.Check.K811
