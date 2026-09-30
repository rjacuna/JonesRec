import JonesRec.Ore.ListPoly
import JonesRec.Ore.Check.K811.RData
import JonesRec.Ore.Check.K811.Row03

/-!
# `Â(8_11)`, row 3: the kernel checks (generated)

* `kron03`: `D · a_3 = c₀ · r_3 + c₁ · r_2(2x)` in `ℤ[x]`, where `a_3` is row 3 of `Â` at `q = 2`
  (`rowVals 2 row03`), checked at `x = 2^Kexp` with the coefficient bound (`ListPoly.kronCheck_spec`).
* `eps03`: the value of row 3 at `q = 1`, `M = 3`, mod `13` (the `ε` certificate, `EpsCert.lean`).
-/

namespace JonesRec.Ore.Check.K811

open JonesRec.Ore.ListPoly

theorem kron03 : kronCheck Kexp Dl (rowVals 2 row03) c0l (Rl 3) c1l (sigL 1 (Rs 3)) = true := by
  decide +kernel

theorem eps03 : hornerI (rowVals 1 row03) 3 % 13 = 3 := by
  decide +kernel

end JonesRec.Ore.Check.K811
