import JonesRec.Ore.ListPoly
import JonesRec.Ore.Check.K811.Row00
import JonesRec.Ore.Check.K811.Row01
import JonesRec.Ore.Check.K811.Row02
import JonesRec.Ore.Check.K811.Row03
import JonesRec.Ore.Check.K811.Row04
import JonesRec.Ore.Check.K811.Row05
import JonesRec.Ore.Check.K811.Row06
import JonesRec.Ore.Check.K811.Row07
import JonesRec.Ore.Check.K811.Row08
import JonesRec.Ore.Check.K811.Row09
import JonesRec.Ore.Check.K811.Row10
import JonesRec.Ore.Check.K811.Row11
import JonesRec.Ore.Check.K811.Row12
import JonesRec.Ore.Check.K811.Row13

/-!
# `Â(8_11)` as an element of `Dq`

`Ahat = ∑_b E^b · a_b(q, x)` with `a_b = rowZ (rows b) ∈ ℤ[q][x]` (`JonesRec/Ore/ListPoly.lean`; the rows are the
generated files `Row00.lean`, …, `Row13.lean`).  It is `q^140` times the operator stored in
`out/qholo/8_11_ahat.json` (whose `q`-exponents start at `-140`), so every coefficient is a polynomial in `q` and
`x` with integer coefficients (`IntCoeffs`), and its specialisation at `q = 2` is the operator `Â₂` of
`aj/certify_minimal.py` (`coeffs_at`, which uses the same normalisation).  A nonzero scalar `q^140` changes neither
the annihilated sequences nor the right factors.
-/

namespace JonesRec.Ore.Check.K811

open JonesRec.Ore JonesRec.Ore.ListPoly

/-- The fourteen rows of `Â(8_11)`: row `b` is the coefficient of `E^b`. -/
noncomputable def rows : List (ℕ × List (ℕ × List ℤ)) := [row00, row01, row02, row03, row04, row05, row06, row07, row08, row09, row10, row11, row12, row13]

/-- **`Â(8_11)`**, the reconstructed candidate operator with integral coefficients.
Its all-index annihilation of the colored Jones sequence is a separate obligation. -/
noncomputable def Ahat : {A : Dq // IntCoeffs A} := ⟨opQ rows 0, intCoeffs_opQ rows⟩

lemma rows_length : rows.length = 14 := rfl

lemma rows_getD_of_le {j : ℕ} (hj : 14 ≤ j) : rows.getD j (0, []) = (0, []) :=
  List.getD_eq_default _ _ (by rw [rows_length]; exact hj)

end JonesRec.Ore.Check.K811
