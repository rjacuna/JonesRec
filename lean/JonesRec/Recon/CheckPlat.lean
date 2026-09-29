import JonesRec.Recon.Le.WindowP
import JonesRec.Recon.Plat.Bound
import JonesRec.Recon.CoeffLinP

/-!
# Fixed-input evaluation of the plat scope, window and bound definitions (NOT part of the library build)

The plat analogue of `CheckMStrand.lean`.  For a plat on `2b` strands (route `plat`, the two-bridge 4-plat, and
route `plat2b`, a `2b`-plat with any non-crossing cups and caps), `skein/modjones.py` decides the scope of a run,
its interpolation window, its point filter and its number of primes from Python mirrors of Lean definitions.
`skein/test_plat_cert.py` (`test_check_plat`) runs this file with `lean` and compares every record with those
mirrors:

| Lean | Python (`skein/modjones.py`) |
|---|---|
| `decide (IsPlat P)`, `decide (IsPlatKnot P)` (`Engine/Plat/Data.lean`) | `is_plat` (the test's mirror, from `plat_cup_plan`), `is_plat_knot` |
| `decide (PlatParity P)` (`Recon/Plat/Twist.lean`) | `wr + anti + len(plat_eword) + 1` even |
| `platWrithe P`, `platAnti P`, `loopsBT P` (`Engine/Plat/Data.lean`) | `plat_writhe_general`, `plat_anti`, `loops_bt` |
| `(Eword P).length` (`Recon/Plat/Word.lean`) | `len(plat_eword(bottom, top, L))` |
| `platSA P`, `platSB P` (`Recon/Le/StatesP.lean`) | `plat_sA`, `plat_sB` |
| `leLoP`, `leHiP` (`Recon/Le/BandP.lean`), `qLoP`, `qHiP` (`Recon/Le/WindowP.lean`) | `le_window_p`, `le_window_q` |
| `jonesRadiusP P n` (`Recon/Plat/Bound.lean`) | `plat_radius`, and `crude_window_p` from it |
| `platGenOrder P.b n` (`Engine/Plat/Algorithm.lean`) | `lean_generic_K(n, b)` |
| `Nat.log2 (2 * jonesCoeffBoundCrudeP P n)` (`Recon/Plat/Bound.lean`) | `lean_coeff_bound_p(..., 'crude')` |
| `Nat.log2 (2 * jonesCoeffBoundLinP P n)` (`Recon/CoeffLinP.lean`) | `lean_coeff_bound_p(..., 'lin')` |

The plats are `4_1`, `5_2`, `6_1`, `7_7`, `8_9` as the stored 4-plats of `out/` and `out/ladder/` (standard cups
and caps `(1, 2)(3, 4)`), `9_42` as its stored 6-plat, `8_5` as the nested 6-plat `Plat.ofBraid 3 w` of its stored
3-braid, the two-component 6-plat of `Engine/Plat/Data.lean`, and a 4-plat whose bottom pairing `(1, 3)(2, 4)`
crosses (refused by `IsPlat`: only the two scope flags are compared there); the colours are `n ∈ {0, 1, 2, 5, 9}`.
On the knots the scope flags and the parity are also proved by `decide +kernel` (`checkPlat_scope_*`), the form in
which a certified run discharges `IsPlatKnot P ∧ PlatParity P`.  The records are evaluated by `#eval`: `platSA` and
`platSB` re-enter their state closure once per e-smoothed letter and layer, which stays fast on these short words.
Like `CheckMStrand.lean`, the file is kept out of the library build so that `lake build` stays proofs only.
-/

namespace JonesRec.Recon.Le

open JonesRec.Engine JonesRec.Engine.Plat

/-- The colours of the records. -/
def platColours : List ℕ := [0, 1, 2, 5, 9]

/-- The standard cups (and caps) of a 4-plat, `(1, 2)(3, 4)`. -/
def std4 : List (ℕ × ℕ) := [(1, 2), (3, 4)]

/-- One record for the plat `P`: `b`, the word, the pairings, `IsPlat`, `IsPlatKnot`, `PlatParity`, `platWrithe`,
`platAnti`, `loopsBT`, `|Eword|`, `platSA`, `platSB`, and per colour `n` the tuple `(n, leLoP, leHiP, qLoP, qHiP,
jonesRadiusP, platGenOrder P.b n, Nat.log2 (2 * jonesCoeffBoundCrudeP), Nat.log2 (2 * jonesCoeffBoundLinP))`: the
crude bound of stage C1 and the sharp bound of stage C2 (`Recon/SharpSoundP.lean`). -/
def platRecord (P : Plat) :=
  (P.b, P.word, P.bot, P.top, decide (IsPlat P), decide (IsPlatKnot P), decide (PlatParity P), platWrithe P,
    platAnti P, loopsBT P, (Eword P).length, platSA P, platSB P,
    platColours.map fun n => (n, leLoP P n, leHiP P n, qLoP P n, qHiP P n, jonesRadiusP P n, platGenOrder P.b n,
      Nat.log2 (2 * jonesCoeffBoundCrudeP P n), Nat.log2 (2 * jonesCoeffBoundLinP P n)))

/-- `4_1`, the stored 4-plat. -/
def p4_1 : Plat := ⟨2, [2, 2, -1, 2], std4, std4⟩
/-- `5_2`, the stored 4-plat. -/
def p5_2 : Plat := ⟨2, [2, 2, -1, -1, 2], std4, std4⟩
/-- `6_1`, the stored 4-plat. -/
def p6_1 : Plat := ⟨2, [2, 2, 2, 2, -1, 2], std4, std4⟩
/-- `7_7`, the stored 4-plat. -/
def p7_7 : Plat := ⟨2, [2, 2, -1, 2, -1, 2, 2], std4, std4⟩
/-- `8_9`, the stored 4-plat. -/
def p8_9 : Plat := ⟨2, [2, 2, 2, -1, 2, -1, -1, 2], std4, std4⟩
/-- `9_42`, the stored 6-plat. -/
def p9_42 : Plat := ⟨3, [1, -4, -3, 5, -3, -4, -4, 3, -2], [(1, 4), (2, 3), (5, 6)], [(1, 2), (3, 4), (5, 6)]⟩
/-- `8_5`, the nested 6-plat of its stored 3-braid. -/
def p8_5n : Plat := Plat.ofBraid 3 [-1, 2, 2, 2, -1, 2, 2, 2]
/-- A two-component 6-plat. -/
def pLink : Plat := ⟨3, [-1, 5], [(1, 4), (2, 3), (5, 6)], [(1, 4), (2, 3), (5, 6)]⟩
/-- A 4-plat whose bottom pairing crosses. -/
def pCross : Plat := ⟨2, [2], [(1, 3), (2, 4)], std4⟩

theorem checkPlat_scope_4_1 : IsPlatKnot p4_1 ∧ PlatParity p4_1 := by decide +kernel
theorem checkPlat_scope_5_2 : IsPlatKnot p5_2 ∧ PlatParity p5_2 := by decide +kernel
theorem checkPlat_scope_6_1 : IsPlatKnot p6_1 ∧ PlatParity p6_1 := by decide +kernel
theorem checkPlat_scope_7_7 : IsPlatKnot p7_7 ∧ PlatParity p7_7 := by decide +kernel
theorem checkPlat_scope_8_9 : IsPlatKnot p8_9 ∧ PlatParity p8_9 := by decide +kernel
theorem checkPlat_scope_9_42 : IsPlatKnot p9_42 ∧ PlatParity p9_42 := by decide +kernel
theorem checkPlat_scope_8_5n : IsPlatKnot p8_5n ∧ PlatParity p8_5n := by decide +kernel
theorem checkPlat_link : IsPlat pLink ∧ ¬ IsPlatKnot pLink := by decide +kernel
theorem checkPlat_cross : ¬ IsPlat pCross := by decide +kernel

end JonesRec.Recon.Le

open JonesRec.Recon.Le

#eval ("4_1", platRecord p4_1)
#eval ("5_2", platRecord p5_2)
#eval ("6_1", platRecord p6_1)
#eval ("7_7", platRecord p7_7)
#eval ("8_9", platRecord p8_9)
#eval ("9_42", platRecord p9_42)
#eval ("8_5n", platRecord p8_5n)
#eval ("link", platRecord pLink)
#eval ("cross", platRecord pCross)

#print axioms JonesRec.Recon.Le.checkPlat_scope_9_42
#print axioms JonesRec.Recon.Le.checkPlat_cross
