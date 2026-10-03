import JonesRec.Ore.Native.WitFast

/-! Assemble independently checked modular source rows without reducing all
symbolic source coefficients in a single kernel computation. -/
namespace JonesRec.Ore.Native
open JonesRec.Ore.Sys

theorem redLists_eq_of_rows {p n : ℕ} (r : ℕ → List ℤ)
    (reduced : List (List (ZMod p)))
    (hlen : reduced.length = n + 1)
    (hrow : ∀ i ≤ n, (r i).map (Int.cast : ℤ → ZMod p) = reduced.getD i []) :
    redLists p r n = reduced := by
  apply List.ext_getElem
  · simpa only [redLists, List.length_map, List.length_range] using hlen.symm
  · intro i hi hj
    have hb : i < n + 1 := by
      simpa only [redLists, List.length_map, List.length_range] using hi
    rw [← List.getD_eq_getElem _ _ hi, ← List.getD_eq_getElem _ _ hj]
    change ((List.range (n + 1)).map fun l =>
      (r l).map (Int.cast : ℤ → ZMod p)).getD i [] = reduced.getD i []
    rw [getD_range_map _ _ hb]
    exact hrow i (by omega)

end JonesRec.Ore.Native
#print axioms JonesRec.Ore.Native.redLists_eq_of_rows
