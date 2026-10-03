import JonesRec.Ore.Sys.TwoStepDivisibility

namespace JonesRec.Ore.DCurv
open Polynomial Matrix

/-- A companion row has only its subdiagonal and terminal-column contributions. -/
theorem C0poly_row_sum {k : Type*} [Field k]
    (rb b : ℕ → k[X]) (m : ℕ) (i : Fin (m+1)) :
    (∑ t : Fin (m+1), C0poly rb (m+1) i t * b t.val) =
      (if i.val = 0 then 0 else rb (m+1) * b (i.val-1)) - rb i.val * b m := by
  rw [Fin.sum_univ_castSucc]
  have hs (t : Fin m) : C0poly rb (m+1) i t.castSucc =
      if i.val = t.val+1 then rb (m+1) else 0 := by
    simp [C0poly]
  have hl : C0poly rb (m+1) i (Fin.last m) = -rb i.val := by
    simp [C0poly]
  rw [hl]
  simp only [Fin.val_last]
  have hsum : (∑ t : Fin m, C0poly rb (m+1) i t.castSucc * b t.castSucc.val) =
      if i.val = 0 then 0 else rb (m+1) * b (i.val-1) := by
    simp_rw [hs, Fin.val_castSucc, ite_mul, zero_mul]
    by_cases hi : i.val = 0
    · simp [hi]
    · let j : Fin m := ⟨i.val-1, by have := i.isLt; omega⟩
      have ht (t : Fin m) : i.val = t.val+1 ↔ t = j := by
        constructor
        · intro h
          apply Fin.ext
          simp only [j]
          omega
        · intro h
          subst t
          simp only [j]
          omega
      simp_rw [ht]
      simp [hi, j]
  rw [hsum]
  ring

/-- The exact packed quotient balances are the full two-step companion column checks. -/
theorem dvd_Phi0_two_of_explicit_balances {k : Type*} [Field k]
    (rb : ℕ → k[X]) (m : ℕ) (a : k) (D : k[X])
    (hleading : D ∣ shiftPoly a (rb (m+1)))
    (hbalance : ∀ i : Fin (m+1), D ∣
      rb i.val * shiftPoly a (rb m) -
        (if i.val = 0 then 0 else rb (m+1) * shiftPoly a (rb (i.val-1)))) :
    ∀ i j, D ∣ Phi0 rb (m+1) a 2 i j := by
  apply dvd_Phi0_two_of_column_balances rb (m+1) a D hleading
  intro i
  have hrow := C0poly_row_sum rb (fun t => -(shiftPoly a) (rb t)) m i
  rw [hrow]
  convert hbalance i using 1
  split_ifs <;> ring

end JonesRec.Ore.DCurv
#print axioms JonesRec.Ore.DCurv.C0poly_row_sum
#print axioms JonesRec.Ore.DCurv.dvd_Phi0_two_of_explicit_balances
