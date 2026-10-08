import JonesRec.Character.BranchedSmith.K818

/-!
# The exceptional noncyclic presented group at eight crossings

This is an algebraic result about the saved symmetrized Seifert matrix.
The topological identification with the branched-cover homology is external.
-/

namespace JonesRec.Character.IntegralSmith.K818

theorem fifteen_kills (x : ∀ i, ZMod (diagonal i).natAbs) : 15 • x = 0 := by
  have hz (i : Fin 6) : (15 : ZMod (diagonal i).natAbs) = 0 := by
    fin_cases i <;> decide +kernel
  ext i
  change 15 • x i = 0
  simp only [nsmul_eq_mul, Nat.cast_ofNat, hz i, zero_mul]

theorem cokernel_not_cyclic : ¬ IsAddCyclic (Cokernel presentation) := by
  intro h
  letI : IsAddCyclic (∀ i, ZMod (diagonal i).natAbs) := cokernel_equiv.isAddCyclic.mp h
  have hd := AddMonoid.exponent_dvd_of_forall_nsmul_eq_zero fifteen_kills
  rw [IsAddCyclic.exponent_eq_card,
    ← Nat.card_congr cokernel_equiv.toEquiv, cardinality] at hd
  norm_num at hd

end JonesRec.Character.IntegralSmith.K818

#print axioms JonesRec.Character.IntegralSmith.K818.cokernel_not_cyclic
