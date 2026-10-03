import JonesRec.Holonomic.TerminalFirstShiftBinding811
import JonesRec.Holonomic.RankFourPrimitive811

/-! The original cleared denominator is the actual quantum index product.
No nonzero assumption is made on its numerator, including the terminal face. -/
namespace JonesRec.Holonomic.TerminalFirstPreproduct811
open TerminalFirstRecipes811
noncomputable section
variable {K : Type*} [Field K]

theorem denominator_binding (v N X : K) :
    preproductD v N X = RankFourPrimitive811.denominator v N X := by
  rw [TerminalFirstShiftBinding811.preproduct_raw_identity]
  unfold RankFourPrimitive811.denominator
  congr 1 <;> ring

theorem actual_binding (v : K) [Ore.QGeneric v] (n k : ℕ) :
    preproductD v (v^n) ((v^k)^2) =
      ChannelFluxFace811.indexDenominator v n k := by
  rw [denominator_binding]
  exact (RankFourPrimitive811.denominator_at v n k).symm

#print axioms denominator_binding
#print axioms actual_binding
end
end JonesRec.Holonomic.TerminalFirstPreproduct811
