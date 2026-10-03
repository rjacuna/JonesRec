import JonesRec.Holonomic.Born23ScalarAssembly811
import JonesRec.Holonomic.Born23MomentBinding811
import JonesRec.Holonomic.Born23SquareBinding811
import JonesRec.Holonomic.Born23CanonicalPullback811
import JonesRec.Holonomic.Born23ColorAssembly811

/-! Binding the original selected scalar coefficients to the actual local
source and canceled finite pullback. The remaining input displays the two
literal original flux-term comparisons, with no sequence premise. -/
namespace JonesRec.Holonomic.Born23LocalCoefficients811
open Born23CoefficientRecipes811 Born23ScalarAssembly811 Born23MomentBinding811
open Born23SquareBinding811 Born23CanonicalPullback811 Born23LowerCancellation811
open Born23ColorAssembly811 Born23Incident811 Born23FluxTransport811
open Born23IncidentTelescope811 Born23FluxFactors811
open scoped Matrix
noncomputable section
variable {K : Type*} [Field K]

def basisRow (v N X : K) (r : Fin 3) : Fin 2 → K :=
  ![a0 v N r,a1 v N r+a2 v N r/(X-v^(-2 : ℤ))+
    squareCoefficient v N r/(X-v^(-2 : ℤ))^2]

theorem coefficient_row (v N X : K) (h : Regular v N X) (h1 : Regular v N 1)
    (r : Fin 3)
    (h2 : ∀ c, originalTerm v N X r c 2=
      Born23FluxTransport811.dividedFlux v N X r 0*Born23IndexRational811.matrix v N X 0 c)
    (h4 : ∀ c, originalTerm v N X r c 4=
      Born23FluxTransport811.dividedFlux v N X r 1*Born23IndexRational811.matrix v N X 1 c) :
    sourceVector v N X r=basisRow v N X r+canonicalRow v N X r := by
  funext c
  have hs := original_scalar_reduced v N X h r c
  rw [source_term_zero,flux_term_five v N X h,
    original_term_eight v N X h h1,original_term_fourteen v N X h h1,
    original_term_seventeen v N X h h1,original_term_eighteen v N X h h1,h2 c,h4 c] at hs
  have hc : c=0 ∨ c=1 := by omega
  rcases hc with rfl | rfl <;>
    simp only [basisRow,canonicalRow,Pi.add_apply,Pi.sub_apply,
      Matrix.vecMul,dotProduct,Fin.sum_univ_two,Pi.neg_apply,
      Matrix.cons_val_zero,Matrix.cons_val_one] at hs ⊢ <;>
    linear_combination hs

theorem actual_source_term (v : K) (n k : ℕ) (r : Fin 3) :
    sourceTerm v n k r=dotProduct (sourceVector v (v^n) ((v^k)^2) r) (weighted v n k) := by
  have hr : r=0 ∨ r=1 ∨ r=2 := by omega
  rcases hr with rfl | rfl | rfl <;>
    simp only [sourceTerm,sourceVector,dotProduct,Fin.sum_univ_two,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons,zero_mul,zero_add] <;> ring

theorem actual_local_of_row (v : K) [Ore.QGeneric v] (n k : ℕ) (hk : k ≤ n)
    (r : Fin 3)
    (hrow : sourceVector v (v^n) ((v^k)^2) r=
      basisRow v (v^n) ((v^k)^2) r+canonicalRow v (v^n) ((v^k)^2) r) :
    sourceTerm v n k r=
      a0 v (v^n) r*weighted v n k 0+a1 v (v^n) r*weighted v n k 1+
        a2 v (v^n) r*(weighted v n k 1/((v^k)^2-v^(-2 : ℤ)))+
        squareCoefficient v (v^n) r*(weighted v n k 1/((v^k)^2-v^(-2 : ℤ))^2)+
        dotProduct (pullback v n (actualFlux v n r) (actualTerminal v n r) k) (weighted v n k) := by
  rw [actual_source_term,hrow,add_dotProduct,actual_pullback v n k hk r]
  simp only [basisRow,dotProduct,Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one]
  ring

#print axioms coefficient_row
#print axioms actual_source_term
#print axioms actual_local_of_row
end
end JonesRec.Holonomic.Born23LocalCoefficients811
