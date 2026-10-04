import JonesRec.Skein.K811ActualBornMoments811
import JonesRec.Skein.K811PhysicalSourceReadoutActual811
namespace JonesRec.Skein.K811ActualBornReadout811
open Holonomic.ActualMomentSource811 K811ActualBornMoments811
open K811PhysicalSourceReadoutActual811
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def bankCoefficient (n : ℕ) (b : Fin 5) (i : Fin 11) : Scalar :=
  if b=0 then constantCoefficient v (v^n) i
  else if b=2 then poleCoefficient v (v^n) i else 0
theorem actual_bank_coefficient (n k : ℕ) (hk : k≤n) (i : Fin 11) :
    (∑ b : Fin 5, bankCoefficient n b i * bornShape n k b) =
      Holonomic.PhysicalBornColorDecomposition811.oldBornRow v n k i := by
  letI := Holonomic.TerminalFirstFormalSource811.parameter_generic
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  change constantCoefficient v (v^n) i * 1 +
    (0 * (v^k)^2 +
    (poleCoefficient v (v^n) i * (1/((v^k)^2-1/(v^4*(v^n)^2))) +
    (0 * (1/((v^k)^2-1/v^2)) + 0 * (1/((v^k)^2-1/v^2)^2)))) = _
  simp only [mul_one,zero_mul,zero_add,add_zero]
  simpa only [K811WeightedBornMoment811.pole,div_eq_mul_inv,one_mul] using
    (actual_old_born_coefficient v n k hk i).symm
theorem actual_born55_readout (n : ℕ) :
    dotProduct (row55 v (v^n)) (bornMoments55 n) =
      ∑ k ∈ Finset.range (n+1),
        dotProduct (Holonomic.PhysicalBornColorDecomposition811.oldBornRow v n k)
          (Holonomic.ThirdEndpointSource811.born3Source v n k) := by
  classical
  unfold dotProduct
  rw [← Equiv.sum_comp (finProdFinEquiv : Fin 5 × Fin 11 ≃ Fin 55)]
  simp only [row55,Equiv.symm_apply_apply,bornMoments55,Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  trans ∑ i : Fin 11, ∑ k ∈ Finset.range (n+1),
    Holonomic.PhysicalBornColorDecomposition811.oldBornRow v n k i *
      Holonomic.ThirdEndpointSource811.born3Source v n k i
  · apply Finset.sum_congr rfl
    intro i hi
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k hk
    simp only [← mul_assoc]
    rw [← Finset.sum_mul]
    exact congrArg (fun x : Scalar => x *
      Holonomic.ThirdEndpointSource811.born3Source v n k i)
      (actual_bank_coefficient n k (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) i)
  · exact Finset.sum_comm
#print axioms actual_bank_coefficient
#print axioms actual_born55_readout
end
end JonesRec.Skein.K811ActualBornReadout811
