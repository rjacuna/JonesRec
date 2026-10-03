import JonesRec.Holonomic.TargetClosureBornPrimitive811
import JonesRec.Holonomic.ActualMomentSource811
import JonesRec.Holonomic.PhysicalCoupledRow174811

/-! The born primitive assembly in the immutable [1068,174,55,11,11]
layout. All source coordinates are the defining finite sums. Certificate
leaves are ordinary coefficient equalities, never vanishing assumptions. -/
namespace JonesRec.Holonomic.TargetClosureBornSource811
open ActualMomentSource811 ThirdEndpointSource811 TargetClosureBornPrimitive811
open scoped Matrix BigOperators
noncomputable section

def momentWeight (n k : ℕ) (c : Fin 55 → Scalar) (i : Fin 11) : Scalar :=
  ∑ j : Fin 5, c (finProdFinEquiv (j,i)) * bornShape n k j

theorem actual_moment_readout (n : ℕ) (c : Fin 55 → Scalar) :
    dotProduct c (bornMoments55 n) =
      ∑ k ∈ Finset.range (n+1), dotProduct (momentWeight n k c) (born3Source v n k) := by
  classical
  have he : dotProduct c (bornMoments55 n) =
      ∑ ji : Fin 5 × Fin 11,
        c (finProdFinEquiv ji) *
          ∑ k ∈ Finset.range (n+1), bornShape n k ji.1 * born3Source v n k ji.2 := by
    symm
    exact Fintype.sum_equiv (finProdFinEquiv : Fin 5 × Fin 11 ≃ Fin 55) _ _
      (fun ji => by simp [bornMoments55])
  rw [he]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  simp only [dotProduct,momentWeight,Finset.sum_mul,Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

def sourceRow (c : Fin 55 → Scalar) (lower upper : Fin 11 → Scalar) : Fin 1319 → Scalar :=
  Fin.append (0 : Fin 1068 → Scalar) (Fin.append (0 : Fin 174 → Scalar)
    (Fin.append c (Fin.append lower (-upper))))

theorem actual_source_row_readout (frame future : Profile) (n : ℕ)
    (c : Fin 55 → Scalar) (lower upper : Fin 11 → Scalar) :
    dotProduct (sourceRow c lower upper) (source1319 frame future n) =
      dotProduct c (bornMoments55 n) +
        dotProduct lower (born3Source v n 0) - dotProduct upper (born3Source v n n) := by
  unfold sourceRow source1319
  change dotProduct (Fin.append (0 : Fin 1068 → Scalar)
    (Fin.append (0 : Fin 174 → Scalar) (Fin.append c (Fin.append lower (-upper)))))
    (Fin.append (main1068 frame future n)
      (Fin.append (ThirdCoupledSource811.actualCoupled174 v n 0)
        (Fin.append (bornMoments55 n) (Fin.append (born3Source v n 0) (born3Source v n n))))) = _
  rw [PhysicalCoupledRow174811.append_dotProduct,PhysicalCoupledRow174811.append_dotProduct,
    PhysicalCoupledRow174811.append_dotProduct,PhysicalCoupledRow174811.append_dotProduct]
  simp only [zero_dotProduct,zero_add,neg_dotProduct]
  ring

/-- The exported coefficient vector and endpoint rows become an actual
source relation after checking the literal strict and contracted identities.
The actual born source transport is discharged internally. -/
theorem actual_serialized_primitive (frame future : Profile) (n : ℕ)
    (c : Fin 55 → Scalar) (primitive : ℕ → Fin 11 → Scalar) (upper : Fin 11 → Scalar)
    (hlocal : ∀ k < n, momentWeight n k c =
      primitive (k+1) ᵥ* Born3SecondBinding811.originalMomentK11 v (v^n) ((v^k)^2)-primitive k)
    (hterminal : momentWeight n n c = upper-primitive n) :
    dotProduct (sourceRow c (primitive 0) upper) (source1319 frame future n) = 0 := by
  letI := TerminalFirstFormalSource811.parameter_generic
  rw [actual_source_row_readout,actual_moment_readout]
  exact actual_primitive_relation v n primitive (fun k => momentWeight n k c) upper hlocal hterminal

#print axioms actual_moment_readout
#print axioms actual_source_row_readout
#print axioms actual_serialized_primitive
end
end JonesRec.Holonomic.TargetClosureBornSource811
