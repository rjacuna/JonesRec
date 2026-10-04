import JonesRec.Skein.K811Color2MovingPoleBornCommon811
import JonesRec.Holonomic.PhysicalCoupledRow174811

/-! The genuine created-child part of the born row in the fixed source layout.
Only the constant and mixed-pole slots for born coordinate10 occur. -/
namespace JonesRec.Skein.K811Color2MovingPoleBornChild811
open Holonomic Holonomic.ActualMomentSource811
open K811Color2MovingPoleBornRows811 K811Color2MovingPoleBornCommon811
open K811Color2MovingPoleRetained811
open scoped BigOperators
noncomputable section
set_option autoImplicit false

def childRow55 (n : ℕ) : Fin 55 → Scalar :=
  Pi.single 10 (childCoefficient v (v^n)*constantCoefficient v (v^n)) +
    Pi.single 32 (childCoefficient v (v^n)*poleCoefficient v (v^n))

theorem actual_child_sum (n : ℕ) :
    (∑ k ∈ Finset.range (n+1),
      (common v (v^n) (v^k)*childCoefficient v (v^n))*
        ThirdEndpointSource811.born3Source v n k 10) =
      dotProduct (childRow55 n) (bornMoments55 n) := by
  classical
  have h := actual_common_moment n 10
  have h0 : finProdFinEquiv ((0 : Fin 5),(10 : Fin 11)) = (10 : Fin 55) := by decide
  have h2 : finProdFinEquiv ((2 : Fin 5),(10 : Fin 11)) = (32 : Fin 55) := by decide
  rw [h0,h2] at h
  have hs : (∑ k ∈ Finset.range (n+1),
      (common v (v^n) (v^k)*childCoefficient v (v^n))*
        ThirdEndpointSource811.born3Source v n k 10) =
      childCoefficient v (v^n) * (∑ k ∈ Finset.range (n+1),
        common v (v^n) (v^k)*ThirdEndpointSource811.born3Source v n k 10) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [hs,h]
  simp only [childRow55,add_dotProduct,single_dotProduct]
  change _ = childCoefficient v (v^n)*constantCoefficient v (v^n)*bornMoments55 n 10 +
    childCoefficient v (v^n)*poleCoefficient v (v^n)*bornMoments55 n 32
  ring

/-- Peel the fully reduced genuine child from the remaining retained row. -/
theorem actual_retained_face (n : ℕ) :
    (∑ k ∈ Finset.range (n+1),
      dotProduct (retainedRow v (v^n) (v^k)) (ThirdEndpointSource811.born3Source v n k)) =
    (∑ k ∈ Finset.range (n+1),
      (common v (v^n) (v^k)*v)*dotProduct (retainedCoefficient v (v^n) ((v^k)^2))
        (ThirdEndpointSource811.born3Source v n k)) +
      dotProduct (childRow55 n) (bornMoments55 n) := by
  classical
  simp only [retainedRow,add_dotProduct,smul_dotProduct,single_dotProduct,smul_eq_mul,
    Finset.sum_add_distrib,actual_child_sum]

/-- Original [1068,174,55,11,11] layout, with zero in every other block. -/
def childRow1319 (n : ℕ) : Fin 1319 → Scalar :=
  Fin.append (0 : Fin 1068 → Scalar)
    (Fin.append (0 : Fin 174 → Scalar)
      (Fin.append (childRow55 n) (Fin.append (0 : Fin 11 → Scalar) (0 : Fin 11 → Scalar))))

theorem actual_child_source (frame future : Profile) (n : ℕ) :
    dotProduct (childRow1319 n) (source1319 frame future n) =
      ∑ k ∈ Finset.range (n+1),
        (common v (v^n) (v^k)*childCoefficient v (v^n))*
          ThirdEndpointSource811.born3Source v n k 10 := by
  unfold childRow1319 source1319
  rw [PhysicalCoupledRow174811.append_dotProduct,
    PhysicalCoupledRow174811.append_dotProduct,
    PhysicalCoupledRow174811.append_dotProduct,
    PhysicalCoupledRow174811.append_dotProduct]
  simp only [zero_dotProduct,zero_add,add_zero]
  exact (actual_child_sum n).symm

#print axioms actual_child_sum
#print axioms actual_retained_face
#print axioms actual_child_source
end
end JonesRec.Skein.K811Color2MovingPoleBornChild811
