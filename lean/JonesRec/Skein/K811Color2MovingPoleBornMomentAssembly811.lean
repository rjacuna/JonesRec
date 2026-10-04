import JonesRec.Skein.K811Color2MovingPoleBornPartialFractions811

/-! Complete physical born face in fixed moments plus explicit unresolved
future and lower contributions. No endpoint is dropped. -/
namespace JonesRec.Skein.K811Color2MovingPoleBornMomentAssembly811
open Holonomic Holonomic.ActualMomentSource811
open K811Color2MovingPoleBornPartialFractions811 K811Color2MovingPoleBornRows811
open K811Color2MovingPoleBornCompression811
open scoped BigOperators
noncomputable section
set_option autoImplicit false

/-- The two already established shape slots, for all eleven coordinates. -/
def fixedRow55 (n : ℕ) : Fin 55 → Scalar :=
  ∑ j : Fin 11,
    (Pi.single (finProdFinEquiv ((0 : Fin 5),j)) (constantRow v (v^n) j) +
     Pi.single (finProdFinEquiv ((2 : Fin 5),j)) (mixedRow v (v^n) j))

def futureMoments (n : ℕ) (j : Fin 11) : Scalar :=
  ∑ k ∈ Finset.range (n+1), ThirdEndpointSource811.born3Source v n k j /
    (futurePoint v (v^n)-(v^k)^2)

theorem actual_retained_sum (n : ℕ) :
    (∑ k ∈ Finset.range (n+1),
      dotProduct (retainedRow v (v^n) (v^k))
        (ThirdEndpointSource811.born3Source v n k)) =
    dotProduct (fixedRow55 n) (bornMoments55 n) +
      dotProduct (futureRow v (v^n)) (futureMoments n) := by
  classical
  have hfixed : dotProduct (fixedRow55 n) (bornMoments55 n) =
      ∑ j : Fin 11,
        (constantRow v (v^n) j * bornMoments55 n (finProdFinEquiv ((0 : Fin 5),j)) +
         mixedRow v (v^n) j * bornMoments55 n (finProdFinEquiv ((2 : Fin 5),j))) := by
    simp only [fixedRow55, sum_dotProduct, add_dotProduct, single_dotProduct]
  rw [hfixed]
  unfold dotProduct
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  exact actual_coordinate_sum n j

/-- Full physical born face: fixed moments, the unreduced future pole,
and the actual rank-four lower sources. -/
theorem actual_born_face (n : ℕ) :
    (∑ k ∈ Finset.range (n+1), compressedBornReadout v n k) =
    dotProduct (fixedRow55 n) (bornMoments55 n) +
      dotProduct (futureRow v (v^n)) (futureMoments n) +
      ∑ k ∈ Finset.range (n+1),
        dotProduct (lowerRow v (v^n) (v^k))
          (fun r => RankFourPrimitiveBinding811.solverReduced v n k n
            (r,Boundary13State811.tailBits 3)) := by
  letI := TerminalFirstFormalSource811.parameter_generic
  rw [K811Color2MovingPoleBornRows811.actual_born_face, actual_retained_sum]

/-- Embed only the proved fixed part in the established source layout. -/
def fixedRow1319 (n : ℕ) : Fin 1319 → Scalar :=
  Fin.append (0 : Fin 1068 → Scalar)
    (Fin.append (0 : Fin 174 → Scalar)
      (Fin.append (fixedRow55 n) (Fin.append (0 : Fin 11 → Scalar) (0 : Fin 11 → Scalar))))

theorem actual_fixed_source (frame future : Profile) (n : ℕ) :
    dotProduct (fixedRow1319 n) (source1319 frame future n) =
      dotProduct (fixedRow55 n) (bornMoments55 n) := by
  unfold fixedRow1319 source1319
  rw [PhysicalCoupledRow174811.append_dotProduct,
    PhysicalCoupledRow174811.append_dotProduct,
    PhysicalCoupledRow174811.append_dotProduct,
    PhysicalCoupledRow174811.append_dotProduct]
  simp only [zero_dotProduct,zero_add,add_zero]

#print axioms actual_fixed_source
#print axioms actual_retained_sum
#print axioms actual_born_face
end
end JonesRec.Skein.K811Color2MovingPoleBornMomentAssembly811
