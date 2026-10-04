import JonesRec.Skein.K811ActualBornReadout811
namespace JonesRec.Skein.K811PhysicalFirstReadout1319
open Holonomic.ActualMomentSource811 K811ActualBornMoments811 K811ActualBornReadout811
open K811PhysicalOffset1SerializedReadout K811PhysicalSourceReadoutActual811
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
/-- Complete physical color1 coefficient row in the original[1068,174,55,11,11]
layout. All frame/future and lower terms are zero here by their actual reduction;
the born55 and signed terminal11 contributions are retained. -/
def wholeRow1319 (n : ℕ) : Fin 1319 → Scalar :=
  Fin.append (Fin.append (ordinaryRow n) (0 : Fin 24 → Scalar))
    (Fin.append (0 : Fin 174 → Scalar)
      (Fin.append (row55 v (v^n))
        (Fin.append (0 : Fin 11 → Scalar)
          (Holonomic.PhysicalBornColorDecomposition811.originalDiagonalRow v n))))
theorem whole_row_readout (frame future : Profile) (n : ℕ) :
    dotProduct (wholeRow1319 n) (source1319 frame future n) =
      dotProduct (serializedRow n) (source1319 frame future n) + bornReadout n := by
  unfold wholeRow1319 serializedRow source1319 main1068 bornReadout
  rw [Holonomic.PhysicalCoupledRow174811.append_dotProduct,
    Holonomic.PhysicalCoupledRow174811.append_dotProduct,
    Holonomic.PhysicalCoupledRow174811.append_dotProduct,
    Holonomic.PhysicalCoupledRow174811.append_dotProduct,
    Holonomic.PhysicalCoupledRow174811.append_dotProduct,
    Holonomic.PhysicalCoupledRow174811.append_dotProduct,
    Holonomic.PhysicalCoupledRow174811.append_dotProduct]
  simp only [zero_dotProduct,zero_add,add_zero]
  rw [actual_born55_readout]
theorem actual_next_jones (frame future : Profile) (n : ℕ) :
    Holonomic.PlatSymbolic.jones Ore.Check.PlatSources.p811 (n+1) =
      dotProduct (wholeRow1319 n) (source1319 frame future n) :=
  (actual_next_jones_serialized frame future n).trans (whole_row_readout frame future n).symm
theorem actual_physical_sum_zero (frame future : Profile) (n : ℕ) :
    (∑ k ∈ Finset.range (n+1),
      Holonomic.ThirdCoupledSource811.actualCoupled174 v n k 0) =
      dotProduct (Pi.single 0 (1 : Scalar)) (source1319 frame future n) := by
  classical
  rw [single_dotProduct,one_mul]
  exact (physical_readout frame future n).symm
/-- Exactly the offset1 physical row needed by the raw target readout.
No saved matrix, source recurrence, sampled zero or Ann premise is assumed. -/
theorem actual_physical_sum_one (frame future : Profile) (n : ℕ) :
    (∑ k ∈ Finset.range (n+1+1),
      Holonomic.ThirdCoupledSource811.actualCoupled174 v (n+1) k 0) =
      dotProduct (wholeRow1319 n) (source1319 frame future n) := by
  have hj := Holonomic.ChannelNetwork811.jones_channel_source (n+1)
  have hf := Holonomic.ThirdSourceReadout811.channel_source_readout v (n+1)
  exact (hj.trans hf).symm.trans (actual_next_jones frame future n)
def firstTwoRows (n : ℕ) : Matrix (Fin 2) (Fin 1319) Scalar :=
  ![Pi.single 0 1,wholeRow1319 n]
theorem actual_first_two_readouts (frame future : Profile) (n : ℕ) (i : Fin 2) :
    (∑ k ∈ Finset.range (n+i.val+1),
      Holonomic.ThirdCoupledSource811.actualCoupled174 v (n+i.val) k 0) =
      dotProduct (firstTwoRows n i) (source1319 frame future n) := by
  fin_cases i
  · simpa [firstTwoRows] using actual_physical_sum_zero frame future n
  · simpa [firstTwoRows] using actual_physical_sum_one frame future n
#print axioms whole_row_readout
#print axioms actual_next_jones
#print axioms actual_physical_sum_zero
#print axioms actual_physical_sum_one
#print axioms actual_first_two_readouts
end
end JonesRec.Skein.K811PhysicalFirstReadout1319
