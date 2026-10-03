import JonesRec.Holonomic.LowerSymmetryFourLower811
import JonesRec.Holonomic.LowerSelectedSymmetry811

/-! Four original lower symmetry relations on the actual coupled174 source.
Every finite-box endpoint is retained. The regularized future boundary is
killed by actual channel support, and the lower term is the true source32.
No source-zero, coefficient-law, recurrence, or annihilation hypothesis. -/
namespace JonesRec.Holonomic.LowerSymmetryFourSource811
open LowerSymmetryFourCoefficients811 LowerSymmetryFourPoint811 LowerSymmetryFourLower811
open LowerDoubleBoxSymmetry811 LowerSelectedSymmetry811
open ThirdEndpointSource811 ThirdSourceMoments811 ThirdCoupledSource811
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

theorem quotient_second_coordinates (r : Fin 4) :
    momentCoordinates (quotientSecond r)=(2,closedColumn r) := by fin_cases r <;> rfl

theorem actual_second_moment (v : K) (n : ℕ) (r : Fin 4) :
    actualQuotient130 v n 0 (quotientSecond r)=
      ∑ k ∈ Finset.range (n+1), literalShape v (v^n) ((v^k)^2) 2*closedVolume v n k 0 r := by
  rw [actual_quotient_component,quotient_second_coordinates]
  simp only [serialized_closed]

/-- This equality is the independent double-box symmetry, before any
primitive or quotient coefficient identity is applied. -/
theorem actual_first_moment (v : K) [Ore.QGeneric v] (n : ℕ) (r : Fin 4) :
    (∑ k ∈ Finset.range (n+1), closedVolume v n k 0 r)=
      actualQuotient130 v n 0 (quotientFirst r) := by
  have hv (i : Fin 10) (t : Fin 4) := actual_volume_moment v n (fun _ => 1) i t
  simp only [one_mul] at hv
  fin_cases r
  · change (∑ k ∈ Finset.range (n+1), source44Volume v n k 0 3 0)=
      actualQuotient130 v n 0 18
    rw [hv 3 0,selected_double_moment v n 18 1 2 0 (by decide)]
    simpa [shapeIndex,originalShape,originalIncident,
      Boundary13State811.incident,Boundary13State811.tailBits,literalShape,
      ThirdSourceMoments811.literalNumerator,ThirdSourceMoments811.literalDenominator] using
      actual_double_moment_swap v n
        (fun k => literalShape v (v^n) ((v^k)^2) 1) (fun _ => 1) 0 1 0 0
  · change (∑ k ∈ Finset.range (n+1), source44Volume v n k 0 3 1)=
      actualQuotient130 v n 0 19
    rw [hv 3 1,selected_double_moment v n 19 1 2 1 (by decide)]
    simpa [shapeIndex,originalShape,originalIncident,
      Boundary13State811.incident,Boundary13State811.tailBits,literalShape,
      ThirdSourceMoments811.literalNumerator,ThirdSourceMoments811.literalDenominator] using
      actual_double_moment_swap v n
        (fun k => literalShape v (v^n) ((v^k)^2) 1) (fun _ => 1) 0 1 0 1
  · change (∑ k ∈ Finset.range (n+1), source44Volume v n k 0 8 0)=
      actualQuotient130 v n 0 20
    rw [hv 8 0,selected_double_moment v n 20 1 2 2 (by decide)]
    simpa [shapeIndex,originalShape,originalIncident,
      Boundary13State811.incident,Boundary13State811.tailBits,literalShape,
      ThirdSourceMoments811.literalNumerator,ThirdSourceMoments811.literalDenominator] using
      actual_double_moment_swap v n
        (fun k => literalShape v (v^n) ((v^k)^2) 1) (fun _ => 1) 1 1 0 0
  · change (∑ k ∈ Finset.range (n+1), source44Volume v n k 0 8 1)=
      actualQuotient130 v n 0 21
    rw [hv 8 1,selected_double_moment v n 21 1 2 3 (by decide)]
    simpa [shapeIndex,originalShape,originalIncident,
      Boundary13State811.incident,Boundary13State811.tailBits,literalShape,
      ThirdSourceMoments811.literalNumerator,ThirdSourceMoments811.literalDenominator] using
      actual_double_moment_swap v n
        (fun k => literalShape v (v^n) ((v^k)^2) 1) (fun _ => 1) 1 1 0 1

theorem actual_finite_primitive (v : K) [Ore.QGeneric v] (n : ℕ) (r : Fin 4) :
    actualQuotient130 v n 0 (quotientFirst r)-
      literalValue v (v^n) 3*actualQuotient130 v n 0 (quotientSecond r)=
      -primitive v n 0 0 r := by
  have hs : (∑ k ∈ Finset.range (n+1),
      (primitive v n (k+1) 0 r-primitive v n k 0 r))=
      (∑ k ∈ Finset.range (n+1), closedVolume v n k 0 r)-
        literalValue v (v^n) 3*(∑ k ∈ Finset.range (n+1),
          literalShape v (v^n) ((v^k)^2) 2*closedVolume v n k 0 r) := by
    rw [Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    rw [actual_ordinary_delta v n k (by have hh := Finset.mem_range.mp hk; omega) r]
    ring
  rw [Finset.sum_range_sub (fun k => primitive v n k 0 r),actual_future_zero,
    zero_sub,actual_first_moment,← actual_second_moment] at hs
  exact hs.symm

def originalQuotientRow (v N : K) (r : Fin 4) (c : Fin 130) : K :=
  (if c=quotientFirst r then literalValue v N 0 else 0)+
  (if c=quotientSecond r then literalValue v N 3 else 0)

theorem actual_original_relation (v : K) [Ore.QGeneric v] (n : ℕ) (r : Fin 4) :
    dotProduct (originalQuotientRow v (v^n) r) (actualQuotient130 v n 0)+
      dotProduct (originalLowerRow v (v^n) r) (actualLowerFamily32 v n 0)=0 := by
  have hc : literalValue v (v^n) 0 = -1 := by
    simp [literalValue,LowerSymmetryFourCoefficients811.literalNumerator,
      LowerSymmetryFourCoefficients811.literalDenominator]
  unfold originalQuotientRow dotProduct
  simp only [add_mul,Finset.sum_add_distrib,ite_mul,zero_mul,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [hc]
  have hl := actual_original_lower_contraction v n 0 r
  have hf := actual_finite_primitive v n r
  change _ + dotProduct (originalLowerRow v (v^n) r) (actualLowerFamily32 v n 0)=0
  rw [hl]
  linear_combination -hf

def originalCoupledRow (v N : K) (r : Fin 4) : Fin 174 → K :=
  Fin.append (originalQuotientRow v N r)
    (Fin.append (originalLowerRow v N r) (fun _ : Fin 12 => 0))

/-- The original rows 8,9,20,21 vanish on the genuine coupled source at
its third lower face. Their terminal12 block is literally zero. -/
theorem actual_coupled_relations (v : K) [Ore.QGeneric v] (n : ℕ) (r : Fin 4) :
    dotProduct (originalCoupledRow v (v^n) r) (actualCoupled174 v n 0)=0 := by
  change (∑ c : Fin (130+(32+12)),
    Fin.append (originalQuotientRow v (v^n) r)
      (Fin.append (originalLowerRow v (v^n) r) (fun _ : Fin 12 => 0)) c*
    Fin.append (actualQuotient130 v n 0)
      (Fin.append (actualLowerFamily32 v n 0) (actualTerminalFamily12 v n 0)) c)=0
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left,Fin.append_right]
  rw [Fin.sum_univ_add]
  simpa [dotProduct] using actual_original_relation v n r

#print axioms quotient_second_coordinates
#print axioms actual_second_moment
#print axioms actual_first_moment
#print axioms actual_finite_primitive
#print axioms actual_original_relation
#print axioms actual_coupled_relations
end
end JonesRec.Holonomic.LowerSymmetryFourSource811
