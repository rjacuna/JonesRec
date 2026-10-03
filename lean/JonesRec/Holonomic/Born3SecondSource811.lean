import JonesRec.Holonomic.SecondSourceAssembly811
import JonesRec.Holonomic.ThirdEndpointBinding811

/-! Strict second-index transport of the actual born3 source is extracted
from the true source44 law at the third endpoint. Its tail3 rows are a
nonzero scalar copy of all eleven born3 coordinates, including affine15. -/
namespace JonesRec.Holonomic.Born3SecondSource811
open QSeries ThirdEndpointSource811 ThirdEndpointTail811 SecondSourceAssembly811
open FirstK2RemainingSource811 FirstK2Lower811
open SecondSourceDirectVolume811 SecondSourceDirectBinding811 SecondSourceChild811
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 3000000

def sourceMatrix11 (v : K) (n k2 : ℕ) : Matrix (Fin 11) (Fin 11) K :=
  fun i j => sourceMatrix v n k2 n (i,3) (j,3)

theorem tail_three_support (v : K) (n k2 k3 : ℕ) (i j : Fin 11) (d : Fin 4) :
    sourceMatrix v n k2 k3 (i,3) (j,d)=
      if d=3 then sourceMatrix v n k2 k3 (i,3) (j,3) else 0 := by
  fin_cases i <;> fin_cases d <;>
    simp [sourceMatrix,remainingMatrix,directRow,childRow,originalDirectMatrix,
      tailMatrix,flatChildMatrix,tailNodeMatrix,Boundary13State811.tailBits,
      ThirdSourceIndex811.nodeFlat,ChannelLocalRational811.nodeKExpanded,ChannelState811.upper]

theorem actual_endpoint_tail_three (v : K) [Ore.QGeneric v] (n k2 : ℕ)
    (h2 : k2≤n) (i : Fin 11) :
    source44 v n k2 n (i,3)=outsideRatio v n*born3Source v n k2 i := by
  simpa [weightedTail,tailRatios] using
    actual_source_component v n k2 h2 (i,3)

theorem outside_ne_zero (v : K) [Ore.QGeneric v] (n : ℕ) : outsideRatio v n ≠ 0 := by
  rw [ThirdEndpointRational811.outside_at v n]
  have h := ThirdEndpointRational811.regular_at v n 0
  unfold ThirdEndpointRational811.outside
  apply div_ne_zero
  · unfold ThirdEndpointRational811.outsideNumerator
    rw [show -v^3*(v^n)^2+v=-(v*(v^2*(v^n)^2-1)) by ring]
    exact neg_ne_zero.mpr (mul_ne_zero h.v_ne h.color)
  · exact (ThirdEndpointRational811.original_denominators_ne v (v^n) ((v^0)^2) h).2.2

theorem actual_born3_k2 (v : K) [Ore.QGeneric v] (n k2 : ℕ) (h2 : k2<n) :
    born3Source v n (k2+1)=(sourceMatrix11 v n k2).mulVec (born3Source v n k2) := by
  funext i
  have hs := congrFun (actual_source_k2 v n k2 n h2) (i,3)
  rw [actual_endpoint_tail_three v n (k2+1) (by omega)] at hs
  simp only [Matrix.mulVec,dotProduct,Fintype.sum_prod_type] at hs
  have hx (j : Fin 11) :
      (∑ d : Fin 4, sourceMatrix v n k2 n (i,3) (j,d)*source44 v n k2 n (j,d))=
        sourceMatrix v n k2 n (i,3) (j,3)*source44 v n k2 n (j,3) := by
    apply Finset.sum_eq_single 3
    · intro d _ hd
      rw [tail_three_support v n k2 n i j d]
      simp only [hd,if_false,zero_mul]
    · intro hh
      exact False.elim (hh (Finset.mem_univ _))
  simp_rw [hx] at hs
  simp_rw [actual_endpoint_tail_three v n k2 (by omega)] at hs
  change outsideRatio v n*born3Source v n (k2+1) i=
    ∑ j : Fin 11, sourceMatrix11 v n k2 i j*(outsideRatio v n*born3Source v n k2 j) at hs
  have he : (∑ j : Fin 11, sourceMatrix11 v n k2 i j*(outsideRatio v n*born3Source v n k2 j))=
      outsideRatio v n*(sourceMatrix11 v n k2).mulVec (born3Source v n k2) i := by
    simp only [Matrix.mulVec,dotProduct,Finset.mul_sum,mul_assoc,mul_left_comm,mul_comm]
  rw [he] at hs
  exact (mul_left_cancel₀ (outside_ne_zero v n)) hs

#print axioms tail_three_support
#print axioms actual_endpoint_tail_three
#print axioms outside_ne_zero
#print axioms actual_born3_k2
end
end JonesRec.Holonomic.Born3SecondSource811
