import JonesRec.Holonomic.Born3SecondBinding811

/-! The original stored born3 eleven-state matrix acts on the actual finite
source at strict second indices. The source law is already proved from the
source44 endpoint embedding and its nonzero tail-three scalar. No source
transition, finite-window identity or annihilation is a hypothesis. -/
namespace JonesRec.Holonomic.Born3SecondActualBinding811
open QSeries QSeries.RacahNewton Born3SecondBinding811 Born3SecondSource811
open SecondSourceAssembly811 SecondSourceDirectBinding811 SecondSourceDirectVolume811
open FirstK2RemainingSource811 FirstK2Lower811 SecondSourceChild811 ThirdEndpointSource811
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 3000000

theorem compact_matrix_at (v : K) [Ore.QGeneric v] (n k2 : ℕ) (h2 : k2<n) :
    compactK11 v (v^n) ((v^k2)^2)=sourceMatrix11 v n k2 := by
  have h : ThirdSourceIndex811.Regular v (v^n) 1 ((v^k2)^2) := by
    simpa only [pow_zero,one_pow] using ThirdSourceIndex811.regular_at v n 0 k2 h2
  have hd (i : Fin 8) (j : Fin 10) :
      originalDirectMatrix v (v^n) (v^k2) (v^n) (i,3) (j,3)=
        ThirdSourceIndex811.indexFactor v (v^n) ((v^k2)^2)*
          incidentMatrix v (v^n) ((v^k2)^2) i j*nodeD v (v^n) ((v^k2)^2) := by
    unfold originalDirectMatrix
    rw [original_incident_binding v (v^n) ((v^k2)^2) h]
    simp [tailNodeMatrix,Boundary13State811.tailBits,ChannelLocalRational811.nodeKExpanded,
      ChannelState811.upper,nodeD]
  ext i j
  fin_cases i <;>
    simp [compactK11,directEntry,sourceMatrix11,sourceMatrix,directRow,childRow,hd,
      remainingMatrix,tailMatrix,flatChildMatrix,tailNodeMatrix,
      Boundary13State811.tailBits,ThirdSourceIndex811.nodeFlat,ChannelState811.upper,nodeD,
      ite_mul]

theorem original_matrix_at (v : K) [Ore.QGeneric v] (n k2 : ℕ) (h2 : k2<n) :
    originalK11 v (v^n) ((v^k2)^2)=sourceMatrix11 v n k2 := by
  have h : ThirdSourceIndex811.Regular v (v^n) 1 ((v^k2)^2) := by
    simpa only [pow_zero,one_pow] using ThirdSourceIndex811.regular_at v n 0 k2 h2
  have hQ : v^2*(v^n)^2-1 ≠ 0 := by
    simpa only [pow_add,pow_mul] using power_minus_ne v (2+n*2) (by omega)
  have hT : v^4*(v^n)^2-1 ≠ 0 := by
    simpa only [pow_add,pow_mul] using power_minus_ne v (4+n*2) (by omega)
  rw [original_k11_binding v (v^n) ((v^k2)^2) h hQ hT]
  exact compact_matrix_at v n k2 h2

theorem actual_original_born3_k2 (v : K) [Ore.QGeneric v] (n k2 : ℕ) (h2 : k2<n) :
    born3Source v n (k2+1)=
      (originalK11 v (v^n) ((v^k2)^2)).mulVec (born3Source v n k2) := by
  rw [original_matrix_at v n k2 h2]
  exact actual_born3_k2 v n k2 h2

theorem actual_original_moment_born3_k2 (v : K) [Ore.QGeneric v] (n k2 : ℕ) (h2 : k2<n) :
    born3Source v n (k2+1)=
      (originalMomentK11 v (v^n) ((v^k2)^2)).mulVec (born3Source v n k2) := by
  rw [original_moment_matrix_binding]
  exact actual_original_born3_k2 v n k2 h2

#print axioms compact_matrix_at
#print axioms original_matrix_at
#print axioms actual_original_born3_k2
#print axioms actual_original_moment_born3_k2
end
end JonesRec.Holonomic.Born3SecondActualBinding811
