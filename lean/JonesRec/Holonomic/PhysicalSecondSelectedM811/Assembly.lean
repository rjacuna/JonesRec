import JonesRec.Holonomic.PhysicalSecondSelectedM811.R02
import JonesRec.Holonomic.PhysicalSecondSelectedM811.R03
import JonesRec.Holonomic.PhysicalSecondSelectedM811.R06
import JonesRec.Holonomic.PhysicalSecondSelectedM811.R07
import JonesRec.Holonomic.PhysicalSecondSelectedM811.R08
import JonesRec.Holonomic.PhysicalSecondSelectedM811.R09
import JonesRec.Holonomic.PhysicalSecondSelectedM811.R10
import JonesRec.Holonomic.PhysicalSecondSelectedM811.R11
import JonesRec.Holonomic.PhysicalSecondSelectedM811.R12
import JonesRec.Holonomic.PhysicalSecondSelectedM811.R13
import JonesRec.Holonomic.PhysicalSecondSelectedM811.R14
import JonesRec.Holonomic.PhysicalSecondSelectedM811.R15
import JonesRec.Holonomic.PhysicalSecondSelectedM811.R18
import JonesRec.Holonomic.PhysicalSecondSelectedM811.R19
import JonesRec.Holonomic.PhysicalSecondSelectedM811.R22
import JonesRec.Holonomic.PhysicalSecondSelectedM811.R23
import JonesRec.Holonomic.PhysicalSecondSelectedM811.R26
import JonesRec.Holonomic.PhysicalSecondSelectedM811.R27
import JonesRec.Holonomic.PhysicalSecondSelectedM811.R28
import JonesRec.Holonomic.PhysicalSecondSelectedM811.R29
import JonesRec.Holonomic.PhysicalSecondSelectedM811.R30
import JonesRec.Holonomic.PhysicalSecondSelectedM811.R31
import JonesRec.Holonomic.PhysicalSecondSelectedM811.R32
import JonesRec.Holonomic.PhysicalSecondSelectedM811.R33
import JonesRec.Holonomic.PhysicalSecondSelectedM811.R34
import JonesRec.Holonomic.PhysicalSecondSelectedM811.R35
import JonesRec.Holonomic.PhysicalSecondSelectedM811.R38
import JonesRec.Holonomic.PhysicalSecondSelectedM811.R39
import JonesRec.Holonomic.PhysicalSecondSelectedM811.R40
import JonesRec.Holonomic.PhysicalSecondSelectedM811.R41
import JonesRec.Holonomic.PhysicalSecondSelectedM811.R42
import JonesRec.Holonomic.PhysicalSecondSelectedM811.R43

namespace JonesRec.Holonomic.PhysicalSecondSelectedM811.Assembly
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]

def sourceRows32 : Fin 32 → Fin 44 := ![2,3,6,7,8,9,10,11,12,13,14,15,18,19,22,23,26,27,28,29,30,31,32,33,34,35,38,39,40,41,42,43]

def selectedMatrix (v N Y Z : K) : Matrix (Fin 32) (Fin 44) K :=
  ![Data.row02 v N Y Z,Data.row03 v N Y Z,Data.row06 v N Y Z,Data.row07 v N Y Z,Data.row08 v N Y Z,Data.row09 v N Y Z,Data.row10 v N Y Z,Data.row11 v N Y Z,Data.row12 v N Y Z,Data.row13 v N Y Z,Data.row14 v N Y Z,Data.row15 v N Y Z,Data.row18 v N Y Z,Data.row19 v N Y Z,Data.row22 v N Y Z,Data.row23 v N Y Z,Data.row26 v N Y Z,Data.row27 v N Y Z,Data.row28 v N Y Z,Data.row29 v N Y Z,Data.row30 v N Y Z,Data.row31 v N Y Z,Data.row32 v N Y Z,Data.row33 v N Y Z,Data.row34 v N Y Z,Data.row35 v N Y Z,Data.row38 v N Y Z,Data.row39 v N Y Z,Data.row40 v N Y Z,Data.row41 v N Y Z,Data.row42 v N Y Z,Data.row43 v N Y Z]

theorem actual_selected_matrix_at (v : K) [Ore.QGeneric v] (n k2 k3 : ℕ)
    (hk : k2<n) (i : Fin 32) (j : Fin 44) :
    selectedMatrix v (v^n) ((v^k2)^2) ((v^k3)^2) i j=
      SecondSourceAssembly811.serializedMatrix v n k2 k3 (sourceRows32 i) j := by
  fin_cases i
  · change Data.row02 _ _ _ _ j = SecondSourceAssembly811.serializedMatrix v n k2 k3 2 j
    exact R02.actual_matrix_at v n k2 k3 hk j
  · change Data.row03 _ _ _ _ j = SecondSourceAssembly811.serializedMatrix v n k2 k3 3 j
    exact R03.actual_matrix_at v n k2 k3 hk j
  · change Data.row06 _ _ _ _ j = SecondSourceAssembly811.serializedMatrix v n k2 k3 6 j
    exact R06.actual_matrix_at v n k2 k3 hk j
  · change Data.row07 _ _ _ _ j = SecondSourceAssembly811.serializedMatrix v n k2 k3 7 j
    exact R07.actual_matrix_at v n k2 k3 hk j
  · change Data.row08 _ _ _ _ j = SecondSourceAssembly811.serializedMatrix v n k2 k3 8 j
    exact R08.actual_matrix_at v n k2 k3 hk j
  · change Data.row09 _ _ _ _ j = SecondSourceAssembly811.serializedMatrix v n k2 k3 9 j
    exact R09.actual_matrix_at v n k2 k3 hk j
  · change Data.row10 _ _ _ _ j = SecondSourceAssembly811.serializedMatrix v n k2 k3 10 j
    exact R10.actual_matrix_at v n k2 k3 hk j
  · change Data.row11 _ _ _ _ j = SecondSourceAssembly811.serializedMatrix v n k2 k3 11 j
    exact R11.actual_matrix_at v n k2 k3 hk j
  · change Data.row12 _ _ _ _ j = SecondSourceAssembly811.serializedMatrix v n k2 k3 12 j
    exact R12.actual_matrix_at v n k2 k3 hk j
  · change Data.row13 _ _ _ _ j = SecondSourceAssembly811.serializedMatrix v n k2 k3 13 j
    exact R13.actual_matrix_at v n k2 k3 hk j
  · change Data.row14 _ _ _ _ j = SecondSourceAssembly811.serializedMatrix v n k2 k3 14 j
    exact R14.actual_matrix_at v n k2 k3 hk j
  · change Data.row15 _ _ _ _ j = SecondSourceAssembly811.serializedMatrix v n k2 k3 15 j
    exact R15.actual_matrix_at v n k2 k3 hk j
  · change Data.row18 _ _ _ _ j = SecondSourceAssembly811.serializedMatrix v n k2 k3 18 j
    exact R18.actual_matrix_at v n k2 k3 hk j
  · change Data.row19 _ _ _ _ j = SecondSourceAssembly811.serializedMatrix v n k2 k3 19 j
    exact R19.actual_matrix_at v n k2 k3 hk j
  · change Data.row22 _ _ _ _ j = SecondSourceAssembly811.serializedMatrix v n k2 k3 22 j
    exact R22.actual_matrix_at v n k2 k3 hk j
  · change Data.row23 _ _ _ _ j = SecondSourceAssembly811.serializedMatrix v n k2 k3 23 j
    exact R23.actual_matrix_at v n k2 k3 hk j
  · change Data.row26 _ _ _ _ j = SecondSourceAssembly811.serializedMatrix v n k2 k3 26 j
    exact R26.actual_matrix_at v n k2 k3 hk j
  · change Data.row27 _ _ _ _ j = SecondSourceAssembly811.serializedMatrix v n k2 k3 27 j
    exact R27.actual_matrix_at v n k2 k3 hk j
  · change Data.row28 _ _ _ _ j = SecondSourceAssembly811.serializedMatrix v n k2 k3 28 j
    exact R28.actual_matrix_at v n k2 k3 hk j
  · change Data.row29 _ _ _ _ j = SecondSourceAssembly811.serializedMatrix v n k2 k3 29 j
    exact R29.actual_matrix_at v n k2 k3 hk j
  · change Data.row30 _ _ _ _ j = SecondSourceAssembly811.serializedMatrix v n k2 k3 30 j
    exact R30.actual_matrix_at v n k2 k3 hk j
  · change Data.row31 _ _ _ _ j = SecondSourceAssembly811.serializedMatrix v n k2 k3 31 j
    exact R31.actual_matrix_at v n k2 k3 hk j
  · change Data.row32 _ _ _ _ j = SecondSourceAssembly811.serializedMatrix v n k2 k3 32 j
    exact R32.actual_matrix_at v n k2 k3 hk j
  · change Data.row33 _ _ _ _ j = SecondSourceAssembly811.serializedMatrix v n k2 k3 33 j
    exact R33.actual_matrix_at v n k2 k3 hk j
  · change Data.row34 _ _ _ _ j = SecondSourceAssembly811.serializedMatrix v n k2 k3 34 j
    exact R34.actual_matrix_at v n k2 k3 hk j
  · change Data.row35 _ _ _ _ j = SecondSourceAssembly811.serializedMatrix v n k2 k3 35 j
    exact R35.actual_matrix_at v n k2 k3 hk j
  · change Data.row38 _ _ _ _ j = SecondSourceAssembly811.serializedMatrix v n k2 k3 38 j
    exact R38.actual_matrix_at v n k2 k3 hk j
  · change Data.row39 _ _ _ _ j = SecondSourceAssembly811.serializedMatrix v n k2 k3 39 j
    exact R39.actual_matrix_at v n k2 k3 hk j
  · change Data.row40 _ _ _ _ j = SecondSourceAssembly811.serializedMatrix v n k2 k3 40 j
    exact R40.actual_matrix_at v n k2 k3 hk j
  · change Data.row41 _ _ _ _ j = SecondSourceAssembly811.serializedMatrix v n k2 k3 41 j
    exact R41.actual_matrix_at v n k2 k3 hk j
  · change Data.row42 _ _ _ _ j = SecondSourceAssembly811.serializedMatrix v n k2 k3 42 j
    exact R42.actual_matrix_at v n k2 k3 hk j
  · change Data.row43 _ _ _ _ j = SecondSourceAssembly811.serializedMatrix v n k2 k3 43 j
    exact R43.actual_matrix_at v n k2 k3 hk j

theorem actual_selected_source_k2 (v : K) [Ore.QGeneric v] (n k2 k3 : ℕ)
    (hk : k2<n) (i : Fin 32) :
    ThirdEndpointSource811.serializedSource44 v n (k2+1) k3 (sourceRows32 i)=
      (selectedMatrix v (v^n) ((v^k2)^2) ((v^k3)^2)).mulVec
        (ThirdEndpointSource811.serializedSource44 v n k2 k3) i := by
  rw [SecondSourceAssembly811.actual_serialized_k2 v n k2 k3 hk]
  simp only [Matrix.mulVec, dotProduct]
  apply Finset.sum_congr rfl
  intro j _
  rw [actual_selected_matrix_at v n k2 k3 hk i j]

#print axioms actual_selected_matrix_at
#print axioms actual_selected_source_k2
end
end JonesRec.Holonomic.PhysicalSecondSelectedM811.Assembly
