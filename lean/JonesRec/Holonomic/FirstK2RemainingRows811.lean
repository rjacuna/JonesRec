import JonesRec.Holonomic.FirstK2RemainingRows811.R0T0
import JonesRec.Holonomic.FirstK2RemainingRows811.R0T1
import JonesRec.Holonomic.FirstK2RemainingRows811.R0T2
import JonesRec.Holonomic.FirstK2RemainingRows811.R0T3
import JonesRec.Holonomic.FirstK2RemainingRows811.R1T0
import JonesRec.Holonomic.FirstK2RemainingRows811.R1T1
import JonesRec.Holonomic.FirstK2RemainingRows811.R1T2
import JonesRec.Holonomic.FirstK2RemainingRows811.R1T3

namespace JonesRec.Holonomic.FirstK2RemainingRows811
noncomputable section
variable {K : Type*} [Field K]
theorem original_remaining_binding (v N Y Z : K) (h : ThirdSourceIndex811.Regular v N 1 Y)
    (hZ : Z ≠ 0) (hQ : v^2*N^2-1 ≠ 0) (hT : v^4*N^2-1 ≠ 0)
    (r : Fin 2) (t : Fin 4) (c : Fin 44) :
    originalRemaining v N Y Z r t c=targetEntry v N Y Z r t c := by
  fin_cases r <;> fin_cases t
  · exact R0T0.original_binding v N Y Z h hZ hQ hT c
  · exact R0T1.original_binding v N Y Z h hZ hQ hT c
  · exact R0T2.original_binding v N Y Z h hZ hQ hT c
  · exact R0T3.original_binding v N Y Z h hZ hQ hT c
  · exact R1T0.original_binding v N Y Z h hZ hQ hT c
  · exact R1T1.original_binding v N Y Z h hZ hQ hT c
  · exact R1T2.original_binding v N Y Z h hZ hQ hT c
  · exact R1T3.original_binding v N Y Z h hZ hQ hT c
#print axioms original_remaining_binding
end
end JonesRec.Holonomic.FirstK2RemainingRows811
