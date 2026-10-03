import JonesRec.Holonomic.Born3SecondBinding811.R0
import JonesRec.Holonomic.Born3SecondBinding811.R1
import JonesRec.Holonomic.Born3SecondBinding811.R2
import JonesRec.Holonomic.Born3SecondBinding811.R3
import JonesRec.Holonomic.Born3SecondBinding811.R4
import JonesRec.Holonomic.Born3SecondBinding811.R5
import JonesRec.Holonomic.Born3SecondBinding811.R6
import JonesRec.Holonomic.Born3SecondBinding811.R7
import JonesRec.Holonomic.Born3SecondBinding811.R8
import JonesRec.Holonomic.Born3SecondBinding811.R9
import JonesRec.Holonomic.Born3SecondBinding811.R10

namespace JonesRec.Holonomic.Born3SecondBinding811
noncomputable section
variable {K : Type*} [Field K]
theorem original_k11_binding (v N Y : K) (h : ThirdSourceIndex811.Regular v N 1 Y)
    (hQ : v^2*N^2-1 ≠ 0) (hT : v^4*N^2-1 ≠ 0) :
    originalK11 v N Y=compactK11 v N Y := by
  ext r c
  fin_cases r
  · exact R0.original_binding v N Y h hQ hT c
  · exact R1.original_binding v N Y h hQ hT c
  · exact R2.original_binding v N Y h hQ hT c
  · exact R3.original_binding v N Y h hQ hT c
  · exact R4.original_binding v N Y h hQ hT c
  · exact R5.original_binding v N Y h hQ hT c
  · exact R6.original_binding v N Y h hQ hT c
  · exact R7.original_binding v N Y h hQ hT c
  · exact R8.original_binding v N Y h hQ hT c
  · exact R9.original_binding v N Y h hQ hT c
  · exact R10.original_binding v N Y h hQ hT c
#print axioms original_k11_binding
end
end JonesRec.Holonomic.Born3SecondBinding811
