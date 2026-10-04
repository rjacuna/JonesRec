import JonesRec.Holonomic.PhysicalSecondClass02Binding811
import JonesRec.Holonomic.PhysicalSecondClass04Binding811
import JonesRec.Holonomic.PhysicalSecondClass06Binding811
import JonesRec.Holonomic.PhysicalSecondClass08Binding811
import JonesRec.Holonomic.PhysicalSecondClass10Binding811
import JonesRec.Holonomic.PhysicalSecondClass12Binding811
import JonesRec.Holonomic.PhysicalSecondClass14Binding811
import JonesRec.Holonomic.PhysicalSecondClass18Binding811
import JonesRec.Holonomic.PhysicalSecondClass22Binding811
import JonesRec.Holonomic.PhysicalSecondClass26Binding811
import JonesRec.Holonomic.PhysicalSecondClass30Binding811
import JonesRec.Holonomic.PhysicalSecondClass34Binding811
import JonesRec.Holonomic.PhysicalSecondClass38Binding811
import JonesRec.Holonomic.PhysicalSecondClass40Binding811
import JonesRec.Holonomic.PhysicalSecondClass42Binding811

/-! Complete original 44-column interior identity, consuming the checked
local balances without a source recurrence or annihilation premise. -/
namespace JonesRec.Holonomic.PhysicalSecondInterior811
open PhysicalSecondScalarAssembly811 PhysicalSecondPrimitiveData811
variable {K : Type*} [Field K] [Algebra ℚ K]

theorem actual_interior (v : K) [Ore.QGeneric v]
    (hv : Transcendental ℚ v) (n k3 : ℕ) :
    InteriorCoefficient v n k3 (PhysicalSecondQuotientRow811.row v (v^n) ((v^k3)^2))
      (fun k => originalPrimitiveRow v (v^n) ((v^k)^2) ((v^k3)^2)) := by
  intro k hk
  funext j
  fin_cases j
  · exact PhysicalSecondFluxZeroClasses811.actual_local_balance v hv n k k3 hk 0 (by simp [PhysicalSecondFluxZeroClasses811.ZeroColumn, PhysicalSecondClass04Binding811.Class04])
  · exact PhysicalSecondFluxZeroClasses811.actual_local_balance v hv n k k3 hk 1 (by simp [PhysicalSecondFluxZeroClasses811.ZeroColumn, PhysicalSecondClass04Binding811.Class04])
  · exact PhysicalSecondClass02Binding811.actual_local_balance v hv n k k3 hk
  · exact PhysicalSecondClass02Binding811.actual_local_balance_three v hv n k k3 hk
  · exact PhysicalSecondClass04Binding811.actual_local_balance v hv n k k3 hk 4 (by simp [PhysicalSecondFluxZeroClasses811.ZeroColumn, PhysicalSecondClass04Binding811.Class04])
  · exact PhysicalSecondClass04Binding811.actual_local_balance v hv n k k3 hk 5 (by simp [PhysicalSecondFluxZeroClasses811.ZeroColumn, PhysicalSecondClass04Binding811.Class04])
  · exact PhysicalSecondClass06Binding811.actual_local_balance v hv n k k3 hk
  · exact PhysicalSecondClass06Binding811.actual_local_balance_seven v hv n k k3 hk
  · exact PhysicalSecondClass08Binding811.actual_local_balance v hv n k k3 hk
  · exact PhysicalSecondClass08Binding811.actual_local_balance_9 v hv n k k3 hk
  · exact PhysicalSecondClass10Binding811.actual_local_balance v hv n k k3 hk
  · exact PhysicalSecondClass10Binding811.actual_local_balance_eleven v hv n k k3 hk
  · exact PhysicalSecondClass12Binding811.actual_local_balance v hv n k k3 hk
  · exact PhysicalSecondClass12Binding811.actual_local_balance_13 v hv n k k3 hk
  · exact PhysicalSecondClass14Binding811.actual_local_balance v hv n k k3 hk
  · exact PhysicalSecondClass14Binding811.actual_local_balance_fifteen v hv n k k3 hk
  · exact PhysicalSecondFluxZeroClasses811.actual_local_balance v hv n k k3 hk 16 (by simp [PhysicalSecondFluxZeroClasses811.ZeroColumn, PhysicalSecondClass04Binding811.Class04])
  · exact PhysicalSecondFluxZeroClasses811.actual_local_balance v hv n k k3 hk 17 (by simp [PhysicalSecondFluxZeroClasses811.ZeroColumn, PhysicalSecondClass04Binding811.Class04])
  · exact PhysicalSecondClass18Binding811.actual_local_balance v hv n k k3 hk
  · exact PhysicalSecondClass18Binding811.actual_local_balance_nineteen v hv n k k3 hk
  · exact PhysicalSecondClass04Binding811.actual_local_balance v hv n k k3 hk 20 (by simp [PhysicalSecondFluxZeroClasses811.ZeroColumn, PhysicalSecondClass04Binding811.Class04])
  · exact PhysicalSecondClass04Binding811.actual_local_balance v hv n k k3 hk 21 (by simp [PhysicalSecondFluxZeroClasses811.ZeroColumn, PhysicalSecondClass04Binding811.Class04])
  · exact PhysicalSecondClass22Binding811.actual_local_balance v hv n k k3 hk
  · exact PhysicalSecondClass22Binding811.actual_local_balance_twenty_three v hv n k k3 hk
  · exact PhysicalSecondFluxZeroClasses811.actual_local_balance v hv n k k3 hk 24 (by simp [PhysicalSecondFluxZeroClasses811.ZeroColumn, PhysicalSecondClass04Binding811.Class04])
  · exact PhysicalSecondFluxZeroClasses811.actual_local_balance v hv n k k3 hk 25 (by simp [PhysicalSecondFluxZeroClasses811.ZeroColumn, PhysicalSecondClass04Binding811.Class04])
  · exact PhysicalSecondClass26Binding811.actual_local_balance v hv n k k3 hk
  · exact PhysicalSecondClass26Binding811.actual_local_balance_twenty_seven v hv n k k3 hk
  · exact PhysicalSecondClass08Binding811.actual_local_balance_28 v hv n k k3 hk
  · exact PhysicalSecondClass08Binding811.actual_local_balance_29 v hv n k k3 hk
  · exact PhysicalSecondClass30Binding811.actual_local_balance v hv n k k3 hk
  · exact PhysicalSecondClass30Binding811.actual_local_balance_thirty_one v hv n k k3 hk
  · exact PhysicalSecondClass12Binding811.actual_local_balance_32 v hv n k k3 hk
  · exact PhysicalSecondClass12Binding811.actual_local_balance_33 v hv n k k3 hk
  · exact PhysicalSecondClass34Binding811.actual_local_balance v hv n k k3 hk
  · exact PhysicalSecondClass34Binding811.actual_local_balance_thirty_five v hv n k k3 hk
  · exact PhysicalSecondFluxZeroClasses811.actual_local_balance v hv n k k3 hk 36 (by simp [PhysicalSecondFluxZeroClasses811.ZeroColumn, PhysicalSecondClass04Binding811.Class04])
  · exact PhysicalSecondFluxZeroClasses811.actual_local_balance v hv n k k3 hk 37 (by simp [PhysicalSecondFluxZeroClasses811.ZeroColumn, PhysicalSecondClass04Binding811.Class04])
  · exact PhysicalSecondClass38Binding811.actual_local_balance v hv n k k3 hk
  · exact PhysicalSecondClass38Binding811.actual_local_balance_thirty_nine v hv n k k3 hk
  · exact PhysicalSecondClass40Binding811.actual_local_balance v hv n k k3 hk
  · exact PhysicalSecondClass40Binding811.actual_local_balance_41 v hv n k k3 hk
  · exact PhysicalSecondClass42Binding811.actual_local_balance v hv n k k3 hk
  · exact PhysicalSecondClass42Binding811.actual_local_balance_forty_three v hv n k k3 hk

#print axioms actual_interior
end JonesRec.Holonomic.PhysicalSecondInterior811
