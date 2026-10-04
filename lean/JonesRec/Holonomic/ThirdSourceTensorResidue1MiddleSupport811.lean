import JonesRec.Holonomic.ThirdSourceTensorResidue1Recipe811
namespace JonesRec.Holonomic.ThirdSourceTensorResidue1MiddleSupport811
open ThirdSourceTensorResidue1Recipe811 ThirdSourceTensorCanonicalBinding811 ThirdSourceTensorSelectedBinding811
noncomputable section
variable {K : Type*} [Field K]
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000

theorem selected4 (v N Y Z : K) (i : Fin 20) :
    coreSelected v N Y (selectedRows i) 4 = if i=6 then coreSelected v N Y 9 4 else if i=14 then coreSelected v N Y 31 4 else if i=16 then coreSelected v N Y 47 4 else 0 := by
  fin_cases i
  all_goals rfl
#print axioms selected4

theorem linear4 (v N Y Z : K) (i : Fin 4) :
    coreWeight 0 v N Y Z (linearRows i) 4 = if i=0 then coreWeight 0 v N Y Z 4 4 else 0 := by
  fin_cases i
  all_goals first | rfl | (change (0:K)*_ - 0=0; simp) | (change (_*(0:K))*_ - 0=0; simp) | (change (_:K)*(0:K)-0=0; simp)
#print axioms linear4

theorem zero4 (v N Y Z : K) (i : Fin 3) :
    coreWeight 1 v N Y Z (zeroRows i) 4 = if i=0 then coreWeight 1 v N Y Z 2 4 else 0 := by
  fin_cases i
  all_goals first | rfl | (change (0:K)*_ - 0=0; simp) | (change (_*(0:K))*_ - 0=0; simp) | (change (_:K)*(0:K)-0=0; simp)
#print axioms zero4

theorem selected5 (v N Y Z : K) (i : Fin 20) :
    coreSelected v N Y (selectedRows i) 5 = if i=7 then coreSelected v N Y 10 5 else if i=17 then coreSelected v N Y 48 5 else 0 := by
  fin_cases i
  all_goals rfl
#print axioms selected5

theorem linear5 (v N Y Z : K) (i : Fin 4) :
    coreWeight 0 v N Y Z (linearRows i) 5 = if i=0 then coreWeight 0 v N Y Z 4 5 else if i=1 then coreWeight 0 v N Y Z 5 5 else 0 := by
  fin_cases i
  all_goals first | rfl | (change (0:K)*_ - 0=0; simp) | (change (_*(0:K))*_ - 0=0; simp) | (change (_:K)*(0:K)-0=0; simp)
#print axioms linear5

theorem zero5 (v N Y Z : K) (i : Fin 3) :
    coreWeight 1 v N Y Z (zeroRows i) 5 = if i=0 then coreWeight 1 v N Y Z 2 5 else if i=1 then coreWeight 1 v N Y Z 5 5 else 0 := by
  fin_cases i
  all_goals first | rfl | (change (0:K)*_ - 0=0; simp) | (change (_*(0:K))*_ - 0=0; simp) | (change (_:K)*(0:K)-0=0; simp)
#print axioms zero5

theorem selected6 (v N Y Z : K) (i : Fin 20) :
    coreSelected v N Y (selectedRows i) 6 = if i=8 then coreSelected v N Y 11 6 else if i=15 then coreSelected v N Y 32 6 else if i=18 then coreSelected v N Y 49 6 else 0 := by
  fin_cases i
  all_goals rfl
#print axioms selected6

theorem linear6 (v N Y Z : K) (i : Fin 4) :
    coreWeight 0 v N Y Z (linearRows i) 6 = if i=2 then coreWeight 0 v N Y Z 6 6 else 0 := by
  fin_cases i
  all_goals first | rfl | (change (0:K)*_ - 0=0; simp) | (change (_*(0:K))*_ - 0=0; simp) | (change (_:K)*(0:K)-0=0; simp)
#print axioms linear6

theorem zero6 (v N Y Z : K) (i : Fin 3) :
    coreWeight 1 v N Y Z (zeroRows i) 6 = if i=0 then coreWeight 1 v N Y Z 2 6 else 0 := by
  fin_cases i
  all_goals first | rfl | (change (0:K)*_ - 0=0; simp) | (change (_*(0:K))*_ - 0=0; simp) | (change (_:K)*(0:K)-0=0; simp)
#print axioms zero6

theorem selected7 (v N Y Z : K) (i : Fin 20) :
    coreSelected v N Y (selectedRows i) 7 = if i=9 then coreSelected v N Y 12 7 else if i=19 then coreSelected v N Y 50 7 else 0 := by
  fin_cases i
  all_goals rfl
#print axioms selected7

theorem linear7 (v N Y Z : K) (i : Fin 4) :
    coreWeight 0 v N Y Z (linearRows i) 7 = if i=2 then coreWeight 0 v N Y Z 6 7 else if i=3 then coreWeight 0 v N Y Z 7 7 else 0 := by
  fin_cases i
  all_goals first | rfl | (change (0:K)*_ - 0=0; simp) | (change (_*(0:K))*_ - 0=0; simp) | (change (_:K)*(0:K)-0=0; simp)
#print axioms linear7

theorem zero7 (v N Y Z : K) (i : Fin 3) :
    coreWeight 1 v N Y Z (zeroRows i) 7 = if i=0 then coreWeight 1 v N Y Z 2 7 else if i=2 then coreWeight 1 v N Y Z 7 7 else 0 := by
  fin_cases i
  all_goals first | rfl | (change (0:K)*_ - 0=0; simp) | (change (_*(0:K))*_ - 0=0; simp) | (change (_:K)*(0:K)-0=0; simp)
#print axioms zero7
end
end JonesRec.Holonomic.ThirdSourceTensorResidue1MiddleSupport811
