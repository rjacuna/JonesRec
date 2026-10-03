import JonesRec.Holonomic.FirstK2CoefficientRecipes811
import JonesRec.Holonomic.FirstK2ScalarGuards811

namespace JonesRec.Holonomic.FirstK2TermComparisons811
open Recon.PolynomialCircuit JonesRec.Ore.Check.A811FirstK2Scalar
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000000
abbrev Regular (v N Y X : K) := FirstK2ScalarGuards811.Regular v N Y X
def originalNumerator (r : Fin 2) (c : Fin 4) : Fin 19 → Expr 4 :=
  (![![FULLINCIDENT_K2_0_C0.originalNumeratorCircuits,FULLINCIDENT_K2_0_C1.originalNumeratorCircuits,
      FULLINCIDENT_K2_0_C2.originalNumeratorCircuits,FULLINCIDENT_K2_0_C3.originalNumeratorCircuits],
    ![(fun _ => .int 0),(fun _ => .int 0),FULLINCIDENT_K2_5_C2.originalNumeratorCircuits,
      FULLINCIDENT_K2_5_C3.originalNumeratorCircuits]] r) c
def originalDenominator (r : Fin 2) (c : Fin 4) : Fin 19 → Expr 4 :=
  (![![FULLINCIDENT_K2_0_C0.originalDenominatorCircuits,FULLINCIDENT_K2_0_C1.originalDenominatorCircuits,
      FULLINCIDENT_K2_0_C2.originalDenominatorCircuits,FULLINCIDENT_K2_0_C3.originalDenominatorCircuits],
    ![(fun _ => .int 1),(fun _ => .int 1),FULLINCIDENT_K2_5_C2.originalDenominatorCircuits,
      FULLINCIDENT_K2_5_C3.originalDenominatorCircuits]] r) c
def originalTerm (v N Y X : K) (r : Fin 2) (c : Fin 4) (i : Fin 19) : K :=
  eval ![v,N,Y,X] (originalNumerator r c i)/eval ![v,N,Y,X] (originalDenominator r c i)
theorem original_scalar_sum (v N Y X : K) (h : Regular v N Y X) (r : Fin 2) (c : Fin 4) :
    ∑ i,originalTerm v N Y X r c i=0 := by
  fin_cases r <;> fin_cases c
  · exact FULLINCIDENT_K2_0_C0.original_rational_algebra _
      (FirstK2ScalarGuards811.N0.original_denominators_ne v N Y X h)
      (FirstK2ScalarGuards811.N0.original_common_ne v N Y X h)
  · exact FULLINCIDENT_K2_0_C1.original_rational_algebra _
      (FirstK2ScalarGuards811.N1.original_denominators_ne v N Y X h)
      (FirstK2ScalarGuards811.N1.original_common_ne v N Y X h)
  · exact FULLINCIDENT_K2_0_C2.original_rational_algebra _
      (FirstK2ScalarGuards811.N2.original_denominators_ne v N Y X h)
      (FirstK2ScalarGuards811.N2.original_common_ne v N Y X h)
  · exact FULLINCIDENT_K2_0_C3.original_rational_algebra _
      (FirstK2ScalarGuards811.N3.original_denominators_ne v N Y X h)
      (FirstK2ScalarGuards811.N3.original_common_ne v N Y X h)
  · simp [originalTerm,originalNumerator,eval]
  · simp [originalTerm,originalNumerator,eval]
  · exact FULLINCIDENT_K2_5_C2.original_rational_algebra _
      (FirstK2ScalarGuards811.N22.original_denominators_ne v N Y X h)
      (FirstK2ScalarGuards811.N22.original_common_ne v N Y X h)
  · exact FULLINCIDENT_K2_5_C3.original_rational_algebra _
      (FirstK2ScalarGuards811.N23.original_denominators_ne v N Y X h)
      (FirstK2ScalarGuards811.N23.original_common_ne v N Y X h)
def S : Expr 4 := (.add (.pow (.var 0) 2) (.mul (.int (-1)) (.int (1))))
def C : Expr 4 := (.add (.mul (.pow (.var 0) 6) (.pow (.var 1) 4)) (.mul (.int (-1)) (.int (1))))
def R1 : Expr 4 := (.add (.mul (.pow (.var 0) 2) (.var 3)) (.mul (.int (-1)) (.int (1))))
def H1 : Expr 4 := (.add (.mul (.mul (.pow (.var 0) 4) (.pow (.var 1) 2)) (.var 3)) (.mul (.int (-1)) (.int (1))))
def R2 : Expr 4 := (.add (.mul (.pow (.var 0) 2) (.var 2)) (.mul (.int (-1)) (.int (1))))
def H2 : Expr 4 := (.add (.mul (.mul (.pow (.var 0) 4) (.pow (.var 1) 2)) (.var 2)) (.mul (.int (-1)) (.int (1))))
def I2 : Expr 4 := (.add (.pow (.var 1) 2) (.mul (.int (-1)) (.var 2)))
def YmN : Expr 4 := (.add (.var 2) (.mul (.int (-1)) (.pow (.var 1) 2)))
def A1 : Expr 4 := (.add (.mul (.pow (.var 0) 2) (.pow (.var 1) 2)) (.mul (.int (-1)) (.var 3)))
def A2 : Expr 4 := (.add (.mul (.pow (.var 0) 2) (.pow (.var 1) 2)) (.mul (.int (-1)) (.var 2)))
def Q : Expr 4 := (.add (.mul (.pow (.var 0) 2) (.pow (.var 1) 2)) (.mul (.int (-1)) (.int (1))))
def leafNum0 : Expr 4 := (.mul (.mul (.int (-1)) (.var 0)) R1)
def leafDen0 : Expr 4 := (.pow S 2)
def leafNum1 : Expr 4 := (.mul Q A1)
def leafDen1 : Expr 4 := (.mul (.mul (.pow (.var 1) 2) (.var 3)) (.mul (.var 0) (.mul (.pow S 2) C)))
def leafNum2 : Expr 4 := (.int (0))
def leafDen2 : Expr 4 := (.int (1))
def leafNum3 : Expr 4 := (.mul A1 H1)
def leafDen3 : Expr 4 := (.mul (.mul (.pow (.var 1) 2) (.var 3)) (.mul (.var 0) (.pow S 2)))
def node1Num0 : Expr 4 := (.mul (.int (-1)) (.mul (.var 0) (.mul R1 (.add (.mul (.mul (.pow (.var 0) 2) (.var 3)) (.var 2)) (.mul (.int (-1)) (.int (1)))))))
def node1Den0 : Expr 4 := (.mul (.var 3) (.pow S 2))
def node1Num1 : Expr 4 := (.mul (.int (-1)) (.mul (.mul (.pow (.var 0) 5) Q) (.mul A1 A2)))
def node1Den1 : Expr 4 := (.mul (.pow S 2) C)
def node1Num2 : Expr 4 := (.int (0))
def node1Den2 : Expr 4 := (.int (1))
def node1Num3 : Expr 4 := (.mul A1 H1)
def node1Den3 : Expr 4 := (.mul (.mul (.pow (.var 1) 2) (.var 3)) (.mul (.var 0) (.pow S 2)))
def node2Num0 : Expr 4 := (.mul (.int (-1)) (.mul (.var 0) (.mul R2 (.add (.mul (.mul (.pow (.var 0) 2) (.var 2)) (.var 3)) (.mul (.int (-1)) (.int (1)))))))
def node2Den0 : Expr 4 := (.mul (.var 2) (.pow S 2))
def node2Num1 : Expr 4 := (.mul (.int (-1)) (.mul (.mul (.pow (.var 0) 5) Q) (.mul A2 A1)))
def node2Den1 : Expr 4 := (.mul (.pow S 2) C)
def node2Num2 : Expr 4 := (.int (0))
def node2Den2 : Expr 4 := (.int (1))
def node2Num3 : Expr 4 := (.mul A2 H2)
def node2Den3 : Expr 4 := (.mul (.mul (.pow (.var 1) 2) (.var 2)) (.mul (.var 0) (.pow S 2)))
def indexNum : Expr 4 := (.mul (.int (-1)) (.mul (.pow (.var 1) 2) (.mul (.pow (.var 2) 2) (.pow S 4))))
def indexDen : Expr 4 := (.mul (.pow R2 2) (.mul I2 H2))
def bNum0 : Expr 4 := (.add (.add (.mul (.mul (.pow (.var 0) 3) (.pow (.var 1) 2)) (.mul (.pow (.var 2) 2) (.var 3))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 5)) (.mul (.pow (.var 1) 2) (.mul (.pow (.var 2) 2) (.var 3)))) (.mul (.mul (.int (-1)) (.pow (.var 0) 5)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))))) (.add (.mul (.mul (.pow (.var 0) 7) (.pow (.var 1) 2)) (.mul (.pow (.var 2) 2) (.var 3))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 7)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 9)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))))))
def bDen0 : Expr 4 := (.mul (.mul I2 (.mul (.pow R2 2) H2)) (.int (1)))
def cNum0 : Expr 4 := (.add (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 5)) (.mul (.pow (.var 1) 4) (.mul (.pow (.var 2) 2) (.pow (.var 3) 2)))) (.add (.mul (.mul (.int (6)) (.pow (.var 0) 7)) (.mul (.pow (.var 1) 4) (.mul (.pow (.var 2) 2) (.pow (.var 3) 2)))) (.mul (.mul (.int (-15)) (.pow (.var 0) 9)) (.mul (.pow (.var 1) 4) (.mul (.pow (.var 2) 2) (.pow (.var 3) 2)))))) (.add (.add (.mul (.mul (.int (20)) (.pow (.var 0) 11)) (.mul (.pow (.var 1) 4) (.mul (.pow (.var 2) 2) (.pow (.var 3) 2)))) (.mul (.mul (.int (-15)) (.pow (.var 0) 13)) (.mul (.pow (.var 1) 4) (.mul (.pow (.var 2) 2) (.pow (.var 3) 2))))) (.add (.mul (.mul (.int (6)) (.pow (.var 0) 15)) (.mul (.pow (.var 1) 4) (.mul (.pow (.var 2) 2) (.pow (.var 3) 2)))) (.mul (.mul (.int (-1)) (.pow (.var 0) 17)) (.mul (.pow (.var 1) 4) (.mul (.pow (.var 2) 2) (.pow (.var 3) 2)))))))
def cDen0 : Expr 4 := (.mul (.mul (.mul I2 (.pow R2 2)) (.mul (.pow R1 2) (.mul H2 H1))) (.int (1)))
def bNum1 : Expr 4 := (.add (.add (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 7)) (.mul (.pow (.var 1) 4) (.mul (.pow (.var 2) 3) (.var 3)))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 9)) (.mul (.pow (.var 1) 4) (.mul (.pow (.var 2) 3) (.var 3)))) (.mul (.pow (.var 0) 9) (.mul (.pow (.var 1) 6) (.pow (.var 2) 3))))) (.add (.mul (.mul (.pow (.var 0) 9) (.pow (.var 1) 6)) (.mul (.pow (.var 2) 2) (.var 3))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 11)) (.mul (.pow (.var 1) 4) (.mul (.pow (.var 2) 3) (.var 3)))) (.mul (.mul (.int (-2)) (.pow (.var 0) 11)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 3)))))) (.add (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 11)) (.mul (.pow (.var 1) 6) (.mul (.pow (.var 2) 2) (.var 3)))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 11)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 2))) (.mul (.pow (.var 0) 13) (.mul (.pow (.var 1) 6) (.pow (.var 2) 3))))) (.add (.mul (.mul (.pow (.var 0) 13) (.pow (.var 1) 6)) (.mul (.pow (.var 2) 2) (.var 3))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 13)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 15)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 2)))))))
def bDen1 : Expr 4 := (.mul (.mul I2 (.mul (.pow R2 2) H2)) C)
def cNum1 : Expr 4 := (.add (.add (.add (.mul (.mul (.pow (.var 0) 9) (.pow (.var 1) 6)) (.mul (.pow (.var 2) 3) (.pow (.var 3) 2))) (.add (.mul (.mul (.int (-6)) (.pow (.var 0) 11)) (.mul (.pow (.var 1) 6) (.mul (.pow (.var 2) 3) (.pow (.var 3) 2)))) (.mul (.mul (.int (-1)) (.pow (.var 0) 11)) (.mul (.pow (.var 1) 8) (.mul (.pow (.var 2) 2) (.pow (.var 3) 2)))))) (.add (.add (.mul (.mul (.int (15)) (.pow (.var 0) 13)) (.mul (.pow (.var 1) 6) (.mul (.pow (.var 2) 3) (.pow (.var 3) 2)))) (.mul (.mul (.int (6)) (.pow (.var 0) 13)) (.mul (.pow (.var 1) 8) (.mul (.pow (.var 2) 2) (.pow (.var 3) 2))))) (.add (.mul (.mul (.int (-20)) (.pow (.var 0) 15)) (.mul (.pow (.var 1) 6) (.mul (.pow (.var 2) 3) (.pow (.var 3) 2)))) (.mul (.mul (.int (-15)) (.pow (.var 0) 15)) (.mul (.pow (.var 1) 8) (.mul (.pow (.var 2) 2) (.pow (.var 3) 2))))))) (.add (.add (.mul (.mul (.int (15)) (.pow (.var 0) 17)) (.mul (.pow (.var 1) 6) (.mul (.pow (.var 2) 3) (.pow (.var 3) 2)))) (.add (.mul (.mul (.int (20)) (.pow (.var 0) 17)) (.mul (.pow (.var 1) 8) (.mul (.pow (.var 2) 2) (.pow (.var 3) 2)))) (.mul (.mul (.int (-6)) (.pow (.var 0) 19)) (.mul (.pow (.var 1) 6) (.mul (.pow (.var 2) 3) (.pow (.var 3) 2)))))) (.add (.add (.mul (.mul (.int (-15)) (.pow (.var 0) 19)) (.mul (.pow (.var 1) 8) (.mul (.pow (.var 2) 2) (.pow (.var 3) 2)))) (.mul (.mul (.pow (.var 0) 21) (.pow (.var 1) 6)) (.mul (.pow (.var 2) 3) (.pow (.var 3) 2)))) (.add (.mul (.mul (.int (6)) (.pow (.var 0) 21)) (.mul (.pow (.var 1) 8) (.mul (.pow (.var 2) 2) (.pow (.var 3) 2)))) (.mul (.mul (.int (-1)) (.pow (.var 0) 23)) (.mul (.pow (.var 1) 8) (.mul (.pow (.var 2) 2) (.pow (.var 3) 2))))))))
def cDen1 : Expr 4 := (.mul (.mul (.mul I2 (.pow R2 2)) (.mul (.pow R1 2) (.mul H2 H1))) C)
def aNum0 : Expr 4 := (.add (.add (.add (.mul (.var 0) (.pow (.var 2) 3)) (.mul (.mul (.int (-1)) (.var 0)) (.mul (.pow (.var 1) 2) (.var 2)))) (.add (.mul (.int (-2)) (.mul (.pow (.var 0) 3) (.pow (.var 2) 3))) (.mul (.mul (.int (2)) (.pow (.var 0) 3)) (.mul (.pow (.var 1) 2) (.var 2))))) (.add (.add (.mul (.pow (.var 0) 5) (.pow (.var 2) 3)) (.mul (.mul (.int (-1)) (.pow (.var 0) 5)) (.mul (.pow (.var 1) 2) (.var 2)))) (.add (.mul (.pow (.var 0) 5) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 7)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))) (.mul (.pow (.var 0) 9) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2)))))))
def aDen0 : Expr 4 := (.mul (.mul (.int (1)) (.mul (.pow (.var 0) 0) (.pow (.var 1) 0))) (.mul (.mul YmN (.pow R2 2)) (.mul (.pow C 0) H2)))
def aNum1 : Expr 4 := (.add (.add (.pow (.var 2) 3) (.add (.mul (.int (-2)) (.mul (.pow (.var 0) 2) (.pow (.var 2) 3))) (.mul (.mul (.int (-1)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2))))) (.add (.mul (.pow (.var 0) 4) (.pow (.var 2) 3)) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2))))))
def aDen1 : Expr 4 := (.mul (.mul (.int (1)) (.mul (.pow (.var 0) 3) (.pow (.var 1) 2))) (.mul (.mul YmN (.pow R2 2)) (.mul (.pow C 0) H2)))
def aNum2 : Expr 4 := (.add (.add (.mul (.var 0) (.pow (.var 2) 3)) (.add (.mul (.int (-2)) (.mul (.pow (.var 0) 3) (.pow (.var 2) 3))) (.mul (.mul (.int (-1)) (.pow (.var 0) 3)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2))))) (.add (.mul (.pow (.var 0) 5) (.pow (.var 2) 3)) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 5)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 7)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2))))))
def aDen2 : Expr 4 := (.mul (.mul (.int (-1)) (.mul (.pow (.var 0) 0) (.pow (.var 1) 0))) (.mul (.mul YmN (.pow R2 2)) (.mul (.pow C 1) H2)))
def aNum3 : Expr 4 := (.add (.add (.pow (.var 2) 3) (.add (.mul (.int (-2)) (.mul (.pow (.var 0) 2) (.pow (.var 2) 3))) (.mul (.mul (.int (-1)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2))))) (.add (.mul (.pow (.var 0) 4) (.pow (.var 2) 3)) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2))))))
def aDen3 : Expr 4 := (.mul (.mul (.int (1)) (.mul (.pow (.var 0) 3) (.pow (.var 1) 2))) (.mul (.mul YmN (.pow R2 2)) (.mul (.pow C 0) H2)))
def aNum4 : Expr 4 := (.add (.add (.mul (.int (-1)) (.mul (.var 0) (.pow (.var 2) 3))) (.add (.mul (.int (2)) (.mul (.pow (.var 0) 3) (.pow (.var 2) 3))) (.mul (.pow (.var 0) 3) (.mul (.pow (.var 1) 2) (.pow (.var 2) 3))))) (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 5) (.pow (.var 2) 3))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 5)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 3))) (.mul (.pow (.var 0) 7) (.mul (.pow (.var 1) 2) (.pow (.var 2) 3))))))
def aDen4 : Expr 4 := (.mul (.mul (.int (1)) (.mul (.pow (.var 0) 0) (.pow (.var 1) 0))) (.mul (.mul YmN (.pow R2 2)) (.mul (.pow C 1) H2)))
def aNum5 : Expr 4 := (.add (.add (.pow (.var 2) 3) (.add (.mul (.int (-2)) (.mul (.pow (.var 0) 2) (.pow (.var 2) 3))) (.mul (.mul (.int (-1)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2))))) (.add (.mul (.pow (.var 0) 4) (.pow (.var 2) 3)) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2))))))
def aDen5 : Expr 4 := (.mul (.mul (.int (1)) (.mul (.pow (.var 0) 3) (.pow (.var 1) 2))) (.mul (.mul YmN (.pow R2 2)) (.mul (.pow C 0) H2)))
def aNum6 : Expr 4 := (.add (.add (.add (.mul (.var 0) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2))) (.add (.mul (.mul (.int (-1)) (.var 0)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 3))) (.mul (.mul (.int (-2)) (.pow (.var 0) 3)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2))))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 3)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 3))) (.add (.mul (.pow (.var 0) 5) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 5)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 3)))))) (.add (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 5)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))) (.add (.mul (.pow (.var 0) 5) (.mul (.pow (.var 1) 4) (.pow (.var 2) 3))) (.mul (.mul (.int (2)) (.pow (.var 0) 7)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 7)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 3))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 9)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))) (.mul (.pow (.var 0) 9) (.mul (.pow (.var 1) 4) (.pow (.var 2) 3)))))))
def aDen6 : Expr 4 := (.mul (.mul (.int (-1)) (.mul (.pow (.var 0) 0) (.pow (.var 1) 0))) (.mul (.mul YmN (.pow R2 2)) (.mul (.pow C 1) H2)))
def aNum7 : Expr 4 := (.add (.add (.add (.mul (.var 0) (.pow (.var 2) 3)) (.add (.mul (.int (-2)) (.mul (.pow (.var 0) 3) (.pow (.var 2) 3))) (.mul (.mul (.int (-1)) (.pow (.var 0) 3)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2))))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 3)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 3))) (.add (.mul (.pow (.var 0) 5) (.pow (.var 2) 3)) (.mul (.mul (.int (2)) (.pow (.var 0) 5)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2)))))) (.add (.add (.mul (.mul (.int (2)) (.pow (.var 0) 5)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 3))) (.add (.mul (.pow (.var 0) 5) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 7)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2))))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 7)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 3))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 7)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))) (.mul (.pow (.var 0) 9) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2)))))))
def aDen7 : Expr 4 := (.mul (.mul (.int (1)) (.mul (.pow (.var 0) 0) (.pow (.var 1) 0))) (.mul (.mul YmN (.pow R2 2)) (.mul (.pow C 2) H2)))
def aNum8 : Expr 4 := (.add (.add (.mul (.int (-1)) (.pow (.var 2) 3)) (.add (.mul (.int (2)) (.mul (.pow (.var 0) 2) (.pow (.var 2) 3))) (.mul (.pow (.var 0) 2) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2))))) (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 4) (.pow (.var 2) 3))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2))) (.mul (.pow (.var 0) 6) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2))))))
def aDen8 : Expr 4 := (.mul (.mul (.int (-1)) (.mul (.pow (.var 0) 3) (.pow (.var 1) 2))) (.mul (.mul YmN (.pow R2 2)) (.mul (.pow C 0) H2)))
def aNum9 : Expr 4 := (.add (.add (.add (.add (.mul (.var 0) (.mul (.pow (.var 1) 2) (.pow (.var 2) 3))) (.mul (.mul (.int (-2)) (.pow (.var 0) 3)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 3)))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 3)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))) (.mul (.pow (.var 0) 5) (.mul (.pow (.var 1) 2) (.pow (.var 2) 3))))) (.add (.add (.mul (.mul (.int (2)) (.pow (.var 0) 5)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))) (.mul (.mul (.int (-2)) (.pow (.var 0) 5)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 3)))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 7)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))) (.add (.mul (.mul (.int (4)) (.pow (.var 0) 7)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 3))) (.mul (.mul (.int (2)) (.pow (.var 0) 7)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 2))))))) (.add (.add (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 9)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 3))) (.mul (.mul (.int (-4)) (.pow (.var 0) 9)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 2)))) (.add (.mul (.pow (.var 0) 9) (.mul (.pow (.var 1) 6) (.pow (.var 2) 3))) (.mul (.mul (.int (2)) (.pow (.var 0) 11)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 2))))) (.add (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 11)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 3))) (.mul (.mul (.int (-1)) (.pow (.var 0) 11)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 2)))) (.add (.mul (.pow (.var 0) 13) (.mul (.pow (.var 1) 6) (.pow (.var 2) 3))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 13)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 15)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 2))))))))
def aDen9 : Expr 4 := (.mul (.mul (.int (-1)) (.mul (.pow (.var 0) 0) (.pow (.var 1) 0))) (.mul (.mul YmN (.pow R2 2)) (.mul (.pow C 2) H2)))
def aNum10 : Expr 4 := (.add (.add (.add (.mul (.mul (.int (-1)) (.var 0)) (.mul (.pow (.var 1) 2) (.var 2))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 3)) (.mul (.pow (.var 1) 2) (.var 2))) (.mul (.pow (.var 0) 3) (.mul (.pow (.var 1) 2) (.pow (.var 2) 3))))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 5)) (.mul (.pow (.var 1) 2) (.var 2))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 5)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 3))) (.mul (.pow (.var 0) 5) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2)))))) (.add (.add (.mul (.pow (.var 0) 7) (.mul (.pow (.var 1) 2) (.pow (.var 2) 3))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 7)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 7)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 3))))) (.add (.mul (.pow (.var 0) 9) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 9)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 3))) (.mul (.mul (.int (-1)) (.pow (.var 0) 11)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 3)))))))
def aDen10 : Expr 4 := (.mul (.mul (.int (1)) (.mul (.pow (.var 0) 0) (.pow (.var 1) 0))) (.mul (.mul YmN (.pow R2 2)) (.mul (.pow C 0) H2)))
def aNum11 : Expr 4 := (.add (.add (.add (.mul (.var 0) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2))) (.add (.mul (.mul (.int (-1)) (.var 0)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 3))) (.mul (.mul (.int (-2)) (.pow (.var 0) 3)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2))))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 3)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 3))) (.add (.mul (.pow (.var 0) 5) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 5)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 3)))))) (.add (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 5)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))) (.add (.mul (.pow (.var 0) 5) (.mul (.pow (.var 1) 4) (.pow (.var 2) 3))) (.mul (.mul (.int (2)) (.pow (.var 0) 7)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 7)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 3))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 9)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))) (.mul (.pow (.var 0) 9) (.mul (.pow (.var 1) 4) (.pow (.var 2) 3)))))))
def aDen11 : Expr 4 := (.mul (.mul (.int (-1)) (.mul (.pow (.var 0) 0) (.pow (.var 1) 0))) (.mul (.mul YmN (.pow R2 2)) (.mul (.pow C 0) H2)))
def aNum12 : Expr 4 := (.add (.add (.add (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 3)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 3))) (.mul (.mul (.int (4)) (.pow (.var 0) 5)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 3)))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 5)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))) (.mul (.mul (.int (2)) (.pow (.var 0) 5)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 3))))) (.add (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 7)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 3))) (.mul (.mul (.int (-4)) (.pow (.var 0) 7)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2)))) (.add (.mul (.mul (.int (-3)) (.pow (.var 0) 7)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 3))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 7)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 2))) (.mul (.mul (.int (2)) (.pow (.var 0) 9)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))))))) (.add (.add (.add (.mul (.mul (.int (3)) (.pow (.var 0) 9)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 9)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 3)))) (.add (.mul (.pow (.var 0) 11) (.mul (.pow (.var 1) 4) (.pow (.var 2) 3))) (.mul (.mul (.int (2)) (.pow (.var 0) 11)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 3))))) (.add (.add (.mul (.pow (.var 0) 11) (.mul (.pow (.var 1) 8) (.pow (.var 2) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 13)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 2)))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 13)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 3))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 13)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 2))) (.mul (.pow (.var 0) 15) (.mul (.pow (.var 1) 8) (.pow (.var 2) 2))))))))
def aDen12 : Expr 4 := (.mul (.mul (.int (1)) (.mul (.pow (.var 0) 0) (.pow (.var 1) 0))) (.mul (.mul YmN (.pow R2 2)) (.mul (.pow C 1) H2)))
def aNum13 : Expr 4 := (.add (.add (.add (.add (.mul (.mul (.int (-3)) (.var 0)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 3))) (.add (.mul (.mul (.int (6)) (.pow (.var 0) 3)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 3))) (.mul (.mul (.int (3)) (.pow (.var 0) 3)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))))) (.add (.add (.mul (.mul (.int (3)) (.pow (.var 0) 3)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 3))) (.mul (.mul (.int (-3)) (.pow (.var 0) 5)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 3)))) (.add (.mul (.mul (.int (-6)) (.pow (.var 0) 5)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))) (.mul (.mul (.int (-2)) (.pow (.var 0) 5)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 3)))))) (.add (.add (.mul (.mul (.int (-3)) (.pow (.var 0) 5)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 2))) (.add (.mul (.mul (.int (3)) (.pow (.var 0) 7)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))) (.mul (.mul (.int (-5)) (.pow (.var 0) 7)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 3))))) (.add (.add (.mul (.mul (.int (2)) (.pow (.var 0) 7)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 2))) (.mul (.mul (.int (-4)) (.pow (.var 0) 7)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 3)))) (.add (.mul (.mul (.int (4)) (.pow (.var 0) 9)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 3))) (.mul (.mul (.int (5)) (.pow (.var 0) 9)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 2))))))) (.add (.add (.add (.mul (.mul (.int (7)) (.pow (.var 0) 9)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 3))) (.add (.mul (.mul (.int (4)) (.pow (.var 0) 9)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 2))) (.mul (.mul (.int (-4)) (.pow (.var 0) 11)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 2))))) (.add (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 11)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 3))) (.mul (.mul (.int (-7)) (.pow (.var 0) 11)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 2)))) (.add (.mul (.pow (.var 0) 11) (.mul (.pow (.var 1) 8) (.pow (.var 2) 3))) (.mul (.mul (.int (-1)) (.pow (.var 0) 13)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 3)))))) (.add (.add (.mul (.mul (.int (2)) (.pow (.var 0) 13)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 2))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 13)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 3))) (.mul (.mul (.int (-1)) (.pow (.var 0) 13)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 2))))) (.add (.add (.mul (.pow (.var 0) 15) (.mul (.pow (.var 1) 8) (.pow (.var 2) 2))) (.mul (.pow (.var 0) 15) (.mul (.pow (.var 1) 8) (.pow (.var 2) 3)))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 15)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 17)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 2))))))))
def aDen13 : Expr 4 := (.mul (.mul (.int (1)) (.mul (.pow (.var 0) 0) (.pow (.var 1) 0))) (.mul (.mul YmN (.pow R2 2)) (.mul (.pow C 1) H2)))
def aNum14 : Expr 4 := (.add (.add (.add (.add (.mul (.pow (.var 1) 2) (.pow (.var 2) 3)) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 3))) (.mul (.mul (.int (-1)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 3))) (.add (.mul (.pow (.var 0) 4) (.mul (.pow (.var 1) 2) (.pow (.var 2) 3))) (.mul (.mul (.int (2)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2)))))) (.add (.add (.mul (.pow (.var 0) 4) (.mul (.pow (.var 1) 6) (.pow (.var 2) 2))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))) (.mul (.mul (.int (3)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 3))))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 3))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 3))) (.mul (.mul (.int (-3)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 2))))))) (.add (.add (.add (.mul (.mul (.int (-3)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 3))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 2))) (.mul (.mul (.int (2)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 2))))) (.add (.mul (.mul (.int (3)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 2))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 3))) (.mul (.pow (.var 0) 12) (.mul (.pow (.var 1) 6) (.pow (.var 2) 3)))))) (.add (.add (.mul (.mul (.int (2)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 3))) (.add (.mul (.pow (.var 0) 12) (.mul (.pow (.var 1) 10) (.pow (.var 2) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 2))))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 3))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 2))) (.mul (.pow (.var 0) 16) (.mul (.pow (.var 1) 10) (.pow (.var 2) 2))))))))
def aDen14 : Expr 4 := (.mul (.mul (.int (-1)) (.mul (.pow (.var 0) 1) (.pow (.var 1) 0))) (.mul (.mul YmN (.pow R2 2)) (.mul (.pow C 1) H2)))
def shapeNum0 : Expr 4 := (.int (1))
def shapeDen0 : Expr 4 := (.int (1))
def shapeNum1 : Expr 4 := (.mul (.pow (.var 0) 4) (.pow (.var 1) 2))
def shapeDen1 : Expr 4 := H1
def shapeNum2 : Expr 4 := (.int (1))
def shapeDen2 : Expr 4 := (.int (1))
def shapeNum3 : Expr 4 := (.var 3)
def shapeDen3 : Expr 4 := (.int (1))
def shapeNum4 : Expr 4 := (.mul (.pow (.var 0) 4) (.pow (.var 1) 2))
def shapeDen4 : Expr 4 := H1
def shapeNum5 : Expr 4 := (.int (1))
def shapeDen5 : Expr 4 := (.int (1))
def shapeNum6 : Expr 4 := (.mul (.pow (.var 0) 4) (.pow (.var 1) 2))
def shapeDen6 : Expr 4 := H1
def shapeNum7 : Expr 4 := (.pow (.var 0) 2)
def shapeDen7 : Expr 4 := R1
def shapeNum8 : Expr 4 := (.int (1))
def shapeDen8 : Expr 4 := (.int (1))
def shapeNum9 : Expr 4 := (.var 3)
def shapeDen9 : Expr 4 := (.int (1))
def shapeNum10 : Expr 4 := (.mul (.pow (.var 0) 4) (.pow (.var 1) 2))
def shapeDen10 : Expr 4 := H1
def shapeNum11 : Expr 4 := (.pow (.var 0) 2)
def shapeDen11 : Expr 4 := R1
def shapeNum12 : Expr 4 := (.pow (.var 0) 4)
def shapeDen12 : Expr 4 := (.pow R1 2)
theorem guardS_ne (v N Y X : K) (h : Regular v N Y X) :
    eval ![v,N,Y,X] S ≠ 0 := by
  simpa [S,eval,sub_eq_add_neg] using h.S_ne
#print axioms guardS_ne
theorem guardC_ne (v N Y X : K) (h : Regular v N Y X) :
    eval ![v,N,Y,X] C ≠ 0 := by
  simpa [C,eval,sub_eq_add_neg] using h.C_ne
#print axioms guardC_ne
theorem guardR1_ne (v N Y X : K) (h : Regular v N Y X) :
    eval ![v,N,Y,X] R1 ≠ 0 := by
  simpa [R1,eval,sub_eq_add_neg] using h.R1_ne
#print axioms guardR1_ne
theorem guardH1_ne (v N Y X : K) (h : Regular v N Y X) :
    eval ![v,N,Y,X] H1 ≠ 0 := by
  simpa [H1,eval,sub_eq_add_neg] using h.H1_ne
#print axioms guardH1_ne
theorem guardR2_ne (v N Y X : K) (h : Regular v N Y X) :
    eval ![v,N,Y,X] R2 ≠ 0 := by
  simpa [R2,eval,sub_eq_add_neg] using h.R2_ne
#print axioms guardR2_ne
theorem guardH2_ne (v N Y X : K) (h : Regular v N Y X) :
    eval ![v,N,Y,X] H2 ≠ 0 := by
  simpa [H2,eval,sub_eq_add_neg] using h.H2_ne
#print axioms guardH2_ne
theorem guardI2_ne (v N Y X : K) (h : Regular v N Y X) :
    eval ![v,N,Y,X] I2 ≠ 0 := by
  simpa [I2,eval,sub_eq_add_neg] using h.I2_ne
#print axioms guardI2_ne
theorem guardYmN_ne (v N Y X : K) (h : Regular v N Y X) :
    eval ![v,N,Y,X] YmN ≠ 0 := by
  have hy : Y-N^2 ≠ 0 := by convert neg_ne_zero.mpr h.I2_ne using 1 <;> ring
  simpa [YmN,eval,sub_eq_add_neg] using hy
#print axioms guardYmN_ne

namespace R0C0T0
def numerator : Expr 4 := (.mul indexNum node2Num0)
def denominator : Expr 4 := (.mul indexDen node2Den0)
def nx : Expr 4 := originalNumerator 0 0 0
def dx : Expr 4 := originalDenominator 0 0 0
def crossCircuit : Expr 4 := .add (.mul nx denominator) (.mul (.int (-1)) (.mul numerator dx))
theorem cross_binding (v N Y X : K) :
    eval ![v,N,Y,X] nx*eval ![v,N,Y,X] denominator=
      eval ![v,N,Y,X] numerator*eval ![v,N,Y,X] dx := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 20 2048 [2048] 0 (by decide) ![v,N,Y,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N Y X : K) (h : Regular v N Y X) :
    eval ![v,N,Y,X] denominator ≠ 0 := by
  simpa [denominator,eval] using (mul_ne_zero (show eval ![v,N,Y,X] indexDen ≠ 0 from by simpa [indexDen,eval] using (mul_ne_zero (pow_ne_zero 2 (guardR2_ne v N Y X h)) (mul_ne_zero (guardI2_ne v N Y X h) (guardH2_ne v N Y X h)))) (show eval ![v,N,Y,X] node2Den0 ≠ 0 from by simpa [node2Den0,eval] using (mul_ne_zero h.Y_ne (pow_ne_zero 2 (guardS_ne v N Y X h)))))
theorem fraction_binding (v N Y X : K) (h : Regular v N Y X) :
    originalTerm v N Y X 0 0 0=eval ![v,N,Y,X] numerator/eval ![v,N,Y,X] denominator := by
  apply (div_eq_div_iff
    (FirstK2ScalarGuards811.N0.original_denominators_ne v N Y X h 0)
    (denominator_ne v N Y X h)).2
  exact cross_binding v N Y X
#print axioms cross_binding
#print axioms denominator_ne
#print axioms fraction_binding
end R0C0T0

namespace R0C0T1
def numerator : Expr 4 := (.mul cNum0 (.mul leafNum0 node1Num0))
def denominator : Expr 4 := (.mul cDen0 (.mul leafDen0 node1Den0))
def nx : Expr 4 := originalNumerator 0 0 1
def dx : Expr 4 := originalDenominator 0 0 1
def crossCircuit : Expr 4 := .add (.mul nx denominator) (.mul (.int (-1)) (.mul numerator dx))
theorem cross_binding (v N Y X : K) :
    eval ![v,N,Y,X] nx*eval ![v,N,Y,X] denominator=
      eval ![v,N,Y,X] numerator*eval ![v,N,Y,X] dx := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 38 65536 [65536] 0 (by decide) ![v,N,Y,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N Y X : K) (h : Regular v N Y X) :
    eval ![v,N,Y,X] denominator ≠ 0 := by
  simpa [denominator,eval] using (mul_ne_zero (show eval ![v,N,Y,X] cDen0 ≠ 0 from by simpa [cDen0,eval] using (mul_ne_zero (mul_ne_zero (mul_ne_zero (guardI2_ne v N Y X h) (pow_ne_zero 2 (guardR2_ne v N Y X h))) (mul_ne_zero (pow_ne_zero 2 (guardR1_ne v N Y X h)) (mul_ne_zero (guardH2_ne v N Y X h) (guardH1_ne v N Y X h)))) (one_ne_zero : (1 : K) ≠ 0))) (mul_ne_zero (show eval ![v,N,Y,X] leafDen0 ≠ 0 from by simpa [leafDen0,eval] using (pow_ne_zero 2 (guardS_ne v N Y X h))) (show eval ![v,N,Y,X] node1Den0 ≠ 0 from by simpa [node1Den0,eval] using (mul_ne_zero h.X_ne (pow_ne_zero 2 (guardS_ne v N Y X h))))))
theorem fraction_binding (v N Y X : K) (h : Regular v N Y X) :
    originalTerm v N Y X 0 0 1=eval ![v,N,Y,X] numerator/eval ![v,N,Y,X] denominator := by
  apply (div_eq_div_iff
    (FirstK2ScalarGuards811.N0.original_denominators_ne v N Y X h 1)
    (denominator_ne v N Y X h)).2
  exact cross_binding v N Y X
#print axioms cross_binding
#print axioms denominator_ne
#print axioms fraction_binding
end R0C0T1

namespace R0C0T5
def numerator : Expr 4 := bNum0
def denominator : Expr 4 := bDen0
def nx : Expr 4 := originalNumerator 0 0 5
def dx : Expr 4 := originalDenominator 0 0 5
def crossCircuit : Expr 4 := .add (.mul nx denominator) (.mul (.int (-1)) (.mul numerator dx))
theorem cross_binding (v N Y X : K) :
    eval ![v,N,Y,X] nx*eval ![v,N,Y,X] denominator=
      eval ![v,N,Y,X] numerator*eval ![v,N,Y,X] dx := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 18 512 [512] 0 (by decide) ![v,N,Y,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N Y X : K) (h : Regular v N Y X) :
    eval ![v,N,Y,X] denominator ≠ 0 := by
  simpa [denominator,eval] using (show eval ![v,N,Y,X] bDen0 ≠ 0 from by simpa [bDen0,eval] using (mul_ne_zero (mul_ne_zero (guardI2_ne v N Y X h) (mul_ne_zero (pow_ne_zero 2 (guardR2_ne v N Y X h)) (guardH2_ne v N Y X h))) (one_ne_zero : (1 : K) ≠ 0)))
theorem fraction_binding (v N Y X : K) (h : Regular v N Y X) :
    originalTerm v N Y X 0 0 5=eval ![v,N,Y,X] numerator/eval ![v,N,Y,X] denominator := by
  apply (div_eq_div_iff
    (FirstK2ScalarGuards811.N0.original_denominators_ne v N Y X h 5)
    (denominator_ne v N Y X h)).2
  exact cross_binding v N Y X
#print axioms cross_binding
#print axioms denominator_ne
#print axioms fraction_binding
end R0C0T5

namespace R0C0T6
def numerator : Expr 4 := (.mul (.int (-1)) (.mul aNum0 shapeNum0))
def denominator : Expr 4 := (.mul aDen0 shapeDen0)
def nx : Expr 4 := originalNumerator 0 0 6
def dx : Expr 4 := originalDenominator 0 0 6
def crossCircuit : Expr 4 := .add (.mul nx denominator) (.mul (.int (-1)) (.mul numerator dx))
theorem cross_binding (v N Y X : K) :
    eval ![v,N,Y,X] nx*eval ![v,N,Y,X] denominator=
      eval ![v,N,Y,X] numerator*eval ![v,N,Y,X] dx := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 18 512 [512] 0 (by decide) ![v,N,Y,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N Y X : K) (h : Regular v N Y X) :
    eval ![v,N,Y,X] denominator ≠ 0 := by
  simpa [denominator,eval] using (mul_ne_zero (show eval ![v,N,Y,X] aDen0 ≠ 0 from by simpa [aDen0,eval] using (mul_ne_zero (mul_ne_zero (one_ne_zero : (1 : K) ≠ 0) (mul_ne_zero (pow_ne_zero 0 h.v_ne) (pow_ne_zero 0 h.N_ne))) (mul_ne_zero (mul_ne_zero (guardYmN_ne v N Y X h) (pow_ne_zero 2 (guardR2_ne v N Y X h))) (mul_ne_zero (pow_ne_zero 0 (guardC_ne v N Y X h)) (guardH2_ne v N Y X h))))) (show eval ![v,N,Y,X] shapeDen0 ≠ 0 from by simpa [shapeDen0,eval] using (one_ne_zero : (1 : K) ≠ 0)))
theorem fraction_binding (v N Y X : K) (h : Regular v N Y X) :
    originalTerm v N Y X 0 0 6=eval ![v,N,Y,X] numerator/eval ![v,N,Y,X] denominator := by
  apply (div_eq_div_iff
    (FirstK2ScalarGuards811.N0.original_denominators_ne v N Y X h 6)
    (denominator_ne v N Y X h)).2
  exact cross_binding v N Y X
#print axioms cross_binding
#print axioms denominator_ne
#print axioms fraction_binding
end R0C0T6

namespace R0C0T7
def numerator : Expr 4 := (.mul (.int (-1)) (.mul aNum1 shapeNum1))
def denominator : Expr 4 := (.mul aDen1 shapeDen1)
def nx : Expr 4 := originalNumerator 0 0 7
def dx : Expr 4 := originalDenominator 0 0 7
def crossCircuit : Expr 4 := .add (.mul nx denominator) (.mul (.int (-1)) (.mul numerator dx))
theorem cross_binding (v N Y X : K) :
    eval ![v,N,Y,X] nx*eval ![v,N,Y,X] denominator=
      eval ![v,N,Y,X] numerator*eval ![v,N,Y,X] dx := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 23 1024 [1024] 0 (by decide) ![v,N,Y,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N Y X : K) (h : Regular v N Y X) :
    eval ![v,N,Y,X] denominator ≠ 0 := by
  simpa [denominator,eval] using (mul_ne_zero (show eval ![v,N,Y,X] aDen1 ≠ 0 from by simpa [aDen1,eval] using (mul_ne_zero (mul_ne_zero (one_ne_zero : (1 : K) ≠ 0) (mul_ne_zero (pow_ne_zero 3 h.v_ne) (pow_ne_zero 2 h.N_ne))) (mul_ne_zero (mul_ne_zero (guardYmN_ne v N Y X h) (pow_ne_zero 2 (guardR2_ne v N Y X h))) (mul_ne_zero (pow_ne_zero 0 (guardC_ne v N Y X h)) (guardH2_ne v N Y X h))))) (show eval ![v,N,Y,X] shapeDen1 ≠ 0 from by simpa [shapeDen1,eval] using (guardH1_ne v N Y X h)))
theorem fraction_binding (v N Y X : K) (h : Regular v N Y X) :
    originalTerm v N Y X 0 0 7=eval ![v,N,Y,X] numerator/eval ![v,N,Y,X] denominator := by
  apply (div_eq_div_iff
    (FirstK2ScalarGuards811.N0.original_denominators_ne v N Y X h 7)
    (denominator_ne v N Y X h)).2
  exact cross_binding v N Y X
#print axioms cross_binding
#print axioms denominator_ne
#print axioms fraction_binding
end R0C0T7

namespace R0C1T0
def numerator : Expr 4 := (.mul indexNum node2Num1)
def denominator : Expr 4 := (.mul indexDen node2Den1)
def nx : Expr 4 := originalNumerator 0 1 0
def dx : Expr 4 := originalDenominator 0 1 0
def crossCircuit : Expr 4 := .add (.mul nx denominator) (.mul (.int (-1)) (.mul numerator dx))
theorem cross_binding (v N Y X : K) :
    eval ![v,N,Y,X] nx*eval ![v,N,Y,X] denominator=
      eval ![v,N,Y,X] numerator*eval ![v,N,Y,X] dx := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 34 16384 [16384] 0 (by decide) ![v,N,Y,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N Y X : K) (h : Regular v N Y X) :
    eval ![v,N,Y,X] denominator ≠ 0 := by
  simpa [denominator,eval] using (mul_ne_zero (show eval ![v,N,Y,X] indexDen ≠ 0 from by simpa [indexDen,eval] using (mul_ne_zero (pow_ne_zero 2 (guardR2_ne v N Y X h)) (mul_ne_zero (guardI2_ne v N Y X h) (guardH2_ne v N Y X h)))) (show eval ![v,N,Y,X] node2Den1 ≠ 0 from by simpa [node2Den1,eval] using (mul_ne_zero (pow_ne_zero 2 (guardS_ne v N Y X h)) (guardC_ne v N Y X h))))
theorem fraction_binding (v N Y X : K) (h : Regular v N Y X) :
    originalTerm v N Y X 0 1 0=eval ![v,N,Y,X] numerator/eval ![v,N,Y,X] denominator := by
  apply (div_eq_div_iff
    (FirstK2ScalarGuards811.N1.original_denominators_ne v N Y X h 0)
    (denominator_ne v N Y X h)).2
  exact cross_binding v N Y X
#print axioms cross_binding
#print axioms denominator_ne
#print axioms fraction_binding
end R0C1T0

namespace R0C1T1
def numerator : Expr 4 := (.mul cNum0 (.mul leafNum0 node1Num1))
def denominator : Expr 4 := (.mul cDen0 (.mul leafDen0 node1Den1))
def nx : Expr 4 := originalNumerator 0 1 1
def dx : Expr 4 := originalDenominator 0 1 1
def crossCircuit : Expr 4 := .add (.mul nx denominator) (.mul (.int (-1)) (.mul numerator dx))
theorem cross_binding (v N Y X : K) :
    eval ![v,N,Y,X] nx*eval ![v,N,Y,X] denominator=
      eval ![v,N,Y,X] numerator*eval ![v,N,Y,X] dx := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 52 524288 [524288] 0 (by decide) ![v,N,Y,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N Y X : K) (h : Regular v N Y X) :
    eval ![v,N,Y,X] denominator ≠ 0 := by
  simpa [denominator,eval] using (mul_ne_zero (show eval ![v,N,Y,X] cDen0 ≠ 0 from by simpa [cDen0,eval] using (mul_ne_zero (mul_ne_zero (mul_ne_zero (guardI2_ne v N Y X h) (pow_ne_zero 2 (guardR2_ne v N Y X h))) (mul_ne_zero (pow_ne_zero 2 (guardR1_ne v N Y X h)) (mul_ne_zero (guardH2_ne v N Y X h) (guardH1_ne v N Y X h)))) (one_ne_zero : (1 : K) ≠ 0))) (mul_ne_zero (show eval ![v,N,Y,X] leafDen0 ≠ 0 from by simpa [leafDen0,eval] using (pow_ne_zero 2 (guardS_ne v N Y X h))) (show eval ![v,N,Y,X] node1Den1 ≠ 0 from by simpa [node1Den1,eval] using (mul_ne_zero (pow_ne_zero 2 (guardS_ne v N Y X h)) (guardC_ne v N Y X h)))))
theorem fraction_binding (v N Y X : K) (h : Regular v N Y X) :
    originalTerm v N Y X 0 1 1=eval ![v,N,Y,X] numerator/eval ![v,N,Y,X] denominator := by
  apply (div_eq_div_iff
    (FirstK2ScalarGuards811.N1.original_denominators_ne v N Y X h 1)
    (denominator_ne v N Y X h)).2
  exact cross_binding v N Y X
#print axioms cross_binding
#print axioms denominator_ne
#print axioms fraction_binding
end R0C1T1

namespace R0C1T2
def numerator : Expr 4 := (.mul cNum1 (.mul leafNum0 node1Num3))
def denominator : Expr 4 := (.mul cDen1 (.mul leafDen0 node1Den3))
def nx : Expr 4 := originalNumerator 0 1 2
def dx : Expr 4 := originalDenominator 0 1 2
def crossCircuit : Expr 4 := .add (.mul nx denominator) (.mul (.int (-1)) (.mul numerator dx))
theorem cross_binding (v N Y X : K) :
    eval ![v,N,Y,X] nx*eval ![v,N,Y,X] denominator=
      eval ![v,N,Y,X] numerator*eval ![v,N,Y,X] dx := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 49 262144 [262144] 0 (by decide) ![v,N,Y,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N Y X : K) (h : Regular v N Y X) :
    eval ![v,N,Y,X] denominator ≠ 0 := by
  simpa [denominator,eval] using (mul_ne_zero (show eval ![v,N,Y,X] cDen1 ≠ 0 from by simpa [cDen1,eval] using (mul_ne_zero (mul_ne_zero (mul_ne_zero (guardI2_ne v N Y X h) (pow_ne_zero 2 (guardR2_ne v N Y X h))) (mul_ne_zero (pow_ne_zero 2 (guardR1_ne v N Y X h)) (mul_ne_zero (guardH2_ne v N Y X h) (guardH1_ne v N Y X h)))) (guardC_ne v N Y X h))) (mul_ne_zero (show eval ![v,N,Y,X] leafDen0 ≠ 0 from by simpa [leafDen0,eval] using (pow_ne_zero 2 (guardS_ne v N Y X h))) (show eval ![v,N,Y,X] node1Den3 ≠ 0 from by simpa [node1Den3,eval] using (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 h.N_ne) h.X_ne) (mul_ne_zero h.v_ne (pow_ne_zero 2 (guardS_ne v N Y X h)))))))
theorem fraction_binding (v N Y X : K) (h : Regular v N Y X) :
    originalTerm v N Y X 0 1 2=eval ![v,N,Y,X] numerator/eval ![v,N,Y,X] denominator := by
  apply (div_eq_div_iff
    (FirstK2ScalarGuards811.N1.original_denominators_ne v N Y X h 2)
    (denominator_ne v N Y X h)).2
  exact cross_binding v N Y X
#print axioms cross_binding
#print axioms denominator_ne
#print axioms fraction_binding
end R0C1T2

namespace R0C1T5
def numerator : Expr 4 := bNum1
def denominator : Expr 4 := bDen1
def nx : Expr 4 := originalNumerator 0 1 5
def dx : Expr 4 := originalDenominator 0 1 5
def crossCircuit : Expr 4 := .add (.mul nx denominator) (.mul (.int (-1)) (.mul numerator dx))
theorem cross_binding (v N Y X : K) :
    eval ![v,N,Y,X] nx*eval ![v,N,Y,X] denominator=
      eval ![v,N,Y,X] numerator*eval ![v,N,Y,X] dx := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 30 2048 [2048] 0 (by decide) ![v,N,Y,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N Y X : K) (h : Regular v N Y X) :
    eval ![v,N,Y,X] denominator ≠ 0 := by
  simpa [denominator,eval] using (show eval ![v,N,Y,X] bDen1 ≠ 0 from by simpa [bDen1,eval] using (mul_ne_zero (mul_ne_zero (guardI2_ne v N Y X h) (mul_ne_zero (pow_ne_zero 2 (guardR2_ne v N Y X h)) (guardH2_ne v N Y X h))) (guardC_ne v N Y X h)))
theorem fraction_binding (v N Y X : K) (h : Regular v N Y X) :
    originalTerm v N Y X 0 1 5=eval ![v,N,Y,X] numerator/eval ![v,N,Y,X] denominator := by
  apply (div_eq_div_iff
    (FirstK2ScalarGuards811.N1.original_denominators_ne v N Y X h 5)
    (denominator_ne v N Y X h)).2
  exact cross_binding v N Y X
#print axioms cross_binding
#print axioms denominator_ne
#print axioms fraction_binding
end R0C1T5

namespace R0C1T8
def numerator : Expr 4 := (.mul (.int (-1)) (.mul aNum2 shapeNum2))
def denominator : Expr 4 := (.mul aDen2 shapeDen2)
def nx : Expr 4 := originalNumerator 0 1 8
def dx : Expr 4 := originalDenominator 0 1 8
def crossCircuit : Expr 4 := .add (.mul nx denominator) (.mul (.int (-1)) (.mul numerator dx))
theorem cross_binding (v N Y X : K) :
    eval ![v,N,Y,X] nx*eval ![v,N,Y,X] denominator=
      eval ![v,N,Y,X] numerator*eval ![v,N,Y,X] dx := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 22 1024 [1024] 0 (by decide) ![v,N,Y,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N Y X : K) (h : Regular v N Y X) :
    eval ![v,N,Y,X] denominator ≠ 0 := by
  simpa [denominator,eval] using (mul_ne_zero (show eval ![v,N,Y,X] aDen2 ≠ 0 from by simpa [aDen2,eval] using (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (one_ne_zero : (1 : K) ≠ 0)) (mul_ne_zero (pow_ne_zero 0 h.v_ne) (pow_ne_zero 0 h.N_ne))) (mul_ne_zero (mul_ne_zero (guardYmN_ne v N Y X h) (pow_ne_zero 2 (guardR2_ne v N Y X h))) (mul_ne_zero (pow_ne_zero 1 (guardC_ne v N Y X h)) (guardH2_ne v N Y X h))))) (show eval ![v,N,Y,X] shapeDen2 ≠ 0 from by simpa [shapeDen2,eval] using (one_ne_zero : (1 : K) ≠ 0)))
theorem fraction_binding (v N Y X : K) (h : Regular v N Y X) :
    originalTerm v N Y X 0 1 8=eval ![v,N,Y,X] numerator/eval ![v,N,Y,X] denominator := by
  apply (div_eq_div_iff
    (FirstK2ScalarGuards811.N1.original_denominators_ne v N Y X h 8)
    (denominator_ne v N Y X h)).2
  exact cross_binding v N Y X
#print axioms cross_binding
#print axioms denominator_ne
#print axioms fraction_binding
end R0C1T8

namespace R0C1T10
def numerator : Expr 4 := (.mul (.int (-1)) (.mul aNum3 shapeNum4))
def denominator : Expr 4 := (.mul aDen3 shapeDen4)
def nx : Expr 4 := originalNumerator 0 1 10
def dx : Expr 4 := originalDenominator 0 1 10
def crossCircuit : Expr 4 := .add (.mul nx denominator) (.mul (.int (-1)) (.mul numerator dx))
theorem cross_binding (v N Y X : K) :
    eval ![v,N,Y,X] nx*eval ![v,N,Y,X] denominator=
      eval ![v,N,Y,X] numerator*eval ![v,N,Y,X] dx := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 23 1024 [1024] 0 (by decide) ![v,N,Y,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N Y X : K) (h : Regular v N Y X) :
    eval ![v,N,Y,X] denominator ≠ 0 := by
  simpa [denominator,eval] using (mul_ne_zero (show eval ![v,N,Y,X] aDen3 ≠ 0 from by simpa [aDen3,eval] using (mul_ne_zero (mul_ne_zero (one_ne_zero : (1 : K) ≠ 0) (mul_ne_zero (pow_ne_zero 3 h.v_ne) (pow_ne_zero 2 h.N_ne))) (mul_ne_zero (mul_ne_zero (guardYmN_ne v N Y X h) (pow_ne_zero 2 (guardR2_ne v N Y X h))) (mul_ne_zero (pow_ne_zero 0 (guardC_ne v N Y X h)) (guardH2_ne v N Y X h))))) (show eval ![v,N,Y,X] shapeDen4 ≠ 0 from by simpa [shapeDen4,eval] using (guardH1_ne v N Y X h)))
theorem fraction_binding (v N Y X : K) (h : Regular v N Y X) :
    originalTerm v N Y X 0 1 10=eval ![v,N,Y,X] numerator/eval ![v,N,Y,X] denominator := by
  apply (div_eq_div_iff
    (FirstK2ScalarGuards811.N1.original_denominators_ne v N Y X h 10)
    (denominator_ne v N Y X h)).2
  exact cross_binding v N Y X
#print axioms cross_binding
#print axioms denominator_ne
#print axioms fraction_binding
end R0C1T10

namespace R0C2T1
def numerator : Expr 4 := (.mul cNum0 (.mul leafNum1 node1Num0))
def denominator : Expr 4 := (.mul cDen0 (.mul leafDen1 node1Den0))
def nx : Expr 4 := originalNumerator 0 2 1
def dx : Expr 4 := originalDenominator 0 2 1
def crossCircuit : Expr 4 := .add (.mul nx denominator) (.mul (.int (-1)) (.mul numerator dx))
theorem cross_binding (v N Y X : K) :
    eval ![v,N,Y,X] nx*eval ![v,N,Y,X] denominator=
      eval ![v,N,Y,X] numerator*eval ![v,N,Y,X] dx := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 47 524288 [524288] 0 (by decide) ![v,N,Y,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N Y X : K) (h : Regular v N Y X) :
    eval ![v,N,Y,X] denominator ≠ 0 := by
  simpa [denominator,eval] using (mul_ne_zero (show eval ![v,N,Y,X] cDen0 ≠ 0 from by simpa [cDen0,eval] using (mul_ne_zero (mul_ne_zero (mul_ne_zero (guardI2_ne v N Y X h) (pow_ne_zero 2 (guardR2_ne v N Y X h))) (mul_ne_zero (pow_ne_zero 2 (guardR1_ne v N Y X h)) (mul_ne_zero (guardH2_ne v N Y X h) (guardH1_ne v N Y X h)))) (one_ne_zero : (1 : K) ≠ 0))) (mul_ne_zero (show eval ![v,N,Y,X] leafDen1 ≠ 0 from by simpa [leafDen1,eval] using (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 h.N_ne) h.X_ne) (mul_ne_zero h.v_ne (mul_ne_zero (pow_ne_zero 2 (guardS_ne v N Y X h)) (guardC_ne v N Y X h))))) (show eval ![v,N,Y,X] node1Den0 ≠ 0 from by simpa [node1Den0,eval] using (mul_ne_zero h.X_ne (pow_ne_zero 2 (guardS_ne v N Y X h))))))
theorem fraction_binding (v N Y X : K) (h : Regular v N Y X) :
    originalTerm v N Y X 0 2 1=eval ![v,N,Y,X] numerator/eval ![v,N,Y,X] denominator := by
  apply (div_eq_div_iff
    (FirstK2ScalarGuards811.N2.original_denominators_ne v N Y X h 1)
    (denominator_ne v N Y X h)).2
  exact cross_binding v N Y X
#print axioms cross_binding
#print axioms denominator_ne
#print axioms fraction_binding
end R0C2T1

namespace R0C2T11
def numerator : Expr 4 := (.mul (.int (-1)) (.mul aNum4 shapeNum5))
def denominator : Expr 4 := (.mul aDen4 shapeDen5)
def nx : Expr 4 := originalNumerator 0 2 11
def dx : Expr 4 := originalDenominator 0 2 11
def crossCircuit : Expr 4 := .add (.mul nx denominator) (.mul (.int (-1)) (.mul numerator dx))
theorem cross_binding (v N Y X : K) :
    eval ![v,N,Y,X] nx*eval ![v,N,Y,X] denominator=
      eval ![v,N,Y,X] numerator*eval ![v,N,Y,X] dx := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 22 1024 [1024] 0 (by decide) ![v,N,Y,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N Y X : K) (h : Regular v N Y X) :
    eval ![v,N,Y,X] denominator ≠ 0 := by
  simpa [denominator,eval] using (mul_ne_zero (show eval ![v,N,Y,X] aDen4 ≠ 0 from by simpa [aDen4,eval] using (mul_ne_zero (mul_ne_zero (one_ne_zero : (1 : K) ≠ 0) (mul_ne_zero (pow_ne_zero 0 h.v_ne) (pow_ne_zero 0 h.N_ne))) (mul_ne_zero (mul_ne_zero (guardYmN_ne v N Y X h) (pow_ne_zero 2 (guardR2_ne v N Y X h))) (mul_ne_zero (pow_ne_zero 1 (guardC_ne v N Y X h)) (guardH2_ne v N Y X h))))) (show eval ![v,N,Y,X] shapeDen5 ≠ 0 from by simpa [shapeDen5,eval] using (one_ne_zero : (1 : K) ≠ 0)))
theorem fraction_binding (v N Y X : K) (h : Regular v N Y X) :
    originalTerm v N Y X 0 2 11=eval ![v,N,Y,X] numerator/eval ![v,N,Y,X] denominator := by
  apply (div_eq_div_iff
    (FirstK2ScalarGuards811.N2.original_denominators_ne v N Y X h 11)
    (denominator_ne v N Y X h)).2
  exact cross_binding v N Y X
#print axioms cross_binding
#print axioms denominator_ne
#print axioms fraction_binding
end R0C2T11

namespace R0C2T12
def numerator : Expr 4 := (.mul (.int (-1)) (.mul aNum5 shapeNum6))
def denominator : Expr 4 := (.mul aDen5 shapeDen6)
def nx : Expr 4 := originalNumerator 0 2 12
def dx : Expr 4 := originalDenominator 0 2 12
def crossCircuit : Expr 4 := .add (.mul nx denominator) (.mul (.int (-1)) (.mul numerator dx))
theorem cross_binding (v N Y X : K) :
    eval ![v,N,Y,X] nx*eval ![v,N,Y,X] denominator=
      eval ![v,N,Y,X] numerator*eval ![v,N,Y,X] dx := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 23 1024 [1024] 0 (by decide) ![v,N,Y,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N Y X : K) (h : Regular v N Y X) :
    eval ![v,N,Y,X] denominator ≠ 0 := by
  simpa [denominator,eval] using (mul_ne_zero (show eval ![v,N,Y,X] aDen5 ≠ 0 from by simpa [aDen5,eval] using (mul_ne_zero (mul_ne_zero (one_ne_zero : (1 : K) ≠ 0) (mul_ne_zero (pow_ne_zero 3 h.v_ne) (pow_ne_zero 2 h.N_ne))) (mul_ne_zero (mul_ne_zero (guardYmN_ne v N Y X h) (pow_ne_zero 2 (guardR2_ne v N Y X h))) (mul_ne_zero (pow_ne_zero 0 (guardC_ne v N Y X h)) (guardH2_ne v N Y X h))))) (show eval ![v,N,Y,X] shapeDen6 ≠ 0 from by simpa [shapeDen6,eval] using (guardH1_ne v N Y X h)))
theorem fraction_binding (v N Y X : K) (h : Regular v N Y X) :
    originalTerm v N Y X 0 2 12=eval ![v,N,Y,X] numerator/eval ![v,N,Y,X] denominator := by
  apply (div_eq_div_iff
    (FirstK2ScalarGuards811.N2.original_denominators_ne v N Y X h 12)
    (denominator_ne v N Y X h)).2
  exact cross_binding v N Y X
#print axioms cross_binding
#print axioms denominator_ne
#print axioms fraction_binding
end R0C2T12

namespace R0C2T13
def numerator : Expr 4 := (.mul (.int (-1)) (.mul aNum6 shapeNum7))
def denominator : Expr 4 := (.mul aDen6 shapeDen7)
def nx : Expr 4 := originalNumerator 0 2 13
def dx : Expr 4 := originalDenominator 0 2 13
def crossCircuit : Expr 4 := .add (.mul nx denominator) (.mul (.int (-1)) (.mul numerator dx))
theorem cross_binding (v N Y X : K) :
    eval ![v,N,Y,X] nx*eval ![v,N,Y,X] denominator=
      eval ![v,N,Y,X] numerator*eval ![v,N,Y,X] dx := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 28 4096 [4096] 0 (by decide) ![v,N,Y,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N Y X : K) (h : Regular v N Y X) :
    eval ![v,N,Y,X] denominator ≠ 0 := by
  simpa [denominator,eval] using (mul_ne_zero (show eval ![v,N,Y,X] aDen6 ≠ 0 from by simpa [aDen6,eval] using (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (one_ne_zero : (1 : K) ≠ 0)) (mul_ne_zero (pow_ne_zero 0 h.v_ne) (pow_ne_zero 0 h.N_ne))) (mul_ne_zero (mul_ne_zero (guardYmN_ne v N Y X h) (pow_ne_zero 2 (guardR2_ne v N Y X h))) (mul_ne_zero (pow_ne_zero 1 (guardC_ne v N Y X h)) (guardH2_ne v N Y X h))))) (show eval ![v,N,Y,X] shapeDen7 ≠ 0 from by simpa [shapeDen7,eval] using (guardR1_ne v N Y X h)))
theorem fraction_binding (v N Y X : K) (h : Regular v N Y X) :
    originalTerm v N Y X 0 2 13=eval ![v,N,Y,X] numerator/eval ![v,N,Y,X] denominator := by
  apply (div_eq_div_iff
    (FirstK2ScalarGuards811.N2.original_denominators_ne v N Y X h 13)
    (denominator_ne v N Y X h)).2
  exact cross_binding v N Y X
#print axioms cross_binding
#print axioms denominator_ne
#print axioms fraction_binding
end R0C2T13

namespace R0C3T1
def numerator : Expr 4 := (.mul cNum0 (.mul leafNum1 node1Num1))
def denominator : Expr 4 := (.mul cDen0 (.mul leafDen1 node1Den1))
def nx : Expr 4 := originalNumerator 0 3 1
def dx : Expr 4 := originalDenominator 0 3 1
def crossCircuit : Expr 4 := .add (.mul nx denominator) (.mul (.int (-1)) (.mul numerator dx))
theorem cross_binding (v N Y X : K) :
    eval ![v,N,Y,X] nx*eval ![v,N,Y,X] denominator=
      eval ![v,N,Y,X] numerator*eval ![v,N,Y,X] dx := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 61 4194304 [4194304] 0 (by decide) ![v,N,Y,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N Y X : K) (h : Regular v N Y X) :
    eval ![v,N,Y,X] denominator ≠ 0 := by
  simpa [denominator,eval] using (mul_ne_zero (show eval ![v,N,Y,X] cDen0 ≠ 0 from by simpa [cDen0,eval] using (mul_ne_zero (mul_ne_zero (mul_ne_zero (guardI2_ne v N Y X h) (pow_ne_zero 2 (guardR2_ne v N Y X h))) (mul_ne_zero (pow_ne_zero 2 (guardR1_ne v N Y X h)) (mul_ne_zero (guardH2_ne v N Y X h) (guardH1_ne v N Y X h)))) (one_ne_zero : (1 : K) ≠ 0))) (mul_ne_zero (show eval ![v,N,Y,X] leafDen1 ≠ 0 from by simpa [leafDen1,eval] using (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 h.N_ne) h.X_ne) (mul_ne_zero h.v_ne (mul_ne_zero (pow_ne_zero 2 (guardS_ne v N Y X h)) (guardC_ne v N Y X h))))) (show eval ![v,N,Y,X] node1Den1 ≠ 0 from by simpa [node1Den1,eval] using (mul_ne_zero (pow_ne_zero 2 (guardS_ne v N Y X h)) (guardC_ne v N Y X h)))))
theorem fraction_binding (v N Y X : K) (h : Regular v N Y X) :
    originalTerm v N Y X 0 3 1=eval ![v,N,Y,X] numerator/eval ![v,N,Y,X] denominator := by
  apply (div_eq_div_iff
    (FirstK2ScalarGuards811.N3.original_denominators_ne v N Y X h 1)
    (denominator_ne v N Y X h)).2
  exact cross_binding v N Y X
#print axioms cross_binding
#print axioms denominator_ne
#print axioms fraction_binding
end R0C3T1

namespace R0C3T2
def numerator : Expr 4 := (.mul cNum1 (.mul leafNum1 node1Num3))
def denominator : Expr 4 := (.mul cDen1 (.mul leafDen1 node1Den3))
def nx : Expr 4 := originalNumerator 0 3 2
def dx : Expr 4 := originalDenominator 0 3 2
def crossCircuit : Expr 4 := .add (.mul nx denominator) (.mul (.int (-1)) (.mul numerator dx))
theorem cross_binding (v N Y X : K) :
    eval ![v,N,Y,X] nx*eval ![v,N,Y,X] denominator=
      eval ![v,N,Y,X] numerator*eval ![v,N,Y,X] dx := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 58 2097152 [2097152] 0 (by decide) ![v,N,Y,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N Y X : K) (h : Regular v N Y X) :
    eval ![v,N,Y,X] denominator ≠ 0 := by
  simpa [denominator,eval] using (mul_ne_zero (show eval ![v,N,Y,X] cDen1 ≠ 0 from by simpa [cDen1,eval] using (mul_ne_zero (mul_ne_zero (mul_ne_zero (guardI2_ne v N Y X h) (pow_ne_zero 2 (guardR2_ne v N Y X h))) (mul_ne_zero (pow_ne_zero 2 (guardR1_ne v N Y X h)) (mul_ne_zero (guardH2_ne v N Y X h) (guardH1_ne v N Y X h)))) (guardC_ne v N Y X h))) (mul_ne_zero (show eval ![v,N,Y,X] leafDen1 ≠ 0 from by simpa [leafDen1,eval] using (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 h.N_ne) h.X_ne) (mul_ne_zero h.v_ne (mul_ne_zero (pow_ne_zero 2 (guardS_ne v N Y X h)) (guardC_ne v N Y X h))))) (show eval ![v,N,Y,X] node1Den3 ≠ 0 from by simpa [node1Den3,eval] using (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 h.N_ne) h.X_ne) (mul_ne_zero h.v_ne (pow_ne_zero 2 (guardS_ne v N Y X h)))))))
theorem fraction_binding (v N Y X : K) (h : Regular v N Y X) :
    originalTerm v N Y X 0 3 2=eval ![v,N,Y,X] numerator/eval ![v,N,Y,X] denominator := by
  apply (div_eq_div_iff
    (FirstK2ScalarGuards811.N3.original_denominators_ne v N Y X h 2)
    (denominator_ne v N Y X h)).2
  exact cross_binding v N Y X
#print axioms cross_binding
#print axioms denominator_ne
#print axioms fraction_binding
end R0C3T2

namespace R0C3T14
def numerator : Expr 4 := (.mul (.int (-1)) (.mul aNum7 shapeNum8))
def denominator : Expr 4 := (.mul aDen7 shapeDen8)
def nx : Expr 4 := originalNumerator 0 3 14
def dx : Expr 4 := originalDenominator 0 3 14
def crossCircuit : Expr 4 := .add (.mul nx denominator) (.mul (.int (-1)) (.mul numerator dx))
theorem cross_binding (v N Y X : K) :
    eval ![v,N,Y,X] nx*eval ![v,N,Y,X] denominator=
      eval ![v,N,Y,X] numerator*eval ![v,N,Y,X] dx := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 30 4096 [4096] 0 (by decide) ![v,N,Y,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N Y X : K) (h : Regular v N Y X) :
    eval ![v,N,Y,X] denominator ≠ 0 := by
  simpa [denominator,eval] using (mul_ne_zero (show eval ![v,N,Y,X] aDen7 ≠ 0 from by simpa [aDen7,eval] using (mul_ne_zero (mul_ne_zero (one_ne_zero : (1 : K) ≠ 0) (mul_ne_zero (pow_ne_zero 0 h.v_ne) (pow_ne_zero 0 h.N_ne))) (mul_ne_zero (mul_ne_zero (guardYmN_ne v N Y X h) (pow_ne_zero 2 (guardR2_ne v N Y X h))) (mul_ne_zero (pow_ne_zero 2 (guardC_ne v N Y X h)) (guardH2_ne v N Y X h))))) (show eval ![v,N,Y,X] shapeDen8 ≠ 0 from by simpa [shapeDen8,eval] using (one_ne_zero : (1 : K) ≠ 0)))
theorem fraction_binding (v N Y X : K) (h : Regular v N Y X) :
    originalTerm v N Y X 0 3 14=eval ![v,N,Y,X] numerator/eval ![v,N,Y,X] denominator := by
  apply (div_eq_div_iff
    (FirstK2ScalarGuards811.N3.original_denominators_ne v N Y X h 14)
    (denominator_ne v N Y X h)).2
  exact cross_binding v N Y X
#print axioms cross_binding
#print axioms denominator_ne
#print axioms fraction_binding
end R0C3T14

namespace R0C3T16
def numerator : Expr 4 := (.mul (.int (-1)) (.mul aNum8 shapeNum10))
def denominator : Expr 4 := (.mul aDen8 shapeDen10)
def nx : Expr 4 := originalNumerator 0 3 16
def dx : Expr 4 := originalDenominator 0 3 16
def crossCircuit : Expr 4 := .add (.mul nx denominator) (.mul (.int (-1)) (.mul numerator dx))
theorem cross_binding (v N Y X : K) :
    eval ![v,N,Y,X] nx*eval ![v,N,Y,X] denominator=
      eval ![v,N,Y,X] numerator*eval ![v,N,Y,X] dx := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 23 1024 [1024] 0 (by decide) ![v,N,Y,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N Y X : K) (h : Regular v N Y X) :
    eval ![v,N,Y,X] denominator ≠ 0 := by
  simpa [denominator,eval] using (mul_ne_zero (show eval ![v,N,Y,X] aDen8 ≠ 0 from by simpa [aDen8,eval] using (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (one_ne_zero : (1 : K) ≠ 0)) (mul_ne_zero (pow_ne_zero 3 h.v_ne) (pow_ne_zero 2 h.N_ne))) (mul_ne_zero (mul_ne_zero (guardYmN_ne v N Y X h) (pow_ne_zero 2 (guardR2_ne v N Y X h))) (mul_ne_zero (pow_ne_zero 0 (guardC_ne v N Y X h)) (guardH2_ne v N Y X h))))) (show eval ![v,N,Y,X] shapeDen10 ≠ 0 from by simpa [shapeDen10,eval] using (guardH1_ne v N Y X h)))
theorem fraction_binding (v N Y X : K) (h : Regular v N Y X) :
    originalTerm v N Y X 0 3 16=eval ![v,N,Y,X] numerator/eval ![v,N,Y,X] denominator := by
  apply (div_eq_div_iff
    (FirstK2ScalarGuards811.N3.original_denominators_ne v N Y X h 16)
    (denominator_ne v N Y X h)).2
  exact cross_binding v N Y X
#print axioms cross_binding
#print axioms denominator_ne
#print axioms fraction_binding
end R0C3T16

namespace R0C3T17
def numerator : Expr 4 := (.mul (.int (-1)) (.mul aNum9 shapeNum11))
def denominator : Expr 4 := (.mul aDen9 shapeDen11)
def nx : Expr 4 := originalNumerator 0 3 17
def dx : Expr 4 := originalDenominator 0 3 17
def crossCircuit : Expr 4 := .add (.mul nx denominator) (.mul (.int (-1)) (.mul numerator dx))
theorem cross_binding (v N Y X : K) :
    eval ![v,N,Y,X] nx*eval ![v,N,Y,X] denominator=
      eval ![v,N,Y,X] numerator*eval ![v,N,Y,X] dx := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 40 16384 [16384] 0 (by decide) ![v,N,Y,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N Y X : K) (h : Regular v N Y X) :
    eval ![v,N,Y,X] denominator ≠ 0 := by
  simpa [denominator,eval] using (mul_ne_zero (show eval ![v,N,Y,X] aDen9 ≠ 0 from by simpa [aDen9,eval] using (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (one_ne_zero : (1 : K) ≠ 0)) (mul_ne_zero (pow_ne_zero 0 h.v_ne) (pow_ne_zero 0 h.N_ne))) (mul_ne_zero (mul_ne_zero (guardYmN_ne v N Y X h) (pow_ne_zero 2 (guardR2_ne v N Y X h))) (mul_ne_zero (pow_ne_zero 2 (guardC_ne v N Y X h)) (guardH2_ne v N Y X h))))) (show eval ![v,N,Y,X] shapeDen11 ≠ 0 from by simpa [shapeDen11,eval] using (guardR1_ne v N Y X h)))
theorem fraction_binding (v N Y X : K) (h : Regular v N Y X) :
    originalTerm v N Y X 0 3 17=eval ![v,N,Y,X] numerator/eval ![v,N,Y,X] denominator := by
  apply (div_eq_div_iff
    (FirstK2ScalarGuards811.N3.original_denominators_ne v N Y X h 17)
    (denominator_ne v N Y X h)).2
  exact cross_binding v N Y X
#print axioms cross_binding
#print axioms denominator_ne
#print axioms fraction_binding
end R0C3T17

namespace R1C2T0
def numerator : Expr 4 := (.mul indexNum node2Num0)
def denominator : Expr 4 := (.mul indexDen node2Den0)
def nx : Expr 4 := originalNumerator 1 2 0
def dx : Expr 4 := originalDenominator 1 2 0
def crossCircuit : Expr 4 := .add (.mul nx denominator) (.mul (.int (-1)) (.mul numerator dx))
theorem cross_binding (v N Y X : K) :
    eval ![v,N,Y,X] nx*eval ![v,N,Y,X] denominator=
      eval ![v,N,Y,X] numerator*eval ![v,N,Y,X] dx := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 20 2048 [2048] 0 (by decide) ![v,N,Y,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N Y X : K) (h : Regular v N Y X) :
    eval ![v,N,Y,X] denominator ≠ 0 := by
  simpa [denominator,eval] using (mul_ne_zero (show eval ![v,N,Y,X] indexDen ≠ 0 from by simpa [indexDen,eval] using (mul_ne_zero (pow_ne_zero 2 (guardR2_ne v N Y X h)) (mul_ne_zero (guardI2_ne v N Y X h) (guardH2_ne v N Y X h)))) (show eval ![v,N,Y,X] node2Den0 ≠ 0 from by simpa [node2Den0,eval] using (mul_ne_zero h.Y_ne (pow_ne_zero 2 (guardS_ne v N Y X h)))))
theorem fraction_binding (v N Y X : K) (h : Regular v N Y X) :
    originalTerm v N Y X 1 2 0=eval ![v,N,Y,X] numerator/eval ![v,N,Y,X] denominator := by
  apply (div_eq_div_iff
    (FirstK2ScalarGuards811.N22.original_denominators_ne v N Y X h 0)
    (denominator_ne v N Y X h)).2
  exact cross_binding v N Y X
#print axioms cross_binding
#print axioms denominator_ne
#print axioms fraction_binding
end R1C2T0

namespace R1C2T3
def numerator : Expr 4 := (.mul cNum0 (.mul leafNum3 node1Num0))
def denominator : Expr 4 := (.mul cDen0 (.mul leafDen3 node1Den0))
def nx : Expr 4 := originalNumerator 1 2 3
def dx : Expr 4 := originalDenominator 1 2 3
def crossCircuit : Expr 4 := .add (.mul nx denominator) (.mul (.int (-1)) (.mul numerator dx))
theorem cross_binding (v N Y X : K) :
    eval ![v,N,Y,X] nx*eval ![v,N,Y,X] denominator=
      eval ![v,N,Y,X] numerator*eval ![v,N,Y,X] dx := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 39 131072 [131072] 0 (by decide) ![v,N,Y,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N Y X : K) (h : Regular v N Y X) :
    eval ![v,N,Y,X] denominator ≠ 0 := by
  simpa [denominator,eval] using (mul_ne_zero (show eval ![v,N,Y,X] cDen0 ≠ 0 from by simpa [cDen0,eval] using (mul_ne_zero (mul_ne_zero (mul_ne_zero (guardI2_ne v N Y X h) (pow_ne_zero 2 (guardR2_ne v N Y X h))) (mul_ne_zero (pow_ne_zero 2 (guardR1_ne v N Y X h)) (mul_ne_zero (guardH2_ne v N Y X h) (guardH1_ne v N Y X h)))) (one_ne_zero : (1 : K) ≠ 0))) (mul_ne_zero (show eval ![v,N,Y,X] leafDen3 ≠ 0 from by simpa [leafDen3,eval] using (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 h.N_ne) h.X_ne) (mul_ne_zero h.v_ne (pow_ne_zero 2 (guardS_ne v N Y X h))))) (show eval ![v,N,Y,X] node1Den0 ≠ 0 from by simpa [node1Den0,eval] using (mul_ne_zero h.X_ne (pow_ne_zero 2 (guardS_ne v N Y X h))))))
theorem fraction_binding (v N Y X : K) (h : Regular v N Y X) :
    originalTerm v N Y X 1 2 3=eval ![v,N,Y,X] numerator/eval ![v,N,Y,X] denominator := by
  apply (div_eq_div_iff
    (FirstK2ScalarGuards811.N22.original_denominators_ne v N Y X h 3)
    (denominator_ne v N Y X h)).2
  exact cross_binding v N Y X
#print axioms cross_binding
#print axioms denominator_ne
#print axioms fraction_binding
end R1C2T3

namespace R1C2T5
def numerator : Expr 4 := bNum0
def denominator : Expr 4 := bDen0
def nx : Expr 4 := originalNumerator 1 2 5
def dx : Expr 4 := originalDenominator 1 2 5
def crossCircuit : Expr 4 := .add (.mul nx denominator) (.mul (.int (-1)) (.mul numerator dx))
theorem cross_binding (v N Y X : K) :
    eval ![v,N,Y,X] nx*eval ![v,N,Y,X] denominator=
      eval ![v,N,Y,X] numerator*eval ![v,N,Y,X] dx := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 18 512 [512] 0 (by decide) ![v,N,Y,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N Y X : K) (h : Regular v N Y X) :
    eval ![v,N,Y,X] denominator ≠ 0 := by
  simpa [denominator,eval] using (show eval ![v,N,Y,X] bDen0 ≠ 0 from by simpa [bDen0,eval] using (mul_ne_zero (mul_ne_zero (guardI2_ne v N Y X h) (mul_ne_zero (pow_ne_zero 2 (guardR2_ne v N Y X h)) (guardH2_ne v N Y X h))) (one_ne_zero : (1 : K) ≠ 0)))
theorem fraction_binding (v N Y X : K) (h : Regular v N Y X) :
    originalTerm v N Y X 1 2 5=eval ![v,N,Y,X] numerator/eval ![v,N,Y,X] denominator := by
  apply (div_eq_div_iff
    (FirstK2ScalarGuards811.N22.original_denominators_ne v N Y X h 5)
    (denominator_ne v N Y X h)).2
  exact cross_binding v N Y X
#print axioms cross_binding
#print axioms denominator_ne
#print axioms fraction_binding
end R1C2T5

namespace R1C2T11
def numerator : Expr 4 := (.mul (.int (-1)) (.mul aNum10 shapeNum5))
def denominator : Expr 4 := (.mul aDen10 shapeDen5)
def nx : Expr 4 := originalNumerator 1 2 11
def dx : Expr 4 := originalDenominator 1 2 11
def crossCircuit : Expr 4 := .add (.mul nx denominator) (.mul (.int (-1)) (.mul numerator dx))
theorem cross_binding (v N Y X : K) :
    eval ![v,N,Y,X] nx*eval ![v,N,Y,X] denominator=
      eval ![v,N,Y,X] numerator*eval ![v,N,Y,X] dx := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 20 1024 [1024] 0 (by decide) ![v,N,Y,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N Y X : K) (h : Regular v N Y X) :
    eval ![v,N,Y,X] denominator ≠ 0 := by
  simpa [denominator,eval] using (mul_ne_zero (show eval ![v,N,Y,X] aDen10 ≠ 0 from by simpa [aDen10,eval] using (mul_ne_zero (mul_ne_zero (one_ne_zero : (1 : K) ≠ 0) (mul_ne_zero (pow_ne_zero 0 h.v_ne) (pow_ne_zero 0 h.N_ne))) (mul_ne_zero (mul_ne_zero (guardYmN_ne v N Y X h) (pow_ne_zero 2 (guardR2_ne v N Y X h))) (mul_ne_zero (pow_ne_zero 0 (guardC_ne v N Y X h)) (guardH2_ne v N Y X h))))) (show eval ![v,N,Y,X] shapeDen5 ≠ 0 from by simpa [shapeDen5,eval] using (one_ne_zero : (1 : K) ≠ 0)))
theorem fraction_binding (v N Y X : K) (h : Regular v N Y X) :
    originalTerm v N Y X 1 2 11=eval ![v,N,Y,X] numerator/eval ![v,N,Y,X] denominator := by
  apply (div_eq_div_iff
    (FirstK2ScalarGuards811.N22.original_denominators_ne v N Y X h 11)
    (denominator_ne v N Y X h)).2
  exact cross_binding v N Y X
#print axioms cross_binding
#print axioms denominator_ne
#print axioms fraction_binding
end R1C2T11

namespace R1C2T13
def numerator : Expr 4 := (.mul (.int (-1)) (.mul aNum11 shapeNum7))
def denominator : Expr 4 := (.mul aDen11 shapeDen7)
def nx : Expr 4 := originalNumerator 1 2 13
def dx : Expr 4 := originalDenominator 1 2 13
def crossCircuit : Expr 4 := .add (.mul nx denominator) (.mul (.int (-1)) (.mul numerator dx))
theorem cross_binding (v N Y X : K) :
    eval ![v,N,Y,X] nx*eval ![v,N,Y,X] denominator=
      eval ![v,N,Y,X] numerator*eval ![v,N,Y,X] dx := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 22 2048 [2048] 0 (by decide) ![v,N,Y,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N Y X : K) (h : Regular v N Y X) :
    eval ![v,N,Y,X] denominator ≠ 0 := by
  simpa [denominator,eval] using (mul_ne_zero (show eval ![v,N,Y,X] aDen11 ≠ 0 from by simpa [aDen11,eval] using (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (one_ne_zero : (1 : K) ≠ 0)) (mul_ne_zero (pow_ne_zero 0 h.v_ne) (pow_ne_zero 0 h.N_ne))) (mul_ne_zero (mul_ne_zero (guardYmN_ne v N Y X h) (pow_ne_zero 2 (guardR2_ne v N Y X h))) (mul_ne_zero (pow_ne_zero 0 (guardC_ne v N Y X h)) (guardH2_ne v N Y X h))))) (show eval ![v,N,Y,X] shapeDen7 ≠ 0 from by simpa [shapeDen7,eval] using (guardR1_ne v N Y X h)))
theorem fraction_binding (v N Y X : K) (h : Regular v N Y X) :
    originalTerm v N Y X 1 2 13=eval ![v,N,Y,X] numerator/eval ![v,N,Y,X] denominator := by
  apply (div_eq_div_iff
    (FirstK2ScalarGuards811.N22.original_denominators_ne v N Y X h 13)
    (denominator_ne v N Y X h)).2
  exact cross_binding v N Y X
#print axioms cross_binding
#print axioms denominator_ne
#print axioms fraction_binding
end R1C2T13

namespace R1C3T0
def numerator : Expr 4 := (.mul indexNum node2Num1)
def denominator : Expr 4 := (.mul indexDen node2Den1)
def nx : Expr 4 := originalNumerator 1 3 0
def dx : Expr 4 := originalDenominator 1 3 0
def crossCircuit : Expr 4 := .add (.mul nx denominator) (.mul (.int (-1)) (.mul numerator dx))
theorem cross_binding (v N Y X : K) :
    eval ![v,N,Y,X] nx*eval ![v,N,Y,X] denominator=
      eval ![v,N,Y,X] numerator*eval ![v,N,Y,X] dx := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 34 16384 [16384] 0 (by decide) ![v,N,Y,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N Y X : K) (h : Regular v N Y X) :
    eval ![v,N,Y,X] denominator ≠ 0 := by
  simpa [denominator,eval] using (mul_ne_zero (show eval ![v,N,Y,X] indexDen ≠ 0 from by simpa [indexDen,eval] using (mul_ne_zero (pow_ne_zero 2 (guardR2_ne v N Y X h)) (mul_ne_zero (guardI2_ne v N Y X h) (guardH2_ne v N Y X h)))) (show eval ![v,N,Y,X] node2Den1 ≠ 0 from by simpa [node2Den1,eval] using (mul_ne_zero (pow_ne_zero 2 (guardS_ne v N Y X h)) (guardC_ne v N Y X h))))
theorem fraction_binding (v N Y X : K) (h : Regular v N Y X) :
    originalTerm v N Y X 1 3 0=eval ![v,N,Y,X] numerator/eval ![v,N,Y,X] denominator := by
  apply (div_eq_div_iff
    (FirstK2ScalarGuards811.N23.original_denominators_ne v N Y X h 0)
    (denominator_ne v N Y X h)).2
  exact cross_binding v N Y X
#print axioms cross_binding
#print axioms denominator_ne
#print axioms fraction_binding
end R1C3T0

namespace R1C3T3
def numerator : Expr 4 := (.mul cNum0 (.mul leafNum3 node1Num1))
def denominator : Expr 4 := (.mul cDen0 (.mul leafDen3 node1Den1))
def nx : Expr 4 := originalNumerator 1 3 3
def dx : Expr 4 := originalDenominator 1 3 3
def crossCircuit : Expr 4 := .add (.mul nx denominator) (.mul (.int (-1)) (.mul numerator dx))
theorem cross_binding (v N Y X : K) :
    eval ![v,N,Y,X] nx*eval ![v,N,Y,X] denominator=
      eval ![v,N,Y,X] numerator*eval ![v,N,Y,X] dx := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 53 1048576 [1048576] 0 (by decide) ![v,N,Y,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N Y X : K) (h : Regular v N Y X) :
    eval ![v,N,Y,X] denominator ≠ 0 := by
  simpa [denominator,eval] using (mul_ne_zero (show eval ![v,N,Y,X] cDen0 ≠ 0 from by simpa [cDen0,eval] using (mul_ne_zero (mul_ne_zero (mul_ne_zero (guardI2_ne v N Y X h) (pow_ne_zero 2 (guardR2_ne v N Y X h))) (mul_ne_zero (pow_ne_zero 2 (guardR1_ne v N Y X h)) (mul_ne_zero (guardH2_ne v N Y X h) (guardH1_ne v N Y X h)))) (one_ne_zero : (1 : K) ≠ 0))) (mul_ne_zero (show eval ![v,N,Y,X] leafDen3 ≠ 0 from by simpa [leafDen3,eval] using (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 h.N_ne) h.X_ne) (mul_ne_zero h.v_ne (pow_ne_zero 2 (guardS_ne v N Y X h))))) (show eval ![v,N,Y,X] node1Den1 ≠ 0 from by simpa [node1Den1,eval] using (mul_ne_zero (pow_ne_zero 2 (guardS_ne v N Y X h)) (guardC_ne v N Y X h)))))
theorem fraction_binding (v N Y X : K) (h : Regular v N Y X) :
    originalTerm v N Y X 1 3 3=eval ![v,N,Y,X] numerator/eval ![v,N,Y,X] denominator := by
  apply (div_eq_div_iff
    (FirstK2ScalarGuards811.N23.original_denominators_ne v N Y X h 3)
    (denominator_ne v N Y X h)).2
  exact cross_binding v N Y X
#print axioms cross_binding
#print axioms denominator_ne
#print axioms fraction_binding
end R1C3T3

namespace R1C3T14
def numerator : Expr 4 := (.mul (.int (-1)) (.mul aNum12 shapeNum8))
def denominator : Expr 4 := (.mul aDen12 shapeDen8)
def nx : Expr 4 := originalNumerator 1 3 14
def dx : Expr 4 := originalDenominator 1 3 14
def crossCircuit : Expr 4 := .add (.mul nx denominator) (.mul (.int (-1)) (.mul numerator dx))
theorem cross_binding (v N Y X : K) :
    eval ![v,N,Y,X] nx*eval ![v,N,Y,X] denominator=
      eval ![v,N,Y,X] numerator*eval ![v,N,Y,X] dx := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 30 4096 [4096] 0 (by decide) ![v,N,Y,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N Y X : K) (h : Regular v N Y X) :
    eval ![v,N,Y,X] denominator ≠ 0 := by
  simpa [denominator,eval] using (mul_ne_zero (show eval ![v,N,Y,X] aDen12 ≠ 0 from by simpa [aDen12,eval] using (mul_ne_zero (mul_ne_zero (one_ne_zero : (1 : K) ≠ 0) (mul_ne_zero (pow_ne_zero 0 h.v_ne) (pow_ne_zero 0 h.N_ne))) (mul_ne_zero (mul_ne_zero (guardYmN_ne v N Y X h) (pow_ne_zero 2 (guardR2_ne v N Y X h))) (mul_ne_zero (pow_ne_zero 1 (guardC_ne v N Y X h)) (guardH2_ne v N Y X h))))) (show eval ![v,N,Y,X] shapeDen8 ≠ 0 from by simpa [shapeDen8,eval] using (one_ne_zero : (1 : K) ≠ 0)))
theorem fraction_binding (v N Y X : K) (h : Regular v N Y X) :
    originalTerm v N Y X 1 3 14=eval ![v,N,Y,X] numerator/eval ![v,N,Y,X] denominator := by
  apply (div_eq_div_iff
    (FirstK2ScalarGuards811.N23.original_denominators_ne v N Y X h 14)
    (denominator_ne v N Y X h)).2
  exact cross_binding v N Y X
#print axioms cross_binding
#print axioms denominator_ne
#print axioms fraction_binding
end R1C3T14

namespace R1C3T17
def numerator : Expr 4 := (.mul (.int (-1)) (.mul aNum13 shapeNum11))
def denominator : Expr 4 := (.mul aDen13 shapeDen11)
def nx : Expr 4 := originalNumerator 1 3 17
def dx : Expr 4 := originalDenominator 1 3 17
def crossCircuit : Expr 4 := .add (.mul nx denominator) (.mul (.int (-1)) (.mul numerator dx))
theorem cross_binding (v N Y X : K) :
    eval ![v,N,Y,X] nx*eval ![v,N,Y,X] denominator=
      eval ![v,N,Y,X] numerator*eval ![v,N,Y,X] dx := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 36 16384 [16384] 0 (by decide) ![v,N,Y,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N Y X : K) (h : Regular v N Y X) :
    eval ![v,N,Y,X] denominator ≠ 0 := by
  simpa [denominator,eval] using (mul_ne_zero (show eval ![v,N,Y,X] aDen13 ≠ 0 from by simpa [aDen13,eval] using (mul_ne_zero (mul_ne_zero (one_ne_zero : (1 : K) ≠ 0) (mul_ne_zero (pow_ne_zero 0 h.v_ne) (pow_ne_zero 0 h.N_ne))) (mul_ne_zero (mul_ne_zero (guardYmN_ne v N Y X h) (pow_ne_zero 2 (guardR2_ne v N Y X h))) (mul_ne_zero (pow_ne_zero 1 (guardC_ne v N Y X h)) (guardH2_ne v N Y X h))))) (show eval ![v,N,Y,X] shapeDen11 ≠ 0 from by simpa [shapeDen11,eval] using (guardR1_ne v N Y X h)))
theorem fraction_binding (v N Y X : K) (h : Regular v N Y X) :
    originalTerm v N Y X 1 3 17=eval ![v,N,Y,X] numerator/eval ![v,N,Y,X] denominator := by
  apply (div_eq_div_iff
    (FirstK2ScalarGuards811.N23.original_denominators_ne v N Y X h 17)
    (denominator_ne v N Y X h)).2
  exact cross_binding v N Y X
#print axioms cross_binding
#print axioms denominator_ne
#print axioms fraction_binding
end R1C3T17

namespace R1C3T18
def numerator : Expr 4 := (.mul (.int (-1)) (.mul aNum14 shapeNum12))
def denominator : Expr 4 := (.mul aDen14 shapeDen12)
def nx : Expr 4 := originalNumerator 1 3 18
def dx : Expr 4 := originalDenominator 1 3 18
def crossCircuit : Expr 4 := .add (.mul nx denominator) (.mul (.int (-1)) (.mul numerator dx))
theorem cross_binding (v N Y X : K) :
    eval ![v,N,Y,X] nx*eval ![v,N,Y,X] denominator=
      eval ![v,N,Y,X] numerator*eval ![v,N,Y,X] dx := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 39 16384 [16384] 0 (by decide) ![v,N,Y,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N Y X : K) (h : Regular v N Y X) :
    eval ![v,N,Y,X] denominator ≠ 0 := by
  simpa [denominator,eval] using (mul_ne_zero (show eval ![v,N,Y,X] aDen14 ≠ 0 from by simpa [aDen14,eval] using (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (one_ne_zero : (1 : K) ≠ 0)) (mul_ne_zero (pow_ne_zero 1 h.v_ne) (pow_ne_zero 0 h.N_ne))) (mul_ne_zero (mul_ne_zero (guardYmN_ne v N Y X h) (pow_ne_zero 2 (guardR2_ne v N Y X h))) (mul_ne_zero (pow_ne_zero 1 (guardC_ne v N Y X h)) (guardH2_ne v N Y X h))))) (show eval ![v,N,Y,X] shapeDen12 ≠ 0 from by simpa [shapeDen12,eval] using (pow_ne_zero 2 (guardR1_ne v N Y X h))))
theorem fraction_binding (v N Y X : K) (h : Regular v N Y X) :
    originalTerm v N Y X 1 3 18=eval ![v,N,Y,X] numerator/eval ![v,N,Y,X] denominator := by
  apply (div_eq_div_iff
    (FirstK2ScalarGuards811.N23.original_denominators_ne v N Y X h 18)
    (denominator_ne v N Y X h)).2
  exact cross_binding v N Y X
#print axioms cross_binding
#print axioms denominator_ne
#print axioms fraction_binding
end R1C3T18
#print axioms original_scalar_sum
end
end JonesRec.Holonomic.FirstK2TermComparisons811
