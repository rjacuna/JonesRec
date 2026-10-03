import JonesRec.Holonomic.TerminalFirstGuards811
import JonesRec.Holonomic.SecondSourceTerminalSource811
import JonesRec.Holonomic.TerminalFirstRecovery811

namespace JonesRec.Holonomic.TerminalOriginalScalar811.Data
open Recon.PolynomialCircuit TerminalFirstRecipes811
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

/-! Literal original Et scalar fractions and original point P.
Source Et scalar SHA256: 8e1b4f72fcaa2701fc55af520bcdbac3368f24f7d970abb701354c799bcd5d0f. -/
def targetNumerator0 : Expr 3 := (.add (.int (-1)) (.mul (.int (1)) (.pow (.var 0) 2)))
def targetDenominator0 : Expr 3 := (.add (.mul (.int (1)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 2))) (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 2))) (.mul (.int (1)) (.mul (.pow (.var 0) 8) (.pow (.var 1) 4)))))
def targetValue0 (v N : K) : K :=
  eval ![v,N,1] targetNumerator0/eval ![v,N,1] targetDenominator0
def targetDenominatorProduct0 (v N : K) : K := (1 : K)*(factorValue v N 1 15)^2*(factorValue v N 1 16)^4*(factorValue v N 1 3)^1
def targetNumerator1 : Expr 3 := (.add (.add (.add (.int (1)) (.mul (.int (-1)) (.pow (.var 1) 2))) (.add (.mul (.int (-1)) (.pow (.var 0) 2)) (.add (.mul (.int (1)) (.mul (.pow (.var 0) 2) (.pow (.var 1) 2))) (.mul (.int (1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 2)))))) (.add (.add (.mul (.int (-2)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 4))) (.add (.mul (.int (1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 6))) (.mul (.int (-1)) (.mul (.pow (.var 0) 8) (.pow (.var 1) 4))))) (.add (.mul (.int (1)) (.mul (.pow (.var 0) 8) (.pow (.var 1) 6))) (.add (.mul (.int (1)) (.mul (.pow (.var 0) 10) (.pow (.var 1) 6))) (.mul (.int (-1)) (.mul (.pow (.var 0) 10) (.pow (.var 1) 8)))))))
def targetDenominator1 : Expr 3 := (.add (.add (.add (.mul (.int (1)) (.pow (.var 0) 2)) (.mul (.int (-1)) (.mul (.pow (.var 0) 2) (.pow (.var 1) 2)))) (.add (.mul (.int (-1)) (.pow (.var 0) 4)) (.add (.mul (.int (2)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 2))) (.mul (.int (-3)) (.mul (.pow (.var 0) 8) (.pow (.var 1) 4)))))) (.add (.add (.mul (.int (1)) (.mul (.pow (.var 0) 8) (.pow (.var 1) 6))) (.add (.mul (.int (1)) (.mul (.pow (.var 0) 10) (.pow (.var 1) 4))) (.mul (.int (1)) (.mul (.pow (.var 0) 10) (.pow (.var 1) 6))))) (.add (.mul (.int (-2)) (.mul (.pow (.var 0) 12) (.pow (.var 1) 6))) (.add (.mul (.int (2)) (.mul (.pow (.var 0) 14) (.pow (.var 1) 8))) (.mul (.int (-1)) (.mul (.pow (.var 0) 16) (.pow (.var 1) 10)))))))
def targetValue1 (v N : K) : K :=
  eval ![v,N,1] targetNumerator1/eval ![v,N,1] targetDenominator1
def targetDenominatorProduct1 (v N : K) : K := (-1 : K)*(factorValue v N 1 16)^2*(factorValue v N 1 5)^1*(factorValue v N 1 6)^1*(factorValue v N 1 3)^1*(factorValue v N 1 7)^1
def targetNumerator2 : Expr 3 := (.add (.add (.mul (.int (1)) (.mul (.pow (.var 0) 7) (.pow (.var 1) 8))) (.add (.mul (.int (-2)) (.mul (.pow (.var 0) 9) (.pow (.var 1) 8))) (.mul (.int (-1)) (.mul (.pow (.var 0) 9) (.pow (.var 1) 10))))) (.add (.mul (.int (1)) (.mul (.pow (.var 0) 11) (.pow (.var 1) 8))) (.add (.mul (.int (2)) (.mul (.pow (.var 0) 11) (.pow (.var 1) 10))) (.mul (.int (-1)) (.mul (.pow (.var 0) 13) (.pow (.var 1) 10))))))
def targetDenominator2 : Expr 3 := (.add (.add (.add (.add (.int (1)) (.mul (.int (-1)) (.pow (.var 1) 2))) (.add (.mul (.int (-1)) (.pow (.var 0) 2)) (.add (.mul (.int (1)) (.mul (.pow (.var 0) 2) (.pow (.var 1) 2))) (.mul (.int (-1)) (.mul (.pow (.var 0) 2) (.pow (.var 1) 4)))))) (.add (.add (.mul (.int (1)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 2))) (.add (.mul (.int (-2)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 4))) (.mul (.int (2)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 6))))) (.add (.mul (.int (2)) (.mul (.pow (.var 0) 8) (.pow (.var 1) 4))) (.add (.mul (.int (-3)) (.mul (.pow (.var 0) 8) (.pow (.var 1) 6))) (.mul (.int (2)) (.mul (.pow (.var 0) 8) (.pow (.var 1) 8))))))) (.add (.add (.add (.mul (.int (-2)) (.mul (.pow (.var 0) 10) (.pow (.var 1) 6))) (.mul (.int (1)) (.mul (.pow (.var 0) 10) (.pow (.var 1) 8)))) (.add (.mul (.int (1)) (.mul (.pow (.var 0) 12) (.pow (.var 1) 8))) (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 12) (.pow (.var 1) 10))) (.mul (.int (-1)) (.mul (.pow (.var 0) 14) (.pow (.var 1) 8)))))) (.add (.add (.mul (.int (3)) (.mul (.pow (.var 0) 14) (.pow (.var 1) 10))) (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 14) (.pow (.var 1) 12))) (.mul (.int (1)) (.mul (.pow (.var 0) 16) (.pow (.var 1) 10))))) (.add (.mul (.int (-2)) (.mul (.pow (.var 0) 16) (.pow (.var 1) 12))) (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 20) (.pow (.var 1) 14))) (.mul (.int (1)) (.mul (.pow (.var 0) 22) (.pow (.var 1) 16))))))))
def targetValue2 (v N : K) : K :=
  eval ![v,N,1] targetNumerator2/eval ![v,N,1] targetDenominator2
def targetDenominatorProduct2 (v N : K) : K := (1 : K)*(factorValue v N 1 2)^1*(factorValue v N 1 5)^2*(factorValue v N 1 6)^2*(factorValue v N 1 3)^1*(factorValue v N 1 7)^1
def targetNumerator3 : Expr 3 := (.int (1))
def targetDenominator3 : Expr 3 := (.int (1))
def targetValue3 (v N : K) : K :=
  eval ![v,N,1] targetNumerator3/eval ![v,N,1] targetDenominator3
def targetDenominatorProduct3 (v N : K) : K := (1 : K)
def targetNumerator4 : Expr 3 := (.add (.int (1)) (.mul (.int (-1)) (.mul (.pow (.var 0) 2) (.pow (.var 1) 2))))
def targetDenominator4 : Expr 3 := (.add (.mul (.int (-1)) (.pow (.var 1) 2)) (.add (.mul (.int (1)) (.mul (.pow (.var 0) 2) (.pow (.var 1) 2))) (.mul (.int (-1)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 4)))))
def targetValue4 (v N : K) : K :=
  eval ![v,N,1] targetNumerator4/eval ![v,N,1] targetDenominator4
def targetDenominatorProduct4 (v N : K) : K := (-1 : K)*(factorValue v N 1 15)^2*(factorValue v N 1 3)^1
def targetNumerator5 : Expr 3 := (.mul (.int (-1)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 2)))
def targetDenominator5 : Expr 3 := (.add (.int (1)) (.mul (.int (-1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 4))))
def targetValue5 (v N : K) : K :=
  eval ![v,N,1] targetNumerator5/eval ![v,N,1] targetDenominator5
def targetDenominatorProduct5 (v N : K) : K := (-1 : K)*(factorValue v N 1 5)^1*(factorValue v N 1 6)^1
def targetNumerator6 : Expr 3 := (.int (-1))
def targetDenominator6 : Expr 3 := (.add (.mul (.int (1)) (.mul (.pow (.var 0) 2) (.pow (.var 1) 2))) (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 2))) (.mul (.int (1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 4)))))
def targetValue6 (v N : K) : K :=
  eval ![v,N,1] targetNumerator6/eval ![v,N,1] targetDenominator6
def targetDenominatorProduct6 (v N : K) : K := (1 : K)*(factorValue v N 1 15)^2*(factorValue v N 1 16)^2*(factorValue v N 1 3)^1
def targetNumerator7 : Expr 3 := (.add (.add (.add (.int (-1)) (.mul (.int (1)) (.pow (.var 1) 2))) (.add (.mul (.int (1)) (.pow (.var 0) 2)) (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 2) (.pow (.var 1) 2))) (.mul (.int (-1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 2)))))) (.add (.add (.mul (.int (2)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 4))) (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 6))) (.mul (.int (1)) (.mul (.pow (.var 0) 8) (.pow (.var 1) 4))))) (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 8) (.pow (.var 1) 6))) (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 10) (.pow (.var 1) 6))) (.mul (.int (1)) (.mul (.pow (.var 0) 10) (.pow (.var 1) 8)))))))
def targetDenominator7 : Expr 3 := (.add (.add (.add (.add (.int (-1)) (.mul (.int (1)) (.pow (.var 1) 2))) (.add (.mul (.int (2)) (.pow (.var 0) 2)) (.mul (.int (-1)) (.mul (.pow (.var 0) 2) (.pow (.var 1) 2))))) (.add (.add (.mul (.int (-1)) (.pow (.var 0) 4)) (.mul (.int (-2)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 2)))) (.add (.mul (.int (2)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 2))) (.mul (.int (3)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 4)))))) (.add (.add (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 6))) (.mul (.int (-4)) (.mul (.pow (.var 0) 8) (.pow (.var 1) 4)))) (.add (.mul (.int (1)) (.mul (.pow (.var 0) 10) (.pow (.var 1) 4))) (.mul (.int (3)) (.mul (.pow (.var 0) 10) (.pow (.var 1) 6))))) (.add (.add (.mul (.int (-2)) (.mul (.pow (.var 0) 12) (.pow (.var 1) 6))) (.mul (.int (-2)) (.mul (.pow (.var 0) 12) (.pow (.var 1) 8)))) (.add (.mul (.int (2)) (.mul (.pow (.var 0) 14) (.pow (.var 1) 8))) (.add (.mul (.int (1)) (.mul (.pow (.var 0) 14) (.pow (.var 1) 10))) (.mul (.int (-1)) (.mul (.pow (.var 0) 16) (.pow (.var 1) 10))))))))
def targetValue7 (v N : K) : K :=
  eval ![v,N,1] targetNumerator7/eval ![v,N,1] targetDenominator7
def targetDenominatorProduct7 (v N : K) : K := (-1 : K)*(factorValue v N 1 17)^1*(factorValue v N 1 18)^1*(factorValue v N 1 5)^1*(factorValue v N 1 6)^1*(factorValue v N 1 3)^1*(factorValue v N 1 7)^1
def targetNumerator8 : Expr 3 := (.add (.add (.mul (.int (1)) (.mul (.pow (.var 0) 9) (.pow (.var 1) 8))) (.mul (.int (-1)) (.mul (.pow (.var 0) 11) (.pow (.var 1) 8)))) (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 11) (.pow (.var 1) 10))) (.mul (.int (1)) (.mul (.pow (.var 0) 13) (.pow (.var 1) 10)))))
def targetDenominator8 : Expr 3 := (.add (.add (.add (.add (.int (1)) (.mul (.int (-1)) (.pow (.var 1) 2))) (.add (.mul (.int (-1)) (.pow (.var 0) 2)) (.add (.mul (.int (1)) (.mul (.pow (.var 0) 2) (.pow (.var 1) 2))) (.mul (.int (-1)) (.mul (.pow (.var 0) 2) (.pow (.var 1) 4)))))) (.add (.add (.mul (.int (1)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 2))) (.add (.mul (.int (-2)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 4))) (.mul (.int (2)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 6))))) (.add (.mul (.int (2)) (.mul (.pow (.var 0) 8) (.pow (.var 1) 4))) (.add (.mul (.int (-3)) (.mul (.pow (.var 0) 8) (.pow (.var 1) 6))) (.mul (.int (2)) (.mul (.pow (.var 0) 8) (.pow (.var 1) 8))))))) (.add (.add (.add (.mul (.int (-2)) (.mul (.pow (.var 0) 10) (.pow (.var 1) 6))) (.mul (.int (1)) (.mul (.pow (.var 0) 10) (.pow (.var 1) 8)))) (.add (.mul (.int (1)) (.mul (.pow (.var 0) 12) (.pow (.var 1) 8))) (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 12) (.pow (.var 1) 10))) (.mul (.int (-1)) (.mul (.pow (.var 0) 14) (.pow (.var 1) 8)))))) (.add (.add (.mul (.int (3)) (.mul (.pow (.var 0) 14) (.pow (.var 1) 10))) (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 14) (.pow (.var 1) 12))) (.mul (.int (1)) (.mul (.pow (.var 0) 16) (.pow (.var 1) 10))))) (.add (.mul (.int (-2)) (.mul (.pow (.var 0) 16) (.pow (.var 1) 12))) (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 20) (.pow (.var 1) 14))) (.mul (.int (1)) (.mul (.pow (.var 0) 22) (.pow (.var 1) 16))))))))
def targetValue8 (v N : K) : K :=
  eval ![v,N,1] targetNumerator8/eval ![v,N,1] targetDenominator8
def targetDenominatorProduct8 (v N : K) : K := (1 : K)*(factorValue v N 1 2)^1*(factorValue v N 1 5)^2*(factorValue v N 1 6)^2*(factorValue v N 1 3)^1*(factorValue v N 1 7)^1
def targetNumerator9 : Expr 3 := (.add (.add (.int (1)) (.mul (.int (-1)) (.pow (.var 1) 2))) (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 2))) (.mul (.int (1)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 4)))))
def targetDenominator9 : Expr 3 := (.add (.add (.mul (.int (-1)) (.pow (.var 0) 2)) (.mul (.int (1)) (.mul (.pow (.var 0) 2) (.pow (.var 1) 2)))) (.add (.mul (.int (1)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 2))) (.mul (.int (-1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 4)))))
def targetValue9 (v N : K) : K :=
  eval ![v,N,1] targetNumerator9/eval ![v,N,1] targetDenominator9
def targetDenominatorProduct9 (v N : K) : K := (-1 : K)*(factorValue v N 1 16)^2*(factorValue v N 1 7)^1
def targetNumerator10 : Expr 3 := (.add (.mul (.int (1)) (.mul (.pow (.var 0) 7) (.pow (.var 1) 8))) (.add (.mul (.int (-2)) (.mul (.pow (.var 0) 9) (.pow (.var 1) 8))) (.mul (.int (1)) (.mul (.pow (.var 0) 11) (.pow (.var 1) 8)))))
def targetDenominator10 : Expr 3 := (.add (.add (.int (-1)) (.add (.mul (.int (1)) (.pow (.var 1) 2)) (.mul (.int (1)) (.mul (.pow (.var 0) 2) (.pow (.var 1) 4))))) (.add (.add (.mul (.int (1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 4))) (.mul (.int (-2)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 6)))) (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 8) (.pow (.var 1) 8))) (.mul (.int (1)) (.mul (.pow (.var 0) 12) (.pow (.var 1) 10))))))
def targetValue10 (v N : K) : K :=
  eval ![v,N,1] targetNumerator10/eval ![v,N,1] targetDenominator10
def targetDenominatorProduct10 (v N : K) : K := (1 : K)*(factorValue v N 1 2)^1*(factorValue v N 1 5)^1*(factorValue v N 1 6)^1*(factorValue v N 1 7)^1
def targetNumerator11 : Expr 3 := (.int (1))
def targetDenominator11 : Expr 3 := (.mul (.int (1)) (.mul (.pow (.var 0) 2) (.pow (.var 1) 2)))
def targetValue11 (v N : K) : K :=
  eval ![v,N,1] targetNumerator11/eval ![v,N,1] targetDenominator11
def targetDenominatorProduct11 (v N : K) : K := (1 : K)*(factorValue v N 1 15)^2*(factorValue v N 1 16)^2
def targetNumerator12 : Expr 3 := (.add (.add (.int (1)) (.mul (.int (-1)) (.pow (.var 1) 2))) (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 2))) (.mul (.int (1)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 4)))))
def targetDenominator12 : Expr 3 := (.add (.add (.int (-1)) (.add (.mul (.int (1)) (.pow (.var 1) 2)) (.mul (.int (1)) (.pow (.var 0) 2)))) (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 2))) (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 4))) (.mul (.int (1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 4))))))
def targetValue12 (v N : K) : K :=
  eval ![v,N,1] targetNumerator12/eval ![v,N,1] targetDenominator12
def targetDenominatorProduct12 (v N : K) : K := (1 : K)*(factorValue v N 1 17)^1*(factorValue v N 1 18)^1*(factorValue v N 1 7)^1
def targetNumerator13 : Expr 3 := (.mul (.int (1)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 2)))
def targetDenominator13 : Expr 3 := (.add (.int (-1)) (.mul (.int (1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 4))))
def targetValue13 (v N : K) : K :=
  eval ![v,N,1] targetNumerator13/eval ![v,N,1] targetDenominator13
def targetDenominatorProduct13 (v N : K) : K := (1 : K)*(factorValue v N 1 5)^1*(factorValue v N 1 6)^1
def targetNumerator14 : Expr 3 := (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 9) (.pow (.var 1) 8))) (.mul (.int (1)) (.mul (.pow (.var 0) 11) (.pow (.var 1) 8))))
def targetDenominator14 : Expr 3 := (.add (.add (.int (1)) (.add (.mul (.int (-1)) (.pow (.var 1) 2)) (.mul (.int (-1)) (.mul (.pow (.var 0) 2) (.pow (.var 1) 4))))) (.add (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 4))) (.mul (.int (2)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 6)))) (.add (.mul (.int (1)) (.mul (.pow (.var 0) 8) (.pow (.var 1) 8))) (.mul (.int (-1)) (.mul (.pow (.var 0) 12) (.pow (.var 1) 10))))))
def targetValue14 (v N : K) : K :=
  eval ![v,N,1] targetNumerator14/eval ![v,N,1] targetDenominator14
def targetDenominatorProduct14 (v N : K) : K := (-1 : K)*(factorValue v N 1 2)^1*(factorValue v N 1 5)^1*(factorValue v N 1 6)^1*(factorValue v N 1 7)^1
def targetNumerator15 : Expr 3 := (.add (.add (.add (.int (-1)) (.mul (.int (1)) (.pow (.var 1) 2))) (.add (.mul (.int (1)) (.mul (.pow (.var 0) 2) (.pow (.var 1) 2))) (.mul (.int (-1)) (.mul (.pow (.var 0) 2) (.pow (.var 1) 4))))) (.add (.add (.mul (.int (1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 4))) (.mul (.int (-1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 6)))) (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 8) (.pow (.var 1) 6))) (.mul (.int (1)) (.mul (.pow (.var 0) 8) (.pow (.var 1) 8))))))
def targetDenominator15 : Expr 3 := (.add (.add (.add (.mul (.int (1)) (.mul (.pow (.var 0) 2) (.pow (.var 1) 4))) (.mul (.int (-1)) (.mul (.pow (.var 0) 2) (.pow (.var 1) 6)))) (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 4))) (.mul (.int (2)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 8))))) (.add (.add (.mul (.int (1)) (.mul (.pow (.var 0) 8) (.pow (.var 1) 6))) (.mul (.int (-1)) (.mul (.pow (.var 0) 8) (.pow (.var 1) 8)))) (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 10) (.pow (.var 1) 8))) (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 10) (.pow (.var 1) 10))) (.mul (.int (1)) (.mul (.pow (.var 0) 12) (.pow (.var 1) 10)))))))
def targetValue15 (v N : K) : K :=
  eval ![v,N,1] targetNumerator15/eval ![v,N,1] targetDenominator15
def targetDenominatorProduct15 (v N : K) : K := (1 : K)*(factorValue v N 1 17)^1*(factorValue v N 1 18)^1*(factorValue v N 1 16)^2*(factorValue v N 1 15)^4*(factorValue v N 1 12)^1*(factorValue v N 1 13)^1*(factorValue v N 1 7)^1
def targetNumerator16 : Expr 3 := (.mul (.int (1)) (.pow (.var 0) 2))
def targetDenominator16 : Expr 3 := (.add (.int (-1)) (.mul (.int (1)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 2))))
def targetValue16 (v N : K) : K :=
  eval ![v,N,1] targetNumerator16/eval ![v,N,1] targetDenominator16
def targetDenominatorProduct16 (v N : K) : K := (1 : K)*(factorValue v N 1 12)^1*(factorValue v N 1 13)^1
def targetNumerator17 : Expr 3 := (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 7) (.pow (.var 1) 6))) (.mul (.int (1)) (.mul (.pow (.var 0) 9) (.pow (.var 1) 6))))
def targetDenominator17 : Expr 3 := (.add (.add (.int (1)) (.add (.mul (.int (-1)) (.pow (.var 1) 2)) (.mul (.int (-1)) (.mul (.pow (.var 0) 2) (.pow (.var 1) 4))))) (.add (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 2))) (.mul (.int (1)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 4)))) (.add (.mul (.int (2)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 6))) (.mul (.int (-1)) (.mul (.pow (.var 0) 10) (.pow (.var 1) 8))))))
def targetValue17 (v N : K) : K :=
  eval ![v,N,1] targetNumerator17/eval ![v,N,1] targetDenominator17
def targetDenominatorProduct17 (v N : K) : K := (-1 : K)*(factorValue v N 1 12)^1*(factorValue v N 1 13)^1*(factorValue v N 1 2)^1*(factorValue v N 1 7)^1
def pointNumerator0 : Expr 3 := (.int (1))
def pointDenominator0 : Expr 3 := (.int (1))
def pointValue0 (v N : K) : K :=
  eval ![v,N,1] pointNumerator0/eval ![v,N,1] pointDenominator0
def pointDenominatorProduct0 (v N : K) : K := (1 : K)
def pointNumerator1 : Expr 3 := (.mul (.int (-1)) (.pow (.var 0) 2))
def pointDenominator1 : Expr 3 := (.add (.int (-1)) (.mul (.int (1)) (.pow (.var 0) 2)))
def pointValue1 (v N : K) : K :=
  eval ![v,N,1] pointNumerator1/eval ![v,N,1] pointDenominator1
def pointDenominatorProduct1 (v N : K) : K := (1 : K)*(factorValue v N 1 17)^1*(factorValue v N 1 18)^1
def pointNumerator2 : Expr 3 := (.int (-1))
def pointDenominator2 : Expr 3 := (.mul (.int (-1)) (.mul (.pow (.var 0) 2) (.pow (.var 1) 2)))
def pointValue2 (v N : K) : K :=
  eval ![v,N,1] pointNumerator2/eval ![v,N,1] pointDenominator2
def pointDenominatorProduct2 (v N : K) : K := (-1 : K)*(factorValue v N 1 15)^2*(factorValue v N 1 16)^2
def pointNumerator3 : Expr 3 := (.mul (.int (-1)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 2)))
def pointDenominator3 : Expr 3 := (.add (.int (1)) (.mul (.int (-1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 4))))
def pointValue3 (v N : K) : K :=
  eval ![v,N,1] pointNumerator3/eval ![v,N,1] pointDenominator3
def pointDenominatorProduct3 (v N : K) : K := (-1 : K)*(factorValue v N 1 5)^1*(factorValue v N 1 6)^1
def pointNumerator4 : Expr 3 := (.mul (.int (1)) (.pow (.var 0) 2))
def pointDenominator4 : Expr 3 := (.add (.int (1)) (.mul (.int (-1)) (.pow (.var 0) 2)))
def pointValue4 (v N : K) : K :=
  eval ![v,N,1] pointNumerator4/eval ![v,N,1] pointDenominator4
def pointDenominatorProduct4 (v N : K) : K := (-1 : K)*(factorValue v N 1 17)^1*(factorValue v N 1 18)^1
def pointNumerator5 : Expr 3 := (.int (1))
def pointDenominator5 : Expr 3 := (.mul (.int (1)) (.mul (.pow (.var 0) 2) (.pow (.var 1) 2)))
def pointValue5 (v N : K) : K :=
  eval ![v,N,1] pointNumerator5/eval ![v,N,1] pointDenominator5
def pointDenominatorProduct5 (v N : K) : K := (1 : K)*(factorValue v N 1 15)^2*(factorValue v N 1 16)^2
def pointNumerator6 : Expr 3 := (.mul (.int (1)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 2)))
def pointDenominator6 : Expr 3 := (.add (.int (-1)) (.mul (.int (1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 4))))
def pointValue6 (v N : K) : K :=
  eval ![v,N,1] pointNumerator6/eval ![v,N,1] pointDenominator6
def pointDenominatorProduct6 (v N : K) : K := (1 : K)*(factorValue v N 1 5)^1*(factorValue v N 1 6)^1
def pointNumerator7 : Expr 3 := (.add (.int (-1)) (.mul (.int (1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 4))))
def pointDenominator7 : Expr 3 := (.add (.add (.mul (.int (-1)) (.pow (.var 1) 2)) (.mul (.int (1)) (.mul (.pow (.var 0) 2) (.pow (.var 1) 2)))) (.add (.mul (.int (1)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 4))) (.mul (.int (-1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 4)))))
def pointValue7 (v N : K) : K :=
  eval ![v,N,1] pointNumerator7/eval ![v,N,1] pointDenominator7
def pointDenominatorProduct7 (v N : K) : K := (-1 : K)*(factorValue v N 1 17)^1*(factorValue v N 1 18)^1*(factorValue v N 1 15)^2*(factorValue v N 1 12)^1*(factorValue v N 1 13)^1
def pointNumerator8 : Expr 3 := (.add (.add (.int (-1)) (.mul (.int (1)) (.pow (.var 1) 2))) (.add (.mul (.int (1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 4))) (.mul (.int (-1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 6)))))
def pointDenominator8 : Expr 3 := (.add (.add (.mul (.int (1)) (.mul (.pow (.var 0) 2) (.pow (.var 1) 4))) (.mul (.int (-1)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 4)))) (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 6))) (.mul (.int (1)) (.mul (.pow (.var 0) 8) (.pow (.var 1) 6)))))
def pointValue8 (v N : K) : K :=
  eval ![v,N,1] pointNumerator8/eval ![v,N,1] pointDenominator8
def pointDenominatorProduct8 (v N : K) : K := (1 : K)*(factorValue v N 1 17)^1*(factorValue v N 1 18)^1*(factorValue v N 1 16)^2*(factorValue v N 1 15)^4*(factorValue v N 1 12)^1*(factorValue v N 1 13)^1
def pointNumerator9 : Expr 3 := (.mul (.int (1)) (.pow (.var 0) 2))
def pointDenominator9 : Expr 3 := (.add (.int (-1)) (.mul (.int (1)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 2))))
def pointValue9 (v N : K) : K :=
  eval ![v,N,1] pointNumerator9/eval ![v,N,1] pointDenominator9
def pointDenominatorProduct9 (v N : K) : K := (1 : K)*(factorValue v N 1 12)^1*(factorValue v N 1 13)^1
def targetIds0 : Fin 6 → Option (Fin 18) := ![some 0,none,some 0,some 1,none,some 2]
def targetIds1 : Fin 6 → Option (Fin 18) := ![some 3,none,none,none,none,none]
def targetIds2 : Fin 6 → Option (Fin 18) := ![none,some 3,none,none,none,none]
def targetIds3 : Fin 6 → Option (Fin 18) := ![some 4,some 5,some 6,some 7,none,some 8]
def targetIds4 : Fin 6 → Option (Fin 18) := ![none,none,none,some 9,none,some 10]
def targetIds5 : Fin 6 → Option (Fin 18) := ![none,none,some 3,none,none,none]
def targetIds6 : Fin 6 → Option (Fin 18) := ![none,none,none,some 3,none,none]
def targetIds7 : Fin 6 → Option (Fin 18) := ![none,none,none,none,some 3,none]
def targetIds8 : Fin 6 → Option (Fin 18) := ![none,none,some 11,some 12,some 13,some 14]
def targetIds9 : Fin 6 → Option (Fin 18) := ![none,none,none,some 15,some 16,some 17]
def targetIds10 : Fin 6 → Option (Fin 18) := ![none,none,none,none,none,some 3]
def targetIds (r : Fin 11) : Fin 6 → Option (Fin 18) :=
  ![targetIds0,targetIds1,targetIds2,targetIds3,targetIds4,targetIds5,targetIds6,targetIds7,targetIds8,targetIds9,targetIds10] r
def targetValue (v N : K) (i : Fin 18) : K :=
  ![targetValue0 v N,targetValue1 v N,targetValue2 v N,targetValue3 v N,targetValue4 v N,targetValue5 v N,targetValue6 v N,targetValue7 v N,targetValue8 v N,targetValue9 v N,targetValue10 v N,targetValue11 v N,targetValue12 v N,targetValue13 v N,targetValue14 v N,targetValue15 v N,targetValue16 v N,targetValue17 v N] i
def targetOpt (v N : K) : Option (Fin 18) → K
  | none => 0
  | some i => targetValue v N i
def targetMatrix (v N : K) : Matrix (Fin 11) (Fin 6) K :=
  fun r c => targetOpt v N (targetIds r c)
def pointIds0 : Fin 8 → Option (Fin 10) := ![some 0,none,none,none,none,none,none,none]
def pointIds1 : Fin 8 → Option (Fin 10) := ![none,some 0,none,none,none,none,none,none]
def pointIds2 : Fin 8 → Option (Fin 10) := ![none,none,some 0,none,none,none,none,none]
def pointIds3 : Fin 8 → Option (Fin 10) := ![some 1,some 2,some 3,none,none,none,none,none]
def pointIds4 : Fin 8 → Option (Fin 10) := ![none,none,none,some 0,none,none,none,none]
def pointIds5 : Fin 8 → Option (Fin 10) := ![none,none,none,none,some 0,none,none,none]
def pointIds6 : Fin 8 → Option (Fin 10) := ![none,none,none,none,none,some 0,none,none]
def pointIds7 : Fin 8 → Option (Fin 10) := ![none,none,none,none,none,none,some 0,none]
def pointIds8 : Fin 8 → Option (Fin 10) := ![none,none,none,some 4,some 5,none,some 6,none]
def pointIds9 : Fin 8 → Option (Fin 10) := ![none,none,none,some 7,none,some 8,some 9,none]
def pointIds10 : Fin 8 → Option (Fin 10) := ![none,none,none,none,none,none,none,some 0]
def pointIds (r : Fin 11) : Fin 8 → Option (Fin 10) :=
  ![pointIds0,pointIds1,pointIds2,pointIds3,pointIds4,pointIds5,pointIds6,pointIds7,pointIds8,pointIds9,pointIds10] r
def pointValue (v N : K) (i : Fin 10) : K :=
  ![pointValue0 v N,pointValue1 v N,pointValue2 v N,pointValue3 v N,pointValue4 v N,pointValue5 v N,pointValue6 v N,pointValue7 v N,pointValue8 v N,pointValue9 v N] i
def pointOpt (v N : K) : Option (Fin 10) → K
  | none => 0
  | some i => pointValue v N i
def pointMatrix (v N : K) : Matrix (Fin 11) (Fin 8) K :=
  fun r c => pointOpt v N (pointIds r c)
end
end JonesRec.Holonomic.TerminalOriginalScalar811.Data
