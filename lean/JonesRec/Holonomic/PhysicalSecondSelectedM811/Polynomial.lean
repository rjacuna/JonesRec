import JonesRec.Holonomic.PhysicalSecondSelectedM811.Data
import Mathlib.Tactic.Ring

namespace JonesRec.Holonomic.PhysicalSecondSelectedM811.Polynomial
open JonesRec.Holonomic.PhysicalSecondSelectedM811.Data
variable {K : Type*} [Field K]

theorem cancelNumerator0 (v N Y Z : K) : rawNumerator0 v N Y Z = numerator0 v N Y Z*quotient0 v N Y Z := by
  unfold rawNumerator0 numerator0 quotient0
  ring
#print axioms cancelNumerator0

theorem cancelDenominator0 (v N Y Z : K) : rawDenominator0 v N Y Z = denominator0 v N Y Z*quotient0 v N Y Z := by
  unfold rawDenominator0 denominator0 quotient0
  ring
#print axioms cancelDenominator0

theorem factor0 (v N Y Z : K) : rawDenominator0 v N Y Z = (((-1 : K)*(atom1 v N Y Z)^2)*((atom7 v N Y Z)^2*(atom9 v N Y Z)^1)) := by
  unfold rawDenominator0 atom1 atom7 atom9
  ring
#print axioms factor0

theorem cancelNumerator1 (v N Y Z : K) : rawNumerator1 v N Y Z = numerator1 v N Y Z*quotient1 v N Y Z := by
  unfold rawNumerator1 numerator1 quotient1
  ring
#print axioms cancelNumerator1

theorem cancelDenominator1 (v N Y Z : K) : rawDenominator1 v N Y Z = denominator1 v N Y Z*quotient1 v N Y Z := by
  unfold rawDenominator1 denominator1 quotient1
  ring
#print axioms cancelDenominator1

theorem factor1 (v N Y Z : K) : rawDenominator1 v N Y Z = (((-1 : K)*(atom0 v N Y Z)^4)*((atom1 v N Y Z)^4*((atom7 v N Y Z)^2*(atom9 v N Y Z)^1))) := by
  unfold rawDenominator1 atom0 atom1 atom7 atom9
  ring
#print axioms factor1

theorem cancelNumerator2 (v N Y Z : K) : rawNumerator2 v N Y Z = numerator2 v N Y Z*quotient2 v N Y Z := by
  unfold rawNumerator2 numerator2 quotient2
  ring
#print axioms cancelNumerator2

theorem cancelDenominator2 (v N Y Z : K) : rawDenominator2 v N Y Z = denominator2 v N Y Z*quotient2 v N Y Z := by
  unfold rawDenominator2 denominator2 quotient2
  ring
#print axioms cancelDenominator2

theorem factor2 (v N Y Z : K) : rawDenominator2 v N Y Z = (((atom1 v N Y Z)^2*(atom5 v N Y Z)^1)*((atom6 v N Y Z)^1*((atom7 v N Y Z)^2*(atom9 v N Y Z)^1))) := by
  unfold rawDenominator2 atom1 atom5 atom6 atom7 atom9
  ring
#print axioms factor2

theorem cancelNumerator3 (v N Y Z : K) : rawNumerator3 v N Y Z = numerator3 v N Y Z*quotient3 v N Y Z := by
  unfold rawNumerator3 numerator3 quotient3
  ring
#print axioms cancelNumerator3

theorem cancelDenominator3 (v N Y Z : K) : rawDenominator3 v N Y Z = denominator3 v N Y Z*quotient3 v N Y Z := by
  unfold rawDenominator3 denominator3 quotient3
  ring
#print axioms cancelDenominator3

theorem factor3 (v N Y Z : K) : rawDenominator3 v N Y Z = (((-1 : K)*((atom1 v N Y Z)^2*(atom5 v N Y Z)^1))*((atom6 v N Y Z)^1*((atom7 v N Y Z)^2*(atom9 v N Y Z)^1))) := by
  unfold rawDenominator3 atom1 atom5 atom6 atom7 atom9
  ring
#print axioms factor3

theorem cancelNumerator4 (v N Y Z : K) : rawNumerator4 v N Y Z = numerator4 v N Y Z*quotient4 v N Y Z := by
  unfold rawNumerator4 numerator4 quotient4
  ring
#print axioms cancelNumerator4

theorem cancelDenominator4 (v N Y Z : K) : rawDenominator4 v N Y Z = denominator4 v N Y Z*quotient4 v N Y Z := by
  unfold rawDenominator4 denominator4 quotient4
  ring
#print axioms cancelDenominator4

theorem factor4 (v N Y Z : K) : rawDenominator4 v N Y Z = (((atom5 v N Y Z)^1*(atom6 v N Y Z)^1)*((atom7 v N Y Z)^2*(atom9 v N Y Z)^1)) := by
  unfold rawDenominator4 atom5 atom6 atom7 atom9
  ring
#print axioms factor4

theorem cancelNumerator5 (v N Y Z : K) : rawNumerator5 v N Y Z = numerator5 v N Y Z*quotient5 v N Y Z := by
  unfold rawNumerator5 numerator5 quotient5
  ring
#print axioms cancelNumerator5

theorem cancelDenominator5 (v N Y Z : K) : rawDenominator5 v N Y Z = denominator5 v N Y Z*quotient5 v N Y Z := by
  unfold rawDenominator5 denominator5 quotient5
  ring
#print axioms cancelDenominator5

theorem factor5 (v N Y Z : K) : rawDenominator5 v N Y Z = (((-1 : K)*((atom1 v N Y Z)^2*(atom5 v N Y Z)^2))*((atom6 v N Y Z)^2*((atom7 v N Y Z)^2*(atom9 v N Y Z)^1))) := by
  unfold rawDenominator5 atom1 atom5 atom6 atom7 atom9
  ring
#print axioms factor5

theorem cancelNumerator6 (v N Y Z : K) : rawNumerator6 v N Y Z = numerator1 v N Y Z*quotient6 v N Y Z := by
  unfold rawNumerator6 numerator1 quotient6
  ring
#print axioms cancelNumerator6

theorem cancelDenominator6 (v N Y Z : K) : rawDenominator6 v N Y Z = denominator1 v N Y Z*quotient6 v N Y Z := by
  unfold rawDenominator6 denominator1 quotient6
  ring
#print axioms cancelDenominator6

theorem factor6 (v N Y Z : K) : rawDenominator6 v N Y Z = (((atom0 v N Y Z)^4*(atom1 v N Y Z)^4)*((atom7 v N Y Z)^2*(atom9 v N Y Z)^1)) := by
  unfold rawDenominator6 atom0 atom1 atom7 atom9
  ring
#print axioms factor6

theorem cancelNumerator7 (v N Y Z : K) : rawNumerator7 v N Y Z = numerator6 v N Y Z*quotient7 v N Y Z := by
  unfold rawNumerator7 numerator6 quotient7
  ring
#print axioms cancelNumerator7

theorem cancelDenominator7 (v N Y Z : K) : rawDenominator7 v N Y Z = denominator6 v N Y Z*quotient7 v N Y Z := by
  unfold rawDenominator7 denominator6 quotient7
  ring
#print axioms cancelDenominator7

theorem factor7 (v N Y Z : K) : rawDenominator7 v N Y Z = (((atom5 v N Y Z)^2*(atom6 v N Y Z)^2)*((atom7 v N Y Z)^2*(atom9 v N Y Z)^1)) := by
  unfold rawDenominator7 atom5 atom6 atom7 atom9
  ring
#print axioms factor7

theorem cancelNumerator8 (v N Y Z : K) : rawNumerator8 v N Y Z = numerator7 v N Y Z*quotient8 v N Y Z := by
  unfold rawNumerator8 numerator7 quotient8
  ring
#print axioms cancelNumerator8

theorem cancelDenominator8 (v N Y Z : K) : rawDenominator8 v N Y Z = denominator7 v N Y Z*quotient8 v N Y Z := by
  unfold rawDenominator8 denominator7 quotient8
  ring
#print axioms cancelDenominator8

theorem factor8 (v N Y Z : K) : rawDenominator8 v N Y Z = ((((-1 : K)*(atom0 v N Y Z)^1)*((atom1 v N Y Z)^2*(atom2 v N Y Z)^1))*(((atom4 v N Y Z)^2*(atom7 v N Y Z)^1)*((atom8 v N Y Z)^1*(atom9 v N Y Z)^1))) := by
  unfold rawDenominator8 atom0 atom1 atom2 atom4 atom7 atom8 atom9
  ring
#print axioms factor8

theorem cancelNumerator9 (v N Y Z : K) : rawNumerator9 v N Y Z = numerator8 v N Y Z*quotient9 v N Y Z := by
  unfold rawNumerator9 numerator8 quotient9
  ring
#print axioms cancelNumerator9

theorem cancelDenominator9 (v N Y Z : K) : rawDenominator9 v N Y Z = denominator8 v N Y Z*quotient9 v N Y Z := by
  unfold rawDenominator9 denominator8 quotient9
  ring
#print axioms cancelDenominator9

theorem factor9 (v N Y Z : K) : rawDenominator9 v N Y Z = (((atom0 v N Y Z)^2*((atom1 v N Y Z)^2*(atom2 v N Y Z)^1))*(((atom4 v N Y Z)^2*(atom7 v N Y Z)^1)*((atom8 v N Y Z)^1*(atom9 v N Y Z)^1))) := by
  unfold rawDenominator9 atom0 atom1 atom2 atom4 atom7 atom8 atom9
  ring
#print axioms factor9

theorem cancelNumerator10 (v N Y Z : K) : rawNumerator10 v N Y Z = numerator9 v N Y Z*quotient10 v N Y Z := by
  unfold rawNumerator10 numerator9 quotient10
  ring
#print axioms cancelNumerator10

theorem cancelDenominator10 (v N Y Z : K) : rawDenominator10 v N Y Z = denominator9 v N Y Z*quotient10 v N Y Z := by
  unfold rawDenominator10 denominator9 quotient10
  ring
#print axioms cancelDenominator10

theorem factor10 (v N Y Z : K) : rawDenominator10 v N Y Z = ((((atom0 v N Y Z)^1*(atom1 v N Y Z)^2)*((atom2 v N Y Z)^1*(atom4 v N Y Z)^2))*(((atom5 v N Y Z)^1*(atom6 v N Y Z)^1)*((atom7 v N Y Z)^2*((atom8 v N Y Z)^1*(atom9 v N Y Z)^1)))) := by
  unfold rawDenominator10 atom0 atom1 atom2 atom4 atom5 atom6 atom7 atom8 atom9
  ring
#print axioms factor10

theorem cancelNumerator11 (v N Y Z : K) : rawNumerator11 v N Y Z = numerator10 v N Y Z*quotient11 v N Y Z := by
  unfold rawNumerator11 numerator10 quotient11
  ring
#print axioms cancelNumerator11

theorem cancelDenominator11 (v N Y Z : K) : rawDenominator11 v N Y Z = denominator10 v N Y Z*quotient11 v N Y Z := by
  unfold rawDenominator11 denominator10 quotient11
  ring
#print axioms cancelDenominator11

theorem factor11 (v N Y Z : K) : rawDenominator11 v N Y Z = (((atom0 v N Y Z)^1*((atom1 v N Y Z)^2*(atom2 v N Y Z)^1))*(((atom4 v N Y Z)^2*(atom7 v N Y Z)^2)*((atom8 v N Y Z)^1*(atom9 v N Y Z)^1))) := by
  unfold rawDenominator11 atom0 atom1 atom2 atom4 atom7 atom8 atom9
  ring
#print axioms factor11

theorem cancelNumerator12 (v N Y Z : K) : rawNumerator12 v N Y Z = numerator11 v N Y Z*quotient12 v N Y Z := by
  unfold rawNumerator12 numerator11 quotient12
  ring
#print axioms cancelNumerator12

theorem cancelDenominator12 (v N Y Z : K) : rawDenominator12 v N Y Z = denominator11 v N Y Z*quotient12 v N Y Z := by
  unfold rawDenominator12 denominator11 quotient12
  ring
#print axioms cancelDenominator12

theorem factor12 (v N Y Z : K) : rawDenominator12 v N Y Z = (((atom0 v N Y Z)^1*(atom3 v N Y Z)^1)*((atom4 v N Y Z)^2*((atom7 v N Y Z)^2*(atom9 v N Y Z)^1))) := by
  unfold rawDenominator12 atom0 atom3 atom4 atom7 atom9
  ring
#print axioms factor12

theorem cancelNumerator13 (v N Y Z : K) : rawNumerator13 v N Y Z = numerator12 v N Y Z*quotient13 v N Y Z := by
  unfold rawNumerator13 numerator12 quotient13
  ring
#print axioms cancelNumerator13

theorem cancelDenominator13 (v N Y Z : K) : rawDenominator13 v N Y Z = denominator12 v N Y Z*quotient13 v N Y Z := by
  unfold rawDenominator13 denominator12 quotient13
  ring
#print axioms cancelDenominator13

theorem factor13 (v N Y Z : K) : rawDenominator13 v N Y Z = ((((atom0 v N Y Z)^2*(atom1 v N Y Z)^2)*((atom2 v N Y Z)^1*(atom3 v N Y Z)^1))*(((atom4 v N Y Z)^2*(atom5 v N Y Z)^1)*((atom6 v N Y Z)^1*((atom7 v N Y Z)^2*(atom9 v N Y Z)^1)))) := by
  unfold rawDenominator13 atom0 atom1 atom2 atom3 atom4 atom5 atom6 atom7 atom9
  ring
#print axioms factor13

theorem cancelNumerator14 (v N Y Z : K) : rawNumerator14 v N Y Z = numerator13 v N Y Z*quotient14 v N Y Z := by
  unfold rawNumerator14 numerator13 quotient14
  ring
#print axioms cancelNumerator14

theorem cancelDenominator14 (v N Y Z : K) : rawDenominator14 v N Y Z = denominator13 v N Y Z*quotient14 v N Y Z := by
  unfold rawDenominator14 denominator13 quotient14
  ring
#print axioms cancelDenominator14

theorem factor14 (v N Y Z : K) : rawDenominator14 v N Y Z = (((atom0 v N Y Z)^2*((atom1 v N Y Z)^2*(atom2 v N Y Z)^1))*((atom4 v N Y Z)^2*((atom7 v N Y Z)^2*(atom9 v N Y Z)^1))) := by
  unfold rawDenominator14 atom0 atom1 atom2 atom4 atom7 atom9
  ring
#print axioms factor14

theorem cancelNumerator15 (v N Y Z : K) : rawNumerator15 v N Y Z = numerator14 v N Y Z*quotient15 v N Y Z := by
  unfold rawNumerator15 numerator14 quotient15
  ring
#print axioms cancelNumerator15

theorem cancelDenominator15 (v N Y Z : K) : rawDenominator15 v N Y Z = denominator14 v N Y Z*quotient15 v N Y Z := by
  unfold rawDenominator15 denominator14 quotient15
  ring
#print axioms cancelDenominator15

theorem factor15 (v N Y Z : K) : rawDenominator15 v N Y Z = ((-1 : K)*((atom7 v N Y Z)^2*(atom9 v N Y Z)^1)) := by
  unfold rawDenominator15 atom7 atom9
  ring
#print axioms factor15

theorem cancelNumerator16 (v N Y Z : K) : rawNumerator16 v N Y Z = numerator15 v N Y Z*quotient16 v N Y Z := by
  unfold rawNumerator16 numerator15 quotient16
  ring
#print axioms cancelNumerator16

theorem cancelDenominator16 (v N Y Z : K) : rawDenominator16 v N Y Z = denominator15 v N Y Z*quotient16 v N Y Z := by
  unfold rawDenominator16 denominator15 quotient16
  ring
#print axioms cancelDenominator16

theorem factor16 (v N Y Z : K) : rawDenominator16 v N Y Z = ((atom7 v N Y Z)^2*(atom9 v N Y Z)^1) := by
  unfold rawDenominator16 atom7 atom9
  ring
#print axioms factor16

theorem cancelNumerator17 (v N Y Z : K) : rawNumerator17 v N Y Z = numerator16 v N Y Z*quotient17 v N Y Z := by
  unfold rawNumerator17 numerator16 quotient17
  ring
#print axioms cancelNumerator17

theorem cancelDenominator17 (v N Y Z : K) : rawDenominator17 v N Y Z = denominator16 v N Y Z*quotient17 v N Y Z := by
  unfold rawDenominator17 denominator16 quotient17
  ring
#print axioms cancelDenominator17

theorem factor17 (v N Y Z : K) : rawDenominator17 v N Y Z = (((-1 : K)*(atom5 v N Y Z)^1)*((atom6 v N Y Z)^1*((atom7 v N Y Z)^2*(atom9 v N Y Z)^1))) := by
  unfold rawDenominator17 atom5 atom6 atom7 atom9
  ring
#print axioms factor17

theorem cancelNumerator18 (v N Y Z : K) : rawNumerator18 v N Y Z = numerator17 v N Y Z*quotient18 v N Y Z := by
  unfold rawNumerator18 numerator17 quotient18
  ring
#print axioms cancelNumerator18

theorem cancelDenominator18 (v N Y Z : K) : rawDenominator18 v N Y Z = denominator17 v N Y Z*quotient18 v N Y Z := by
  unfold rawDenominator18 denominator17 quotient18
  ring
#print axioms cancelDenominator18

theorem factor18 (v N Y Z : K) : rawDenominator18 v N Y Z = (((atom5 v N Y Z)^1*(atom6 v N Y Z)^1)*((atom7 v N Y Z)^2*(atom9 v N Y Z)^1)) := by
  unfold rawDenominator18 atom5 atom6 atom7 atom9
  ring
#print axioms factor18

theorem cancelNumerator19 (v N Y Z : K) : rawNumerator19 v N Y Z = numerator18 v N Y Z*quotient19 v N Y Z := by
  unfold rawNumerator19 numerator18 quotient19
  ring
#print axioms cancelNumerator19

theorem cancelDenominator19 (v N Y Z : K) : rawDenominator19 v N Y Z = denominator18 v N Y Z*quotient19 v N Y Z := by
  unfold rawDenominator19 denominator18 quotient19
  ring
#print axioms cancelDenominator19

theorem factor19 (v N Y Z : K) : rawDenominator19 v N Y Z = (((-1 : K)*(atom5 v N Y Z)^1)*((atom6 v N Y Z)^1*((atom7 v N Y Z)^2*(atom9 v N Y Z)^1))) := by
  unfold rawDenominator19 atom5 atom6 atom7 atom9
  ring
#print axioms factor19

theorem cancelNumerator20 (v N Y Z : K) : rawNumerator20 v N Y Z = numerator19 v N Y Z*quotient20 v N Y Z := by
  unfold rawNumerator20 numerator19 quotient20
  ring
#print axioms cancelNumerator20

theorem cancelDenominator20 (v N Y Z : K) : rawDenominator20 v N Y Z = denominator19 v N Y Z*quotient20 v N Y Z := by
  unfold rawDenominator20 denominator19 quotient20
  ring
#print axioms cancelDenominator20

theorem factor20 (v N Y Z : K) : rawDenominator20 v N Y Z = (((atom0 v N Y Z)^1*((atom1 v N Y Z)^2*(atom2 v N Y Z)^1))*(((atom4 v N Y Z)^2*(atom7 v N Y Z)^1)*((atom8 v N Y Z)^1*(atom9 v N Y Z)^1))) := by
  unfold rawDenominator20 atom0 atom1 atom2 atom4 atom7 atom8 atom9
  ring
#print axioms factor20

theorem cancelNumerator21 (v N Y Z : K) : rawNumerator21 v N Y Z = numerator20 v N Y Z*quotient21 v N Y Z := by
  unfold rawNumerator21 numerator20 quotient21
  ring
#print axioms cancelNumerator21

theorem cancelDenominator21 (v N Y Z : K) : rawDenominator21 v N Y Z = denominator20 v N Y Z*quotient21 v N Y Z := by
  unfold rawDenominator21 denominator20 quotient21
  ring
#print axioms cancelDenominator21

theorem factor21 (v N Y Z : K) : rawDenominator21 v N Y Z = ((((atom0 v N Y Z)^1*(atom1 v N Y Z)^2)*((atom2 v N Y Z)^1*(atom4 v N Y Z)^2))*(((atom5 v N Y Z)^1*(atom6 v N Y Z)^1)*((atom7 v N Y Z)^2*((atom8 v N Y Z)^1*(atom9 v N Y Z)^1)))) := by
  unfold rawDenominator21 atom0 atom1 atom2 atom4 atom5 atom6 atom7 atom8 atom9
  ring
#print axioms factor21

theorem cancelNumerator22 (v N Y Z : K) : rawNumerator22 v N Y Z = numerator11 v N Y Z*quotient22 v N Y Z := by
  unfold rawNumerator22 numerator11 quotient22
  ring
#print axioms cancelNumerator22

theorem cancelDenominator22 (v N Y Z : K) : rawDenominator22 v N Y Z = denominator11 v N Y Z*quotient22 v N Y Z := by
  unfold rawDenominator22 denominator11 quotient22
  ring
#print axioms cancelDenominator22

theorem factor22 (v N Y Z : K) : rawDenominator22 v N Y Z = (((atom0 v N Y Z)^1*(atom3 v N Y Z)^1)*((atom4 v N Y Z)^2*((atom7 v N Y Z)^2*(atom9 v N Y Z)^1))) := by
  unfold rawDenominator22 atom0 atom3 atom4 atom7 atom9
  ring
#print axioms factor22

theorem cancelNumerator23 (v N Y Z : K) : rawNumerator23 v N Y Z = numerator12 v N Y Z*quotient23 v N Y Z := by
  unfold rawNumerator23 numerator12 quotient23
  ring
#print axioms cancelNumerator23

theorem cancelDenominator23 (v N Y Z : K) : rawDenominator23 v N Y Z = denominator12 v N Y Z*quotient23 v N Y Z := by
  unfold rawDenominator23 denominator12 quotient23
  ring
#print axioms cancelDenominator23

theorem factor23 (v N Y Z : K) : rawDenominator23 v N Y Z = ((((atom0 v N Y Z)^2*(atom1 v N Y Z)^2)*((atom2 v N Y Z)^1*(atom3 v N Y Z)^1))*(((atom4 v N Y Z)^2*(atom5 v N Y Z)^1)*((atom6 v N Y Z)^1*((atom7 v N Y Z)^2*(atom9 v N Y Z)^1)))) := by
  unfold rawDenominator23 atom0 atom1 atom2 atom3 atom4 atom5 atom6 atom7 atom9
  ring
#print axioms factor23

theorem cancelNumerator24 (v N Y Z : K) : rawNumerator24 v N Y Z = numerator13 v N Y Z*quotient24 v N Y Z := by
  unfold rawNumerator24 numerator13 quotient24
  ring
#print axioms cancelNumerator24

theorem cancelDenominator24 (v N Y Z : K) : rawDenominator24 v N Y Z = denominator13 v N Y Z*quotient24 v N Y Z := by
  unfold rawDenominator24 denominator13 quotient24
  ring
#print axioms cancelDenominator24

theorem factor24 (v N Y Z : K) : rawDenominator24 v N Y Z = (((atom0 v N Y Z)^2*((atom1 v N Y Z)^2*(atom2 v N Y Z)^1))*((atom4 v N Y Z)^2*((atom7 v N Y Z)^2*(atom9 v N Y Z)^1))) := by
  unfold rawDenominator24 atom0 atom1 atom2 atom4 atom7 atom9
  ring
#print axioms factor24
end JonesRec.Holonomic.PhysicalSecondSelectedM811.Polynomial
