import JonesRec.Recon.SparseBivariateCircuit

/-! Actual scalar-target leaf 2, retained as signed sparse coefficient lists.
Portable input SHA256: bde0f94a4b231bea89b5faa9a9cde8efce4f6a390504257a8f24d6ff5b5242e1
Original square variables: W=v^2,H=N^2; stride 1548, base 2^166.
These are polynomial bindings, not a Jones annihilation assertion. -/
namespace JonesRec.Ore.Check.Ann.A811TargetLeaves.L2
open JonesRec.Recon.SparseHornerPolynomial
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000000

def row0chunk0 : List (ℕ × ℤ) := [(373,(-1))]
def row0 : List (ℕ × ℤ) := row0chunk0
def row1chunk0 : List (ℕ × ℤ) := [(371,(1)),(370,(1)),(369,(1)),(368,(1)),(367,(1)),(366,(1)),(365,(1)),(364,(1)),(363,(1)),(362,(1)),(361,(1)),(360,(1)),(359,(1))]
def row1 : List (ℕ × ℤ) := row1chunk0
def row2chunk0 : List (ℕ × ℤ) := [(368,(-1)),(367,(-1)),(366,(-2)),(365,(-2)),(364,(-3)),(363,(-3)),(362,(-4)),(361,(-4)),(360,(-5)),(359,(-5)),(358,(-6)),(357,(-6)),(356,(-6)),(355,(-5)),(354,(-5)),(353,(-4)),(352,(-4)),(351,(-3)),(350,(-3)),(349,(-2)),(348,(-2)),(347,(-1)),(346,(-1))]
def row2 : List (ℕ × ℤ) := row2chunk0
def row3chunk0 : List (ℕ × ℤ) := [(364,(1)),(363,(1)),(362,(2)),(361,(3)),(360,(4)),(359,(5)),(358,(7)),(357,(8)),(356,(10)),(355,(12)),(354,(14)),(353,(15)),(352,(17)),(351,(17)),(350,(18)),(349,(18)),(348,(18)),(347,(17)),(346,(17)),(345,(15)),(344,(14)),(343,(12)),(342,(10)),(341,(8)),(340,(7)),(339,(5)),(338,(4)),(337,(3)),(336,(2)),(335,(1)),(334,(1))]
def row3 : List (ℕ × ℤ) := row3chunk0
def row4chunk0 : List (ℕ × ℤ) := [(359,(-1)),(358,(-1)),(357,(-2)),(356,(-3)),(355,(-5)),(354,(-6)),(353,(-9)),(352,(-11)),(351,(-15)),(350,(-18)),(349,(-22)),(348,(-25)),(347,(-30)),(346,(-32)),(345,(-36)),(344,(-38)),(343,(-41)),(342,(-41)),(341,(-43)),(340,(-41)),(339,(-41)),(338,(-38)),(337,(-36)),(336,(-32)),(335,(-30)),(334,(-25)),(333,(-22)),(332,(-18)),(331,(-15)),(330,(-11)),(329,(-9)),(328,(-6))]
def row4chunk1 : List (ℕ × ℤ) := [(327,(-5)),(326,(-3)),(325,(-2)),(324,(-1)),(323,(-1))]
def row4 : List (ℕ × ℤ) := (row4chunk0 ++ row4chunk1)
def row5chunk0 : List (ℕ × ℤ) := [(353,(1)),(352,(1)),(351,(2)),(350,(3)),(349,(5)),(348,(7)),(347,(10)),(346,(13)),(345,(18)),(344,(22)),(343,(28)),(342,(33)),(341,(40)),(340,(45)),(339,(52)),(338,(57)),(337,(63)),(336,(66)),(335,(70)),(334,(71)),(333,(73)),(332,(71)),(331,(70)),(330,(66)),(329,(63)),(328,(57)),(327,(52)),(326,(45)),(325,(40)),(324,(33)),(323,(28)),(322,(22))]
def row5chunk1 : List (ℕ × ℤ) := [(321,(18)),(320,(13)),(319,(10)),(318,(7)),(317,(5)),(316,(3)),(315,(2)),(314,(1)),(313,(1))]
def row5 : List (ℕ × ℤ) := (row5chunk0 ++ row5chunk1)
def row6chunk0 : List (ℕ × ℤ) := [(346,(-1)),(345,(-1)),(344,(-2)),(343,(-3)),(342,(-5)),(341,(-7)),(340,(-11)),(339,(-14)),(338,(-19)),(337,(-24)),(336,(-31)),(335,(-37)),(334,(-46)),(333,(-52)),(332,(-61)),(331,(-68)),(330,(-76)),(329,(-81)),(328,(-88)),(327,(-90)),(326,(-94)),(325,(-94)),(324,(-94)),(323,(-90)),(322,(-88)),(321,(-81)),(320,(-76)),(319,(-68)),(318,(-61)),(317,(-52)),(316,(-46)),(315,(-37))]
def row6chunk1 : List (ℕ × ℤ) := [(314,(-31)),(313,(-24)),(312,(-19)),(311,(-14)),(310,(-11)),(309,(-7)),(308,(-5)),(307,(-3)),(306,(-2)),(305,(-1)),(304,(-1))]
def row6 : List (ℕ × ℤ) := (row6chunk0 ++ row6chunk1)
def row7chunk0 : List (ℕ × ℤ) := [(338,(1)),(337,(1)),(336,(2)),(335,(3)),(334,(5)),(333,(7)),(332,(11)),(331,(14)),(330,(19)),(329,(24)),(328,(31)),(327,(37)),(326,(46)),(325,(52)),(324,(61)),(323,(68)),(322,(76)),(321,(81)),(320,(88)),(319,(90)),(318,(94)),(317,(94)),(316,(94)),(315,(90)),(314,(88)),(313,(81)),(312,(76)),(311,(68)),(310,(61)),(309,(52)),(308,(46)),(307,(37))]
def row7chunk1 : List (ℕ × ℤ) := [(306,(31)),(305,(24)),(304,(19)),(303,(14)),(302,(11)),(301,(7)),(300,(5)),(299,(3)),(298,(2)),(297,(1)),(296,(1))]
def row7 : List (ℕ × ℤ) := (row7chunk0 ++ row7chunk1)
def row8chunk0 : List (ℕ × ℤ) := [(329,(-1)),(328,(-1)),(327,(-2)),(326,(-3)),(325,(-5)),(324,(-7)),(323,(-10)),(322,(-13)),(321,(-18)),(320,(-22)),(319,(-28)),(318,(-33)),(317,(-40)),(316,(-45)),(315,(-52)),(314,(-57)),(313,(-63)),(312,(-66)),(311,(-70)),(310,(-71)),(309,(-73)),(308,(-71)),(307,(-70)),(306,(-66)),(305,(-63)),(304,(-57)),(303,(-52)),(302,(-45)),(301,(-40)),(300,(-33)),(299,(-28)),(298,(-22))]
def row8chunk1 : List (ℕ × ℤ) := [(297,(-18)),(296,(-13)),(295,(-10)),(294,(-7)),(293,(-5)),(292,(-3)),(291,(-2)),(290,(-1)),(289,(-1))]
def row8 : List (ℕ × ℤ) := (row8chunk0 ++ row8chunk1)
def row9chunk0 : List (ℕ × ℤ) := [(319,(1)),(318,(1)),(317,(2)),(316,(3)),(315,(5)),(314,(6)),(313,(9)),(312,(11)),(311,(15)),(310,(18)),(309,(22)),(308,(25)),(307,(30)),(306,(32)),(305,(36)),(304,(38)),(303,(41)),(302,(41)),(301,(43)),(300,(41)),(299,(41)),(298,(38)),(297,(36)),(296,(32)),(295,(30)),(294,(25)),(293,(22)),(292,(18)),(291,(15)),(290,(11)),(289,(9)),(288,(6))]
def row9chunk1 : List (ℕ × ℤ) := [(287,(5)),(286,(3)),(285,(2)),(284,(1)),(283,(1))]
def row9 : List (ℕ × ℤ) := (row9chunk0 ++ row9chunk1)
def row10chunk0 : List (ℕ × ℤ) := [(308,(-1)),(307,(-1)),(306,(-2)),(305,(-3)),(304,(-4)),(303,(-5)),(302,(-7)),(301,(-8)),(300,(-10)),(299,(-12)),(298,(-14)),(297,(-15)),(296,(-17)),(295,(-17)),(294,(-18)),(293,(-18)),(292,(-18)),(291,(-17)),(290,(-17)),(289,(-15)),(288,(-14)),(287,(-12)),(286,(-10)),(285,(-8)),(284,(-7)),(283,(-5)),(282,(-4)),(281,(-3)),(280,(-2)),(279,(-1)),(278,(-1))]
def row10 : List (ℕ × ℤ) := row10chunk0
def row11chunk0 : List (ℕ × ℤ) := [(296,(1)),(295,(1)),(294,(2)),(293,(2)),(292,(3)),(291,(3)),(290,(4)),(289,(4)),(288,(5)),(287,(5)),(286,(6)),(285,(6)),(284,(6)),(283,(5)),(282,(5)),(281,(4)),(280,(4)),(279,(3)),(278,(3)),(277,(2)),(276,(2)),(275,(1)),(274,(1))]
def row11 : List (ℕ × ℤ) := row11chunk0
def row12chunk0 : List (ℕ × ℤ) := [(283,(-1)),(282,(-1)),(281,(-1)),(280,(-1)),(279,(-1)),(278,(-1)),(277,(-1)),(276,(-1)),(275,(-1)),(274,(-1)),(273,(-1)),(272,(-1)),(271,(-1))]
def row12 : List (ℕ × ℤ) := row12chunk0
def row13chunk0 : List (ℕ × ℤ) := [(269,(1))]
def row13 : List (ℕ × ℤ) := row13chunk0
def groupChunk0 : List (ℕ × List (ℕ × ℤ)) := [(66,row0),(65,row1),(64,row2),(63,row3),(62,row4),(61,row5),(60,row6),(59,row7),(58,row8),(57,row9),(56,row10),(55,row11),(54,row12),(53,row13)]
def groups : List (ℕ × List (ℕ × ℤ)) := groupChunk0
#check groups
def positive : List (ℕ × List (ℕ × ℕ)) := positiveGroups groups
def negative : List (ℕ × List (ℕ × ℕ)) := negativeGroups groups
noncomputable def symbolicPolynomial : MvPolynomial (Fin 2) ℤ :=
  Recon.SparseBivariateCircuit.denote groups
noncomputable def polynomialPositive : Polynomial ℕ := nestedDenote 1548 positive
noncomputable def polynomialNegative : Polynomial ℕ := nestedDenote 1548 negative
def packedPositive : ℕ := nestedPowerEval 166 1548 positive
def packedNegative : ℕ := nestedPowerEval 166 1548 negative

theorem checkedBox : Recon.SparseBivariateCircuit.boxCheck 373 66 groups = true := by decide
theorem degreeW : symbolicPolynomial.degreeOf 0 ≤ 373 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 373 66 groups checkedBox).1
theorem degreeH : symbolicPolynomial.degreeOf 1 ≤ 66 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 373 66 groups checkedBox).2
theorem symbolicPacked : Recon.PolynomialCircuit.pack 2 1547 symbolicPolynomial = nestedDenote 1548 groups :=
  Recon.SparseBivariateCircuit.pack_denote 1547 groups

theorem signed_binding : nestedDenote 1548 groups =
    polynomialPositive.map (Nat.castRingHom ℤ) - polynomialNegative.map (Nat.castRingHom ℤ) :=
  nestedDenote_signed_split 1548 groups
#print axioms signed_binding

theorem packedPositive_binding : packedPositive = polynomialPositive.eval (2^166) :=
  nestedPowerEval_correct_of_check 166 1548 positive (by decide)
#print axioms packedPositive_binding
theorem packedNegative_binding : packedNegative = polynomialNegative.eval (2^166) :=
  nestedPowerEval_correct_of_check 166 1548 negative (by decide)
#print axioms packedNegative_binding
theorem massPositive : polynomialPositive.eval 1 = 4096 := by
  rw [polynomialPositive,nestedDenote_eval_one]
  decide
#print axioms massPositive
theorem massNegative : polynomialNegative.eval 1 = 4096 := by
  rw [polynomialNegative,nestedDenote_eval_one]
  decide
#print axioms massNegative

end JonesRec.Ore.Check.Ann.A811TargetLeaves.L2
