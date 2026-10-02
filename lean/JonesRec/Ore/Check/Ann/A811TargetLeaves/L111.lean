import JonesRec.Recon.SparseBivariateCircuit

/-! Actual scalar-target leaf 111, retained as signed sparse coefficient lists.
Portable input SHA256: bde0f94a4b231bea89b5faa9a9cde8efce4f6a390504257a8f24d6ff5b5242e1
Original square variables: W=v^2,H=N^2; stride 1548, base 2^166.
These are polynomial bindings, not a Jones annihilation assertion. -/
namespace JonesRec.Ore.Check.Ann.A811TargetLeaves.L111
open JonesRec.Recon.SparseHornerPolynomial
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000000

def row0chunk0 : List (ℕ × ℤ) := [(339,(-1))]
def row0 : List (ℕ × ℤ) := row0chunk0
def row1chunk0 : List (ℕ × ℤ) := [(337,(1)),(335,(1)),(334,(1)),(333,(1)),(332,(1)),(331,(1)),(330,(1)),(329,(1)),(328,(1)),(327,(1)),(326,(1)),(325,(1))]
def row1 : List (ℕ × ℤ) := row1chunk0
def row2chunk0 : List (ℕ × ℤ) := [(333,(-1)),(332,(-1)),(331,(-1)),(330,(-2)),(329,(-2)),(328,(-3)),(327,(-3)),(326,(-4)),(325,(-4)),(324,(-5)),(323,(-5)),(322,(-5)),(321,(-5)),(320,(-5)),(319,(-4)),(318,(-4)),(317,(-3)),(316,(-3)),(315,(-2)),(314,(-2)),(313,(-1)),(312,(-1))]
def row2 : List (ℕ × ℤ) := row2chunk0
def row3chunk0 : List (ℕ × ℤ) := [(328,(1)),(327,(1)),(326,(2)),(325,(2)),(324,(4)),(323,(4)),(322,(6)),(321,(7)),(320,(9)),(319,(10)),(318,(12)),(317,(12)),(316,(14)),(315,(14)),(314,(15)),(313,(14)),(312,(15)),(311,(13)),(310,(13)),(309,(11)),(308,(10)),(307,(8)),(306,(7)),(305,(5)),(304,(4)),(303,(3)),(302,(2)),(301,(1)),(300,(1))]
def row3 : List (ℕ × ℤ) := row3chunk0
def row4chunk0 : List (ℕ × ℤ) := [(322,(-1)),(321,(-1)),(320,(-2)),(319,(-3)),(318,(-4)),(317,(-6)),(316,(-8)),(315,(-10)),(314,(-13)),(313,(-16)),(312,(-18)),(311,(-21)),(310,(-24)),(309,(-26)),(308,(-28)),(307,(-30)),(306,(-30)),(305,(-31)),(304,(-30)),(303,(-29)),(302,(-27)),(301,(-26)),(300,(-22)),(299,(-20)),(298,(-17)),(297,(-14)),(296,(-11)),(295,(-9)),(294,(-6)),(293,(-5)),(292,(-3)),(291,(-2))]
def row4chunk1 : List (ℕ × ℤ) := [(290,(-1)),(289,(-1))]
def row4 : List (ℕ × ℤ) := (row4chunk0 ++ row4chunk1)
def row5chunk0 : List (ℕ × ℤ) := [(315,(1)),(314,(1)),(313,(2)),(312,(3)),(311,(5)),(310,(6)),(309,(10)),(308,(12)),(307,(16)),(306,(19)),(305,(24)),(304,(27)),(303,(33)),(302,(35)),(301,(40)),(300,(42)),(299,(46)),(298,(45)),(297,(48)),(296,(46)),(295,(46)),(294,(43)),(293,(41)),(292,(36)),(291,(34)),(290,(28)),(289,(25)),(288,(20)),(287,(17)),(286,(12)),(285,(10)),(284,(7))]
def row5chunk1 : List (ℕ × ℤ) := [(283,(5)),(282,(3)),(281,(2)),(280,(1)),(279,(1))]
def row5 : List (ℕ × ℤ) := (row5chunk0 ++ row5chunk1)
def row6chunk0 : List (ℕ × ℤ) := [(307,(-1)),(306,(-1)),(305,(-2)),(304,(-3)),(303,(-5)),(302,(-7)),(301,(-10)),(300,(-13)),(299,(-17)),(298,(-21)),(297,(-26)),(296,(-30)),(295,(-36)),(294,(-40)),(293,(-44)),(292,(-48)),(291,(-51)),(290,(-53)),(289,(-54)),(288,(-54)),(287,(-53)),(286,(-51)),(285,(-48)),(284,(-44)),(283,(-40)),(282,(-36)),(281,(-30)),(280,(-26)),(279,(-21)),(278,(-17)),(277,(-13)),(276,(-10))]
def row6chunk1 : List (ℕ × ℤ) := [(275,(-7)),(274,(-5)),(273,(-3)),(272,(-2)),(271,(-1)),(270,(-1))]
def row6 : List (ℕ × ℤ) := (row6chunk0 ++ row6chunk1)
def row7chunk0 : List (ℕ × ℤ) := [(298,(1)),(297,(1)),(296,(2)),(295,(3)),(294,(5)),(293,(7)),(292,(10)),(291,(12)),(290,(17)),(289,(20)),(288,(25)),(287,(28)),(286,(34)),(285,(36)),(284,(41)),(283,(43)),(282,(46)),(281,(46)),(280,(48)),(279,(45)),(278,(46)),(277,(42)),(276,(40)),(275,(35)),(274,(33)),(273,(27)),(272,(24)),(271,(19)),(270,(16)),(269,(12)),(268,(10)),(267,(6))]
def row7chunk1 : List (ℕ × ℤ) := [(266,(5)),(265,(3)),(264,(2)),(263,(1)),(262,(1))]
def row7 : List (ℕ × ℤ) := (row7chunk0 ++ row7chunk1)
def row8chunk0 : List (ℕ × ℤ) := [(288,(-1)),(287,(-1)),(286,(-2)),(285,(-3)),(284,(-5)),(283,(-6)),(282,(-9)),(281,(-11)),(280,(-14)),(279,(-17)),(278,(-20)),(277,(-22)),(276,(-26)),(275,(-27)),(274,(-29)),(273,(-30)),(272,(-31)),(271,(-30)),(270,(-30)),(269,(-28)),(268,(-26)),(267,(-24)),(266,(-21)),(265,(-18)),(264,(-16)),(263,(-13)),(262,(-10)),(261,(-8)),(260,(-6)),(259,(-4)),(258,(-3)),(257,(-2))]
def row8chunk1 : List (ℕ × ℤ) := [(256,(-1)),(255,(-1))]
def row8 : List (ℕ × ℤ) := (row8chunk0 ++ row8chunk1)
def row9chunk0 : List (ℕ × ℤ) := [(277,(1)),(276,(1)),(275,(2)),(274,(3)),(273,(4)),(272,(5)),(271,(7)),(270,(8)),(269,(10)),(268,(11)),(267,(13)),(266,(13)),(265,(15)),(264,(14)),(263,(15)),(262,(14)),(261,(14)),(260,(12)),(259,(12)),(258,(10)),(257,(9)),(256,(7)),(255,(6)),(254,(4)),(253,(4)),(252,(2)),(251,(2)),(250,(1)),(249,(1))]
def row9 : List (ℕ × ℤ) := row9chunk0
def row10chunk0 : List (ℕ × ℤ) := [(265,(-1)),(264,(-1)),(263,(-2)),(262,(-2)),(261,(-3)),(260,(-3)),(259,(-4)),(258,(-4)),(257,(-5)),(256,(-5)),(255,(-5)),(254,(-5)),(253,(-5)),(252,(-4)),(251,(-4)),(250,(-3)),(249,(-3)),(248,(-2)),(247,(-2)),(246,(-1)),(245,(-1)),(244,(-1))]
def row10 : List (ℕ × ℤ) := row10chunk0
def row11chunk0 : List (ℕ × ℤ) := [(252,(1)),(251,(1)),(250,(1)),(249,(1)),(248,(1)),(247,(1)),(246,(1)),(245,(1)),(244,(1)),(243,(1)),(242,(1)),(240,(1))]
def row11 : List (ℕ × ℤ) := row11chunk0
def row12chunk0 : List (ℕ × ℤ) := [(238,(-1))]
def row12 : List (ℕ × ℤ) := row12chunk0
def groupChunk0 : List (ℕ × List (ℕ × ℤ)) := [(50,row0),(49,row1),(48,row2),(47,row3),(46,row4),(45,row5),(44,row6),(43,row7),(42,row8),(41,row9),(40,row10),(39,row11),(38,row12)]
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

theorem checkedBox : Recon.SparseBivariateCircuit.boxCheck 339 50 groups = true := by decide
theorem degreeW : symbolicPolynomial.degreeOf 0 ≤ 339 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 339 50 groups checkedBox).1
theorem degreeH : symbolicPolynomial.degreeOf 1 ≤ 50 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 339 50 groups checkedBox).2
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
theorem massPositive : polynomialPositive.eval 1 = 2048 := by
  rw [polynomialPositive,nestedDenote_eval_one]
  decide
#print axioms massPositive
theorem massNegative : polynomialNegative.eval 1 = 2048 := by
  rw [polynomialNegative,nestedDenote_eval_one]
  decide
#print axioms massNegative

end JonesRec.Ore.Check.Ann.A811TargetLeaves.L111
