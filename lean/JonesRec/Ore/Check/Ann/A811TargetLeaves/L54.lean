import JonesRec.Recon.SparseBivariateCircuit

/-! Actual scalar-target leaf 54, retained as signed sparse coefficient lists.
Portable input SHA256: bde0f94a4b231bea89b5faa9a9cde8efce4f6a390504257a8f24d6ff5b5242e1
Original square variables: W=v^2,H=N^2; stride 1548, base 2^166.
These are polynomial bindings, not a Jones annihilation assertion. -/
namespace JonesRec.Ore.Check.Ann.A811TargetLeaves.L54
open JonesRec.Recon.SparseHornerPolynomial
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000000

def row0chunk0 : List (ℕ × ℤ) := [(360,(-1))]
def row0 : List (ℕ × ℤ) := row0chunk0
def row1chunk0 : List (ℕ × ℤ) := [(357,(1)),(356,(1)),(355,(1)),(354,(1)),(353,(1)),(352,(1)),(351,(1)),(350,(1)),(349,(1)),(348,(1)),(347,(1)),(346,(1))]
def row1 : List (ℕ × ℤ) := row1chunk0
def row2chunk0 : List (ℕ × ℤ) := [(353,(-1)),(352,(-1)),(351,(-2)),(350,(-2)),(349,(-3)),(348,(-3)),(347,(-4)),(346,(-4)),(345,(-5)),(344,(-5)),(343,(-6)),(342,(-5)),(341,(-5)),(340,(-4)),(339,(-4)),(338,(-3)),(337,(-3)),(336,(-2)),(335,(-2)),(334,(-1)),(333,(-1))]
def row2 : List (ℕ × ℤ) := row2chunk0
def row3chunk0 : List (ℕ × ℤ) := [(348,(1)),(347,(1)),(346,(2)),(345,(3)),(344,(4)),(343,(5)),(342,(7)),(341,(8)),(340,(10)),(339,(12)),(338,(13)),(337,(14)),(336,(15)),(335,(15)),(334,(15)),(333,(15)),(332,(14)),(331,(13)),(330,(12)),(329,(10)),(328,(8)),(327,(7)),(326,(5)),(325,(4)),(324,(3)),(323,(2)),(322,(1)),(321,(1))]
def row3 : List (ℕ × ℤ) := row3chunk0
def row4chunk0 : List (ℕ × ℤ) := [(342,(-1)),(341,(-1)),(340,(-2)),(339,(-3)),(338,(-5)),(337,(-6)),(336,(-9)),(335,(-11)),(334,(-15)),(333,(-17)),(332,(-21)),(331,(-23)),(330,(-27)),(329,(-28)),(328,(-31)),(327,(-31)),(326,(-33)),(325,(-31)),(324,(-31)),(323,(-28)),(322,(-27)),(321,(-23)),(320,(-21)),(319,(-17)),(318,(-15)),(317,(-11)),(316,(-9)),(315,(-6)),(314,(-5)),(313,(-3)),(312,(-2)),(311,(-1))]
def row4chunk1 : List (ℕ × ℤ) := [(310,(-1))]
def row4 : List (ℕ × ℤ) := (row4chunk0 ++ row4chunk1)
def row5chunk0 : List (ℕ × ℤ) := [(335,(1)),(334,(1)),(333,(2)),(332,(3)),(331,(5)),(330,(7)),(329,(10)),(328,(13)),(327,(17)),(326,(21)),(325,(26)),(324,(30)),(323,(35)),(322,(39)),(321,(43)),(320,(46)),(319,(48)),(318,(49)),(317,(49)),(316,(48)),(315,(46)),(314,(43)),(313,(39)),(312,(35)),(311,(30)),(310,(26)),(309,(21)),(308,(17)),(307,(13)),(306,(10)),(305,(7)),(304,(5))]
def row5chunk1 : List (ℕ × ℤ) := [(303,(3)),(302,(2)),(301,(1)),(300,(1))]
def row5 : List (ℕ × ℤ) := (row5chunk0 ++ row5chunk1)
def row6chunk0 : List (ℕ × ℤ) := [(327,(-1)),(326,(-1)),(325,(-2)),(324,(-3)),(323,(-5)),(322,(-7)),(321,(-11)),(320,(-13)),(319,(-18)),(318,(-22)),(317,(-28)),(316,(-32)),(315,(-39)),(314,(-42)),(313,(-48)),(312,(-51)),(311,(-55)),(310,(-55)),(309,(-58)),(308,(-55)),(307,(-55)),(306,(-51)),(305,(-48)),(304,(-42)),(303,(-39)),(302,(-32)),(301,(-28)),(300,(-22)),(299,(-18)),(298,(-13)),(297,(-11)),(296,(-7))]
def row6chunk1 : List (ℕ × ℤ) := [(295,(-5)),(294,(-3)),(293,(-2)),(292,(-1)),(291,(-1))]
def row6 : List (ℕ × ℤ) := (row6chunk0 ++ row6chunk1)
def row7chunk0 : List (ℕ × ℤ) := [(318,(1)),(317,(1)),(316,(2)),(315,(3)),(314,(5)),(313,(7)),(312,(10)),(311,(13)),(310,(17)),(309,(21)),(308,(26)),(307,(30)),(306,(35)),(305,(39)),(304,(43)),(303,(46)),(302,(48)),(301,(49)),(300,(49)),(299,(48)),(298,(46)),(297,(43)),(296,(39)),(295,(35)),(294,(30)),(293,(26)),(292,(21)),(291,(17)),(290,(13)),(289,(10)),(288,(7)),(287,(5))]
def row7chunk1 : List (ℕ × ℤ) := [(286,(3)),(285,(2)),(284,(1)),(283,(1))]
def row7 : List (ℕ × ℤ) := (row7chunk0 ++ row7chunk1)
def row8chunk0 : List (ℕ × ℤ) := [(308,(-1)),(307,(-1)),(306,(-2)),(305,(-3)),(304,(-5)),(303,(-6)),(302,(-9)),(301,(-11)),(300,(-15)),(299,(-17)),(298,(-21)),(297,(-23)),(296,(-27)),(295,(-28)),(294,(-31)),(293,(-31)),(292,(-33)),(291,(-31)),(290,(-31)),(289,(-28)),(288,(-27)),(287,(-23)),(286,(-21)),(285,(-17)),(284,(-15)),(283,(-11)),(282,(-9)),(281,(-6)),(280,(-5)),(279,(-3)),(278,(-2)),(277,(-1))]
def row8chunk1 : List (ℕ × ℤ) := [(276,(-1))]
def row8 : List (ℕ × ℤ) := (row8chunk0 ++ row8chunk1)
def row9chunk0 : List (ℕ × ℤ) := [(297,(1)),(296,(1)),(295,(2)),(294,(3)),(293,(4)),(292,(5)),(291,(7)),(290,(8)),(289,(10)),(288,(12)),(287,(13)),(286,(14)),(285,(15)),(284,(15)),(283,(15)),(282,(15)),(281,(14)),(280,(13)),(279,(12)),(278,(10)),(277,(8)),(276,(7)),(275,(5)),(274,(4)),(273,(3)),(272,(2)),(271,(1)),(270,(1))]
def row9 : List (ℕ × ℤ) := row9chunk0
def row10chunk0 : List (ℕ × ℤ) := [(285,(-1)),(284,(-1)),(283,(-2)),(282,(-2)),(281,(-3)),(280,(-3)),(279,(-4)),(278,(-4)),(277,(-5)),(276,(-5)),(275,(-6)),(274,(-5)),(273,(-5)),(272,(-4)),(271,(-4)),(270,(-3)),(269,(-3)),(268,(-2)),(267,(-2)),(266,(-1)),(265,(-1))]
def row10 : List (ℕ × ℤ) := row10chunk0
def row11chunk0 : List (ℕ × ℤ) := [(272,(1)),(271,(1)),(270,(1)),(269,(1)),(268,(1)),(267,(1)),(266,(1)),(265,(1)),(264,(1)),(263,(1)),(262,(1)),(261,(1))]
def row11 : List (ℕ × ℤ) := row11chunk0
def row12chunk0 : List (ℕ × ℤ) := [(258,(-1))]
def row12 : List (ℕ × ℤ) := row12chunk0
def groupChunk0 : List (ℕ × List (ℕ × ℤ)) := [(58,row0),(57,row1),(56,row2),(55,row3),(54,row4),(53,row5),(52,row6),(51,row7),(50,row8),(49,row9),(48,row10),(47,row11),(46,row12)]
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

theorem checkedBox : Recon.SparseBivariateCircuit.boxCheck 360 58 groups = true := by decide
theorem degreeW : symbolicPolynomial.degreeOf 0 ≤ 360 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 360 58 groups checkedBox).1
theorem degreeH : symbolicPolynomial.degreeOf 1 ≤ 58 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 360 58 groups checkedBox).2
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

end JonesRec.Ore.Check.Ann.A811TargetLeaves.L54
