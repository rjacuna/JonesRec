import JonesRec.Recon.SparseBivariateCircuit

/-! Actual scalar-target leaf 160, retained as signed sparse coefficient lists.
Portable input SHA256: bde0f94a4b231bea89b5faa9a9cde8efce4f6a390504257a8f24d6ff5b5242e1
Original square variables: W=v^2,H=N^2; stride 1548, base 2^166.
These are polynomial bindings, not a Jones annihilation assertion. -/
namespace JonesRec.Ore.Check.Ann.A811TargetLeaves.L160
open JonesRec.Recon.SparseHornerPolynomial
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000000

def row0chunk0 : List (ℕ × ℤ) := [(310,(-1))]
def row0 : List (ℕ × ℤ) := row0chunk0
def row1chunk0 : List (ℕ × ℤ) := [(308,(1)),(307,(1)),(305,(1)),(304,(1)),(303,(1)),(302,(1)),(301,(1)),(300,(1)),(299,(1)),(298,(1)),(297,(1)),(296,(1))]
def row1 : List (ℕ × ℤ) := row1chunk0
def row2chunk0 : List (ℕ × ℤ) := [(305,(-1)),(303,(-1)),(302,(-2)),(301,(-2)),(300,(-2)),(299,(-3)),(298,(-3)),(297,(-4)),(296,(-4)),(295,(-5)),(294,(-5)),(293,(-5)),(292,(-4)),(291,(-5)),(290,(-4)),(289,(-4)),(288,(-3)),(287,(-3)),(286,(-2)),(285,(-2)),(284,(-1)),(283,(-1))]
def row2 : List (ℕ × ℤ) := row2chunk0
def row3chunk0 : List (ℕ × ℤ) := [(300,(1)),(299,(1)),(298,(1)),(297,(2)),(296,(3)),(295,(4)),(294,(5)),(293,(6)),(292,(8)),(291,(9)),(290,(10)),(289,(12)),(288,(13)),(287,(13)),(286,(14)),(285,(14)),(284,(14)),(283,(14)),(282,(13)),(281,(12)),(280,(11)),(279,(9)),(278,(8)),(277,(7)),(276,(5)),(275,(4)),(274,(3)),(273,(2)),(272,(1)),(271,(1))]
def row3 : List (ℕ × ℤ) := row3chunk0
def row4chunk0 : List (ℕ × ℤ) := [(294,(-1)),(293,(-1)),(292,(-2)),(291,(-2)),(290,(-4)),(289,(-5)),(288,(-7)),(287,(-9)),(286,(-12)),(285,(-13)),(284,(-17)),(283,(-19)),(282,(-22)),(281,(-24)),(280,(-27)),(279,(-27)),(278,(-30)),(277,(-29)),(276,(-30)),(275,(-29)),(274,(-28)),(273,(-25)),(272,(-25)),(271,(-21)),(270,(-19)),(269,(-16)),(268,(-14)),(267,(-10)),(266,(-9)),(265,(-6)),(264,(-5)),(263,(-3))]
def row4chunk1 : List (ℕ × ℤ) := [(262,(-2)),(261,(-1)),(260,(-1))]
def row4 : List (ℕ × ℤ) := (row4chunk0 ++ row4chunk1)
def row5chunk0 : List (ℕ × ℤ) := [(287,(1)),(286,(1)),(285,(2)),(284,(3)),(283,(4)),(282,(6)),(281,(9)),(280,(11)),(279,(14)),(278,(18)),(277,(21)),(276,(25)),(275,(30)),(274,(33)),(273,(37)),(272,(40)),(271,(42)),(270,(45)),(269,(46)),(268,(45)),(267,(45)),(266,(44)),(265,(41)),(264,(38)),(263,(35)),(262,(31)),(261,(27)),(260,(23)),(259,(19)),(258,(16)),(257,(12)),(256,(9))]
def row5chunk1 : List (ℕ × ℤ) := [(255,(7)),(254,(5)),(253,(3)),(252,(2)),(251,(1)),(250,(1))]
def row5 : List (ℕ × ℤ) := (row5chunk0 ++ row5chunk1)
def row6chunk0 : List (ℕ × ℤ) := [(279,(-1)),(278,(-1)),(277,(-2)),(276,(-3)),(275,(-5)),(274,(-6)),(273,(-10)),(272,(-12)),(271,(-16)),(270,(-19)),(269,(-24)),(268,(-28)),(267,(-34)),(266,(-36)),(265,(-42)),(264,(-45)),(263,(-49)),(262,(-50)),(261,(-53)),(260,(-52)),(259,(-53)),(258,(-50)),(257,(-49)),(256,(-45)),(255,(-42)),(254,(-36)),(253,(-34)),(252,(-28)),(251,(-24)),(250,(-19)),(249,(-16)),(248,(-12))]
def row6chunk1 : List (ℕ × ℤ) := [(247,(-10)),(246,(-6)),(245,(-5)),(244,(-3)),(243,(-2)),(242,(-1)),(241,(-1))]
def row6 : List (ℕ × ℤ) := (row6chunk0 ++ row6chunk1)
def row7chunk0 : List (ℕ × ℤ) := [(270,(1)),(269,(1)),(268,(2)),(267,(3)),(266,(5)),(265,(7)),(264,(9)),(263,(12)),(262,(16)),(261,(19)),(260,(23)),(259,(27)),(258,(31)),(257,(35)),(256,(38)),(255,(41)),(254,(44)),(253,(45)),(252,(45)),(251,(46)),(250,(45)),(249,(42)),(248,(40)),(247,(37)),(246,(33)),(245,(30)),(244,(25)),(243,(21)),(242,(18)),(241,(14)),(240,(11)),(239,(9))]
def row7chunk1 : List (ℕ × ℤ) := [(238,(6)),(237,(4)),(236,(3)),(235,(2)),(234,(1)),(233,(1))]
def row7 : List (ℕ × ℤ) := (row7chunk0 ++ row7chunk1)
def row8chunk0 : List (ℕ × ℤ) := [(260,(-1)),(259,(-1)),(258,(-2)),(257,(-3)),(256,(-5)),(255,(-6)),(254,(-9)),(253,(-10)),(252,(-14)),(251,(-16)),(250,(-19)),(249,(-21)),(248,(-25)),(247,(-25)),(246,(-28)),(245,(-29)),(244,(-30)),(243,(-29)),(242,(-30)),(241,(-27)),(240,(-27)),(239,(-24)),(238,(-22)),(237,(-19)),(236,(-17)),(235,(-13)),(234,(-12)),(233,(-9)),(232,(-7)),(231,(-5)),(230,(-4)),(229,(-2))]
def row8chunk1 : List (ℕ × ℤ) := [(228,(-2)),(227,(-1)),(226,(-1))]
def row8 : List (ℕ × ℤ) := (row8chunk0 ++ row8chunk1)
def row9chunk0 : List (ℕ × ℤ) := [(249,(1)),(248,(1)),(247,(2)),(246,(3)),(245,(4)),(244,(5)),(243,(7)),(242,(8)),(241,(9)),(240,(11)),(239,(12)),(238,(13)),(237,(14)),(236,(14)),(235,(14)),(234,(14)),(233,(13)),(232,(13)),(231,(12)),(230,(10)),(229,(9)),(228,(8)),(227,(6)),(226,(5)),(225,(4)),(224,(3)),(223,(2)),(222,(1)),(221,(1)),(220,(1))]
def row9 : List (ℕ × ℤ) := row9chunk0
def row10chunk0 : List (ℕ × ℤ) := [(237,(-1)),(236,(-1)),(235,(-2)),(234,(-2)),(233,(-3)),(232,(-3)),(231,(-4)),(230,(-4)),(229,(-5)),(228,(-4)),(227,(-5)),(226,(-5)),(225,(-5)),(224,(-4)),(223,(-4)),(222,(-3)),(221,(-3)),(220,(-2)),(219,(-2)),(218,(-2)),(217,(-1)),(215,(-1))]
def row10 : List (ℕ × ℤ) := row10chunk0
def row11chunk0 : List (ℕ × ℤ) := [(224,(1)),(223,(1)),(222,(1)),(221,(1)),(220,(1)),(219,(1)),(218,(1)),(217,(1)),(216,(1)),(215,(1)),(213,(1)),(212,(1))]
def row11 : List (ℕ × ℤ) := row11chunk0
def row12chunk0 : List (ℕ × ℤ) := [(210,(-1))]
def row12 : List (ℕ × ℤ) := row12chunk0
def groupChunk0 : List (ℕ × List (ℕ × ℤ)) := [(42,row0),(41,row1),(40,row2),(39,row3),(38,row4),(37,row5),(36,row6),(35,row7),(34,row8),(33,row9),(32,row10),(31,row11),(30,row12)]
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

theorem checkedBox : Recon.SparseBivariateCircuit.boxCheck 310 42 groups = true := by decide
theorem degreeW : symbolicPolynomial.degreeOf 0 ≤ 310 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 310 42 groups checkedBox).1
theorem degreeH : symbolicPolynomial.degreeOf 1 ≤ 42 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 310 42 groups checkedBox).2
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

end JonesRec.Ore.Check.Ann.A811TargetLeaves.L160
