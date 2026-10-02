import JonesRec.Recon.SparseBivariateCircuit

/-! Actual scalar-target leaf 199, retained as signed sparse coefficient lists.
Portable input SHA256: bde0f94a4b231bea89b5faa9a9cde8efce4f6a390504257a8f24d6ff5b5242e1
Original square variables: W=v^2,H=N^2; stride 1548, base 2^166.
These are polynomial bindings, not a Jones annihilation assertion. -/
namespace JonesRec.Ore.Check.Ann.A811TargetLeaves.L199
open JonesRec.Recon.SparseHornerPolynomial
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000000

def row0chunk0 : List (ℕ × ℤ) := [(280,(1))]
def row0 : List (ℕ × ℤ) := row0chunk0
def row1chunk0 : List (ℕ × ℤ) := [(278,(-1)),(277,(-1)),(276,(-1)),(274,(-1)),(273,(-1)),(272,(-1)),(271,(-1)),(270,(-1)),(269,(-1)),(268,(-1)),(267,(-1)),(266,(-1))]
def row1 : List (ℕ × ℤ) := row1chunk0
def row2chunk0 : List (ℕ × ℤ) := [(275,(1)),(274,(1)),(273,(1)),(272,(1)),(271,(2)),(270,(3)),(269,(3)),(268,(3)),(267,(4)),(266,(4)),(265,(5)),(264,(5)),(263,(5)),(262,(4)),(261,(4)),(260,(4)),(259,(4)),(258,(3)),(257,(3)),(256,(2)),(255,(2)),(254,(1)),(253,(1))]
def row2 : List (ℕ × ℤ) := row2chunk0
def row3chunk0 : List (ℕ × ℤ) := [(271,(-1)),(269,(-1)),(268,(-2)),(267,(-3)),(266,(-3)),(265,(-4)),(264,(-5)),(263,(-7)),(262,(-8)),(261,(-10)),(260,(-10)),(259,(-12)),(258,(-12)),(257,(-14)),(256,(-14)),(255,(-14)),(254,(-13)),(253,(-14)),(252,(-12)),(251,(-12)),(250,(-10)),(249,(-9)),(248,(-7)),(247,(-7)),(246,(-5)),(245,(-4)),(244,(-3)),(243,(-2)),(242,(-1)),(241,(-1))]
def row3 : List (ℕ × ℤ) := row3chunk0
def row4chunk0 : List (ℕ × ℤ) := [(265,(1)),(264,(1)),(263,(1)),(262,(2)),(261,(3)),(260,(5)),(259,(6)),(258,(8)),(257,(10)),(256,(12)),(255,(15)),(254,(18)),(253,(20)),(252,(22)),(251,(24)),(250,(27)),(249,(28)),(248,(29)),(247,(29)),(246,(29)),(245,(28)),(244,(27)),(243,(25)),(242,(23)),(241,(20)),(240,(18)),(239,(15)),(238,(13)),(237,(10)),(236,(8)),(235,(6)),(234,(5))]
def row4chunk1 : List (ℕ × ℤ) := [(233,(3)),(232,(2)),(231,(1)),(230,(1))]
def row4 : List (ℕ × ℤ) := (row4chunk0 ++ row4chunk1)
def row5chunk0 : List (ℕ × ℤ) := [(258,(-1)),(257,(-1)),(256,(-2)),(255,(-2)),(254,(-4)),(253,(-5)),(252,(-8)),(251,(-10)),(250,(-13)),(249,(-15)),(248,(-20)),(247,(-23)),(246,(-28)),(245,(-30)),(244,(-35)),(243,(-37)),(242,(-41)),(241,(-42)),(240,(-45)),(239,(-44)),(238,(-45)),(237,(-43)),(236,(-43)),(235,(-39)),(234,(-37)),(233,(-32)),(232,(-30)),(231,(-25)),(230,(-22)),(229,(-17)),(228,(-15)),(227,(-11))]
def row5chunk1 : List (ℕ × ℤ) := [(226,(-9)),(225,(-6)),(224,(-5)),(223,(-3)),(222,(-2)),(221,(-1)),(220,(-1))]
def row5 : List (ℕ × ℤ) := (row5chunk0 ++ row5chunk1)
def row6chunk0 : List (ℕ × ℤ) := [(250,(1)),(249,(1)),(248,(2)),(247,(3)),(246,(4)),(245,(6)),(244,(9)),(243,(11)),(242,(14)),(241,(18)),(240,(22)),(239,(26)),(238,(31)),(237,(35)),(236,(39)),(235,(43)),(234,(46)),(233,(49)),(232,(51)),(231,(51)),(230,(51)),(229,(51)),(228,(49)),(227,(46)),(226,(43)),(225,(39)),(224,(35)),(223,(31)),(222,(26)),(221,(22)),(220,(18)),(219,(14))]
def row6chunk1 : List (ℕ × ℤ) := [(218,(11)),(217,(9)),(216,(6)),(215,(4)),(214,(3)),(213,(2)),(212,(1)),(211,(1))]
def row6 : List (ℕ × ℤ) := (row6chunk0 ++ row6chunk1)
def row7chunk0 : List (ℕ × ℤ) := [(241,(-1)),(240,(-1)),(239,(-2)),(238,(-3)),(237,(-5)),(236,(-6)),(235,(-9)),(234,(-11)),(233,(-15)),(232,(-17)),(231,(-22)),(230,(-25)),(229,(-30)),(228,(-32)),(227,(-37)),(226,(-39)),(225,(-43)),(224,(-43)),(223,(-45)),(222,(-44)),(221,(-45)),(220,(-42)),(219,(-41)),(218,(-37)),(217,(-35)),(216,(-30)),(215,(-28)),(214,(-23)),(213,(-20)),(212,(-15)),(211,(-13)),(210,(-10))]
def row7chunk1 : List (ℕ × ℤ) := [(209,(-8)),(208,(-5)),(207,(-4)),(206,(-2)),(205,(-2)),(204,(-1)),(203,(-1))]
def row7 : List (ℕ × ℤ) := (row7chunk0 ++ row7chunk1)
def row8chunk0 : List (ℕ × ℤ) := [(231,(1)),(230,(1)),(229,(2)),(228,(3)),(227,(5)),(226,(6)),(225,(8)),(224,(10)),(223,(13)),(222,(15)),(221,(18)),(220,(20)),(219,(23)),(218,(25)),(217,(27)),(216,(28)),(215,(29)),(214,(29)),(213,(29)),(212,(28)),(211,(27)),(210,(24)),(209,(22)),(208,(20)),(207,(18)),(206,(15)),(205,(12)),(204,(10)),(203,(8)),(202,(6)),(201,(5)),(200,(3))]
def row8chunk1 : List (ℕ × ℤ) := [(199,(2)),(198,(1)),(197,(1)),(196,(1))]
def row8 : List (ℕ × ℤ) := (row8chunk0 ++ row8chunk1)
def row9chunk0 : List (ℕ × ℤ) := [(220,(-1)),(219,(-1)),(218,(-2)),(217,(-3)),(216,(-4)),(215,(-5)),(214,(-7)),(213,(-7)),(212,(-9)),(211,(-10)),(210,(-12)),(209,(-12)),(208,(-14)),(207,(-13)),(206,(-14)),(205,(-14)),(204,(-14)),(203,(-12)),(202,(-12)),(201,(-10)),(200,(-10)),(199,(-8)),(198,(-7)),(197,(-5)),(196,(-4)),(195,(-3)),(194,(-3)),(193,(-2)),(192,(-1)),(190,(-1))]
def row9 : List (ℕ × ℤ) := row9chunk0
def row10chunk0 : List (ℕ × ℤ) := [(208,(1)),(207,(1)),(206,(2)),(205,(2)),(204,(3)),(203,(3)),(202,(4)),(201,(4)),(200,(4)),(199,(4)),(198,(5)),(197,(5)),(196,(5)),(195,(4)),(194,(4)),(193,(3)),(192,(3)),(191,(3)),(190,(2)),(189,(1)),(188,(1)),(187,(1)),(186,(1))]
def row10 : List (ℕ × ℤ) := row10chunk0
def row11chunk0 : List (ℕ × ℤ) := [(195,(-1)),(194,(-1)),(193,(-1)),(192,(-1)),(191,(-1)),(190,(-1)),(189,(-1)),(188,(-1)),(187,(-1)),(185,(-1)),(184,(-1)),(183,(-1))]
def row11 : List (ℕ × ℤ) := row11chunk0
def row12chunk0 : List (ℕ × ℤ) := [(181,(1))]
def row12 : List (ℕ × ℤ) := row12chunk0
def groupChunk0 : List (ℕ × List (ℕ × ℤ)) := [(36,row0),(35,row1),(34,row2),(33,row3),(32,row4),(31,row5),(30,row6),(29,row7),(28,row8),(27,row9),(26,row10),(25,row11),(24,row12)]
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

theorem checkedBox : Recon.SparseBivariateCircuit.boxCheck 280 36 groups = true := by decide
theorem degreeW : symbolicPolynomial.degreeOf 0 ≤ 280 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 280 36 groups checkedBox).1
theorem degreeH : symbolicPolynomial.degreeOf 1 ≤ 36 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 280 36 groups checkedBox).2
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

end JonesRec.Ore.Check.Ann.A811TargetLeaves.L199
