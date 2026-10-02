import JonesRec.Recon.SparseBivariateCircuit

-- BEGIN BUNDLED MODULE JonesRec.Ore.Check.Ann.A811TargetLeaves.L156

/-! Actual scalar-target leaf 156, retained as signed sparse coefficient lists.
Portable input SHA256: bde0f94a4b231bea89b5faa9a9cde8efce4f6a390504257a8f24d6ff5b5242e1
Original square variables: W=v^2,H=N^2; stride 1548, base 2^166.
These are polynomial bindings, not a Jones annihilation assertion. -/
namespace JonesRec.Ore.Check.Ann.A811TargetLeaves.L156
open JonesRec.Recon.SparseHornerPolynomial
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000000

def row0chunk0 : List (ℕ × ℤ) := [(21,(1)),(20,(-1))]
def row0 : List (ℕ × ℤ) := row0chunk0
def row1chunk0 : List (ℕ × ℤ) := [(20,(-1)),(19,(-5)),(18,(6))]
def row1 : List (ℕ × ℤ) := row1chunk0
def row2chunk0 : List (ℕ × ℤ) := [(18,(7)),(17,(4)),(16,(-12)),(15,(1))]
def row2 : List (ℕ × ℤ) := row2chunk0
def row3chunk0 : List (ℕ × ℤ) := [(16,(-17)),(15,(15)),(14,(8)),(13,(-6))]
def row3 : List (ℕ × ℤ) := row3chunk0
def row4chunk0 : List (ℕ × ℤ) := [(14,(14)),(13,(-30)),(12,(5)),(11,(11))]
def row4 : List (ℕ × ℤ) := row4chunk0
def row5chunk0 : List (ℕ × ℤ) := [(12,(6)),(11,(20)),(10,(-24)),(9,(-2))]
def row5 : List (ℕ × ℤ) := row5chunk0
def row6chunk0 : List (ℕ × ℤ) := [(10,(-18)),(9,(2)),(8,(25)),(7,(-9))]
def row6 : List (ℕ × ℤ) := row6chunk0
def row7chunk0 : List (ℕ × ℤ) := [(8,(12)),(7,(-19)),(6,(-2)),(5,(9))]
def row7 : List (ℕ × ℤ) := row7chunk0
def row8chunk0 : List (ℕ × ℤ) := [(6,(-3)),(5,(21)),(4,(-15)),(3,(-3))]
def row8 : List (ℕ × ℤ) := row8chunk0
def row9chunk0 : List (ℕ × ℤ) := [(3,(-12)),(2,(12))]
def row9 : List (ℕ × ℤ) := row9chunk0
def row10chunk0 : List (ℕ × ℤ) := [(1,(3)),(0,(-3))]
def row10 : List (ℕ × ℤ) := row10chunk0
def groupChunk0 : List (ℕ × List (ℕ × ℤ)) := [(10,row0),(9,row1),(8,row2),(7,row3),(6,row4),(5,row5),(4,row6),(3,row7),(2,row8),(1,row9),(0,row10)]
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

theorem checkedBox : Recon.SparseBivariateCircuit.boxCheck 21 10 groups = true := by decide
theorem degreeW : symbolicPolynomial.degreeOf 0 ≤ 21 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 21 10 groups checkedBox).1
theorem degreeH : symbolicPolynomial.degreeOf 1 ≤ 10 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 21 10 groups checkedBox).2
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
theorem massPositive : polynomialPositive.eval 1 = 182 := by
  rw [polynomialPositive,nestedDenote_eval_one]
  decide
#print axioms massPositive
theorem massNegative : polynomialNegative.eval 1 = 182 := by
  rw [polynomialNegative,nestedDenote_eval_one]
  decide
#print axioms massNegative

end JonesRec.Ore.Check.Ann.A811TargetLeaves.L156
-- END BUNDLED MODULE JonesRec.Ore.Check.Ann.A811TargetLeaves.L156

-- BEGIN BUNDLED MODULE JonesRec.Ore.Check.Ann.A811TargetLeaves.L157

/-! Actual scalar-target leaf 157, retained as signed sparse coefficient lists.
Portable input SHA256: bde0f94a4b231bea89b5faa9a9cde8efce4f6a390504257a8f24d6ff5b5242e1
Original square variables: W=v^2,H=N^2; stride 1548, base 2^166.
These are polynomial bindings, not a Jones annihilation assertion. -/
namespace JonesRec.Ore.Check.Ann.A811TargetLeaves.L157
open JonesRec.Recon.SparseHornerPolynomial
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000000

def row0chunk0 : List (ℕ × ℤ) := [(6,(-1))]
def row0 : List (ℕ × ℤ) := row0chunk0
def row1chunk0 : List (ℕ × ℤ) := [(5,(2))]
def row1 : List (ℕ × ℤ) := row1chunk0
def row2chunk0 : List (ℕ × ℤ) := [(4,(-1))]
def row2 : List (ℕ × ℤ) := row2chunk0
def groupChunk0 : List (ℕ × List (ℕ × ℤ)) := [(7,row0),(6,row1),(5,row2)]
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

theorem checkedBox : Recon.SparseBivariateCircuit.boxCheck 6 7 groups = true := by decide
theorem degreeW : symbolicPolynomial.degreeOf 0 ≤ 6 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 6 7 groups checkedBox).1
theorem degreeH : symbolicPolynomial.degreeOf 1 ≤ 7 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 6 7 groups checkedBox).2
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
theorem massPositive : polynomialPositive.eval 1 = 2 := by
  rw [polynomialPositive,nestedDenote_eval_one]
  decide
#print axioms massPositive
theorem massNegative : polynomialNegative.eval 1 = 2 := by
  rw [polynomialNegative,nestedDenote_eval_one]
  decide
#print axioms massNegative

end JonesRec.Ore.Check.Ann.A811TargetLeaves.L157
-- END BUNDLED MODULE JonesRec.Ore.Check.Ann.A811TargetLeaves.L157

-- BEGIN BUNDLED MODULE JonesRec.Ore.Check.Ann.A811TargetLeaves.L158

/-! Actual scalar-target leaf 158, retained as signed sparse coefficient lists.
Portable input SHA256: bde0f94a4b231bea89b5faa9a9cde8efce4f6a390504257a8f24d6ff5b5242e1
Original square variables: W=v^2,H=N^2; stride 1548, base 2^166.
These are polynomial bindings, not a Jones annihilation assertion. -/
namespace JonesRec.Ore.Check.Ann.A811TargetLeaves.L158
open JonesRec.Recon.SparseHornerPolynomial
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000000

def row0chunk0 : List (ℕ × ℤ) := [(20,(1)),(19,(-1))]
def row0 : List (ℕ × ℤ) := row0chunk0
def row1chunk0 : List (ℕ × ℤ) := [(18,(-7)),(17,(7))]
def row1 : List (ℕ × ℤ) := row1chunk0
def row2chunk0 : List (ℕ × ℤ) := [(16,(17)),(15,(-18)),(14,(1))]
def row2 : List (ℕ × ℤ) := row2chunk0
def row3chunk0 : List (ℕ × ℤ) := [(14,(-14)),(13,(21)),(12,(-7))]
def row3 : List (ℕ × ℤ) := row3chunk0
def row4chunk0 : List (ℕ × ℤ) := [(12,(-6)),(11,(-11)),(10,(17))]
def row4 : List (ℕ × ℤ) := row4chunk0
def row5chunk0 : List (ℕ × ℤ) := [(10,(18)),(9,(-5)),(8,(-13))]
def row5 : List (ℕ × ℤ) := row5chunk0
def row6chunk0 : List (ℕ × ℤ) := [(8,(-12)),(7,(19)),(6,(-7))]
def row6 : List (ℕ × ℤ) := row6chunk0
def row7chunk0 : List (ℕ × ℤ) := [(6,(3)),(5,(-21)),(4,(18))]
def row7 : List (ℕ × ℤ) := row7chunk0
def row8chunk0 : List (ℕ × ℤ) := [(3,(12)),(2,(-12))]
def row8 : List (ℕ × ℤ) := row8chunk0
def row9chunk0 : List (ℕ × ℤ) := [(1,(-3)),(0,(3))]
def row9 : List (ℕ × ℤ) := row9chunk0
def groupChunk0 : List (ℕ × List (ℕ × ℤ)) := [(9,row0),(8,row1),(7,row2),(6,row3),(5,row4),(4,row5),(3,row6),(2,row7),(1,row8),(0,row9)]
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

theorem checkedBox : Recon.SparseBivariateCircuit.boxCheck 20 9 groups = true := by decide
theorem degreeW : symbolicPolynomial.degreeOf 0 ≤ 20 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 20 9 groups checkedBox).1
theorem degreeH : symbolicPolynomial.degreeOf 1 ≤ 9 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 20 9 groups checkedBox).2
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
theorem massPositive : polynomialPositive.eval 1 = 137 := by
  rw [polynomialPositive,nestedDenote_eval_one]
  decide
#print axioms massPositive
theorem massNegative : polynomialNegative.eval 1 = 137 := by
  rw [polynomialNegative,nestedDenote_eval_one]
  decide
#print axioms massNegative

end JonesRec.Ore.Check.Ann.A811TargetLeaves.L158
-- END BUNDLED MODULE JonesRec.Ore.Check.Ann.A811TargetLeaves.L158

-- BEGIN BUNDLED MODULE JonesRec.Ore.Check.Ann.A811TargetLeaves.L163

/-! Actual scalar-target leaf 163, retained as signed sparse coefficient lists.
Portable input SHA256: bde0f94a4b231bea89b5faa9a9cde8efce4f6a390504257a8f24d6ff5b5242e1
Original square variables: W=v^2,H=N^2; stride 1548, base 2^166.
These are polynomial bindings, not a Jones annihilation assertion. -/
namespace JonesRec.Ore.Check.Ann.A811TargetLeaves.L163
open JonesRec.Recon.SparseHornerPolynomial
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000000

def row0chunk0 : List (ℕ × ℤ) := [(45,(-5))]
def row0 : List (ℕ × ℤ) := row0chunk0
def row1chunk0 : List (ℕ × ℤ) := [(43,(22)),(42,(18))]
def row1 : List (ℕ × ℤ) := row1chunk0
def row2chunk0 : List (ℕ × ℤ) := [(42,(5)),(41,(-33)),(40,(-78)),(39,(-22)),(38,(5))]
def row2 : List (ℕ × ℤ) := row2chunk0
def row3chunk0 : List (ℕ × ℤ) := [(40,(-17)),(39,(-8)),(38,(107)),(37,(87)),(36,(-18)),(35,(-18))]
def row3 : List (ℕ × ℤ) := row3chunk0
def row4chunk0 : List (ℕ × ℤ) := [(38,(17)),(37,(89)),(36,(20)),(35,(-80)),(34,(44)),(33,(99)),(32,(22))]
def row4 : List (ℕ × ℤ) := row4chunk0
def row5chunk0 : List (ℕ × ℤ) := [(36,(4)),(35,(-79)),(34,(-188)),(33,(-90)),(32,(-101)),(31,(-212)),(30,(-106)),(29,(-1))]
def row5 : List (ℕ × ℤ) := row5chunk0
def row6chunk0 : List (ℕ × ℤ) := [(34,(-19)),(33,(-28)),(32,(91)),(31,(141)),(30,(73)),(29,(144)),(28,(136)),(27,(-17)),(26,(-21))]
def row6 : List (ℕ × ℤ) := row6chunk0
def row7chunk0 : List (ℕ × ℤ) := [(32,(13)),(31,(69)),(30,(101)),(29,(88)),(28,(145)),(27,(189)),(26,(98)),(25,(120)),(24,(102)),(23,(19))]
def row7 : List (ℕ × ℤ) := row7chunk0
def row8chunk0 : List (ℕ × ℤ) := [(30,(-3)),(29,(-26)),(28,(-74)),(27,(-148)),(26,(-220)),(25,(-310)),(24,(-310)),(23,(-218)),(22,(-158)),(21,(-61)),(20,(-6))]
def row8 : List (ℕ × ℤ) := row8chunk0
def row9chunk0 : List (ℕ × ℤ) := [(27,(-4)),(26,(-29)),(25,(-29)),(24,(6)),(23,(-15)),(22,(29)),(21,(33)),(20,(7)),(19,(6)),(18,(4))]
def row9 : List (ℕ × ℤ) := row9chunk0
def row10chunk0 : List (ℕ × ℤ) := [(25,(3)),(24,(38)),(23,(102)),(22,(102)),(21,(180)),(20,(287)),(19,(231)),(18,(192)),(17,(161)),(16,(56)),(15,(6))]
def row10 : List (ℕ × ℤ) := row10chunk0
def row11chunk0 : List (ℕ × ℤ) := [(22,(-9)),(21,(-48)),(20,(-36)),(19,(-5)),(18,(-139)),(17,(-177)),(16,(-75)),(15,(-128)),(14,(-111)),(13,(-23))]
def row11 : List (ℕ × ℤ) := row11chunk0
def row12chunk0 : List (ℕ × ℤ) := [(19,(7)),(18,(-8)),(17,(-101)),(16,(-92)),(15,(14)),(14,(-90)),(13,(-124)),(12,(19)),(11,(26))]
def row12 : List (ℕ × ℤ) := row12chunk0
def row13chunk0 : List (ℕ × ℤ) := [(16,(4)),(15,(55)),(14,(105)),(13,(21)),(12,(18)),(11,(164)),(10,(106)),(9,(4))]
def row13 : List (ℕ × ℤ) := row13chunk0
def row14chunk0 : List (ℕ × ℤ) := [(13,(-9)),(12,(-37)),(11,(-5)),(10,(68)),(9,(-12)),(8,(-85)),(7,(-27))]
def row14 : List (ℕ × ℤ) := row14chunk0
def row15chunk0 : List (ℕ × ℤ) := [(10,(5)),(9,(2)),(8,(-46)),(7,(-56)),(6,(10)),(5,(19))]
def row15 : List (ℕ × ℤ) := row15chunk0
def row16chunk0 : List (ℕ × ℤ) := [(7,(-1)),(6,(9)),(5,(30)),(4,(15)),(3,(-5))]
def row16 : List (ℕ × ℤ) := row16chunk0
def row17chunk0 : List (ℕ × ℤ) := [(3,(-5)),(2,(-7))]
def row17 : List (ℕ × ℤ) := row17chunk0
def row18chunk0 : List (ℕ × ℤ) := [(0,(1))]
def row18 : List (ℕ × ℤ) := row18chunk0
def groupChunk0 : List (ℕ × List (ℕ × ℤ)) := [(18,row0),(17,row1),(16,row2),(15,row3),(14,row4),(13,row5),(12,row6),(11,row7),(10,row8),(9,row9),(8,row10),(7,row11),(6,row12),(5,row13),(4,row14),(3,row15),(2,row16),(1,row17),(0,row18)]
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

theorem checkedBox : Recon.SparseBivariateCircuit.boxCheck 45 18 groups = true := by decide
theorem degreeW : symbolicPolynomial.degreeOf 0 ≤ 45 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 45 18 groups checkedBox).1
theorem degreeH : symbolicPolynomial.degreeOf 1 ≤ 18 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 45 18 groups checkedBox).2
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
theorem massPositive : polynomialPositive.eval 1 = 4213 := by
  rw [polynomialPositive,nestedDenote_eval_one]
  decide
#print axioms massPositive
theorem massNegative : polynomialNegative.eval 1 = 4213 := by
  rw [polynomialNegative,nestedDenote_eval_one]
  decide
#print axioms massNegative

end JonesRec.Ore.Check.Ann.A811TargetLeaves.L163
-- END BUNDLED MODULE JonesRec.Ore.Check.Ann.A811TargetLeaves.L163

-- BEGIN BUNDLED MODULE JonesRec.Ore.Check.Ann.A811TargetLeaves.L164

/-! Actual scalar-target leaf 164, retained as signed sparse coefficient lists.
Portable input SHA256: bde0f94a4b231bea89b5faa9a9cde8efce4f6a390504257a8f24d6ff5b5242e1
Original square variables: W=v^2,H=N^2; stride 1548, base 2^166.
These are polynomial bindings, not a Jones annihilation assertion. -/
namespace JonesRec.Ore.Check.Ann.A811TargetLeaves.L164
open JonesRec.Recon.SparseHornerPolynomial
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000000

def row0chunk0 : List (ℕ × ℤ) := [(46,(-5))]
def row0 : List (ℕ × ℤ) := row0chunk0
def row1chunk0 : List (ℕ × ℤ) := [(45,(5)),(44,(22)),(43,(18))]
def row1 : List (ℕ × ℤ) := row1chunk0
def row2chunk0 : List (ℕ × ℤ) := [(43,(-11)),(42,(-51)),(41,(-78)),(40,(-22)),(39,(5))]
def row2 : List (ℕ × ℤ) := row2chunk0
def row3chunk0 : List (ℕ × ℤ) := [(42,(-5)),(41,(-9)),(40,(48)),(39,(129)),(38,(82)),(37,(-18)),(36,(-18))]
def row3 : List (ℕ × ℤ) := row3chunk0
def row4chunk0 : List (ℕ × ℤ) := [(40,(17)),(39,(64)),(38,(75)),(37,(-39)),(36,(-68)),(35,(62)),(34,(99)),(33,(22))]
def row4 : List (ℕ × ℤ) := row4chunk0
def row5chunk0 : List (ℕ × ℤ) := [(38,(-17)),(37,(-92)),(36,(-232)),(35,(-219)),(34,(-116)),(33,(-178)),(32,(-234)),(31,(-106)),(30,(-1))]
def row5 : List (ℕ × ℤ) := row5chunk0
def row6chunk0 : List (ℕ × ℤ) := [(36,(-4)),(35,(24)),(34,(141)),(33,(280)),(32,(196)),(31,(166)),(30,(222)),(29,(137)),(28,(-17)),(27,(-21))]
def row6 : List (ℕ × ℤ) := row6chunk0
def row7chunk0 : List (ℕ × ℤ) := [(34,(19)),(33,(73)),(32,(130)),(31,(118)),(30,(160)),(29,(265)),(28,(189)),(27,(118)),(26,(141)),(25,(102)),(24,(19))]
def row7 : List (ℕ × ℤ) := row7chunk0
def row8chunk0 : List (ℕ × ℤ) := [(32,(-13)),(31,(-81)),(30,(-210)),(29,(-363)),(28,(-489)),(27,(-601)),(26,(-586)),(25,(-416)),(24,(-294)),(23,(-177)),(22,(-61)),(21,(-6))]
def row8 : List (ℕ × ℤ) := row8chunk0
def row9chunk0 : List (ℕ × ℤ) := [(30,(3)),(29,(26)),(28,(69)),(27,(103)),(26,(150)),(25,(156)),(24,(145)),(23,(97)),(22,(64)),(21,(43)),(20,(12)),(19,(4))]
def row9 : List (ℕ × ℤ) := row9chunk0
def row10chunk0 : List (ℕ × ℤ) := [(27,(4)),(26,(41)),(25,(156)),(24,(314)),(23,(428)),(22,(568)),(21,(556)),(20,(428)),(19,(265)),(18,(165)),(17,(56)),(16,(6))]
def row10 : List (ℕ × ℤ) := row10chunk0
def row11chunk0 : List (ℕ × ℤ) := [(25,(-3)),(24,(-38)),(23,(-142)),(22,(-289)),(21,(-348)),(20,(-412)),(19,(-486)),(18,(-374)),(17,(-244)),(16,(-189)),(15,(-117)),(14,(-23))]
def row11 : List (ℕ × ℤ) := row11chunk0
def row12chunk0 : List (ℕ × ℤ) := [(22,(9)),(21,(48)),(20,(73)),(19,(-6)),(18,(-154)),(17,(-127)),(16,(-103)),(15,(-178)),(14,(-86)),(13,(34)),(12,(26))]
def row12 : List (ℕ × ℤ) := row12chunk0
def row13chunk0 : List (ℕ × ℤ) := [(19,(-7)),(18,(8)),(17,(115)),(16,(299)),(15,(350)),(14,(237)),(13,(278)),(12,(288)),(11,(110)),(10,(4))]
def row13 : List (ℕ × ℤ) := row13chunk0
def row14chunk0 : List (ℕ × ℤ) := [(16,(-4)),(15,(-55)),(14,(-148)),(13,(-174)),(12,(-52)),(11,(7)),(10,(-127)),(9,(-121)),(8,(-27))]
def row14 : List (ℕ × ℤ) := row14chunk0
def row15chunk0 : List (ℕ × ℤ) := [(13,(9)),(12,(37)),(11,(31)),(10,(-57)),(9,(-155)),(8,(-88)),(7,(26)),(6,(19))]
def row15 : List (ℕ × ℤ) := row15chunk0
def row16chunk0 : List (ℕ × ℤ) := [(10,(-5)),(9,(-2)),(8,(40)),(7,(99)),(6,(106)),(5,(31)),(4,(-5))]
def row16 : List (ℕ × ℤ) := row16chunk0
def row17chunk0 : List (ℕ × ℤ) := [(7,(1)),(6,(-9)),(5,(-30)),(4,(-41)),(3,(-24))]
def row17 : List (ℕ × ℤ) := row17chunk0
def row18chunk0 : List (ℕ × ℤ) := [(3,(5)),(2,(7)),(1,(6))]
def row18 : List (ℕ × ℤ) := row18chunk0
def row19chunk0 : List (ℕ × ℤ) := [(0,(-1))]
def row19 : List (ℕ × ℤ) := row19chunk0
def groupChunk0 : List (ℕ × List (ℕ × ℤ)) := [(19,row0),(18,row1),(17,row2),(16,row3),(15,row4),(14,row5),(13,row6),(12,row7),(11,row8),(10,row9),(9,row10),(8,row11),(7,row12),(6,row13),(5,row14),(4,row15),(3,row16),(2,row17),(1,row18),(0,row19)]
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

theorem checkedBox : Recon.SparseBivariateCircuit.boxCheck 46 19 groups = true := by decide
theorem degreeW : symbolicPolynomial.degreeOf 0 ≤ 46 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 46 19 groups checkedBox).1
theorem degreeH : symbolicPolynomial.degreeOf 1 ≤ 19 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 46 19 groups checkedBox).2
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
theorem massPositive : polynomialPositive.eval 1 = 9310 := by
  rw [polynomialPositive,nestedDenote_eval_one]
  decide
#print axioms massPositive
theorem massNegative : polynomialNegative.eval 1 = 9309 := by
  rw [polynomialNegative,nestedDenote_eval_one]
  decide
#print axioms massNegative

end JonesRec.Ore.Check.Ann.A811TargetLeaves.L164
-- END BUNDLED MODULE JonesRec.Ore.Check.Ann.A811TargetLeaves.L164

-- BEGIN BUNDLED MODULE JonesRec.Ore.Check.Ann.A811TargetLeaves.L165

/-! Actual scalar-target leaf 165, retained as signed sparse coefficient lists.
Portable input SHA256: bde0f94a4b231bea89b5faa9a9cde8efce4f6a390504257a8f24d6ff5b5242e1
Original square variables: W=v^2,H=N^2; stride 1548, base 2^166.
These are polynomial bindings, not a Jones annihilation assertion. -/
namespace JonesRec.Ore.Check.Ann.A811TargetLeaves.L165
open JonesRec.Recon.SparseHornerPolynomial
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000000

def row0chunk0 : List (ℕ × ℤ) := [(49,(5))]
def row0 : List (ℕ × ℤ) := row0chunk0
def row1chunk0 : List (ℕ × ℤ) := [(48,(-5)),(47,(-22)),(46,(-18))]
def row1 : List (ℕ × ℤ) := row1chunk0
def row2chunk0 : List (ℕ × ℤ) := [(46,(6)),(45,(51)),(44,(78)),(43,(22)),(42,(-5))]
def row2 : List (ℕ × ℤ) := row2chunk0
def row3chunk0 : List (ℕ × ℤ) := [(45,(10)),(44,(31)),(43,(-30)),(42,(-129)),(41,(-82)),(40,(18)),(39,(18))]
def row3 : List (ℕ × ℤ) := row3chunk0
def row4chunk0 : List (ℕ × ℤ) := [(43,(-28)),(42,(-115)),(41,(-153)),(40,(17)),(39,(73)),(38,(-62)),(37,(-99)),(36,(-22))]
def row4 : List (ℕ × ℤ) := row4chunk0
def row5chunk0 : List (ℕ × ℤ) := [(42,(-5)),(41,(8)),(40,(140)),(39,(361)),(38,(301)),(37,(98)),(36,(160)),(35,(234)),(34,(106)),(33,(1))]
def row5 : List (ℕ × ℤ) := row5chunk0
def row6chunk0 : List (ℕ × ℤ) := [(40,(17)),(39,(68)),(38,(51)),(37,(-180)),(36,(-348)),(35,(-134)),(34,(-67)),(33,(-200)),(32,(-137)),(31,(17)),(30,(21))]
def row6 : List (ℕ × ℤ) := row6chunk0
def row7chunk0 : List (ℕ × ℤ) := [(38,(-17)),(37,(-111)),(36,(-305)),(35,(-349)),(34,(-234)),(33,(-338)),(32,(-499)),(31,(-295)),(30,(-119)),(29,(-141)),(28,(-102)),(27,(-19))]
def row7 : List (ℕ × ℤ) := row7chunk0
def row8chunk0 : List (ℕ × ℤ) := [(36,(-4)),(35,(37)),(34,(222)),(33,(490)),(32,(559)),(31,(655)),(30,(823)),(29,(723)),(28,(399)),(27,(273)),(26,(177)),(25,(61)),(24,(6))]
def row8 : List (ℕ × ℤ) := row8chunk0
def row9chunk0 : List (ℕ × ℤ) := [(34,(19)),(33,(70)),(32,(104)),(31,(49)),(30,(57)),(29,(115)),(28,(33)),(27,(-27)),(26,(44)),(25,(38)),(24,(-24)),(23,(-12)),(22,(-4))]
def row9 : List (ℕ × ℤ) := row9chunk0
def row10chunk0 : List (ℕ × ℤ) := [(32,(-13)),(31,(-81)),(30,(-214)),(29,(-404)),(28,(-645)),(27,(-915)),(26,(-1014)),(25,(-984)),(24,(-850)),(23,(-605)),(22,(-326)),(21,(-171)),(20,(-56)),(19,(-6))]
def row10 : List (ℕ × ℤ) := row10chunk0
def row11chunk0 : List (ℕ × ℤ) := [(30,(3)),(29,(26)),(28,(72)),(27,(141)),(26,(292)),(25,(445)),(24,(493)),(23,(509)),(22,(550)),(21,(417)),(20,(256)),(19,(193)),(18,(117)),(17,(23))]
def row11 : List (ℕ × ℤ) := row11chunk0
def row12chunk0 : List (ℕ × ℤ) := [(27,(4)),(26,(41)),(25,(147)),(24,(266)),(23,(355)),(22,(574)),(21,(710)),(20,(555)),(19,(368)),(18,(343)),(17,(142)),(16,(-28)),(15,(-26))]
def row12 : List (ℕ × ℤ) := row12chunk0
def row13chunk0 : List (ℕ × ℤ) := [(25,(-3)),(24,(-38)),(23,(-142)),(22,(-282)),(21,(-356)),(20,(-527)),(19,(-785)),(18,(-724)),(17,(-481)),(16,(-467)),(15,(-405)),(14,(-133)),(13,(-4))]
def row13 : List (ℕ × ℤ) := row13chunk0
def row14chunk0 : List (ℕ × ℤ) := [(22,(9)),(21,(48)),(20,(73)),(19,(-2)),(18,(-99)),(17,(21)),(16,(71)),(15,(-126)),(14,(-93)),(13,(161)),(12,(147)),(11,(27))]
def row14 : List (ℕ × ℤ) := row14chunk0
def row15chunk0 : List (ℕ × ℤ) := [(19,(-7)),(18,(8)),(17,(115)),(16,(290)),(15,(313)),(14,(206)),(13,(335)),(12,(443)),(11,(198)),(10,(-22)),(9,(-19))]
def row15 : List (ℕ × ℤ) := row15chunk0
def row16chunk0 : List (ℕ × ℤ) := [(16,(-4)),(15,(-55)),(14,(-148)),(13,(-169)),(12,(-50)),(11,(-33)),(10,(-226)),(9,(-227)),(8,(-58)),(7,(5))]
def row16 : List (ℕ × ℤ) := row16chunk0
def row17chunk0 : List (ℕ × ℤ) := [(13,(9)),(12,(37)),(11,(31)),(10,(-58)),(9,(-146)),(8,(-58)),(7,(67)),(6,(43))]
def row17 : List (ℕ × ℤ) := row17chunk0
def row18chunk0 : List (ℕ × ℤ) := [(10,(-5)),(9,(-2)),(8,(40)),(7,(99)),(6,(101)),(5,(24)),(4,(-11))]
def row18 : List (ℕ × ℤ) := row18chunk0
def row19chunk0 : List (ℕ × ℤ) := [(7,(1)),(6,(-9)),(5,(-30)),(4,(-41)),(3,(-23))]
def row19 : List (ℕ × ℤ) := row19chunk0
def row20chunk0 : List (ℕ × ℤ) := [(3,(5)),(2,(7)),(1,(6))]
def row20 : List (ℕ × ℤ) := row20chunk0
def row21chunk0 : List (ℕ × ℤ) := [(0,(-1))]
def row21 : List (ℕ × ℤ) := row21chunk0
def groupChunk0 : List (ℕ × List (ℕ × ℤ)) := [(21,row0),(20,row1),(19,row2),(18,row3),(17,row4),(16,row5),(15,row6),(14,row7),(13,row8),(12,row9),(11,row10),(10,row11),(9,row12),(8,row13),(7,row14),(6,row15),(5,row16),(4,row17),(3,row18),(2,row19),(1,row20),(0,row21)]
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

theorem checkedBox : Recon.SparseBivariateCircuit.boxCheck 49 21 groups = true := by decide
theorem degreeW : symbolicPolynomial.degreeOf 0 ≤ 49 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 49 21 groups checkedBox).1
theorem degreeH : symbolicPolynomial.degreeOf 1 ≤ 21 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 49 21 groups checkedBox).2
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
theorem massPositive : polynomialPositive.eval 1 = 16848 := by
  rw [polynomialPositive,nestedDenote_eval_one]
  decide
#print axioms massPositive
theorem massNegative : polynomialNegative.eval 1 = 16848 := by
  rw [polynomialNegative,nestedDenote_eval_one]
  decide
#print axioms massNegative

end JonesRec.Ore.Check.Ann.A811TargetLeaves.L165
-- END BUNDLED MODULE JonesRec.Ore.Check.Ann.A811TargetLeaves.L165

-- BEGIN BUNDLED MODULE JonesRec.Ore.Check.Ann.A811TargetLeaves.L166

/-! Actual scalar-target leaf 166, retained as signed sparse coefficient lists.
Portable input SHA256: bde0f94a4b231bea89b5faa9a9cde8efce4f6a390504257a8f24d6ff5b5242e1
Original square variables: W=v^2,H=N^2; stride 1548, base 2^166.
These are polynomial bindings, not a Jones annihilation assertion. -/
namespace JonesRec.Ore.Check.Ann.A811TargetLeaves.L166
open JonesRec.Recon.SparseHornerPolynomial
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000000

def row0chunk0 : List (ℕ × ℤ) := [(46,(6))]
def row0 : List (ℕ × ℤ) := row0chunk0
def row1chunk0 : List (ℕ × ℤ) := [(45,(-7)),(44,(-30)),(43,(-22))]
def row1 : List (ℕ × ℤ) := row1chunk0
def row2chunk0 : List (ℕ × ℤ) := [(44,(1)),(43,(39)),(42,(81)),(41,(111)),(40,(28)),(39,(-6))]
def row2 : List (ℕ × ℤ) := row2chunk0
def row3chunk0 : List (ℕ × ℤ) := [(42,(-15)),(41,(-89)),(40,(-169)),(39,(-224)),(38,(-126)),(37,(23)),(36,(22))]
def row3 : List (ℕ × ℤ) := row3chunk0
def row4chunk0 : List (ℕ × ℤ) := [(40,(55)),(39,(113)),(38,(266)),(37,(204)),(36,(131)),(35,(-84)),(34,(-137)),(33,(-28))]
def row4 : List (ℕ × ℤ) := row4chunk0
def row5chunk0 : List (ℕ × ℤ) := [(38,(-72)),(37,(-157)),(36,(-153)),(35,(-73)),(34,(239)),(33,(355)),(32,(376)),(31,(158)),(30,(3))]
def row5 : List (ℕ × ℤ) := row5chunk0
def row6chunk0 : List (ℕ × ℤ) := [(36,(1)),(35,(150)),(34,(-44)),(33,(-299)),(32,(-620)),(31,(-794)),(30,(-527)),(29,(-263)),(28,(13)),(27,(26))]
def row6 : List (ℕ × ℤ) := row6chunk0
def row7chunk0 : List (ℕ × ℤ) := [(34,(72)),(33,(124)),(32,(145)),(31,(622)),(30,(759)),(29,(680)),(28,(286)),(27,(-119)),(26,(-200)),(25,(-148)),(24,(-25))]
def row7 : List (ℕ × ℤ) := row7chunk0
def row8chunk0 : List (ℕ × ℤ) := [(32,(-57)),(31,(-298)),(30,(-414)),(29,(-473)),(28,(-563)),(27,(25)),(26,(429)),(25,(785)),(24,(600)),(23,(312)),(22,(98)),(21,(8))]
def row8 : List (ℕ × ℤ) := row8chunk0
def row9chunk0 : List (ℕ × ℤ) := [(30,(15)),(29,(143)),(28,(332)),(27,(174)),(26,(-145)),(25,(-584)),(24,(-1094)),(23,(-944)),(22,(-683)),(21,(-210)),(20,(-56)),(19,(-11))]
def row9 : List (ℕ × ℤ) := row9chunk0
def row10chunk0 : List (ℕ × ℤ) := [(27,(4)),(26,(60)),(25,(264)),(24,(803)),(23,(947)),(22,(983)),(21,(560)),(20,(67)),(19,(-126)),(18,(-237)),(17,(-76)),(16,(-8))]
def row10 : List (ℕ × ℤ) := row10chunk0
def row11chunk0 : List (ℕ × ℤ) := [(25,(-15)),(24,(-162)),(23,(-447)),(22,(-753)),(21,(-885)),(20,(-357)),(19,(72)),(18,(522)),(17,(493)),(16,(331)),(15,(205)),(14,(36))]
def row11 : List (ℕ × ℤ) := row11chunk0
def row12chunk0 : List (ℕ × ℤ) := [(22,(53)),(21,(253)),(20,(256)),(19,(137)),(18,(-278)),(17,(-721)),(16,(-614)),(15,(-512)),(14,(-190)),(13,(-107)),(12,(-48))]
def row12 : List (ℕ × ℤ) := row12chunk0
def row13chunk0 : List (ℕ × ℤ) := [(19,(-53)),(18,(4)),(17,(386)),(16,(633)),(15,(794)),(14,(623)),(13,(151)),(12,(14)),(11,(-67)),(10,(-4))]
def row13 : List (ℕ × ℤ) := row13chunk0
def row14chunk0 : List (ℕ × ℤ) := [(16,(-16)),(15,(-274)),(14,(-517)),(13,(-366)),(12,(-252)),(11,(28)),(10,(174)),(9,(113)),(8,(47))]
def row14 : List (ℕ × ℤ) := row14chunk0
def row15chunk0 : List (ℕ × ℤ) := [(13,(59)),(12,(211)),(11,(76)),(10,(-198)),(9,(-180)),(8,(-194)),(7,(-104)),(6,(-34))]
def row15 : List (ℕ × ℤ) := row15chunk0
def row16chunk0 : List (ℕ × ℤ) := [(10,(-37)),(9,(-20)),(8,(217)),(7,(259)),(6,(140)),(5,(69)),(4,(9))]
def row16 : List (ℕ × ℤ) := row16chunk0
def row17chunk0 : List (ℕ × ℤ) := [(7,(9)),(6,(-59)),(5,(-158)),(4,(-86)),(3,(-28))]
def row17 : List (ℕ × ℤ) := row17chunk0
def row18chunk0 : List (ℕ × ℤ) := [(3,(37)),(2,(41)),(1,(4))]
def row18 : List (ℕ × ℤ) := row18chunk0
def row19chunk0 : List (ℕ × ℤ) := [(0,(-9))]
def row19 : List (ℕ × ℤ) := row19chunk0
def groupChunk0 : List (ℕ × List (ℕ × ℤ)) := [(19,row0),(18,row1),(17,row2),(16,row3),(15,row4),(14,row5),(13,row6),(12,row7),(11,row8),(10,row9),(9,row10),(8,row11),(7,row12),(6,row13),(5,row14),(4,row15),(3,row16),(2,row17),(1,row18),(0,row19)]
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

theorem checkedBox : Recon.SparseBivariateCircuit.boxCheck 46 19 groups = true := by decide
theorem degreeW : symbolicPolynomial.degreeOf 0 ≤ 46 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 46 19 groups checkedBox).1
theorem degreeH : symbolicPolynomial.degreeOf 1 ≤ 19 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 46 19 groups checkedBox).2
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
theorem massPositive : polynomialPositive.eval 1 = 18154 := by
  rw [polynomialPositive,nestedDenote_eval_one]
  decide
#print axioms massPositive
theorem massNegative : polynomialNegative.eval 1 = 18155 := by
  rw [polynomialNegative,nestedDenote_eval_one]
  decide
#print axioms massNegative

end JonesRec.Ore.Check.Ann.A811TargetLeaves.L166
-- END BUNDLED MODULE JonesRec.Ore.Check.Ann.A811TargetLeaves.L166

-- BEGIN BUNDLED MODULE JonesRec.Ore.Check.Ann.A811TargetLeaves.L167

/-! Actual scalar-target leaf 167, retained as signed sparse coefficient lists.
Portable input SHA256: bde0f94a4b231bea89b5faa9a9cde8efce4f6a390504257a8f24d6ff5b5242e1
Original square variables: W=v^2,H=N^2; stride 1548, base 2^166.
These are polynomial bindings, not a Jones annihilation assertion. -/
namespace JonesRec.Ore.Check.Ann.A811TargetLeaves.L167
open JonesRec.Recon.SparseHornerPolynomial
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000000

def row0chunk0 : List (ℕ × ℤ) := [(48,(-5))]
def row0 : List (ℕ × ℤ) := row0chunk0
def row1chunk0 : List (ℕ × ℤ) := [(47,(5)),(46,(27)),(45,(18))]
def row1 : List (ℕ × ℤ) := row1chunk0
def row2chunk0 : List (ℕ × ℤ) := [(45,(-22)),(44,(-73)),(43,(-96)),(42,(-22)),(41,(5))]
def row2 : List (ℕ × ℤ) := row2chunk0
def row3chunk0 : List (ℕ × ℤ) := [(44,(1)),(43,(39)),(42,(121)),(41,(207)),(40,(104)),(39,(-23)),(38,(-18))]
def row3 : List (ℕ × ℤ) := row3chunk0
def row4chunk0 : List (ℕ × ℤ) := [(42,(-15)),(41,(-38)),(40,(-110)),(39,(-196)),(38,(-144)),(37,(80)),(36,(117)),(35,(22))]
def row4 : List (ℕ × ℤ) := row4chunk0
def row5chunk0 : List (ℕ × ℤ) := [(40,(55)),(39,(66)),(38,(40)),(37,(-19)),(36,(-78)),(35,(-262)),(34,(-333)),(33,(-128)),(32,(-1))]
def row5 : List (ℕ × ℤ) := row5chunk0
def row6chunk0 : List (ℕ × ℤ) := [(38,(-72)),(37,(-181)),(36,(-41)),(35,(208)),(34,(416)),(33,(507)),(32,(484)),(31,(243)),(30,(-16)),(29,(-21))]
def row6 : List (ℕ × ℤ) := row6chunk0
def row7chunk0 : List (ℕ × ℤ) := [(36,(1)),(35,(192)),(34,(120)),(33,(-204)),(32,(-436)),(31,(-431)),(30,(-225)),(29,(-22)),(28,(158)),(27,(123)),(26,(19))]
def row7 : List (ℕ × ℤ) := row7chunk0
def row8chunk0 : List (ℕ × ℤ) := [(34,(72)),(33,(109)),(32,(7)),(31,(273)),(30,(339)),(29,(46)),(28,(-322)),(27,(-542)),(26,(-461)),(25,(-279)),(24,(-80)),(23,(-6))]
def row8 : List (ℕ × ℤ) := row8chunk0
def row9chunk0 : List (ℕ × ℤ) := [(32,(-57)),(31,(-298)),(30,(-403)),(29,(-406)),(28,(-432)),(27,(83)),(26,(533)),(25,(717)),(24,(537)),(23,(245)),(22,(73)),(21,(10))]
def row9 : List (ℕ × ℤ) := row9chunk0
def row10chunk0 : List (ℕ × ℤ) := [(30,(15)),(29,(143)),(28,(347)),(27,(283)),(26,(88)),(25,(-153)),(24,(-472)),(23,(-322)),(22,(-119)),(21,(93)),(20,(145)),(19,(52)),(18,(6))]
def row10 : List (ℕ × ℤ) := row10chunk0
def row11chunk0 : List (ℕ × ℤ) := [(27,(4)),(26,(60)),(25,(211)),(24,(603)),(23,(695)),(22,(576)),(21,(136)),(20,(-260)),(19,(-335)),(18,(-333)),(17,(-173)),(16,(-29))]
def row11 : List (ℕ × ℤ) := row11chunk0
def row12chunk0 : List (ℕ × ℤ) := [(25,(-15)),(24,(-162)),(23,(-447)),(22,(-700)),(21,(-873)),(20,(-510)),(19,(-74)),(18,(287)),(17,(245)),(16,(166)),(15,(159)),(14,(49))]
def row12 : List (ℕ × ℤ) := row12chunk0
def row13chunk0 : List (ℕ × ℤ) := [(22,(53)),(21,(253)),(20,(256)),(19,(153)),(18,(-63)),(17,(-388)),(16,(-370)),(15,(-175)),(14,(77)),(13,(30)),(12,(-22))]
def row13 : List (ℕ × ℤ) := row13chunk0
def row14chunk0 : List (ℕ × ℤ) := [(19,(-53)),(18,(4)),(17,(386)),(16,(574)),(15,(620)),(14,(560)),(13,(187)),(12,(-74)),(11,(-139)),(10,(-31))]
def row14 : List (ℕ × ℤ) := row14chunk0
def row15chunk0 : List (ℕ × ℤ) := [(16,(-16)),(15,(-274)),(14,(-517)),(13,(-329)),(12,(-241)),(11,(-130)),(10,(46)),(9,(94)),(8,(46))]
def row15 : List (ℕ × ℤ) := row15chunk0
def row16chunk0 : List (ℕ × ℤ) := [(13,(59)),(12,(211)),(11,(76)),(10,(-207)),(9,(-121)),(8,(-73)),(7,(-52)),(6,(-24))]
def row16 : List (ℕ × ℤ) := row16chunk0
def row17chunk0 : List (ℕ × ℤ) := [(10,(-37)),(9,(-20)),(8,(217)),(7,(259)),(6,(103)),(5,(37)),(4,(5))]
def row17 : List (ℕ × ℤ) := row17chunk0
def row18chunk0 : List (ℕ × ℤ) := [(7,(9)),(6,(-59)),(5,(-158)),(4,(-86)),(3,(-19))]
def row18 : List (ℕ × ℤ) := row18chunk0
def row19chunk0 : List (ℕ × ℤ) := [(3,(37)),(2,(41)),(1,(4))]
def row19 : List (ℕ × ℤ) := row19chunk0
def row20chunk0 : List (ℕ × ℤ) := [(0,(-9))]
def row20 : List (ℕ × ℤ) := row20chunk0
def groupChunk0 : List (ℕ × List (ℕ × ℤ)) := [(20,row0),(19,row1),(18,row2),(17,row3),(16,row4),(15,row5),(14,row6),(13,row7),(12,row8),(11,row9),(10,row10),(9,row11),(8,row12),(7,row13),(6,row14),(5,row15),(4,row16),(3,row17),(2,row18),(1,row19),(0,row20)]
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

theorem checkedBox : Recon.SparseBivariateCircuit.boxCheck 48 20 groups = true := by decide
theorem degreeW : symbolicPolynomial.degreeOf 0 ≤ 48 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 48 20 groups checkedBox).1
theorem degreeH : symbolicPolynomial.degreeOf 1 ≤ 20 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 48 20 groups checkedBox).2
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
theorem massPositive : polynomialPositive.eval 1 = 15182 := by
  rw [polynomialPositive,nestedDenote_eval_one]
  decide
#print axioms massPositive
theorem massNegative : polynomialNegative.eval 1 = 15182 := by
  rw [polynomialNegative,nestedDenote_eval_one]
  decide
#print axioms massNegative

end JonesRec.Ore.Check.Ann.A811TargetLeaves.L167
-- END BUNDLED MODULE JonesRec.Ore.Check.Ann.A811TargetLeaves.L167
