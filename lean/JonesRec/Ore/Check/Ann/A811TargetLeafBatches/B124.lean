import JonesRec.Recon.SparseBivariateCircuit

-- BEGIN BUNDLED MODULE JonesRec.Ore.Check.Ann.A811TargetLeaves.L124

/-! Actual scalar-target leaf 124, retained as signed sparse coefficient lists.
Portable input SHA256: bde0f94a4b231bea89b5faa9a9cde8efce4f6a390504257a8f24d6ff5b5242e1
Original square variables: W=v^2,H=N^2; stride 1548, base 2^166.
These are polynomial bindings, not a Jones annihilation assertion. -/
namespace JonesRec.Ore.Check.Ann.A811TargetLeaves.L124
open JonesRec.Recon.SparseHornerPolynomial
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000000

def row0chunk0 : List (ℕ × ℤ) := [(19,(-4))]
def row0 : List (ℕ × ℤ) := row0chunk0
def row1chunk0 : List (ℕ × ℤ) := [(17,(19))]
def row1 : List (ℕ × ℤ) := row1chunk0
def row2chunk0 : List (ℕ × ℤ) := [(15,(-32)),(14,(4))]
def row2 : List (ℕ × ℤ) := row2chunk0
def row3chunk0 : List (ℕ × ℤ) := [(13,(14)),(12,(-19))]
def row3 : List (ℕ × ℤ) := row3chunk0
def row4chunk0 : List (ℕ × ℤ) := [(11,(21)),(10,(32))]
def row4 : List (ℕ × ℤ) := row4chunk0
def row5chunk0 : List (ℕ × ℤ) := [(9,(-30)),(8,(-13))]
def row5 : List (ℕ × ℤ) := row5chunk0
def row6chunk0 : List (ℕ × ℤ) := [(7,(15)),(6,(-22))]
def row6 : List (ℕ × ℤ) := row6chunk0
def row7chunk0 : List (ℕ × ℤ) := [(5,(-3)),(4,(30))]
def row7 : List (ℕ × ℤ) := row7chunk0
def row8chunk0 : List (ℕ × ℤ) := [(2,(-15))]
def row8 : List (ℕ × ℤ) := row8chunk0
def row9chunk0 : List (ℕ × ℤ) := [(0,(3))]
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

theorem checkedBox : Recon.SparseBivariateCircuit.boxCheck 19 9 groups = true := by decide
theorem degreeW : symbolicPolynomial.degreeOf 0 ≤ 19 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 19 9 groups checkedBox).1
theorem degreeH : symbolicPolynomial.degreeOf 1 ≤ 9 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 19 9 groups checkedBox).2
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
theorem massPositive : polynomialPositive.eval 1 = 138 := by
  rw [polynomialPositive,nestedDenote_eval_one]
  decide
#print axioms massPositive
theorem massNegative : polynomialNegative.eval 1 = 138 := by
  rw [polynomialNegative,nestedDenote_eval_one]
  decide
#print axioms massNegative

end JonesRec.Ore.Check.Ann.A811TargetLeaves.L124
-- END BUNDLED MODULE JonesRec.Ore.Check.Ann.A811TargetLeaves.L124

-- BEGIN BUNDLED MODULE JonesRec.Ore.Check.Ann.A811TargetLeaves.L125

/-! Actual scalar-target leaf 125, retained as signed sparse coefficient lists.
Portable input SHA256: bde0f94a4b231bea89b5faa9a9cde8efce4f6a390504257a8f24d6ff5b5242e1
Original square variables: W=v^2,H=N^2; stride 1548, base 2^166.
These are polynomial bindings, not a Jones annihilation assertion. -/
namespace JonesRec.Ore.Check.Ann.A811TargetLeaves.L125
open JonesRec.Recon.SparseHornerPolynomial
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000000

def row0chunk0 : List (ℕ × ℤ) := [(7,(-1))]
def row0 : List (ℕ × ℤ) := row0chunk0
def row1chunk0 : List (ℕ × ℤ) := [(6,(3))]
def row1 : List (ℕ × ℤ) := row1chunk0
def row2chunk0 : List (ℕ × ℤ) := [(5,(-3))]
def row2 : List (ℕ × ℤ) := row2chunk0
def row3chunk0 : List (ℕ × ℤ) := [(4,(1))]
def row3 : List (ℕ × ℤ) := row3chunk0
def groupChunk0 : List (ℕ × List (ℕ × ℤ)) := [(7,row0),(6,row1),(5,row2),(4,row3)]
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

theorem checkedBox : Recon.SparseBivariateCircuit.boxCheck 7 7 groups = true := by decide
theorem degreeW : symbolicPolynomial.degreeOf 0 ≤ 7 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 7 7 groups checkedBox).1
theorem degreeH : symbolicPolynomial.degreeOf 1 ≤ 7 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 7 7 groups checkedBox).2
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
theorem massPositive : polynomialPositive.eval 1 = 4 := by
  rw [polynomialPositive,nestedDenote_eval_one]
  decide
#print axioms massPositive
theorem massNegative : polynomialNegative.eval 1 = 4 := by
  rw [polynomialNegative,nestedDenote_eval_one]
  decide
#print axioms massNegative

end JonesRec.Ore.Check.Ann.A811TargetLeaves.L125
-- END BUNDLED MODULE JonesRec.Ore.Check.Ann.A811TargetLeaves.L125

-- BEGIN BUNDLED MODULE JonesRec.Ore.Check.Ann.A811TargetLeaves.L126

/-! Actual scalar-target leaf 126, retained as signed sparse coefficient lists.
Portable input SHA256: bde0f94a4b231bea89b5faa9a9cde8efce4f6a390504257a8f24d6ff5b5242e1
Original square variables: W=v^2,H=N^2; stride 1548, base 2^166.
These are polynomial bindings, not a Jones annihilation assertion. -/
namespace JonesRec.Ore.Check.Ann.A811TargetLeaves.L126
open JonesRec.Recon.SparseHornerPolynomial
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000000

def row0chunk0 : List (ℕ × ℤ) := [(23,(-4))]
def row0 : List (ℕ × ℤ) := row0chunk0
def row1chunk0 : List (ℕ × ℤ) := [(22,(2)),(21,(12))]
def row1 : List (ℕ × ℤ) := row1chunk0
def row2chunk0 : List (ℕ × ℤ) := [(21,(3)),(19,(-11)),(18,(4))]
def row2 : List (ℕ × ℤ) := row2chunk0
def row3chunk0 : List (ℕ × ℤ) := [(20,(-3)),(19,(-13)),(18,(-18)),(17,(-5)),(16,(-12))]
def row3 : List (ℕ × ℤ) := row3chunk0
def row4chunk0 : List (ℕ × ℤ) := [(18,(6)),(17,(17)),(16,(17)),(15,(13)),(14,(11))]
def row4 : List (ℕ × ℤ) := row4chunk0
def row5chunk0 : List (ℕ × ℤ) := [(17,(3)),(16,(4)),(15,(9)),(14,(22)),(13,(10)),(12,(4))]
def row5 : List (ℕ × ℤ) := row5chunk0
def row6chunk0 : List (ℕ × ℤ) := [(15,(-9)),(14,(-17)),(13,(-30)),(12,(-35)),(11,(-16)),(10,(-13))]
def row6 : List (ℕ × ℤ) := row6chunk0
def row7chunk0 : List (ℕ × ℤ) := [(13,(7)),(12,(4)),(11,(3)),(10,(-1)),(9,(-9)),(8,(8))]
def row7 : List (ℕ × ℤ) := row7chunk0
def row8chunk0 : List (ℕ × ℤ) := [(11,(4)),(10,(19)),(9,(22)),(8,(22)),(7,(18)),(6,(-2))]
def row8 : List (ℕ × ℤ) := row8chunk0
def row9chunk0 : List (ℕ × ℤ) := [(9,(-9)),(8,(-15)),(7,(-7)),(6,(-7)),(5,(-7))]
def row9 : List (ℕ × ℤ) := row9chunk0
def row10chunk0 : List (ℕ × ℤ) := [(7,(5)),(6,(-3)),(5,(-10)),(4,(-4))]
def row10 : List (ℕ × ℤ) := row10chunk0
def row11chunk0 : List (ℕ × ℤ) := [(5,(-1)),(4,(9)),(3,(8)),(2,(2))]
def row11 : List (ℕ × ℤ) := row11chunk0
def row12chunk0 : List (ℕ × ℤ) := [(2,(-5)),(1,(-2))]
def row12 : List (ℕ × ℤ) := row12chunk0
def row13chunk0 : List (ℕ × ℤ) := [(0,(1))]
def row13 : List (ℕ × ℤ) := row13chunk0
def groupChunk0 : List (ℕ × List (ℕ × ℤ)) := [(13,row0),(12,row1),(11,row2),(10,row3),(9,row4),(8,row5),(7,row6),(6,row7),(5,row8),(4,row9),(3,row10),(2,row11),(1,row12),(0,row13)]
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

theorem checkedBox : Recon.SparseBivariateCircuit.boxCheck 23 13 groups = true := by decide
theorem degreeW : symbolicPolynomial.degreeOf 0 ≤ 23 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 23 13 groups checkedBox).1
theorem degreeH : symbolicPolynomial.degreeOf 1 ≤ 13 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 23 13 groups checkedBox).2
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
theorem massPositive : polynomialPositive.eval 1 = 269 := by
  rw [polynomialPositive,nestedDenote_eval_one]
  decide
#print axioms massPositive
theorem massNegative : polynomialNegative.eval 1 = 268 := by
  rw [polynomialNegative,nestedDenote_eval_one]
  decide
#print axioms massNegative

end JonesRec.Ore.Check.Ann.A811TargetLeaves.L126
-- END BUNDLED MODULE JonesRec.Ore.Check.Ann.A811TargetLeaves.L126

-- BEGIN BUNDLED MODULE JonesRec.Ore.Check.Ann.A811TargetLeaves.L127

/-! Actual scalar-target leaf 127, retained as signed sparse coefficient lists.
Portable input SHA256: bde0f94a4b231bea89b5faa9a9cde8efce4f6a390504257a8f24d6ff5b5242e1
Original square variables: W=v^2,H=N^2; stride 1548, base 2^166.
These are polynomial bindings, not a Jones annihilation assertion. -/
namespace JonesRec.Ore.Check.Ann.A811TargetLeaves.L127
open JonesRec.Recon.SparseHornerPolynomial
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000000

def row0chunk0 : List (ℕ × ℤ) := [(25,(4))]
def row0 : List (ℕ × ℤ) := row0chunk0
def row1chunk0 : List (ℕ × ℤ) := [(24,(-6)),(23,(-17))]
def row1 : List (ℕ × ℤ) := row1chunk0
def row2chunk0 : List (ℕ × ℤ) := [(23,(3)),(22,(17)),(21,(26)),(20,(-4))]
def row2 : List (ℕ × ℤ) := row2chunk0
def row3chunk0 : List (ℕ × ℤ) := [(20,(-3)),(19,(-5)),(18,(17))]
def row3 : List (ℕ × ℤ) := row3chunk0
def row4chunk0 : List (ℕ × ℤ) := [(20,(-6)),(19,(-25)),(18,(-41)),(17,(-35)),(16,(-26))]
def row4 : List (ℕ × ℤ) := row4chunk0
def row5chunk0 : List (ℕ × ℤ) := [(18,(15)),(17,(37)),(16,(37)),(15,(27)),(14,(9))]
def row5 : List (ℕ × ℤ) := row5chunk0
def row6chunk0 : List (ℕ × ℤ) := [(17,(3)),(16,(-3)),(15,(11)),(14,(39)),(13,(29)),(12,(19))]
def row6 : List (ℕ × ℤ) := row6chunk0
def row7chunk0 : List (ℕ × ℤ) := [(15,(-9)),(14,(-21)),(13,(-55)),(12,(-64)),(11,(-31)),(10,(-24))]
def row7 : List (ℕ × ℤ) := row7chunk0
def row8chunk0 : List (ℕ × ℤ) := [(13,(7)),(12,(13)),(11,(20)),(9,(-14)),(8,(11))]
def row8 : List (ℕ × ℤ) := row8chunk0
def row9chunk0 : List (ℕ × ℤ) := [(11,(4)),(10,(14)),(9,(25)),(8,(38)),(7,(26)),(6,(-2))]
def row9 : List (ℕ × ℤ) := row9chunk0
def row10chunk0 : List (ℕ × ℤ) := [(9,(-9)),(8,(-14)),(7,(-16)),(6,(-17)),(5,(-9))]
def row10 : List (ℕ × ℤ) := row10chunk0
def row11chunk0 : List (ℕ × ℤ) := [(7,(5)),(6,(-3)),(5,(-5)),(4,(-2))]
def row11 : List (ℕ × ℤ) := row11chunk0
def row12chunk0 : List (ℕ × ℤ) := [(5,(-1)),(4,(9)),(3,(7)),(2,(2))]
def row12 : List (ℕ × ℤ) := row12chunk0
def row13chunk0 : List (ℕ × ℤ) := [(2,(-5)),(1,(-2))]
def row13 : List (ℕ × ℤ) := row13chunk0
def row14chunk0 : List (ℕ × ℤ) := [(0,(1))]
def row14 : List (ℕ × ℤ) := row14chunk0
def groupChunk0 : List (ℕ × List (ℕ × ℤ)) := [(14,row0),(13,row1),(12,row2),(11,row3),(10,row4),(9,row5),(8,row6),(7,row7),(6,row8),(5,row9),(4,row10),(3,row11),(2,row12),(1,row13),(0,row14)]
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

theorem checkedBox : Recon.SparseBivariateCircuit.boxCheck 25 14 groups = true := by decide
theorem degreeW : symbolicPolynomial.degreeOf 0 ≤ 25 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 25 14 groups checkedBox).1
theorem degreeH : symbolicPolynomial.degreeOf 1 ≤ 14 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 25 14 groups checkedBox).2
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
theorem massPositive : polynomialPositive.eval 1 = 475 := by
  rw [polynomialPositive,nestedDenote_eval_one]
  decide
#print axioms massPositive
theorem massNegative : polynomialNegative.eval 1 = 474 := by
  rw [polynomialNegative,nestedDenote_eval_one]
  decide
#print axioms massNegative

end JonesRec.Ore.Check.Ann.A811TargetLeaves.L127
-- END BUNDLED MODULE JonesRec.Ore.Check.Ann.A811TargetLeaves.L127

-- BEGIN BUNDLED MODULE JonesRec.Ore.Check.Ann.A811TargetLeaves.L128

/-! Actual scalar-target leaf 128, retained as signed sparse coefficient lists.
Portable input SHA256: bde0f94a4b231bea89b5faa9a9cde8efce4f6a390504257a8f24d6ff5b5242e1
Original square variables: W=v^2,H=N^2; stride 1548, base 2^166.
These are polynomial bindings, not a Jones annihilation assertion. -/
namespace JonesRec.Ore.Check.Ann.A811TargetLeaves.L128
open JonesRec.Recon.SparseHornerPolynomial
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000000

def row0chunk0 : List (ℕ × ℤ) := [(27,(1))]
def row0 : List (ℕ × ℤ) := row0chunk0
def row1chunk0 : List (ℕ × ℤ) := [(26,(-7)),(25,(-4))]
def row1 : List (ℕ × ℤ) := row1chunk0
def row2chunk0 : List (ℕ × ℤ) := [(25,(13)),(24,(29)),(23,(6)),(22,(-1))]
def row2 : List (ℕ × ℤ) := row2chunk0
def row3chunk0 : List (ℕ × ℤ) := [(24,(-10)),(23,(-39)),(22,(-39)),(21,(4)),(20,(4))]
def row3 : List (ℕ × ℤ) := row3chunk0
def row4chunk0 : List (ℕ × ℤ) := [(23,(3)),(22,(10)),(21,(5)),(20,(-13)),(19,(-34)),(18,(-6))]
def row4 : List (ℕ × ℤ) := row4chunk0
def row5chunk0 : List (ℕ × ℤ) := [(21,(11)),(20,(62)),(19,(103)),(18,(87)),(17,(45)),(16,(2))]
def row5 : List (ℕ × ℤ) := row5chunk0
def row6chunk0 : List (ℕ × ℤ) := [(20,(-6)),(19,(-52)),(18,(-114)),(17,(-94)),(16,(-33)),(15,(3)),(14,(5))]
def row6 : List (ℕ × ℤ) := row6chunk0
def row7chunk0 : List (ℕ × ℤ) := [(18,(8)),(17,(25)),(16,(-23)),(15,(-106)),(14,(-101)),(13,(-46)),(12,(-6))]
def row7 : List (ℕ × ℤ) := row7chunk0
def row8chunk0 : List (ℕ × ℤ) := [(17,(3)),(16,(22)),(15,(83)),(14,(175)),(13,(178)),(12,(77)),(11,(28)),(10,(2))]
def row8 : List (ℕ × ℤ) := row8chunk0
def row9chunk0 : List (ℕ × ℤ) := [(15,(-9)),(14,(-45)),(13,(-83)),(12,(-71)),(11,(9)),(10,(43)),(9,(1))]
def row9 : List (ℕ × ℤ) := row9chunk0
def row10chunk0 : List (ℕ × ℤ) := [(13,(7)),(12,(5)),(11,(-42)),(10,(-103)),(9,(-119)),(8,(-63)),(7,(-4))]
def row10 : List (ℕ × ℤ) := row10chunk0
def row11chunk0 : List (ℕ × ℤ) := [(11,(4)),(10,(41)),(9,(85)),(8,(80)),(7,(45)),(6,(17))]
def row11 : List (ℕ × ℤ) := row11chunk0
def row12chunk0 : List (ℕ × ℤ) := [(9,(-9)),(8,(-31)),(7,(-16)),(6,(20)),(5,(18)),(4,(2))]
def row12 : List (ℕ × ℤ) := row12chunk0
def row13chunk0 : List (ℕ × ℤ) := [(7,(5)),(6,(1)),(5,(-32)),(4,(-38)),(3,(-12))]
def row13 : List (ℕ × ℤ) := row13chunk0
def row14chunk0 : List (ℕ × ℤ) := [(5,(-1)),(4,(9)),(3,(24)),(2,(12))]
def row14 : List (ℕ × ℤ) := row14chunk0
def row15chunk0 : List (ℕ × ℤ) := [(2,(-5)),(1,(-6))]
def row15 : List (ℕ × ℤ) := row15chunk0
def row16chunk0 : List (ℕ × ℤ) := [(0,(1))]
def row16 : List (ℕ × ℤ) := row16chunk0
def groupChunk0 : List (ℕ × List (ℕ × ℤ)) := [(16,row0),(15,row1),(14,row2),(13,row3),(12,row4),(11,row5),(10,row6),(9,row7),(8,row8),(7,row9),(6,row10),(5,row11),(4,row12),(3,row13),(2,row14),(1,row15),(0,row16)]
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

theorem checkedBox : Recon.SparseBivariateCircuit.boxCheck 27 16 groups = true := by decide
theorem degreeW : symbolicPolynomial.degreeOf 0 ≤ 27 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 27 16 groups checkedBox).1
theorem degreeH : symbolicPolynomial.degreeOf 1 ≤ 16 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 27 16 groups checkedBox).2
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
theorem massPositive : polynomialPositive.eval 1 = 1423 := by
  rw [polynomialPositive,nestedDenote_eval_one]
  decide
#print axioms massPositive
theorem massNegative : polynomialNegative.eval 1 = 1423 := by
  rw [polynomialNegative,nestedDenote_eval_one]
  decide
#print axioms massNegative

end JonesRec.Ore.Check.Ann.A811TargetLeaves.L128
-- END BUNDLED MODULE JonesRec.Ore.Check.Ann.A811TargetLeaves.L128

-- BEGIN BUNDLED MODULE JonesRec.Ore.Check.Ann.A811TargetLeaves.L129

/-! Actual scalar-target leaf 129, retained as signed sparse coefficient lists.
Portable input SHA256: bde0f94a4b231bea89b5faa9a9cde8efce4f6a390504257a8f24d6ff5b5242e1
Original square variables: W=v^2,H=N^2; stride 1548, base 2^166.
These are polynomial bindings, not a Jones annihilation assertion. -/
namespace JonesRec.Ore.Check.Ann.A811TargetLeaves.L129
open JonesRec.Recon.SparseHornerPolynomial
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000000

def row0chunk0 : List (ℕ × ℤ) := [(30,(1))]
def row0 : List (ℕ × ℤ) := row0chunk0
def row1chunk0 : List (ℕ × ℤ) := [(29,(-7)),(28,(-4))]
def row1 : List (ℕ × ℤ) := row1chunk0
def row2chunk0 : List (ℕ × ℤ) := [(28,(13)),(27,(28)),(26,(6)),(25,(-1))]
def row2 : List (ℕ × ℤ) := row2chunk0
def row3chunk0 : List (ℕ × ℤ) := [(27,(-10)),(26,(-32)),(25,(-35)),(24,(4)),(23,(4))]
def row3 : List (ℕ × ℤ) := row3chunk0
def row4chunk0 : List (ℕ × ℤ) := [(26,(3)),(25,(-3)),(24,(-24)),(23,(-19)),(22,(-33)),(21,(-6))]
def row4 : List (ℕ × ℤ) := row4chunk0
def row5chunk0 : List (ℕ × ℤ) := [(24,(21)),(23,(101)),(22,(142)),(21,(83)),(20,(41)),(19,(2))]
def row5 : List (ℕ × ℤ) := row5chunk0
def row6chunk0 : List (ℕ × ℤ) := [(23,(-9)),(22,(-62)),(21,(-119)),(20,(-81)),(19,(1)),(18,(9)),(17,(5))]
def row6 : List (ℕ × ℤ) := row6chunk0
def row7chunk0 : List (ℕ × ℤ) := [(21,(-3)),(20,(-37)),(19,(-126)),(18,(-193)),(17,(-146)),(16,(-48)),(15,(-6))]
def row7 : List (ℕ × ℤ) := row7chunk0
def row8chunk0 : List (ℕ × ℤ) := [(20,(9)),(19,(74)),(18,(197)),(17,(269)),(16,(211)),(15,(74)),(14,(23)),(13,(2))]
def row8 : List (ℕ × ℤ) := row8chunk0
def row9chunk0 : List (ℕ × ℤ) := [(18,(-17)),(17,(-70)),(16,(-60)),(15,(35)),(14,(110)),(13,(89)),(12,(7))]
def row9 : List (ℕ × ℤ) := row9chunk0
def row10chunk0 : List (ℕ × ℤ) := [(17,(-3)),(16,(-15)),(15,(-78)),(14,(-217)),(13,(-281)),(12,(-196)),(11,(-91)),(10,(-6))]
def row10 : List (ℕ × ℤ) := row10chunk0
def row11chunk0 : List (ℕ × ℤ) := [(15,(9)),(14,(49)),(13,(124)),(12,(156)),(11,(71)),(10,(2)),(9,(16))]
def row11 : List (ℕ × ℤ) := row11chunk0
def row12chunk0 : List (ℕ × ℤ) := [(13,(-7)),(12,(-14)),(11,(11)),(10,(87)),(9,(139)),(8,(81)),(7,(6))]
def row12 : List (ℕ × ℤ) := row12chunk0
def row13chunk0 : List (ℕ × ℤ) := [(11,(-4)),(10,(-36)),(9,(-84)),(8,(-112)),(7,(-83)),(6,(-29))]
def row13 : List (ℕ × ℤ) := row13chunk0
def row14chunk0 : List (ℕ × ℤ) := [(9,(9)),(8,(30)),(7,(25)),(6,(4)),(5,(-6)),(4,(-2))]
def row14 : List (ℕ × ℤ) := row14chunk0
def row15chunk0 : List (ℕ × ℤ) := [(7,(-5)),(6,(-1)),(5,(27)),(4,(32)),(3,(12))]
def row15 : List (ℕ × ℤ) := row15chunk0
def row16chunk0 : List (ℕ × ℤ) := [(5,(1)),(4,(-9)),(3,(-23)),(2,(-12))]
def row16 : List (ℕ × ℤ) := row16chunk0
def row17chunk0 : List (ℕ × ℤ) := [(2,(5)),(1,(6))]
def row17 : List (ℕ × ℤ) := row17chunk0
def row18chunk0 : List (ℕ × ℤ) := [(0,(-1))]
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

theorem checkedBox : Recon.SparseBivariateCircuit.boxCheck 30 18 groups = true := by decide
theorem degreeW : symbolicPolynomial.degreeOf 0 ≤ 30 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 30 18 groups checkedBox).1
theorem degreeH : symbolicPolynomial.degreeOf 1 ≤ 18 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 30 18 groups checkedBox).2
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
theorem massPositive : polynomialPositive.eval 1 = 2466 := by
  rw [polynomialPositive,nestedDenote_eval_one]
  decide
#print axioms massPositive
theorem massNegative : polynomialNegative.eval 1 = 2466 := by
  rw [polynomialNegative,nestedDenote_eval_one]
  decide
#print axioms massNegative

end JonesRec.Ore.Check.Ann.A811TargetLeaves.L129
-- END BUNDLED MODULE JonesRec.Ore.Check.Ann.A811TargetLeaves.L129

-- BEGIN BUNDLED MODULE JonesRec.Ore.Check.Ann.A811TargetLeaves.L130

/-! Actual scalar-target leaf 130, retained as signed sparse coefficient lists.
Portable input SHA256: bde0f94a4b231bea89b5faa9a9cde8efce4f6a390504257a8f24d6ff5b5242e1
Original square variables: W=v^2,H=N^2; stride 1548, base 2^166.
These are polynomial bindings, not a Jones annihilation assertion. -/
namespace JonesRec.Ore.Check.Ann.A811TargetLeaves.L130
open JonesRec.Recon.SparseHornerPolynomial
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000000

def row0chunk0 : List (ℕ × ℤ) := [(26,(4))]
def row0 : List (ℕ × ℤ) := row0chunk0
def row1chunk0 : List (ℕ × ℤ) := [(25,(-11)),(24,(-20))]
def row1 : List (ℕ × ℤ) := row1chunk0
def row2chunk0 : List (ℕ × ℤ) := [(24,(12)),(23,(53)),(22,(35)),(21,(-4))]
def row2 : List (ℕ × ℤ) := row2chunk0
def row3chunk0 : List (ℕ × ℤ) := [(23,(-6)),(22,(-60)),(21,(-75)),(20,(-8)),(19,(20))]
def row3 : List (ℕ × ℤ) := row3chunk0
def row4chunk0 : List (ℕ × ℤ) := [(22,(1)),(21,(32)),(20,(70)),(19,(3)),(18,(-73)),(17,(-35))]
def row4 : List (ℕ × ℤ) := row4chunk0
def row5chunk0 : List (ℕ × ℤ) := [(20,(-5)),(19,(-16)),(18,(28)),(17,(116)),(16,(109)),(15,(18))]
def row5 : List (ℕ × ℤ) := row5chunk0
def row6chunk0 : List (ℕ × ℤ) := [(19,(-1)),(18,(-18)),(17,(-82)),(16,(-114)),(15,(-128)),(14,(-32)),(13,(22))]
def row6 : List (ℕ × ℤ) := row6chunk0
def row7chunk0 : List (ℕ × ℤ) := [(17,(11)),(16,(72)),(15,(109)),(14,(58)),(13,(5)),(12,(-55)),(11,(-34))]
def row7 : List (ℕ × ℤ) := row7chunk0
def row8chunk0 : List (ℕ × ℤ) := [(15,(-26)),(14,(-60)),(13,(20)),(12,(81)),(11,(75)),(10,(59)),(9,(18))]
def row8 : List (ℕ × ℤ) := row8chunk0
def row9chunk0 : List (ℕ × ℤ) := [(13,(17)),(12,(-38)),(11,(-144)),(10,(-108)),(9,(-42)),(8,(-27)),(7,(-4))]
def row9 : List (ℕ × ℤ) := row9chunk0
def row10chunk0 : List (ℕ × ℤ) := [(11,(13)),(10,(96)),(9,(108)),(8,(-2)),(6,(9))]
def row10 : List (ℕ × ℤ) := row10chunk0
def row11chunk0 : List (ℕ × ℤ) := [(9,(-25)),(8,(-57)),(7,(17)),(6,(72)),(5,(4)),(4,(-2))]
def row11 : List (ℕ × ℤ) := row11chunk0
def row12chunk0 : List (ℕ × ℤ) := [(7,(14)),(6,(-5)),(5,(-70)),(4,(-47))]
def row12 : List (ℕ × ℤ) := row12chunk0
def row13chunk0 : List (ℕ × ℤ) := [(5,(-3)),(4,(25)),(3,(40)),(2,(10))]
def row13 : List (ℕ × ℤ) := row13chunk0
def row14chunk0 : List (ℕ × ℤ) := [(2,(-14)),(1,(-8))]
def row14 : List (ℕ × ℤ) := row14chunk0
def row15chunk0 : List (ℕ × ℤ) := [(0,(3))]
def row15 : List (ℕ × ℤ) := row15chunk0
def groupChunk0 : List (ℕ × List (ℕ × ℤ)) := [(15,row0),(14,row1),(13,row2),(12,row3),(11,row4),(10,row5),(9,row6),(8,row7),(7,row8),(6,row9),(5,row10),(4,row11),(3,row12),(2,row13),(1,row14),(0,row15)]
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

theorem checkedBox : Recon.SparseBivariateCircuit.boxCheck 26 15 groups = true := by decide
theorem degreeW : symbolicPolynomial.degreeOf 0 ≤ 26 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 26 15 groups checkedBox).1
theorem degreeH : symbolicPolynomial.degreeOf 1 ≤ 15 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 26 15 groups checkedBox).2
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
theorem massPositive : polynomialPositive.eval 1 = 1459 := by
  rw [polynomialPositive,nestedDenote_eval_one]
  decide
#print axioms massPositive
theorem massNegative : polynomialNegative.eval 1 = 1459 := by
  rw [polynomialNegative,nestedDenote_eval_one]
  decide
#print axioms massNegative

end JonesRec.Ore.Check.Ann.A811TargetLeaves.L130
-- END BUNDLED MODULE JonesRec.Ore.Check.Ann.A811TargetLeaves.L130

-- BEGIN BUNDLED MODULE JonesRec.Ore.Check.Ann.A811TargetLeaves.L131

/-! Actual scalar-target leaf 131, retained as signed sparse coefficient lists.
Portable input SHA256: bde0f94a4b231bea89b5faa9a9cde8efce4f6a390504257a8f24d6ff5b5242e1
Original square variables: W=v^2,H=N^2; stride 1548, base 2^166.
These are polynomial bindings, not a Jones annihilation assertion. -/
namespace JonesRec.Ore.Check.Ann.A811TargetLeaves.L131
open JonesRec.Recon.SparseHornerPolynomial
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000000

def row0chunk0 : List (ℕ × ℤ) := [(28,(3))]
def row0 : List (ℕ × ℤ) := row0chunk0
def row1chunk0 : List (ℕ × ℤ) := [(27,(-7)),(26,(-16))]
def row1 : List (ℕ × ℤ) := row1chunk0
def row2chunk0 : List (ℕ × ℤ) := [(26,(6)),(25,(29)),(24,(33)),(23,(-3))]
def row2 : List (ℕ × ℤ) := row2chunk0
def row3chunk0 : List (ℕ × ℤ) := [(25,(-2)),(24,(-18)),(23,(-42)),(22,(-21)),(21,(16))]
def row3 : List (ℕ × ℤ) := row3chunk0
def row4chunk0 : List (ℕ × ℤ) := [(23,(3)),(22,(24)),(21,(10)),(20,(-34)),(19,(-33))]
def row4 : List (ℕ × ℤ) := row4chunk0
def row5chunk0 : List (ℕ × ℤ) := [(22,(1)),(21,(-10)),(20,(-22)),(19,(36)),(18,(73)),(17,(27))]
def row5 : List (ℕ × ℤ) := row5chunk0
def row6chunk0 : List (ℕ × ℤ) := [(20,(2)),(19,(14)),(18,(11)),(17,(-48)),(16,(-42)),(15,(7))]
def row6 : List (ℕ × ℤ) := row6chunk0
def row7chunk0 : List (ℕ × ℤ) := [(19,(1)),(18,(9)),(17,(30)),(16,(26)),(15,(44)),(14,(-8)),(13,(-32))]
def row7 : List (ℕ × ℤ) := row7chunk0
def row8chunk0 : List (ℕ × ℤ) := [(17,(-11)),(16,(-53)),(15,(-73)),(14,(-52)),(13,(-31)),(12,(23)),(11,(27))]
def row8 : List (ℕ × ℤ) := row8chunk0
def row9chunk0 : List (ℕ × ℤ) := [(15,(26)),(14,(56)),(13,(11)),(12,(-5)),(11,(-9)),(10,(-21)),(9,(-11))]
def row9 : List (ℕ × ℤ) := row9chunk0
def row10chunk0 : List (ℕ × ℤ) := [(13,(-17)),(12,(25)),(11,(97)),(10,(65)),(9,(38)),(8,(17)),(7,(2))]
def row10 : List (ℕ × ℤ) := row10chunk0
def row11chunk0 : List (ℕ × ℤ) := [(11,(-13)),(10,(-85)),(9,(-96)),(8,(-20)),(7,(-26)),(6,(-9))]
def row11 : List (ℕ × ℤ) := row11chunk0
def row12chunk0 : List (ℕ × ℤ) := [(9,(25)),(8,(54)),(7,(-4)),(6,(-44)),(5,(6)),(4,(2))]
def row12 : List (ℕ × ℤ) := row12chunk0
def row13chunk0 : List (ℕ × ℤ) := [(7,(-14)),(6,(5)),(5,(59)),(4,(39))]
def row13 : List (ℕ × ℤ) := row13chunk0
def row14chunk0 : List (ℕ × ℤ) := [(5,(3)),(4,(-25)),(3,(-37)),(2,(-10))]
def row14 : List (ℕ × ℤ) := row14chunk0
def row15chunk0 : List (ℕ × ℤ) := [(2,(14)),(1,(8))]
def row15 : List (ℕ × ℤ) := row15chunk0
def row16chunk0 : List (ℕ × ℤ) := [(0,(-3))]
def row16 : List (ℕ × ℤ) := row16chunk0
def groupChunk0 : List (ℕ × List (ℕ × ℤ)) := [(16,row0),(15,row1),(14,row2),(13,row3),(12,row4),(11,row5),(10,row6),(9,row7),(8,row8),(7,row9),(6,row10),(5,row11),(4,row12),(3,row13),(2,row14),(1,row15),(0,row16)]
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

theorem checkedBox : Recon.SparseBivariateCircuit.boxCheck 28 16 groups = true := by decide
theorem degreeW : symbolicPolynomial.degreeOf 0 ≤ 28 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 28 16 groups checkedBox).1
theorem degreeH : symbolicPolynomial.degreeOf 1 ≤ 16 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 28 16 groups checkedBox).2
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
theorem massPositive : polynomialPositive.eval 1 = 1007 := by
  rw [polynomialPositive,nestedDenote_eval_one]
  decide
#print axioms massPositive
theorem massNegative : polynomialNegative.eval 1 = 1007 := by
  rw [polynomialNegative,nestedDenote_eval_one]
  decide
#print axioms massNegative

end JonesRec.Ore.Check.Ann.A811TargetLeaves.L131
-- END BUNDLED MODULE JonesRec.Ore.Check.Ann.A811TargetLeaves.L131
