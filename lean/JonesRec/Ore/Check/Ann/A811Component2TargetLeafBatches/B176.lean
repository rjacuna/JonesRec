import JonesRec.Recon.SparseBivariateCircuit

-- BEGIN BUNDLED MODULE JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L176

/-! Actual scalar-target leaf 176, retained as signed sparse coefficient lists.
Portable input SHA256: 4a6fe0c7cbb5ad567100db0533298ad263b7280f7e96dfa5e8ff859a541c2291
Original square variables: W=v^2,H=N^2; stride 1553, base 2^167.
These are polynomial bindings, not a Jones annihilation assertion. -/
namespace JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L176
open JonesRec.Recon.SparseHornerPolynomial
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000000

def row0chunk0 : List (ℕ × ℤ) := [(20,(-4))]
def row0 : List (ℕ × ℤ) := row0chunk0
def row1chunk0 : List (ℕ × ℤ) := [(19,(4)),(18,(15))]
def row1 : List (ℕ × ℤ) := row1chunk0
def row2chunk0 : List (ℕ × ℤ) := [(17,(-19)),(16,(-17)),(15,(4))]
def row2 : List (ℕ × ℤ) := row2chunk0
def row3chunk0 : List (ℕ × ℤ) := [(15,(32)),(14,(-7)),(13,(-15))]
def row3 : List (ℕ × ℤ) := row3chunk0
def row4chunk0 : List (ℕ × ℤ) := [(13,(-14)),(12,(37)),(11,(17))]
def row4 : List (ℕ × ℤ) := row4chunk0
def row5chunk0 : List (ℕ × ℤ) := [(11,(-21)),(10,(-44)),(9,(4))]
def row5 : List (ℕ × ℤ) := row5chunk0
def row6chunk0 : List (ℕ × ℤ) := [(9,(30)),(8,(16)),(7,(-18))]
def row6 : List (ℕ × ℤ) := row6chunk0
def row7chunk0 : List (ℕ × ℤ) := [(7,(-15)),(6,(22)),(5,(12))]
def row7 : List (ℕ × ℤ) := row7chunk0
def row8chunk0 : List (ℕ × ℤ) := [(5,(3)),(4,(-30)),(3,(-3))]
def row8 : List (ℕ × ℤ) := row8chunk0
def row9chunk0 : List (ℕ × ℤ) := [(2,(15))]
def row9 : List (ℕ × ℤ) := row9chunk0
def row10chunk0 : List (ℕ × ℤ) := [(0,(-3))]
def row10 : List (ℕ × ℤ) := row10chunk0
def groupChunk0 : List (ℕ × List (ℕ × ℤ)) := [(10,row0),(9,row1),(8,row2),(7,row3),(6,row4),(5,row5),(4,row6),(3,row7),(2,row8),(1,row9),(0,row10)]
def groups : List (ℕ × List (ℕ × ℤ)) := groupChunk0
#check groups
def positive : List (ℕ × List (ℕ × ℕ)) := positiveGroups groups
def negative : List (ℕ × List (ℕ × ℕ)) := negativeGroups groups
noncomputable def symbolicPolynomial : MvPolynomial (Fin 2) ℤ :=
  Recon.SparseBivariateCircuit.denote groups
noncomputable def polynomialPositive : Polynomial ℕ := nestedDenote 1553 positive
noncomputable def polynomialNegative : Polynomial ℕ := nestedDenote 1553 negative
def packedPositive : ℕ := nestedPowerEval 167 1553 positive
def packedNegative : ℕ := nestedPowerEval 167 1553 negative

theorem checkedBox : Recon.SparseBivariateCircuit.boxCheck 20 10 groups = true := by decide
theorem degreeW : symbolicPolynomial.degreeOf 0 ≤ 20 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 20 10 groups checkedBox).1
theorem degreeH : symbolicPolynomial.degreeOf 1 ≤ 10 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 20 10 groups checkedBox).2
theorem symbolicPacked : Recon.PolynomialCircuit.pack 2 1552 symbolicPolynomial = nestedDenote 1553 groups :=
  Recon.SparseBivariateCircuit.pack_denote 1552 groups

theorem signed_binding : nestedDenote 1553 groups =
    polynomialPositive.map (Nat.castRingHom ℤ) - polynomialNegative.map (Nat.castRingHom ℤ) :=
  nestedDenote_signed_split 1553 groups
#print axioms signed_binding

theorem packedPositive_binding : packedPositive = polynomialPositive.eval (2^167) :=
  nestedPowerEval_correct_of_check 167 1553 positive (by decide)
#print axioms packedPositive_binding
theorem packedNegative_binding : packedNegative = polynomialNegative.eval (2^167) :=
  nestedPowerEval_correct_of_check 167 1553 negative (by decide)
#print axioms packedNegative_binding
theorem massPositive : polynomialPositive.eval 1 = 211 := by
  rw [polynomialPositive,nestedDenote_eval_one]
  decide
#print axioms massPositive
theorem massNegative : polynomialNegative.eval 1 = 210 := by
  rw [polynomialNegative,nestedDenote_eval_one]
  decide
#print axioms massNegative

end JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L176
-- END BUNDLED MODULE JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L176

-- BEGIN BUNDLED MODULE JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L177

/-! Actual scalar-target leaf 177, retained as signed sparse coefficient lists.
Portable input SHA256: 4a6fe0c7cbb5ad567100db0533298ad263b7280f7e96dfa5e8ff859a541c2291
Original square variables: W=v^2,H=N^2; stride 1553, base 2^167.
These are polynomial bindings, not a Jones annihilation assertion. -/
namespace JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L177
open JonesRec.Recon.SparseHornerPolynomial
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000000

def row0chunk0 : List (ℕ × ℤ) := [(19,(4))]
def row0 : List (ℕ × ℤ) := row0chunk0
def row1chunk0 : List (ℕ × ℤ) := [(17,(-19))]
def row1 : List (ℕ × ℤ) := row1chunk0
def row2chunk0 : List (ℕ × ℤ) := [(15,(32)),(14,(-4))]
def row2 : List (ℕ × ℤ) := row2chunk0
def row3chunk0 : List (ℕ × ℤ) := [(13,(-14)),(12,(19))]
def row3 : List (ℕ × ℤ) := row3chunk0
def row4chunk0 : List (ℕ × ℤ) := [(11,(-21)),(10,(-32))]
def row4 : List (ℕ × ℤ) := row4chunk0
def row5chunk0 : List (ℕ × ℤ) := [(9,(30)),(8,(13))]
def row5 : List (ℕ × ℤ) := row5chunk0
def row6chunk0 : List (ℕ × ℤ) := [(7,(-15)),(6,(22))]
def row6 : List (ℕ × ℤ) := row6chunk0
def row7chunk0 : List (ℕ × ℤ) := [(5,(3)),(4,(-30))]
def row7 : List (ℕ × ℤ) := row7chunk0
def row8chunk0 : List (ℕ × ℤ) := [(2,(15))]
def row8 : List (ℕ × ℤ) := row8chunk0
def row9chunk0 : List (ℕ × ℤ) := [(0,(-3))]
def row9 : List (ℕ × ℤ) := row9chunk0
def groupChunk0 : List (ℕ × List (ℕ × ℤ)) := [(9,row0),(8,row1),(7,row2),(6,row3),(5,row4),(4,row5),(3,row6),(2,row7),(1,row8),(0,row9)]
def groups : List (ℕ × List (ℕ × ℤ)) := groupChunk0
#check groups
def positive : List (ℕ × List (ℕ × ℕ)) := positiveGroups groups
def negative : List (ℕ × List (ℕ × ℕ)) := negativeGroups groups
noncomputable def symbolicPolynomial : MvPolynomial (Fin 2) ℤ :=
  Recon.SparseBivariateCircuit.denote groups
noncomputable def polynomialPositive : Polynomial ℕ := nestedDenote 1553 positive
noncomputable def polynomialNegative : Polynomial ℕ := nestedDenote 1553 negative
def packedPositive : ℕ := nestedPowerEval 167 1553 positive
def packedNegative : ℕ := nestedPowerEval 167 1553 negative

theorem checkedBox : Recon.SparseBivariateCircuit.boxCheck 19 9 groups = true := by decide
theorem degreeW : symbolicPolynomial.degreeOf 0 ≤ 19 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 19 9 groups checkedBox).1
theorem degreeH : symbolicPolynomial.degreeOf 1 ≤ 9 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 19 9 groups checkedBox).2
theorem symbolicPacked : Recon.PolynomialCircuit.pack 2 1552 symbolicPolynomial = nestedDenote 1553 groups :=
  Recon.SparseBivariateCircuit.pack_denote 1552 groups

theorem signed_binding : nestedDenote 1553 groups =
    polynomialPositive.map (Nat.castRingHom ℤ) - polynomialNegative.map (Nat.castRingHom ℤ) :=
  nestedDenote_signed_split 1553 groups
#print axioms signed_binding

theorem packedPositive_binding : packedPositive = polynomialPositive.eval (2^167) :=
  nestedPowerEval_correct_of_check 167 1553 positive (by decide)
#print axioms packedPositive_binding
theorem packedNegative_binding : packedNegative = polynomialNegative.eval (2^167) :=
  nestedPowerEval_correct_of_check 167 1553 negative (by decide)
#print axioms packedNegative_binding
theorem massPositive : polynomialPositive.eval 1 = 138 := by
  rw [polynomialPositive,nestedDenote_eval_one]
  decide
#print axioms massPositive
theorem massNegative : polynomialNegative.eval 1 = 138 := by
  rw [polynomialNegative,nestedDenote_eval_one]
  decide
#print axioms massNegative

end JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L177
-- END BUNDLED MODULE JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L177

-- BEGIN BUNDLED MODULE JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L178

/-! Actual scalar-target leaf 178, retained as signed sparse coefficient lists.
Portable input SHA256: 4a6fe0c7cbb5ad567100db0533298ad263b7280f7e96dfa5e8ff859a541c2291
Original square variables: W=v^2,H=N^2; stride 1553, base 2^167.
These are polynomial bindings, not a Jones annihilation assertion. -/
namespace JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L178
open JonesRec.Recon.SparseHornerPolynomial
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000000

def row0chunk0 : List (ℕ × ℤ) := [(25,(-3)),(24,(4))]
def row0 : List (ℕ × ℤ) := row0chunk0
def row1chunk0 : List (ℕ × ℤ) := [(24,(3)),(23,(7)),(22,(-12)),(21,(1))]
def row1 : List (ℕ × ℤ) := row1chunk0
def row2chunk0 : List (ℕ × ℤ) := [(22,(-4)),(21,(-2)),(20,(8)),(19,(-7))]
def row2 : List (ℕ × ℤ) := row2chunk0
def row3chunk0 : List (ℕ × ℤ) := [(21,(-3)),(20,(-14)),(19,(-4)),(18,(13)),(17,(14)),(16,(-1))]
def row3 : List (ℕ × ℤ) := row3chunk0
def row4chunk0 : List (ℕ × ℤ) := [(19,(9)),(18,(31)),(17,(-11)),(16,(-21)),(15,(-2)),(14,(3))]
def row4 : List (ℕ × ℤ) := row4chunk0
def row5chunk0 : List (ℕ × ℤ) := [(17,(-4)),(15,(34)),(14,(-2)),(13,(-24)),(12,(-1))]
def row5 : List (ℕ × ℤ) := row5chunk0
def row6chunk0 : List (ℕ × ℤ) := [(15,(-13)),(14,(-45)),(13,(-24)),(12,(30)),(11,(20)),(10,(-3))]
def row6 : List (ℕ × ℤ) := row6chunk0
def row7chunk0 : List (ℕ × ℤ) := [(13,(16)),(12,(28)),(11,(-23)),(10,(-22)),(9,(5)),(8,(3))]
def row7 : List (ℕ × ℤ) := row7chunk0
def row8chunk0 : List (ℕ × ℤ) := [(11,(-1)),(10,(20)),(9,(49)),(8,(-10)),(7,(-14)),(6,(-1))]
def row8 : List (ℕ × ℤ) := row8chunk0
def row9chunk0 : List (ℕ × ℤ) := [(9,(-8)),(8,(-26)),(7,(-24)),(6,(24)),(5,(7))]
def row9 : List (ℕ × ℤ) := row9chunk0
def row10chunk0 : List (ℕ × ℤ) := [(7,(5)),(6,(3)),(5,(-6)),(4,(-14)),(3,(-1))]
def row10 : List (ℕ × ℤ) := row10chunk0
def row11chunk0 : List (ℕ × ℤ) := [(5,(-1)),(4,(8)),(3,(10)),(2,(3))]
def row11 : List (ℕ × ℤ) := row11chunk0
def row12chunk0 : List (ℕ × ℤ) := [(2,(-5)),(1,(-3))]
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
noncomputable def polynomialPositive : Polynomial ℕ := nestedDenote 1553 positive
noncomputable def polynomialNegative : Polynomial ℕ := nestedDenote 1553 negative
def packedPositive : ℕ := nestedPowerEval 167 1553 positive
def packedNegative : ℕ := nestedPowerEval 167 1553 negative

theorem checkedBox : Recon.SparseBivariateCircuit.boxCheck 25 13 groups = true := by decide
theorem degreeW : symbolicPolynomial.degreeOf 0 ≤ 25 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 25 13 groups checkedBox).1
theorem degreeH : symbolicPolynomial.degreeOf 1 ≤ 13 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 25 13 groups checkedBox).2
theorem symbolicPacked : Recon.PolynomialCircuit.pack 2 1552 symbolicPolynomial = nestedDenote 1553 groups :=
  Recon.SparseBivariateCircuit.pack_denote 1552 groups

theorem signed_binding : nestedDenote 1553 groups =
    polynomialPositive.map (Nat.castRingHom ℤ) - polynomialNegative.map (Nat.castRingHom ℤ) :=
  nestedDenote_signed_split 1553 groups
#print axioms signed_binding

theorem packedPositive_binding : packedPositive = polynomialPositive.eval (2^167) :=
  nestedPowerEval_correct_of_check 167 1553 positive (by decide)
#print axioms packedPositive_binding
theorem packedNegative_binding : packedNegative = polynomialNegative.eval (2^167) :=
  nestedPowerEval_correct_of_check 167 1553 negative (by decide)
#print axioms packedNegative_binding
theorem massPositive : polynomialPositive.eval 1 = 359 := by
  rw [polynomialPositive,nestedDenote_eval_one]
  decide
#print axioms massPositive
theorem massNegative : polynomialNegative.eval 1 = 359 := by
  rw [polynomialNegative,nestedDenote_eval_one]
  decide
#print axioms massNegative

end JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L178
-- END BUNDLED MODULE JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L178

-- BEGIN BUNDLED MODULE JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L179

/-! Actual scalar-target leaf 179, retained as signed sparse coefficient lists.
Portable input SHA256: 4a6fe0c7cbb5ad567100db0533298ad263b7280f7e96dfa5e8ff859a541c2291
Original square variables: W=v^2,H=N^2; stride 1553, base 2^167.
These are polynomial bindings, not a Jones annihilation assertion. -/
namespace JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L179
open JonesRec.Recon.SparseHornerPolynomial
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000000

def row0chunk0 : List (ℕ × ℤ) := [(28,(3))]
def row0 : List (ℕ × ℤ) := row0chunk0
def row1chunk0 : List (ℕ × ℤ) := [(27,(-3)),(26,(-15))]
def row1 : List (ℕ × ℤ) := row1chunk0
def row2chunk0 : List (ℕ × ℤ) := [(25,(5)),(24,(27)),(23,(-3))]
def row2 : List (ℕ × ℤ) := row2chunk0
def row3chunk0 : List (ℕ × ℤ) := [(24,(6)),(23,(15)),(22,(-12)),(21,(15))]
def row3 : List (ℕ × ℤ) := row3chunk0
def row4chunk0 : List (ℕ × ℤ) := [(22,(-16)),(21,(-44)),(20,(-21)),(19,(-27))]
def row4 : List (ℕ × ℤ) := row4chunk0
def row5chunk0 : List (ℕ × ℤ) := [(21,(-3)),(20,(-1)),(19,(23)),(18,(15)),(17,(14))]
def row5 : List (ℕ × ℤ) := row5chunk0
def row6chunk0 : List (ℕ × ℤ) := [(19,(9)),(18,(37)),(17,(29)),(16,(26)),(15,(17))]
def row6 : List (ℕ × ℤ) := row6chunk0
def row7chunk0 : List (ℕ × ℤ) := [(17,(-4)),(16,(-20)),(15,(-21)),(14,(-25)),(13,(-30))]
def row7 : List (ℕ × ℤ) := row7chunk0
def row8chunk0 : List (ℕ × ℤ) := [(15,(-13)),(14,(-35)),(13,(-22)),(12,(-9)),(11,(18))]
def row8 : List (ℕ × ℤ) := row8chunk0
def row9chunk0 : List (ℕ × ℤ) := [(13,(16)),(12,(31)),(11,(4)),(10,(20)),(9,(-1))]
def row9 : List (ℕ × ℤ) := row9chunk0
def row10chunk0 : List (ℕ × ℤ) := [(11,(-1)),(10,(16)),(9,(37)),(8,(-19)),(7,(-6))]
def row10 : List (ℕ × ℤ) := row10chunk0
def row11chunk0 : List (ℕ × ℤ) := [(9,(-8)),(8,(-25)),(7,(-27)),(6,(18)),(5,(4))]
def row11 : List (ℕ × ℤ) := row11chunk0
def row12chunk0 : List (ℕ × ℤ) := [(7,(5)),(6,(3)),(5,(-2)),(4,(-11)),(3,(-1))]
def row12 : List (ℕ × ℤ) := row12chunk0
def row13chunk0 : List (ℕ × ℤ) := [(5,(-1)),(4,(8)),(3,(9)),(2,(3))]
def row13 : List (ℕ × ℤ) := row13chunk0
def row14chunk0 : List (ℕ × ℤ) := [(2,(-5)),(1,(-3))]
def row14 : List (ℕ × ℤ) := row14chunk0
def row15chunk0 : List (ℕ × ℤ) := [(0,(1))]
def row15 : List (ℕ × ℤ) := row15chunk0
def groupChunk0 : List (ℕ × List (ℕ × ℤ)) := [(15,row0),(14,row1),(13,row2),(12,row3),(11,row4),(10,row5),(9,row6),(8,row7),(7,row8),(6,row9),(5,row10),(4,row11),(3,row12),(2,row13),(1,row14),(0,row15)]
def groups : List (ℕ × List (ℕ × ℤ)) := groupChunk0
#check groups
def positive : List (ℕ × List (ℕ × ℕ)) := positiveGroups groups
def negative : List (ℕ × List (ℕ × ℕ)) := negativeGroups groups
noncomputable def symbolicPolynomial : MvPolynomial (Fin 2) ℤ :=
  Recon.SparseBivariateCircuit.denote groups
noncomputable def polynomialPositive : Polynomial ℕ := nestedDenote 1553 positive
noncomputable def polynomialNegative : Polynomial ℕ := nestedDenote 1553 negative
def packedPositive : ℕ := nestedPowerEval 167 1553 positive
def packedNegative : ℕ := nestedPowerEval 167 1553 negative

theorem checkedBox : Recon.SparseBivariateCircuit.boxCheck 28 15 groups = true := by decide
theorem degreeW : symbolicPolynomial.degreeOf 0 ≤ 28 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 28 15 groups checkedBox).1
theorem degreeH : symbolicPolynomial.degreeOf 1 ≤ 15 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 28 15 groups checkedBox).2
theorem symbolicPacked : Recon.PolynomialCircuit.pack 2 1552 symbolicPolynomial = nestedDenote 1553 groups :=
  Recon.SparseBivariateCircuit.pack_denote 1552 groups

theorem signed_binding : nestedDenote 1553 groups =
    polynomialPositive.map (Nat.castRingHom ℤ) - polynomialNegative.map (Nat.castRingHom ℤ) :=
  nestedDenote_signed_split 1553 groups
#print axioms signed_binding

theorem packedPositive_binding : packedPositive = polynomialPositive.eval (2^167) :=
  nestedPowerEval_correct_of_check 167 1553 positive (by decide)
#print axioms packedPositive_binding
theorem packedNegative_binding : packedNegative = polynomialNegative.eval (2^167) :=
  nestedPowerEval_correct_of_check 167 1553 negative (by decide)
#print axioms packedNegative_binding
theorem massPositive : polynomialPositive.eval 1 = 434 := by
  rw [polynomialPositive,nestedDenote_eval_one]
  decide
#print axioms massPositive
theorem massNegative : polynomialNegative.eval 1 = 434 := by
  rw [polynomialNegative,nestedDenote_eval_one]
  decide
#print axioms massNegative

end JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L179
-- END BUNDLED MODULE JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L179

-- BEGIN BUNDLED MODULE JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L180

/-! Actual scalar-target leaf 180, retained as signed sparse coefficient lists.
Portable input SHA256: 4a6fe0c7cbb5ad567100db0533298ad263b7280f7e96dfa5e8ff859a541c2291
Original square variables: W=v^2,H=N^2; stride 1553, base 2^167.
These are polynomial bindings, not a Jones annihilation assertion. -/
namespace JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L180
open JonesRec.Recon.SparseHornerPolynomial
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000000

def row0chunk0 : List (ℕ × ℤ) := [(25,(-4))]
def row0 : List (ℕ × ℤ) := row0chunk0
def row1chunk0 : List (ℕ × ℤ) := [(24,(4)),(23,(16)),(22,(-1))]
def row1 : List (ℕ × ℤ) := row1chunk0
def row2chunk0 : List (ℕ × ℤ) := [(22,(-17)),(21,(-18)),(20,(8))]
def row2 : List (ℕ × ℤ) := row2chunk0
def row3chunk0 : List (ℕ × ℤ) := [(21,(-3)),(20,(23)),(19,(-15)),(18,(-21)),(17,(1))]
def row3 : List (ℕ × ℤ) := row3chunk0
def row4chunk0 : List (ℕ × ℤ) := [(19,(15)),(18,(3)),(17,(55)),(16,(17)),(15,(-4))]
def row4 : List (ℕ × ℤ) := row4chunk0
def row5chunk0 : List (ℕ × ℤ) := [(17,(-28)),(16,(-35)),(15,(-43)),(14,(18)),(13,(4))]
def row5 : List (ℕ × ℤ) := row5chunk0
def row6chunk0 : List (ℕ × ℤ) := [(15,(19)),(14,(17)),(13,(-16)),(12,(-40)),(11,(2))]
def row6 : List (ℕ × ℤ) := row6chunk0
def row7chunk0 : List (ℕ × ℤ) := [(13,(10)),(12,(31)),(11,(54)),(10,(17)),(9,(-6))]
def row7 : List (ℕ × ℤ) := row7chunk0
def row8chunk0 : List (ℕ × ℤ) := [(11,(-27)),(10,(-36)),(9,(-35)),(8,(13)),(7,(4))]
def row8 : List (ℕ × ℤ) := row8chunk0
def row9chunk0 : List (ℕ × ℤ) := [(9,(20)),(8,(-2)),(7,(-4)),(6,(-17)),(5,(-1))]
def row9 : List (ℕ × ℤ) := row9chunk0
def row10chunk0 : List (ℕ × ℤ) := [(7,(-7)),(6,(26)),(5,(18)),(4,(7))]
def row10 : List (ℕ × ℤ) := row10chunk0
def row11chunk0 : List (ℕ × ℤ) := [(5,(1)),(4,(-20)),(3,(-10)),(2,(-1))]
def row11 : List (ℕ × ℤ) := row11chunk0
def row12chunk0 : List (ℕ × ℤ) := [(2,(7)),(1,(2))]
def row12 : List (ℕ × ℤ) := row12chunk0
def row13chunk0 : List (ℕ × ℤ) := [(0,(-1))]
def row13 : List (ℕ × ℤ) := row13chunk0
def groupChunk0 : List (ℕ × List (ℕ × ℤ)) := [(13,row0),(12,row1),(11,row2),(10,row3),(9,row4),(8,row5),(7,row6),(6,row7),(5,row8),(4,row9),(3,row10),(2,row11),(1,row12),(0,row13)]
def groups : List (ℕ × List (ℕ × ℤ)) := groupChunk0
#check groups
def positive : List (ℕ × List (ℕ × ℕ)) := positiveGroups groups
def negative : List (ℕ × List (ℕ × ℕ)) := negativeGroups groups
noncomputable def symbolicPolynomial : MvPolynomial (Fin 2) ℤ :=
  Recon.SparseBivariateCircuit.denote groups
noncomputable def polynomialPositive : Polynomial ℕ := nestedDenote 1553 positive
noncomputable def polynomialNegative : Polynomial ℕ := nestedDenote 1553 negative
def packedPositive : ℕ := nestedPowerEval 167 1553 positive
def packedNegative : ℕ := nestedPowerEval 167 1553 negative

theorem checkedBox : Recon.SparseBivariateCircuit.boxCheck 25 13 groups = true := by decide
theorem degreeW : symbolicPolynomial.degreeOf 0 ≤ 25 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 25 13 groups checkedBox).1
theorem degreeH : symbolicPolynomial.degreeOf 1 ≤ 13 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 25 13 groups checkedBox).2
theorem symbolicPacked : Recon.PolynomialCircuit.pack 2 1552 symbolicPolynomial = nestedDenote 1553 groups :=
  Recon.SparseBivariateCircuit.pack_denote 1552 groups

theorem signed_binding : nestedDenote 1553 groups =
    polynomialPositive.map (Nat.castRingHom ℤ) - polynomialNegative.map (Nat.castRingHom ℤ) :=
  nestedDenote_signed_split 1553 groups
#print axioms signed_binding

theorem packedPositive_binding : packedPositive = polynomialPositive.eval (2^167) :=
  nestedPowerEval_correct_of_check 167 1553 positive (by decide)
#print axioms packedPositive_binding
theorem packedNegative_binding : packedNegative = polynomialNegative.eval (2^167) :=
  nestedPowerEval_correct_of_check 167 1553 negative (by decide)
#print axioms packedNegative_binding
theorem massPositive : polynomialPositive.eval 1 = 412 := by
  rw [polynomialPositive,nestedDenote_eval_one]
  decide
#print axioms massPositive
theorem massNegative : polynomialNegative.eval 1 = 412 := by
  rw [polynomialNegative,nestedDenote_eval_one]
  decide
#print axioms massNegative

end JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L180
-- END BUNDLED MODULE JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L180

-- BEGIN BUNDLED MODULE JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L181

/-! Actual scalar-target leaf 181, retained as signed sparse coefficient lists.
Portable input SHA256: 4a6fe0c7cbb5ad567100db0533298ad263b7280f7e96dfa5e8ff859a541c2291
Original square variables: W=v^2,H=N^2; stride 1553, base 2^167.
These are polynomial bindings, not a Jones annihilation assertion. -/
namespace JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L181
open JonesRec.Recon.SparseHornerPolynomial
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000000

def row0chunk0 : List (ℕ × ℤ) := [(24,(4))]
def row0 : List (ℕ × ℤ) := row0chunk0
def row1chunk0 : List (ℕ × ℤ) := [(22,(-20)),(21,(1))]
def row1 : List (ℕ × ℤ) := row1chunk0
def row2chunk0 : List (ℕ × ℤ) := [(21,(-3)),(20,(35)),(19,(-9))]
def row2 : List (ℕ × ℤ) := row2chunk0
def row3chunk0 : List (ℕ × ℤ) := [(19,(15)),(18,(-13)),(17,(29)),(16,(-1))]
def row3 : List (ℕ × ℤ) := row3chunk0
def row4chunk0 : List (ℕ × ℤ) := [(17,(-28)),(16,(-32)),(15,(-39)),(14,(5))]
def row4 : List (ℕ × ℤ) := row4chunk0
def row5chunk0 : List (ℕ × ℤ) := [(15,(19)),(14,(30)),(13,(5)),(12,(-8))]
def row5 : List (ℕ × ℤ) := row5chunk0
def row6chunk0 : List (ℕ × ℤ) := [(13,(10)),(12,(17)),(11,(45)),(10,(2))]
def row6 : List (ℕ × ℤ) := row6chunk0
def row7chunk0 : List (ℕ × ℤ) := [(11,(-27)),(10,(-30)),(9,(-47)),(8,(8))]
def row7 : List (ℕ × ℤ) := row7chunk0
def row8chunk0 : List (ℕ × ℤ) := [(9,(20)),(8,(-3)),(7,(10)),(6,(-10))]
def row8 : List (ℕ × ℤ) := row8chunk0
def row9chunk0 : List (ℕ × ℤ) := [(7,(-7)),(6,(26)),(5,(12)),(4,(5))]
def row9 : List (ℕ × ℤ) := row9chunk0
def row10chunk0 : List (ℕ × ℤ) := [(5,(1)),(4,(-20)),(3,(-9)),(2,(-1))]
def row10 : List (ℕ × ℤ) := row10chunk0
def row11chunk0 : List (ℕ × ℤ) := [(2,(7)),(1,(2))]
def row11 : List (ℕ × ℤ) := row11chunk0
def row12chunk0 : List (ℕ × ℤ) := [(0,(-1))]
def row12 : List (ℕ × ℤ) := row12chunk0
def groupChunk0 : List (ℕ × List (ℕ × ℤ)) := [(12,row0),(11,row1),(10,row2),(9,row3),(8,row4),(7,row5),(6,row6),(5,row7),(4,row8),(3,row9),(2,row10),(1,row11),(0,row12)]
def groups : List (ℕ × List (ℕ × ℤ)) := groupChunk0
#check groups
def positive : List (ℕ × List (ℕ × ℕ)) := positiveGroups groups
def negative : List (ℕ × List (ℕ × ℕ)) := negativeGroups groups
noncomputable def symbolicPolynomial : MvPolynomial (Fin 2) ℤ :=
  Recon.SparseBivariateCircuit.denote groups
noncomputable def polynomialPositive : Polynomial ℕ := nestedDenote 1553 positive
noncomputable def polynomialNegative : Polynomial ℕ := nestedDenote 1553 negative
def packedPositive : ℕ := nestedPowerEval 167 1553 positive
def packedNegative : ℕ := nestedPowerEval 167 1553 negative

theorem checkedBox : Recon.SparseBivariateCircuit.boxCheck 24 12 groups = true := by decide
theorem degreeW : symbolicPolynomial.degreeOf 0 ≤ 24 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 24 12 groups checkedBox).1
theorem degreeH : symbolicPolynomial.degreeOf 1 ≤ 12 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 24 12 groups checkedBox).2
theorem symbolicPacked : Recon.PolynomialCircuit.pack 2 1552 symbolicPolynomial = nestedDenote 1553 groups :=
  Recon.SparseBivariateCircuit.pack_denote 1552 groups

theorem signed_binding : nestedDenote 1553 groups =
    polynomialPositive.map (Nat.castRingHom ℤ) - polynomialNegative.map (Nat.castRingHom ℤ) :=
  nestedDenote_signed_split 1553 groups
#print axioms signed_binding

theorem packedPositive_binding : packedPositive = polynomialPositive.eval (2^167) :=
  nestedPowerEval_correct_of_check 167 1553 positive (by decide)
#print axioms packedPositive_binding
theorem packedNegative_binding : packedNegative = polynomialNegative.eval (2^167) :=
  nestedPowerEval_correct_of_check 167 1553 negative (by decide)
#print axioms packedNegative_binding
theorem massPositive : polynomialPositive.eval 1 = 308 := by
  rw [polynomialPositive,nestedDenote_eval_one]
  decide
#print axioms massPositive
theorem massNegative : polynomialNegative.eval 1 = 308 := by
  rw [polynomialNegative,nestedDenote_eval_one]
  decide
#print axioms massNegative

end JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L181
-- END BUNDLED MODULE JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L181

-- BEGIN BUNDLED MODULE JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L182

/-! Actual scalar-target leaf 182, retained as signed sparse coefficient lists.
Portable input SHA256: 4a6fe0c7cbb5ad567100db0533298ad263b7280f7e96dfa5e8ff859a541c2291
Original square variables: W=v^2,H=N^2; stride 1553, base 2^167.
These are polynomial bindings, not a Jones annihilation assertion. -/
namespace JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L182
open JonesRec.Recon.SparseHornerPolynomial
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000000

def row0chunk0 : List (ℕ × ℤ) := [(31,(1))]
def row0 : List (ℕ × ℤ) := row0chunk0
def row1chunk0 : List (ℕ × ℤ) := [(30,(-4))]
def row1 : List (ℕ × ℤ) := row1chunk0
def row2chunk0 : List (ℕ × ℤ) := [(29,(6)),(28,(-1))]
def row2 : List (ℕ × ℤ) := row2chunk0
def row3chunk0 : List (ℕ × ℤ) := [(28,(-4)),(27,(4))]
def row3 : List (ℕ × ℤ) := row3chunk0
def row4chunk0 : List (ℕ × ℤ) := [(27,(1)),(26,(-6))]
def row4 : List (ℕ × ℤ) := row4chunk0
def row5chunk0 : List (ℕ × ℤ) := [(25,(4))]
def row5 : List (ℕ × ℤ) := row5chunk0
def row6chunk0 : List (ℕ × ℤ) := [(24,(-1))]
def row6 : List (ℕ × ℤ) := row6chunk0
def groupChunk0 : List (ℕ × List (ℕ × ℤ)) := [(16,row0),(15,row1),(14,row2),(13,row3),(12,row4),(11,row5),(10,row6)]
def groups : List (ℕ × List (ℕ × ℤ)) := groupChunk0
#check groups
def positive : List (ℕ × List (ℕ × ℕ)) := positiveGroups groups
def negative : List (ℕ × List (ℕ × ℕ)) := negativeGroups groups
noncomputable def symbolicPolynomial : MvPolynomial (Fin 2) ℤ :=
  Recon.SparseBivariateCircuit.denote groups
noncomputable def polynomialPositive : Polynomial ℕ := nestedDenote 1553 positive
noncomputable def polynomialNegative : Polynomial ℕ := nestedDenote 1553 negative
def packedPositive : ℕ := nestedPowerEval 167 1553 positive
def packedNegative : ℕ := nestedPowerEval 167 1553 negative

theorem checkedBox : Recon.SparseBivariateCircuit.boxCheck 31 16 groups = true := by decide
theorem degreeW : symbolicPolynomial.degreeOf 0 ≤ 31 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 31 16 groups checkedBox).1
theorem degreeH : symbolicPolynomial.degreeOf 1 ≤ 16 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 31 16 groups checkedBox).2
theorem symbolicPacked : Recon.PolynomialCircuit.pack 2 1552 symbolicPolynomial = nestedDenote 1553 groups :=
  Recon.SparseBivariateCircuit.pack_denote 1552 groups

theorem signed_binding : nestedDenote 1553 groups =
    polynomialPositive.map (Nat.castRingHom ℤ) - polynomialNegative.map (Nat.castRingHom ℤ) :=
  nestedDenote_signed_split 1553 groups
#print axioms signed_binding

theorem packedPositive_binding : packedPositive = polynomialPositive.eval (2^167) :=
  nestedPowerEval_correct_of_check 167 1553 positive (by decide)
#print axioms packedPositive_binding
theorem packedNegative_binding : packedNegative = polynomialNegative.eval (2^167) :=
  nestedPowerEval_correct_of_check 167 1553 negative (by decide)
#print axioms packedNegative_binding
theorem massPositive : polynomialPositive.eval 1 = 16 := by
  rw [polynomialPositive,nestedDenote_eval_one]
  decide
#print axioms massPositive
theorem massNegative : polynomialNegative.eval 1 = 16 := by
  rw [polynomialNegative,nestedDenote_eval_one]
  decide
#print axioms massNegative

end JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L182
-- END BUNDLED MODULE JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L182

-- BEGIN BUNDLED MODULE JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L183

/-! Actual scalar-target leaf 183, retained as signed sparse coefficient lists.
Portable input SHA256: 4a6fe0c7cbb5ad567100db0533298ad263b7280f7e96dfa5e8ff859a541c2291
Original square variables: W=v^2,H=N^2; stride 1553, base 2^167.
These are polynomial bindings, not a Jones annihilation assertion. -/
namespace JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L183
open JonesRec.Recon.SparseHornerPolynomial
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000000

def row0chunk0 : List (ℕ × ℤ) := [(23,(4))]
def row0 : List (ℕ × ℤ) := row0chunk0
def row1chunk0 : List (ℕ × ℤ) := [(22,(-2)),(21,(-12))]
def row1 : List (ℕ × ℤ) := row1chunk0
def row2chunk0 : List (ℕ × ℤ) := [(21,(-3)),(19,(11)),(18,(-4))]
def row2 : List (ℕ × ℤ) := row2chunk0
def row3chunk0 : List (ℕ × ℤ) := [(20,(3)),(19,(13)),(18,(18)),(17,(5)),(16,(12))]
def row3 : List (ℕ × ℤ) := row3chunk0
def row4chunk0 : List (ℕ × ℤ) := [(18,(-6)),(17,(-17)),(16,(-17)),(15,(-13)),(14,(-11))]
def row4 : List (ℕ × ℤ) := row4chunk0
def row5chunk0 : List (ℕ × ℤ) := [(17,(-3)),(16,(-4)),(15,(-9)),(14,(-22)),(13,(-10)),(12,(-4))]
def row5 : List (ℕ × ℤ) := row5chunk0
def row6chunk0 : List (ℕ × ℤ) := [(15,(9)),(14,(17)),(13,(30)),(12,(35)),(11,(16)),(10,(13))]
def row6 : List (ℕ × ℤ) := row6chunk0
def row7chunk0 : List (ℕ × ℤ) := [(13,(-7)),(12,(-4)),(11,(-3)),(10,(1)),(9,(9)),(8,(-8))]
def row7 : List (ℕ × ℤ) := row7chunk0
def row8chunk0 : List (ℕ × ℤ) := [(11,(-4)),(10,(-19)),(9,(-22)),(8,(-22)),(7,(-18)),(6,(2))]
def row8 : List (ℕ × ℤ) := row8chunk0
def row9chunk0 : List (ℕ × ℤ) := [(9,(9)),(8,(15)),(7,(7)),(6,(7)),(5,(7))]
def row9 : List (ℕ × ℤ) := row9chunk0
def row10chunk0 : List (ℕ × ℤ) := [(7,(-5)),(6,(3)),(5,(10)),(4,(4))]
def row10 : List (ℕ × ℤ) := row10chunk0
def row11chunk0 : List (ℕ × ℤ) := [(5,(1)),(4,(-9)),(3,(-8)),(2,(-2))]
def row11 : List (ℕ × ℤ) := row11chunk0
def row12chunk0 : List (ℕ × ℤ) := [(2,(5)),(1,(2))]
def row12 : List (ℕ × ℤ) := row12chunk0
def row13chunk0 : List (ℕ × ℤ) := [(0,(-1))]
def row13 : List (ℕ × ℤ) := row13chunk0
def groupChunk0 : List (ℕ × List (ℕ × ℤ)) := [(13,row0),(12,row1),(11,row2),(10,row3),(9,row4),(8,row5),(7,row6),(6,row7),(5,row8),(4,row9),(3,row10),(2,row11),(1,row12),(0,row13)]
def groups : List (ℕ × List (ℕ × ℤ)) := groupChunk0
#check groups
def positive : List (ℕ × List (ℕ × ℕ)) := positiveGroups groups
def negative : List (ℕ × List (ℕ × ℕ)) := negativeGroups groups
noncomputable def symbolicPolynomial : MvPolynomial (Fin 2) ℤ :=
  Recon.SparseBivariateCircuit.denote groups
noncomputable def polynomialPositive : Polynomial ℕ := nestedDenote 1553 positive
noncomputable def polynomialNegative : Polynomial ℕ := nestedDenote 1553 negative
def packedPositive : ℕ := nestedPowerEval 167 1553 positive
def packedNegative : ℕ := nestedPowerEval 167 1553 negative

theorem checkedBox : Recon.SparseBivariateCircuit.boxCheck 23 13 groups = true := by decide
theorem degreeW : symbolicPolynomial.degreeOf 0 ≤ 23 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 23 13 groups checkedBox).1
theorem degreeH : symbolicPolynomial.degreeOf 1 ≤ 13 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 23 13 groups checkedBox).2
theorem symbolicPacked : Recon.PolynomialCircuit.pack 2 1552 symbolicPolynomial = nestedDenote 1553 groups :=
  Recon.SparseBivariateCircuit.pack_denote 1552 groups

theorem signed_binding : nestedDenote 1553 groups =
    polynomialPositive.map (Nat.castRingHom ℤ) - polynomialNegative.map (Nat.castRingHom ℤ) :=
  nestedDenote_signed_split 1553 groups
#print axioms signed_binding

theorem packedPositive_binding : packedPositive = polynomialPositive.eval (2^167) :=
  nestedPowerEval_correct_of_check 167 1553 positive (by decide)
#print axioms packedPositive_binding
theorem packedNegative_binding : packedNegative = polynomialNegative.eval (2^167) :=
  nestedPowerEval_correct_of_check 167 1553 negative (by decide)
#print axioms packedNegative_binding
theorem massPositive : polynomialPositive.eval 1 = 268 := by
  rw [polynomialPositive,nestedDenote_eval_one]
  decide
#print axioms massPositive
theorem massNegative : polynomialNegative.eval 1 = 269 := by
  rw [polynomialNegative,nestedDenote_eval_one]
  decide
#print axioms massNegative

end JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L183
-- END BUNDLED MODULE JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L183
