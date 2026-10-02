import JonesRec.Recon.SparseBivariateCircuit

-- BEGIN BUNDLED MODULE JonesRec.Ore.Check.Ann.A811TargetLeaves.L13

/-! Actual scalar-target leaf 13, retained as signed sparse coefficient lists.
Portable input SHA256: bde0f94a4b231bea89b5faa9a9cde8efce4f6a390504257a8f24d6ff5b5242e1
Original square variables: W=v^2,H=N^2; stride 1548, base 2^166.
These are polynomial bindings, not a Jones annihilation assertion. -/
namespace JonesRec.Ore.Check.Ann.A811TargetLeaves.L13
open JonesRec.Recon.SparseHornerPolynomial
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000000

def row0chunk0 : List (ℕ × ℤ) := [(3,(1))]
def row0 : List (ℕ × ℤ) := row0chunk0
def row1chunk0 : List (ℕ × ℤ) := [(2,(-1))]
def row1 : List (ℕ × ℤ) := row1chunk0
def row2chunk0 : List (ℕ × ℤ) := [(0,(1))]
def row2 : List (ℕ × ℤ) := row2chunk0
def groupChunk0 : List (ℕ × List (ℕ × ℤ)) := [(2,row0),(1,row1),(0,row2)]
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

theorem checkedBox : Recon.SparseBivariateCircuit.boxCheck 3 2 groups = true := by decide
theorem degreeW : symbolicPolynomial.degreeOf 0 ≤ 3 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 3 2 groups checkedBox).1
theorem degreeH : symbolicPolynomial.degreeOf 1 ≤ 2 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 3 2 groups checkedBox).2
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
theorem massNegative : polynomialNegative.eval 1 = 1 := by
  rw [polynomialNegative,nestedDenote_eval_one]
  decide
#print axioms massNegative

end JonesRec.Ore.Check.Ann.A811TargetLeaves.L13
-- END BUNDLED MODULE JonesRec.Ore.Check.Ann.A811TargetLeaves.L13

-- BEGIN BUNDLED MODULE JonesRec.Ore.Check.Ann.A811TargetLeaves.L14

/-! Actual scalar-target leaf 14, retained as signed sparse coefficient lists.
Portable input SHA256: bde0f94a4b231bea89b5faa9a9cde8efce4f6a390504257a8f24d6ff5b5242e1
Original square variables: W=v^2,H=N^2; stride 1548, base 2^166.
These are polynomial bindings, not a Jones annihilation assertion. -/
namespace JonesRec.Ore.Check.Ann.A811TargetLeaves.L14
open JonesRec.Recon.SparseHornerPolynomial
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000000

def row0chunk0 : List (ℕ × ℤ) := [(8,(1))]
def row0 : List (ℕ × ℤ) := row0chunk0
def row1chunk0 : List (ℕ × ℤ) := [(7,(-3))]
def row1 : List (ℕ × ℤ) := row1chunk0
def row2chunk0 : List (ℕ × ℤ) := [(6,(3))]
def row2 : List (ℕ × ℤ) := row2chunk0
def row3chunk0 : List (ℕ × ℤ) := [(5,(-1))]
def row3 : List (ℕ × ℤ) := row3chunk0
def groupChunk0 : List (ℕ × List (ℕ × ℤ)) := [(6,row0),(5,row1),(4,row2),(3,row3)]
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

theorem checkedBox : Recon.SparseBivariateCircuit.boxCheck 8 6 groups = true := by decide
theorem degreeW : symbolicPolynomial.degreeOf 0 ≤ 8 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 8 6 groups checkedBox).1
theorem degreeH : symbolicPolynomial.degreeOf 1 ≤ 6 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 8 6 groups checkedBox).2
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

end JonesRec.Ore.Check.Ann.A811TargetLeaves.L14
-- END BUNDLED MODULE JonesRec.Ore.Check.Ann.A811TargetLeaves.L14

-- BEGIN BUNDLED MODULE JonesRec.Ore.Check.Ann.A811TargetLeaves.L15

/-! Actual scalar-target leaf 15, retained as signed sparse coefficient lists.
Portable input SHA256: bde0f94a4b231bea89b5faa9a9cde8efce4f6a390504257a8f24d6ff5b5242e1
Original square variables: W=v^2,H=N^2; stride 1548, base 2^166.
These are polynomial bindings, not a Jones annihilation assertion. -/
namespace JonesRec.Ore.Check.Ann.A811TargetLeaves.L15
open JonesRec.Recon.SparseHornerPolynomial
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000000

def row0chunk0 : List (ℕ × ℤ) := [(2,(-1))]
def row0 : List (ℕ × ℤ) := row0chunk0
def row1chunk0 : List (ℕ × ℤ) := [(0,(1))]
def row1 : List (ℕ × ℤ) := row1chunk0
def groupChunk0 : List (ℕ × List (ℕ × ℤ)) := [(1,row0),(0,row1)]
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

theorem checkedBox : Recon.SparseBivariateCircuit.boxCheck 2 1 groups = true := by decide
theorem degreeW : symbolicPolynomial.degreeOf 0 ≤ 2 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 2 1 groups checkedBox).1
theorem degreeH : symbolicPolynomial.degreeOf 1 ≤ 1 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 2 1 groups checkedBox).2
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
theorem massPositive : polynomialPositive.eval 1 = 1 := by
  rw [polynomialPositive,nestedDenote_eval_one]
  decide
#print axioms massPositive
theorem massNegative : polynomialNegative.eval 1 = 1 := by
  rw [polynomialNegative,nestedDenote_eval_one]
  decide
#print axioms massNegative

end JonesRec.Ore.Check.Ann.A811TargetLeaves.L15
-- END BUNDLED MODULE JonesRec.Ore.Check.Ann.A811TargetLeaves.L15

-- BEGIN BUNDLED MODULE JonesRec.Ore.Check.Ann.A811TargetLeaves.L16

/-! Actual scalar-target leaf 16, retained as signed sparse coefficient lists.
Portable input SHA256: bde0f94a4b231bea89b5faa9a9cde8efce4f6a390504257a8f24d6ff5b5242e1
Original square variables: W=v^2,H=N^2; stride 1548, base 2^166.
These are polynomial bindings, not a Jones annihilation assertion. -/
namespace JonesRec.Ore.Check.Ann.A811TargetLeaves.L16
open JonesRec.Recon.SparseHornerPolynomial
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000000

def row0chunk0 : List (ℕ × ℤ) := [(6,(1))]
def row0 : List (ℕ × ℤ) := row0chunk0
def row1chunk0 : List (ℕ × ℤ) := [(5,(-3))]
def row1 : List (ℕ × ℤ) := row1chunk0
def row2chunk0 : List (ℕ × ℤ) := [(4,(3))]
def row2 : List (ℕ × ℤ) := row2chunk0
def row3chunk0 : List (ℕ × ℤ) := [(3,(-1))]
def row3 : List (ℕ × ℤ) := row3chunk0
def groupChunk0 : List (ℕ × List (ℕ × ℤ)) := [(5,row0),(4,row1),(3,row2),(2,row3)]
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

theorem checkedBox : Recon.SparseBivariateCircuit.boxCheck 6 5 groups = true := by decide
theorem degreeW : symbolicPolynomial.degreeOf 0 ≤ 6 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 6 5 groups checkedBox).1
theorem degreeH : symbolicPolynomial.degreeOf 1 ≤ 5 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 6 5 groups checkedBox).2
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

end JonesRec.Ore.Check.Ann.A811TargetLeaves.L16
-- END BUNDLED MODULE JonesRec.Ore.Check.Ann.A811TargetLeaves.L16

-- BEGIN BUNDLED MODULE JonesRec.Ore.Check.Ann.A811TargetLeaves.L17

/-! Actual scalar-target leaf 17, retained as signed sparse coefficient lists.
Portable input SHA256: bde0f94a4b231bea89b5faa9a9cde8efce4f6a390504257a8f24d6ff5b5242e1
Original square variables: W=v^2,H=N^2; stride 1548, base 2^166.
These are polynomial bindings, not a Jones annihilation assertion. -/
namespace JonesRec.Ore.Check.Ann.A811TargetLeaves.L17
open JonesRec.Recon.SparseHornerPolynomial
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000000

def row0chunk0 : List (ℕ × ℤ) := [(8,(-1))]
def row0 : List (ℕ × ℤ) := row0chunk0
def row1chunk0 : List (ℕ × ℤ) := [(7,(2))]
def row1 : List (ℕ × ℤ) := row1chunk0
def row2chunk0 : List (ℕ × ℤ) := [(6,(-1))]
def row2 : List (ℕ × ℤ) := row2chunk0
def groupChunk0 : List (ℕ × List (ℕ × ℤ)) := [(5,row0),(4,row1),(3,row2)]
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

theorem checkedBox : Recon.SparseBivariateCircuit.boxCheck 8 5 groups = true := by decide
theorem degreeW : symbolicPolynomial.degreeOf 0 ≤ 8 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 8 5 groups checkedBox).1
theorem degreeH : symbolicPolynomial.degreeOf 1 ≤ 5 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 8 5 groups checkedBox).2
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

end JonesRec.Ore.Check.Ann.A811TargetLeaves.L17
-- END BUNDLED MODULE JonesRec.Ore.Check.Ann.A811TargetLeaves.L17

-- BEGIN BUNDLED MODULE JonesRec.Ore.Check.Ann.A811TargetLeaves.L18

/-! Actual scalar-target leaf 18, retained as signed sparse coefficient lists.
Portable input SHA256: bde0f94a4b231bea89b5faa9a9cde8efce4f6a390504257a8f24d6ff5b5242e1
Original square variables: W=v^2,H=N^2; stride 1548, base 2^166.
These are polynomial bindings, not a Jones annihilation assertion. -/
namespace JonesRec.Ore.Check.Ann.A811TargetLeaves.L18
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
def groupChunk0 : List (ℕ × List (ℕ × ℤ)) := [(4,row0),(3,row1),(2,row2)]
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

theorem checkedBox : Recon.SparseBivariateCircuit.boxCheck 6 4 groups = true := by decide
theorem degreeW : symbolicPolynomial.degreeOf 0 ≤ 6 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 6 4 groups checkedBox).1
theorem degreeH : symbolicPolynomial.degreeOf 1 ≤ 4 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 6 4 groups checkedBox).2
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

end JonesRec.Ore.Check.Ann.A811TargetLeaves.L18
-- END BUNDLED MODULE JonesRec.Ore.Check.Ann.A811TargetLeaves.L18

-- BEGIN BUNDLED MODULE JonesRec.Ore.Check.Ann.A811TargetLeaves.L19

/-! Actual scalar-target leaf 19, retained as signed sparse coefficient lists.
Portable input SHA256: bde0f94a4b231bea89b5faa9a9cde8efce4f6a390504257a8f24d6ff5b5242e1
Original square variables: W=v^2,H=N^2; stride 1548, base 2^166.
These are polynomial bindings, not a Jones annihilation assertion. -/
namespace JonesRec.Ore.Check.Ann.A811TargetLeaves.L19
open JonesRec.Recon.SparseHornerPolynomial
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000000

def row0chunk0 : List (ℕ × ℤ) := [(4,(-1))]
def row0 : List (ℕ × ℤ) := row0chunk0
def groupChunk0 : List (ℕ × List (ℕ × ℤ)) := [(2,row0)]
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

theorem checkedBox : Recon.SparseBivariateCircuit.boxCheck 4 2 groups = true := by decide
theorem degreeW : symbolicPolynomial.degreeOf 0 ≤ 4 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 4 2 groups checkedBox).1
theorem degreeH : symbolicPolynomial.degreeOf 1 ≤ 2 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 4 2 groups checkedBox).2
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
theorem massPositive : polynomialPositive.eval 1 = 0 := by
  rw [polynomialPositive,nestedDenote_eval_one]
  decide
#print axioms massPositive
theorem massNegative : polynomialNegative.eval 1 = 1 := by
  rw [polynomialNegative,nestedDenote_eval_one]
  decide
#print axioms massNegative

end JonesRec.Ore.Check.Ann.A811TargetLeaves.L19
-- END BUNDLED MODULE JonesRec.Ore.Check.Ann.A811TargetLeaves.L19

-- BEGIN BUNDLED MODULE JonesRec.Ore.Check.Ann.A811TargetLeaves.L20

/-! Actual scalar-target leaf 20, retained as signed sparse coefficient lists.
Portable input SHA256: bde0f94a4b231bea89b5faa9a9cde8efce4f6a390504257a8f24d6ff5b5242e1
Original square variables: W=v^2,H=N^2; stride 1548, base 2^166.
These are polynomial bindings, not a Jones annihilation assertion. -/
namespace JonesRec.Ore.Check.Ann.A811TargetLeaves.L20
open JonesRec.Recon.SparseHornerPolynomial
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000000

def row0chunk0 : List (ℕ × ℤ) := [(6,(1))]
def row0 : List (ℕ × ℤ) := row0chunk0
def row1chunk0 : List (ℕ × ℤ) := [(3,(-2))]
def row1 : List (ℕ × ℤ) := row1chunk0
def row2chunk0 : List (ℕ × ℤ) := [(0,(1))]
def row2 : List (ℕ × ℤ) := row2chunk0
def groupChunk0 : List (ℕ × List (ℕ × ℤ)) := [(4,row0),(2,row1),(0,row2)]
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

theorem checkedBox : Recon.SparseBivariateCircuit.boxCheck 6 4 groups = true := by decide
theorem degreeW : symbolicPolynomial.degreeOf 0 ≤ 6 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 6 4 groups checkedBox).1
theorem degreeH : symbolicPolynomial.degreeOf 1 ≤ 4 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 6 4 groups checkedBox).2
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

end JonesRec.Ore.Check.Ann.A811TargetLeaves.L20
-- END BUNDLED MODULE JonesRec.Ore.Check.Ann.A811TargetLeaves.L20
