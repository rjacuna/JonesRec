import JonesRec.Recon.SparseBivariateCircuit

/-! Actual scalar-target leaf 112, retained as signed sparse coefficient lists.
Portable input SHA256: bde0f94a4b231bea89b5faa9a9cde8efce4f6a390504257a8f24d6ff5b5242e1
Original square variables: W=v^2,H=N^2; stride 1548, base 2^166.
These are polynomial bindings, not a Jones annihilation assertion. -/
namespace JonesRec.Ore.Check.Ann.A811TargetLeaves.L112
open JonesRec.Recon.SparseHornerPolynomial
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000000

def row0chunk0 : List (ℕ × ℤ) := [(18,(3))]
def row0 : List (ℕ × ℤ) := row0chunk0
def row1chunk0 : List (ℕ × ℤ) := [(17,(3)),(16,(-8))]
def row1 : List (ℕ × ℤ) := row1chunk0
def row2chunk0 : List (ℕ × ℤ) := [(15,(-9)),(14,(4)),(13,(-3))]
def row2 : List (ℕ × ℤ) := row2chunk0
def row3chunk0 : List (ℕ × ℤ) := [(13,(7)),(12,(3)),(11,(8))]
def row3 : List (ℕ × ℤ) := row3chunk0
def row4chunk0 : List (ℕ × ℤ) := [(11,(4)),(10,(3)),(9,(-4))]
def row4 : List (ℕ × ℤ) := row4chunk0
def row5chunk0 : List (ℕ × ℤ) := [(9,(-9)),(8,(-5)),(7,(-6))]
def row5 : List (ℕ × ℤ) := row5chunk0
def row6chunk0 : List (ℕ × ℤ) := [(7,(5)),(6,(-5)),(5,(6))]
def row6 : List (ℕ × ℤ) := row6chunk0
def row7chunk0 : List (ℕ × ℤ) := [(5,(-1)),(4,(9)),(3,(-2))]
def row7 : List (ℕ × ℤ) := row7chunk0
def row8chunk0 : List (ℕ × ℤ) := [(2,(-5))]
def row8 : List (ℕ × ℤ) := row8chunk0
def row9chunk0 : List (ℕ × ℤ) := [(0,(1))]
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

theorem checkedBox : Recon.SparseBivariateCircuit.boxCheck 18 9 groups = true := by decide
theorem degreeW : symbolicPolynomial.degreeOf 0 ≤ 18 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 18 9 groups checkedBox).1
theorem degreeH : symbolicPolynomial.degreeOf 1 ≤ 9 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 18 9 groups checkedBox).2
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
theorem massPositive : polynomialPositive.eval 1 = 56 := by
  rw [polynomialPositive,nestedDenote_eval_one]
  decide
#print axioms massPositive
theorem massNegative : polynomialNegative.eval 1 = 57 := by
  rw [polynomialNegative,nestedDenote_eval_one]
  decide
#print axioms massNegative

end JonesRec.Ore.Check.Ann.A811TargetLeaves.L112
