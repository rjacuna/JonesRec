import JonesRec.Holonomic.PhysicalSecondSelectedM811.Guards
import JonesRec.Holonomic.PhysicalSecondLocalRational

namespace JonesRec.Holonomic.PhysicalSecondSelectedM811.Bindings
open JonesRec.Holonomic.PhysicalSecondSelectedM811.Data JonesRec.Holonomic.PhysicalSecondSelectedM811.Polynomial
variable {K : Type*} [Field K]

theorem named_fraction0 (v N Y Z : K) : named0 v N Y Z = rawNumerator0 v N Y Z/rawDenominator0 v N Y Z := by
  change Recon.PolynomialCircuit.eval ![v,N,Y,Z] FirstK2RemainingRows811.originalNumerator17/Recon.PolynomialCircuit.eval ![v,N,Y,Z] FirstK2RemainingRows811.originalDenominator17 = _
  simp only [rawNumerator0,rawDenominator0,FirstK2RemainingRows811.originalValue,FirstK2RemainingRows811.originalNumerator17,FirstK2RemainingRows811.originalDenominator17,Recon.PolynomialCircuit.eval,Matrix.cons_val]
  congr 1 <;> ring
#print axioms named_fraction0

theorem binding0 (v N Y Z : K) (h : Regular v N Y Z) :
    value0 v N Y Z=named0 v N Y Z := by
  rw [named_fraction0]
  exact (PhysicalSecondLocalRational.reduce_fraction _ _ _ _ _ h.raw0
    (cancelNumerator0 v N Y Z) (cancelDenominator0 v N Y Z)).1.symm
#print axioms binding0

theorem named_fraction1 (v N Y Z : K) : named1 v N Y Z = rawNumerator1 v N Y Z/rawDenominator1 v N Y Z := by
  change Recon.PolynomialCircuit.eval ![v,N,Y,Z] FirstK2RemainingRows811.originalNumerator18/Recon.PolynomialCircuit.eval ![v,N,Y,Z] FirstK2RemainingRows811.originalDenominator18 = _
  simp only [rawNumerator1,rawDenominator1,FirstK2RemainingRows811.originalValue,FirstK2RemainingRows811.originalNumerator18,FirstK2RemainingRows811.originalDenominator18,Recon.PolynomialCircuit.eval,Matrix.cons_val]
  congr 1 <;> ring
#print axioms named_fraction1

theorem binding1 (v N Y Z : K) (h : Regular v N Y Z) :
    value1 v N Y Z=named1 v N Y Z := by
  rw [named_fraction1]
  exact (PhysicalSecondLocalRational.reduce_fraction _ _ _ _ _ h.raw1
    (cancelNumerator1 v N Y Z) (cancelDenominator1 v N Y Z)).1.symm
#print axioms binding1

theorem named_fraction2 (v N Y Z : K) : named2 v N Y Z = rawNumerator2 v N Y Z/rawDenominator2 v N Y Z := by
  change Recon.PolynomialCircuit.eval ![v,N,Y,Z] FirstK2RemainingRows811.originalNumerator19/Recon.PolynomialCircuit.eval ![v,N,Y,Z] FirstK2RemainingRows811.originalDenominator19 = _
  simp only [rawNumerator2,rawDenominator2,FirstK2RemainingRows811.originalValue,FirstK2RemainingRows811.originalNumerator19,FirstK2RemainingRows811.originalDenominator19,Recon.PolynomialCircuit.eval,Matrix.cons_val]
  congr 1 <;> ring
#print axioms named_fraction2

theorem binding2 (v N Y Z : K) (h : Regular v N Y Z) :
    value2 v N Y Z=named2 v N Y Z := by
  rw [named_fraction2]
  exact (PhysicalSecondLocalRational.reduce_fraction _ _ _ _ _ h.raw2
    (cancelNumerator2 v N Y Z) (cancelDenominator2 v N Y Z)).1.symm
#print axioms binding2

theorem named_fraction3 (v N Y Z : K) : named3 v N Y Z = rawNumerator3 v N Y Z/rawDenominator3 v N Y Z := by
  change Recon.PolynomialCircuit.eval ![v,N,Y,Z] FirstK2RemainingRows811.originalNumerator20/Recon.PolynomialCircuit.eval ![v,N,Y,Z] FirstK2RemainingRows811.originalDenominator20 = _
  simp only [rawNumerator3,rawDenominator3,FirstK2RemainingRows811.originalValue,FirstK2RemainingRows811.originalNumerator20,FirstK2RemainingRows811.originalDenominator20,Recon.PolynomialCircuit.eval,Matrix.cons_val]
  congr 1 <;> ring
#print axioms named_fraction3

theorem binding3 (v N Y Z : K) (h : Regular v N Y Z) :
    value3 v N Y Z=named3 v N Y Z := by
  rw [named_fraction3]
  exact (PhysicalSecondLocalRational.reduce_fraction _ _ _ _ _ h.raw3
    (cancelNumerator3 v N Y Z) (cancelDenominator3 v N Y Z)).1.symm
#print axioms binding3

theorem named_fraction4 (v N Y Z : K) : named4 v N Y Z = rawNumerator4 v N Y Z/rawDenominator4 v N Y Z := by
  change Recon.PolynomialCircuit.eval ![v,N,Y,Z] FirstK2RemainingRows811.originalNumerator21/Recon.PolynomialCircuit.eval ![v,N,Y,Z] FirstK2RemainingRows811.originalDenominator21 = _
  simp only [rawNumerator4,rawDenominator4,FirstK2RemainingRows811.originalValue,FirstK2RemainingRows811.originalNumerator21,FirstK2RemainingRows811.originalDenominator21,Recon.PolynomialCircuit.eval,Matrix.cons_val]
  congr 1 <;> ring
#print axioms named_fraction4

theorem binding4 (v N Y Z : K) (h : Regular v N Y Z) :
    value4 v N Y Z=named4 v N Y Z := by
  rw [named_fraction4]
  exact (PhysicalSecondLocalRational.reduce_fraction _ _ _ _ _ h.raw4
    (cancelNumerator4 v N Y Z) (cancelDenominator4 v N Y Z)).1.symm
#print axioms binding4

theorem named_fraction5 (v N Y Z : K) : named5 v N Y Z = rawNumerator5 v N Y Z/rawDenominator5 v N Y Z := by
  change Recon.PolynomialCircuit.eval ![v,N,Y,Z] FirstK2RemainingRows811.originalNumerator22/Recon.PolynomialCircuit.eval ![v,N,Y,Z] FirstK2RemainingRows811.originalDenominator22 = _
  simp only [rawNumerator5,rawDenominator5,FirstK2RemainingRows811.originalValue,FirstK2RemainingRows811.originalNumerator22,FirstK2RemainingRows811.originalDenominator22,Recon.PolynomialCircuit.eval,Matrix.cons_val]
  congr 1 <;> ring
#print axioms named_fraction5

theorem binding5 (v N Y Z : K) (h : Regular v N Y Z) :
    value5 v N Y Z=named5 v N Y Z := by
  rw [named_fraction5]
  exact (PhysicalSecondLocalRational.reduce_fraction _ _ _ _ _ h.raw5
    (cancelNumerator5 v N Y Z) (cancelDenominator5 v N Y Z)).1.symm
#print axioms binding5

theorem named_fraction6 (v N Y Z : K) : named6 v N Y Z = rawNumerator6 v N Y Z/rawDenominator6 v N Y Z := by
  change Recon.PolynomialCircuit.eval ![v,N,Y,Z] FirstK2RemainingRows811.originalNumerator23/Recon.PolynomialCircuit.eval ![v,N,Y,Z] FirstK2RemainingRows811.originalDenominator23 = _
  simp only [rawNumerator6,rawDenominator6,FirstK2RemainingRows811.originalValue,FirstK2RemainingRows811.originalNumerator23,FirstK2RemainingRows811.originalDenominator23,Recon.PolynomialCircuit.eval,Matrix.cons_val]
  congr 1 <;> ring
#print axioms named_fraction6

theorem binding6 (v N Y Z : K) (h : Regular v N Y Z) :
    value1 v N Y Z=named6 v N Y Z := by
  rw [named_fraction6]
  exact (PhysicalSecondLocalRational.reduce_fraction _ _ _ _ _ h.raw6
    (cancelNumerator6 v N Y Z) (cancelDenominator6 v N Y Z)).1.symm
#print axioms binding6

theorem named_fraction7 (v N Y Z : K) : named7 v N Y Z = rawNumerator7 v N Y Z/rawDenominator7 v N Y Z := by
  change Recon.PolynomialCircuit.eval ![v,N,Y,Z] FirstK2RemainingRows811.originalNumerator24/Recon.PolynomialCircuit.eval ![v,N,Y,Z] FirstK2RemainingRows811.originalDenominator24 = _
  simp only [rawNumerator7,rawDenominator7,FirstK2RemainingRows811.originalValue,FirstK2RemainingRows811.originalNumerator24,FirstK2RemainingRows811.originalDenominator24,Recon.PolynomialCircuit.eval,Matrix.cons_val]
  congr 1 <;> ring
#print axioms named_fraction7

theorem binding7 (v N Y Z : K) (h : Regular v N Y Z) :
    value6 v N Y Z=named7 v N Y Z := by
  rw [named_fraction7]
  exact (PhysicalSecondLocalRational.reduce_fraction _ _ _ _ _ h.raw7
    (cancelNumerator7 v N Y Z) (cancelDenominator7 v N Y Z)).1.symm
#print axioms binding7

theorem named_fraction8 (v N Y Z : K) : named8 v N Y Z = rawNumerator8 v N Y Z/rawDenominator8 v N Y Z := by
  change (SecondSourceDirectBinding811.literalNumerator v N Y 0/SecondSourceDirectBinding811.literalDenominator v N Y 0)*(((v^2*N^2-Y)*(v^4*N^2*Y-1))/(N^2*Y*v*(v^2-1)^2)) = _
  rw [div_mul_div_comm]
  congr 1 <;> simp only [rawNumerator8,rawDenominator8,SecondSourceDirectBinding811.literalNumerator,SecondSourceDirectBinding811.literalDenominator,Matrix.cons_val] <;> ring
#print axioms named_fraction8

theorem binding8 (v N Y Z : K) (h : Regular v N Y Z) :
    value7 v N Y Z=named8 v N Y Z := by
  rw [named_fraction8]
  exact (PhysicalSecondLocalRational.reduce_fraction _ _ _ _ _ h.raw8
    (cancelNumerator8 v N Y Z) (cancelDenominator8 v N Y Z)).1.symm
#print axioms binding8

theorem named_fraction9 (v N Y Z : K) : named9 v N Y Z = rawNumerator9 v N Y Z/rawDenominator9 v N Y Z := by
  change (SecondSourceDirectBinding811.literalNumerator v N Y 1/SecondSourceDirectBinding811.literalDenominator v N Y 1)*(((v^2*N^2-Y)*(v^4*N^2*Y-1))/(N^2*Y*v*(v^2-1)^2)) = _
  rw [div_mul_div_comm]
  congr 1 <;> simp only [rawNumerator9,rawDenominator9,SecondSourceDirectBinding811.literalNumerator,SecondSourceDirectBinding811.literalDenominator,Matrix.cons_val] <;> ring
#print axioms named_fraction9

theorem binding9 (v N Y Z : K) (h : Regular v N Y Z) :
    value8 v N Y Z=named9 v N Y Z := by
  rw [named_fraction9]
  exact (PhysicalSecondLocalRational.reduce_fraction _ _ _ _ _ h.raw9
    (cancelNumerator9 v N Y Z) (cancelDenominator9 v N Y Z)).1.symm
#print axioms binding9

theorem named_fraction10 (v N Y Z : K) : named10 v N Y Z = rawNumerator10 v N Y Z/rawDenominator10 v N Y Z := by
  change (SecondSourceDirectBinding811.literalNumerator v N Y 2/SecondSourceDirectBinding811.literalDenominator v N Y 2)*(((v^2*N^2-Y)*(v^4*N^2*Y-1))/(N^2*Y*v*(v^2-1)^2)) = _
  rw [div_mul_div_comm]
  congr 1 <;> simp only [rawNumerator10,rawDenominator10,SecondSourceDirectBinding811.literalNumerator,SecondSourceDirectBinding811.literalDenominator,Matrix.cons_val] <;> ring
#print axioms named_fraction10

theorem binding10 (v N Y Z : K) (h : Regular v N Y Z) :
    value9 v N Y Z=named10 v N Y Z := by
  rw [named_fraction10]
  exact (PhysicalSecondLocalRational.reduce_fraction _ _ _ _ _ h.raw10
    (cancelNumerator10 v N Y Z) (cancelDenominator10 v N Y Z)).1.symm
#print axioms binding10

theorem named_fraction11 (v N Y Z : K) : named11 v N Y Z = rawNumerator11 v N Y Z/rawDenominator11 v N Y Z := by
  change (SecondSourceDirectBinding811.literalNumerator v N Y 3/SecondSourceDirectBinding811.literalDenominator v N Y 3)*(((v^2*N^2-Y)*(v^4*N^2*Y-1))/(N^2*Y*v*(v^2-1)^2)) = _
  rw [div_mul_div_comm]
  congr 1 <;> simp only [rawNumerator11,rawDenominator11,SecondSourceDirectBinding811.literalNumerator,SecondSourceDirectBinding811.literalDenominator,Matrix.cons_val] <;> ring
#print axioms named_fraction11

theorem binding11 (v N Y Z : K) (h : Regular v N Y Z) :
    value10 v N Y Z=named11 v N Y Z := by
  rw [named_fraction11]
  exact (PhysicalSecondLocalRational.reduce_fraction _ _ _ _ _ h.raw11
    (cancelNumerator11 v N Y Z) (cancelDenominator11 v N Y Z)).1.symm
#print axioms binding11

theorem named_fraction12 (v N Y Z : K) : named12 v N Y Z = rawNumerator12 v N Y Z/rawDenominator12 v N Y Z := by
  change (SecondSourceDirectBinding811.literalNumerator v N Y 4/SecondSourceDirectBinding811.literalDenominator v N Y 4)*((-v*(v^2*Y*Z-1))/(Z*(v^2-1)^2)) = _
  rw [div_mul_div_comm]
  congr 1 <;> simp only [rawNumerator12,rawDenominator12,SecondSourceDirectBinding811.literalNumerator,SecondSourceDirectBinding811.literalDenominator,Matrix.cons_val] <;> ring
#print axioms named_fraction12

theorem binding12 (v N Y Z : K) (h : Regular v N Y Z) :
    value11 v N Y Z=named12 v N Y Z := by
  rw [named_fraction12]
  exact (PhysicalSecondLocalRational.reduce_fraction _ _ _ _ _ h.raw12
    (cancelNumerator12 v N Y Z) (cancelDenominator12 v N Y Z)).1.symm
#print axioms binding12

theorem named_fraction13 (v N Y Z : K) : named13 v N Y Z = rawNumerator13 v N Y Z/rawDenominator13 v N Y Z := by
  change (SecondSourceDirectBinding811.literalNumerator v N Y 4/SecondSourceDirectBinding811.literalDenominator v N Y 4)*(((v^2*N^2-Y)*(v^2*N^2-Z))/(N^2*Y*Z*v*(v^2-1)^2*(v^6*N^4-1))) = _
  rw [div_mul_div_comm]
  congr 1 <;> simp only [rawNumerator13,rawDenominator13,SecondSourceDirectBinding811.literalNumerator,SecondSourceDirectBinding811.literalDenominator,Matrix.cons_val] <;> ring
#print axioms named_fraction13

theorem binding13 (v N Y Z : K) (h : Regular v N Y Z) :
    value12 v N Y Z=named13 v N Y Z := by
  rw [named_fraction13]
  exact (PhysicalSecondLocalRational.reduce_fraction _ _ _ _ _ h.raw13
    (cancelNumerator13 v N Y Z) (cancelDenominator13 v N Y Z)).1.symm
#print axioms binding13

theorem named_fraction14 (v N Y Z : K) : named14 v N Y Z = rawNumerator14 v N Y Z/rawDenominator14 v N Y Z := by
  change (SecondSourceDirectBinding811.literalNumerator v N Y 4/SecondSourceDirectBinding811.literalDenominator v N Y 4)*(((v^2*N^2-Y)*(v^4*N^2*Y-1))/(N^2*Y*v*(v^2-1)^2)) = _
  rw [div_mul_div_comm]
  congr 1 <;> simp only [rawNumerator14,rawDenominator14,SecondSourceDirectBinding811.literalNumerator,SecondSourceDirectBinding811.literalDenominator,Matrix.cons_val] <;> ring
#print axioms named_fraction14

theorem binding14 (v N Y Z : K) (h : Regular v N Y Z) :
    value13 v N Y Z=named14 v N Y Z := by
  rw [named_fraction14]
  exact (PhysicalSecondLocalRational.reduce_fraction _ _ _ _ _ h.raw14
    (cancelNumerator14 v N Y Z) (cancelDenominator14 v N Y Z)).1.symm
#print axioms binding14

theorem named_fraction15 (v N Y Z : K) : named15 v N Y Z = rawNumerator15 v N Y Z/rawDenominator15 v N Y Z := by
  change Recon.PolynomialCircuit.eval ![v,N,Y,Z] FirstK2RemainingRows811.originalNumerator35/Recon.PolynomialCircuit.eval ![v,N,Y,Z] FirstK2RemainingRows811.originalDenominator35 = _
  simp only [rawNumerator15,rawDenominator15,FirstK2RemainingRows811.originalValue,FirstK2RemainingRows811.originalNumerator35,FirstK2RemainingRows811.originalDenominator35,Recon.PolynomialCircuit.eval,Matrix.cons_val]
  congr 1 <;> ring
#print axioms named_fraction15

theorem binding15 (v N Y Z : K) (h : Regular v N Y Z) :
    value14 v N Y Z=named15 v N Y Z := by
  rw [named_fraction15]
  exact (PhysicalSecondLocalRational.reduce_fraction _ _ _ _ _ h.raw15
    (cancelNumerator15 v N Y Z) (cancelDenominator15 v N Y Z)).1.symm
#print axioms binding15

theorem named_fraction16 (v N Y Z : K) : named16 v N Y Z = rawNumerator16 v N Y Z/rawDenominator16 v N Y Z := by
  change Recon.PolynomialCircuit.eval ![v,N,Y,Z] FirstK2RemainingRows811.originalNumerator36/Recon.PolynomialCircuit.eval ![v,N,Y,Z] FirstK2RemainingRows811.originalDenominator36 = _
  simp only [rawNumerator16,rawDenominator16,FirstK2RemainingRows811.originalValue,FirstK2RemainingRows811.originalNumerator36,FirstK2RemainingRows811.originalDenominator36,Recon.PolynomialCircuit.eval,Matrix.cons_val]
  congr 1 <;> ring
#print axioms named_fraction16

theorem binding16 (v N Y Z : K) (h : Regular v N Y Z) :
    value15 v N Y Z=named16 v N Y Z := by
  rw [named_fraction16]
  exact (PhysicalSecondLocalRational.reduce_fraction _ _ _ _ _ h.raw16
    (cancelNumerator16 v N Y Z) (cancelDenominator16 v N Y Z)).1.symm
#print axioms binding16

theorem named_fraction17 (v N Y Z : K) : named17 v N Y Z = rawNumerator17 v N Y Z/rawDenominator17 v N Y Z := by
  change Recon.PolynomialCircuit.eval ![v,N,Y,Z] FirstK2RemainingRows811.originalNumerator37/Recon.PolynomialCircuit.eval ![v,N,Y,Z] FirstK2RemainingRows811.originalDenominator37 = _
  simp only [rawNumerator17,rawDenominator17,FirstK2RemainingRows811.originalValue,FirstK2RemainingRows811.originalNumerator37,FirstK2RemainingRows811.originalDenominator37,Recon.PolynomialCircuit.eval,Matrix.cons_val]
  congr 1 <;> ring
#print axioms named_fraction17

theorem binding17 (v N Y Z : K) (h : Regular v N Y Z) :
    value16 v N Y Z=named17 v N Y Z := by
  rw [named_fraction17]
  exact (PhysicalSecondLocalRational.reduce_fraction _ _ _ _ _ h.raw17
    (cancelNumerator17 v N Y Z) (cancelDenominator17 v N Y Z)).1.symm
#print axioms binding17

theorem named_fraction18 (v N Y Z : K) : named18 v N Y Z = rawNumerator18 v N Y Z/rawDenominator18 v N Y Z := by
  change Recon.PolynomialCircuit.eval ![v,N,Y,Z] FirstK2RemainingRows811.originalNumerator38/Recon.PolynomialCircuit.eval ![v,N,Y,Z] FirstK2RemainingRows811.originalDenominator38 = _
  simp only [rawNumerator18,rawDenominator18,FirstK2RemainingRows811.originalValue,FirstK2RemainingRows811.originalNumerator38,FirstK2RemainingRows811.originalDenominator38,Recon.PolynomialCircuit.eval,Matrix.cons_val]
  congr 1 <;> ring
#print axioms named_fraction18

theorem binding18 (v N Y Z : K) (h : Regular v N Y Z) :
    value17 v N Y Z=named18 v N Y Z := by
  rw [named_fraction18]
  exact (PhysicalSecondLocalRational.reduce_fraction _ _ _ _ _ h.raw18
    (cancelNumerator18 v N Y Z) (cancelDenominator18 v N Y Z)).1.symm
#print axioms binding18

theorem named_fraction19 (v N Y Z : K) : named19 v N Y Z = rawNumerator19 v N Y Z/rawDenominator19 v N Y Z := by
  change Recon.PolynomialCircuit.eval ![v,N,Y,Z] FirstK2RemainingRows811.originalNumerator39/Recon.PolynomialCircuit.eval ![v,N,Y,Z] FirstK2RemainingRows811.originalDenominator39 = _
  simp only [rawNumerator19,rawDenominator19,FirstK2RemainingRows811.originalValue,FirstK2RemainingRows811.originalNumerator39,FirstK2RemainingRows811.originalDenominator39,Recon.PolynomialCircuit.eval,Matrix.cons_val]
  congr 1 <;> ring
#print axioms named_fraction19

theorem binding19 (v N Y Z : K) (h : Regular v N Y Z) :
    value18 v N Y Z=named19 v N Y Z := by
  rw [named_fraction19]
  exact (PhysicalSecondLocalRational.reduce_fraction _ _ _ _ _ h.raw19
    (cancelNumerator19 v N Y Z) (cancelDenominator19 v N Y Z)).1.symm
#print axioms binding19

theorem named_fraction20 (v N Y Z : K) : named20 v N Y Z = rawNumerator20 v N Y Z/rawDenominator20 v N Y Z := by
  change (SecondSourceDirectBinding811.literalNumerator v N Y 5/SecondSourceDirectBinding811.literalDenominator v N Y 5)*(((v^2*N^2-Y)*(v^4*N^2*Y-1))/(N^2*Y*v*(v^2-1)^2)) = _
  rw [div_mul_div_comm]
  congr 1 <;> simp only [rawNumerator20,rawDenominator20,SecondSourceDirectBinding811.literalNumerator,SecondSourceDirectBinding811.literalDenominator,Matrix.cons_val] <;> ring
#print axioms named_fraction20

theorem binding20 (v N Y Z : K) (h : Regular v N Y Z) :
    value19 v N Y Z=named20 v N Y Z := by
  rw [named_fraction20]
  exact (PhysicalSecondLocalRational.reduce_fraction _ _ _ _ _ h.raw20
    (cancelNumerator20 v N Y Z) (cancelDenominator20 v N Y Z)).1.symm
#print axioms binding20

theorem named_fraction21 (v N Y Z : K) : named21 v N Y Z = rawNumerator21 v N Y Z/rawDenominator21 v N Y Z := by
  change (SecondSourceDirectBinding811.literalNumerator v N Y 6/SecondSourceDirectBinding811.literalDenominator v N Y 6)*(((v^2*N^2-Y)*(v^4*N^2*Y-1))/(N^2*Y*v*(v^2-1)^2)) = _
  rw [div_mul_div_comm]
  congr 1 <;> simp only [rawNumerator21,rawDenominator21,SecondSourceDirectBinding811.literalNumerator,SecondSourceDirectBinding811.literalDenominator,Matrix.cons_val] <;> ring
#print axioms named_fraction21

theorem binding21 (v N Y Z : K) (h : Regular v N Y Z) :
    value20 v N Y Z=named21 v N Y Z := by
  rw [named_fraction21]
  exact (PhysicalSecondLocalRational.reduce_fraction _ _ _ _ _ h.raw21
    (cancelNumerator21 v N Y Z) (cancelDenominator21 v N Y Z)).1.symm
#print axioms binding21

theorem named_fraction22 (v N Y Z : K) : named22 v N Y Z = rawNumerator22 v N Y Z/rawDenominator22 v N Y Z := by
  change (-Y*(v^2-1)^2*(v^2*N^2-Y)/(v*(v^2*Y-1)^2*(N^2-Y)))*((-v*(v^2*Y*Z-1))/(Z*(v^2-1)^2)) = _
  rw [div_mul_div_comm]
  congr 1 <;> simp only [rawNumerator22,rawDenominator22,SecondSourceDirectBinding811.literalNumerator,SecondSourceDirectBinding811.literalDenominator,Matrix.cons_val] <;> ring
#print axioms named_fraction22

theorem binding22 (v N Y Z : K) (h : Regular v N Y Z) :
    value11 v N Y Z=named22 v N Y Z := by
  rw [named_fraction22]
  exact (PhysicalSecondLocalRational.reduce_fraction _ _ _ _ _ h.raw22
    (cancelNumerator22 v N Y Z) (cancelDenominator22 v N Y Z)).1.symm
#print axioms binding22

theorem named_fraction23 (v N Y Z : K) : named23 v N Y Z = rawNumerator23 v N Y Z/rawDenominator23 v N Y Z := by
  change (-Y*(v^2-1)^2*(v^2*N^2-Y)/(v*(v^2*Y-1)^2*(N^2-Y)))*(((v^2*N^2-Y)*(v^2*N^2-Z))/(N^2*Y*Z*v*(v^2-1)^2*(v^6*N^4-1))) = _
  rw [div_mul_div_comm]
  congr 1 <;> simp only [rawNumerator23,rawDenominator23,SecondSourceDirectBinding811.literalNumerator,SecondSourceDirectBinding811.literalDenominator,Matrix.cons_val] <;> ring
#print axioms named_fraction23

theorem binding23 (v N Y Z : K) (h : Regular v N Y Z) :
    value12 v N Y Z=named23 v N Y Z := by
  rw [named_fraction23]
  exact (PhysicalSecondLocalRational.reduce_fraction _ _ _ _ _ h.raw23
    (cancelNumerator23 v N Y Z) (cancelDenominator23 v N Y Z)).1.symm
#print axioms binding23

theorem named_fraction24 (v N Y Z : K) : named24 v N Y Z = rawNumerator24 v N Y Z/rawDenominator24 v N Y Z := by
  change (-Y*(v^2-1)^2*(v^2*N^2-Y)/(v*(v^2*Y-1)^2*(N^2-Y)))*(((v^2*N^2-Y)*(v^4*N^2*Y-1))/(N^2*Y*v*(v^2-1)^2)) = _
  rw [div_mul_div_comm]
  congr 1 <;> simp only [rawNumerator24,rawDenominator24,SecondSourceDirectBinding811.literalNumerator,SecondSourceDirectBinding811.literalDenominator,Matrix.cons_val] <;> ring
#print axioms named_fraction24

theorem binding24 (v N Y Z : K) (h : Regular v N Y Z) :
    value13 v N Y Z=named24 v N Y Z := by
  rw [named_fraction24]
  exact (PhysicalSecondLocalRational.reduce_fraction _ _ _ _ _ h.raw24
    (cancelNumerator24 v N Y Z) (cancelDenominator24 v N Y Z)).1.symm
#print axioms binding24
end JonesRec.Holonomic.PhysicalSecondSelectedM811.Bindings
