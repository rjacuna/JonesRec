import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.CharP.Algebra

/-! Generated from original selected local class exact DAG SHA256 246ef08bdb3c47385e83b660e8f665d1fd19f9a56b7e4e2d212b3d299b199b99. -/
namespace JonesRec.Skein.K811PhysicalSecondLocal24Data811
noncomputable section
variable {K : Type*} [Field K] [Algebra ℚ K]
local instance : CharZero K := algebraRat.charZero K
set_option linter.unusedVariables false

def p0 (v N Y Z : K) : K := 0

def p1 (v N Y Z : K) : K := ((1 : K) : K)

def originalNode0 (v N Y Z : K) : K := 0

def originalNode1 (v N Y Z : K) : K := 1

structure OriginalRegular (v N Y Z : K) : Prop where

def finalNumerators (v N Y Z : K) : Fin 1 → K := ![-(p0 v N Y Z)]

def finalDenominators (v N Y Z : K) : Fin 1 → K := ![p1 v N Y Z]

def finalQuotients (v N Y Z : K) : Fin 1 → K := ![p1 v N Y Z]

def originalSignedTerms (v N Y Z : K) : Fin 1 → K := ![-(originalNode0 v N Y Z)]
end
end JonesRec.Skein.K811PhysicalSecondLocal24Data811
