import JonesRec.Ore.OperatorSpacePacked

/-! Packed, exact-provenance pilot: F(n)=1+q^n, the constant coefficient
operator space spanned by identity and E. This excludes only that supplied
space. The sequence has the Q-dependent order-one operator
(1+Q) E -(1+q Q), so this is deliberately not global minimality. -/
namespace JonesRec.Ore.Check.PackedOperatorSpace
open Polynomial Matrix OperatorSpacePacked
noncomputable section

def F (n : ℕ) : RatFunc ℚ := 1+RatFunc.X^n
def residual (c : Fin 2 → RatFunc ℚ) (n : ℕ) := c 0*F n+c 1*F (n+1)
def M : Matrix (Fin 2) (Fin 2) ℤ[X] := !![2,1+X;1+X,1+X^2]
def actualM : Matrix (Fin 2) (Fin 2) (RatFunc ℚ) := !![F 0,F 1;F 1,F 2]
def A : Matrix (Fin 2) (Fin 2) ℕ := !![2,3;3,5]
def B : Matrix (Fin 2) (Fin 2) ℕ := !![5,98;98,2]
def pa : Fin 2 → ℕ := ![3074,5123]
def pc : Fin 2 → ℕ := ![5218,100354]

instance : Fact (Nat.Prime 101) := ⟨by norm_num⟩

theorem actual_matrix : actualM = M.map polynomialToRatFunc := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [actualM,M,F,polynomialToRatFunc,Matrix.map_apply]
  exact (map_ofNat (algebraMap ℚ[X] (RatFunc ℚ)) 2).symm

theorem actual_residual (c : Fin 2 → RatFunc ℚ) :
    actualM.mulVec c = fun i => residual c i.val := by
  funext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two,actualM,residual] <;> ring

theorem specialization : M.map (Polynomial.eval₂RingHom (Int.castRingHom (ZMod 101)) 2) =
    A.map (Nat.cast : ℕ → ZMod 101) := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [M,A,Matrix.map_apply]

theorem packed_rows (i : Fin 2) : pa i = Nat.ofDigits 1024 (List.ofFn (A i)) := by
  fin_cases i <;> norm_num [pa,A,List.ofFn_succ,Nat.ofDigits]

theorem packed_columns (j : Fin 2) :
    pc j = Nat.ofDigits 1024 (List.ofFn (fun i => B i j)).reverse := by
  fin_cases j <;> norm_num [pc,B,List.ofFn_succ,Nat.ofDigits]

theorem packed_bound (i j : Fin 2) :
    (List.ofFn (A i)).sum * PackedNat.maxCoeff (List.ofFn (fun k => B k j)).reverse < 1024 := by
  fin_cases i <;> fin_cases j <;> norm_num [A,B,List.ofFn_succ,PackedNat.maxCoeff]

theorem packed_check (i j : Fin 2) :
    (pa i * pc j / 1024^(2-1)) % 1024 % 101 =
      (1 : Matrix (Fin 2) (Fin 2) ℕ) i j % 101 := by
  fin_cases i <;> fin_cases j <;> norm_num [pa,pc,Matrix.one_apply]

/-- Every nonzero rational-q coefficient vector produces a nonzero residual
at index zero or one. All matrix provenance and packed arithmetic are checked. -/
theorem supplied_family_excluded : ∀ c : Fin 2 → RatFunc ℚ,
    c ≠ 0 → ∃ i : Fin 2, residual c i.val ≠ 0 :=
  family_excluded_of_packed 101 1024 2 2 M actualM actual_matrix A B pa pc
    specialization packed_rows packed_columns packed_bound packed_check residual Fin.val actual_residual
end
end JonesRec.Ore.Check.PackedOperatorSpace
#print axioms JonesRec.Ore.Check.PackedOperatorSpace.supplied_family_excluded
