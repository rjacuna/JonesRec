import JonesRec.Ore.PackedNat
import JonesRec.Ore.BoundedKernelRank

/-! L9 exclusion of an entire finite-dimensional residual family. A packed
inverse at one modular specialization proves full rank over rational functions.
The polynomial matrix must be identified with the actual residual matrix;
neither that identity nor residual evaluation is inferred from numerical data.
This theorem does not assert completeness of a right-factor class list. -/
namespace JonesRec.Ore.OperatorSpacePacked
open Polynomial Matrix
noncomputable section

def polynomialToRatFunc : ℤ[X] →+* RatFunc ℚ :=
  (algebraMap ℚ[X] (RatFunc ℚ)).comp (Polynomial.mapRingHom (Int.castRingHom ℚ))

theorem polynomialToRatFunc_injective : Function.Injective polynomialToRatFunc := by
  exact (RatFunc.algebraMap_injective ℚ).comp
    (Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective)

/-- Specialization can destroy rank, but a nonsingular specialization proves
that the polynomial determinant, and hence its rational-function image, is nonzero. -/
theorem det_ne_zero_of_specialization {n p : ℕ}
    (g : ZMod p) (M : Matrix (Fin n) (Fin n) ℤ[X])
    (hdet : (M.map (Polynomial.eval₂RingHom (Int.castRingHom (ZMod p)) g)).det ≠ 0) :
    (M.map polynomialToRatFunc).det ≠ 0 := by
  let ev := Polynomial.eval₂RingHom (Int.castRingHom (ZMod p)) g
  have hm : M.det ≠ 0 := by
    intro hz
    apply hdet
    have hh := ev.map_det M
    rw [hz,map_zero] at hh
    exact hh.symm
  intro hz
  have hh := polynomialToRatFunc.map_det M
  change polynomialToRatFunc M.det = (M.map polynomialToRatFunc).det at hh
  rw [hz] at hh
  exact hm (polynomialToRatFunc_injective (by simpa using hh))

/-- The actual residual matrix has full rank. `hM` binds the matrix to the
symbolic problem and `hspecialization` binds the packed residues to that matrix. -/
theorem actual_det_ne_zero_of_packed (p b n : ℕ) [Fact p.Prime]
    (g : ZMod p) (M : Matrix (Fin n) (Fin n) ℤ[X])
    (actualM : Matrix (Fin n) (Fin n) (RatFunc ℚ))
    (hM : actualM = M.map polynomialToRatFunc)
    (A B : Matrix (Fin n) (Fin n) ℕ) (pa pc : Fin n → ℕ)
    (hspecialization : M.map (Polynomial.eval₂RingHom (Int.castRingHom (ZMod p)) g) =
      A.map (Nat.cast : ℕ → ZMod p))
    (hpa : ∀ i, pa i = Nat.ofDigits b (List.ofFn (A i)))
    (hpc : ∀ j, pc j = Nat.ofDigits b (List.ofFn (fun i => B i j)).reverse)
    (hbound : ∀ i j, (List.ofFn (A i)).sum *
      PackedNat.maxCoeff (List.ofFn (fun k => B k j)).reverse < b)
    (hcheck : ∀ i j, (pa i * pc j / b ^ (n-1)) % b % p =
      (1 : Matrix (Fin n) (Fin n) ℕ) i j % p) :
    actualM.det ≠ 0 := by
  rw [hM]
  apply det_ne_zero_of_specialization g M
  rw [hspecialization]
  exact PackedNat.det_ne_zero_of_packed p b n A B pa pc hpa hpc hbound hcheck

/-- One symbolic residual minor excludes every nonzero rational-parameter
combination, not merely the chosen basis vectors or sampled parameter values.
Rows may be any certified sequence windows, with arbitrary gaps. -/
theorem coefficients_zero_of_packed_residual (p b n : ℕ) [Fact p.Prime]
    (g : ZMod p) (M : Matrix (Fin n) (Fin n) ℤ[X])
    (actualM : Matrix (Fin n) (Fin n) (RatFunc ℚ))
    (hM : actualM = M.map polynomialToRatFunc)
    (A B : Matrix (Fin n) (Fin n) ℕ) (pa pc : Fin n → ℕ)
    (hspecialization : M.map (Polynomial.eval₂RingHom (Int.castRingHom (ZMod p)) g) =
      A.map (Nat.cast : ℕ → ZMod p))
    (hpa : ∀ i, pa i = Nat.ofDigits b (List.ofFn (A i)))
    (hpc : ∀ j, pc j = Nat.ofDigits b (List.ofFn (fun i => B i j)).reverse)
    (hbound : ∀ i j, (List.ofFn (A i)).sum *
      PackedNat.maxCoeff (List.ofFn (fun k => B k j)).reverse < b)
    (hcheck : ∀ i j, (pa i * pc j / b ^ (n-1)) % b % p =
      (1 : Matrix (Fin n) (Fin n) ℕ) i j % p)
    (residual : (Fin n → RatFunc ℚ) → ℕ → RatFunc ℚ) (windows : Fin n → ℕ)
    (hres : ∀ c, actualM.mulVec c = fun i => residual c (windows i))
    (c : Fin n → RatFunc ℚ) (hzero : ∀ i, residual c (windows i) = 0) : c = 0 := by
  have hd := actual_det_ne_zero_of_packed p b n g M actualM hM A B pa pc
    hspecialization hpa hpc hbound hcheck
  by_contra hc
  apply hd
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨c,hc,?_⟩
  rw [hres]
  exact funext hzero

/-- Nonzero parameters in the supplied operator family cannot annihilate the
sequence at all indices. No recurrence assumption is needed for this exclusion:
an exact nonzero residual at even one selected index suffices. -/
theorem family_excluded_of_packed (p b n : ℕ) [Fact p.Prime]
    (g : ZMod p) (M : Matrix (Fin n) (Fin n) ℤ[X])
    (actualM : Matrix (Fin n) (Fin n) (RatFunc ℚ))
    (hM : actualM = M.map polynomialToRatFunc)
    (A B : Matrix (Fin n) (Fin n) ℕ) (pa pc : Fin n → ℕ)
    (hspecialization : M.map (Polynomial.eval₂RingHom (Int.castRingHom (ZMod p)) g) =
      A.map (Nat.cast : ℕ → ZMod p))
    (hpa : ∀ i, pa i = Nat.ofDigits b (List.ofFn (A i)))
    (hpc : ∀ j, pc j = Nat.ofDigits b (List.ofFn (fun i => B i j)).reverse)
    (hbound : ∀ i j, (List.ofFn (A i)).sum *
      PackedNat.maxCoeff (List.ofFn (fun k => B k j)).reverse < b)
    (hcheck : ∀ i j, (pa i * pc j / b ^ (n-1)) % b % p =
      (1 : Matrix (Fin n) (Fin n) ℕ) i j % p)
    (residual : (Fin n → RatFunc ℚ) → ℕ → RatFunc ℚ) (windows : Fin n → ℕ)
    (hres : ∀ c, actualM.mulVec c = fun i => residual c (windows i)) :
    ∀ c : Fin n → RatFunc ℚ, c ≠ 0 → ∃ i, residual c (windows i) ≠ 0 := by
  intro c hc
  by_contra hz
  push Not at hz
  exact hc (coefficients_zero_of_packed_residual p b n g M actualM hM A B pa pc
    hspecialization hpa hpc hbound hcheck residual windows hres c hz)
/-- Row-wise denominator clearing is allowed: vanishing raw residuals imply
vanishing scaled rows. No nonzero-scale premise is needed for exclusion. -/
theorem family_excluded_of_row_scaled_packed (p b n : ℕ) [Fact p.Prime]
    (g : ZMod p) (M : Matrix (Fin n) (Fin n) ℤ[X])
    (actualM : Matrix (Fin n) (Fin n) (RatFunc ℚ))
    (hM : actualM = M.map polynomialToRatFunc)
    (A B : Matrix (Fin n) (Fin n) ℕ) (pa pc : Fin n → ℕ)
    (hspecialization : M.map (Polynomial.eval₂RingHom (Int.castRingHom (ZMod p)) g) =
      A.map (Nat.cast : ℕ → ZMod p))
    (hpa : ∀ i, pa i = Nat.ofDigits b (List.ofFn (A i)))
    (hpc : ∀ j, pc j = Nat.ofDigits b (List.ofFn (fun i => B i j)).reverse)
    (hbound : ∀ i j, (List.ofFn (A i)).sum *
      PackedNat.maxCoeff (List.ofFn (fun k => B k j)).reverse < b)
    (hcheck : ∀ i j, (pa i * pc j / b ^ (n-1)) % b % p =
      (1 : Matrix (Fin n) (Fin n) ℕ) i j % p)
    (residual : (Fin n → RatFunc ℚ) → ℕ → RatFunc ℚ) (windows : Fin n → ℕ)
    (scale : Fin n → RatFunc ℚ)
    (hres : ∀ c, actualM.mulVec c = fun i => scale i * residual c (windows i)) :
    ∀ c : Fin n → RatFunc ℚ, c ≠ 0 → ∃ i, residual c (windows i) ≠ 0 := by
  intro c hc
  by_contra hz
  push Not at hz
  have hd := actual_det_ne_zero_of_packed p b n g M actualM hM A B pa pc
    hspecialization hpa hpc hbound hcheck
  apply hd
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨c,hc,?_⟩
  rw [hres]
  ext i
  simp [hz i]

end
end JonesRec.Ore.OperatorSpacePacked
#print axioms JonesRec.Ore.OperatorSpacePacked.family_excluded_of_packed

#print axioms JonesRec.Ore.OperatorSpacePacked.family_excluded_of_row_scaled_packed
