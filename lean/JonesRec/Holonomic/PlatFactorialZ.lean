import JonesRec.Holonomic.PlatProperAtoms
import JonesRec.Holonomic.ProperNumeratorEnvelope

/-! Guard-aware zero extension of the numerator factorials in the actual
plat source. No qfac(toNat m) is replaced outside its justified domain. -/
namespace JonesRec.Holonomic.PlatFactorialZ
open JonesRec.QSeries JonesRec.TLC PlatProperAtoms
noncomputable section
variable {K : Type*} [Field K]

theorem factorialZ_of_nonneg (v : K) (m : ℤ) (hm : 0 ≤ m) :
    factorialZ v m = qfac v m.toNat := by simp [factorialZ, not_lt.mpr hm]

def tetKZ (v : K) (a1 a2 a3 a4 b1 b2 b3 k : ℤ) : K :=
  (-1 : K)^k * factorialZ v (k+1) * rf v (k-a1) * rf v (k-a2) *
    rf v (k-a3) * rf v (k-a4) * rf v (b1-k) * rf v (b2-k) * rf v (b3-k)

/-- Below the numerator factorial's wall, the first reciprocal factorial
already forces the actual Racah summand to zero. -/
theorem tetK_eq_zeroExtended (v : K) (a1 a2 a3 a4 b1 b2 b3 k : ℤ) (ha : 0 ≤ a1) :
    tetK v a1 a2 a3 a4 b1 b2 b3 k = tetKZ v a1 a2 a3 a4 b1 b2 b3 k := by
  by_cases hk : 0 ≤ k+1
  · simp only [tetKZ, factorialZ_of_nonneg v (k+1) hk, tetK]
  · have hz : rf v (k-a1) = 0 := rf_of_neg v (by omega)
    simp [tetK, tetKZ, hz]

def tetPZ (v : K) (a : Fin 4 → ℤ) (b : Fin 3 → ℤ) : K :=
  factorialZ v (b 0-a 0) * factorialZ v (b 0-a 1) * factorialZ v (b 0-a 2) * factorialZ v (b 0-a 3) *
  factorialZ v (b 1-a 0) * factorialZ v (b 1-a 1) * factorialZ v (b 1-a 2) * factorialZ v (b 1-a 3) *
  factorialZ v (b 2-a 0) * factorialZ v (b 2-a 1) * factorialZ v (b 2-a 2) * factorialZ v (b 2-a 3) *
  rf v (a 0+a 1-b 0) * rf v (a 2+a 3-b 0) * rf v (a 0+a 2-b 1) * rf v (a 1+a 3-b 1) *
  rf v (a 1+a 2-b 2) * rf v (a 0+a 3-b 2)

theorem tetP_eq_zeroExtended (v : K) (a : Fin 4 → ℤ) (b : Fin 3 → ℤ)
    (hab : ∀ i j, a i ≤ b j) :
    tetP v (a 0) (a 1) (a 2) (a 3) (b 0) (b 1) (b 2) = tetPZ v a b := by
  have h (i : Fin 4) (j : Fin 3) : 0 ≤ b j-a i := sub_nonneg.mpr (hab i j)
  simp only [tetPZ, factorialZ_of_nonneg v _ (h 0 0), factorialZ_of_nonneg v _ (h 1 0),
    factorialZ_of_nonneg v _ (h 2 0), factorialZ_of_nonneg v _ (h 3 0),
    factorialZ_of_nonneg v _ (h 0 1), factorialZ_of_nonneg v _ (h 1 1),
    factorialZ_of_nonneg v _ (h 2 1), factorialZ_of_nonneg v _ (h 3 1),
    factorialZ_of_nonneg v _ (h 0 2), factorialZ_of_nonneg v _ (h 1 2),
    factorialZ_of_nonneg v _ (h 2 2), factorialZ_of_nonneg v _ (h 3 2), tetP]

def properSummandZ (A : K) (a b e c d f : ℕ) (k : ℤ) : K :=
  let h := tetHalfParams a b e c d f
  tetPZ (A^2) (fun i => h ⟨i.val, by omega⟩) (fun j => h ⟨4+j.val, by omega⟩) *
    tetKZ (A^2) (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) k

/-- Admissibility discharges every numerator-factorial domain obligation
for the actual engine summand, at all summation indices. -/
theorem properSummand_eq_zeroExtended (A : K) (a b e c d f : ℕ)
    (h1 : Engine.adm a d e = true) (h2 : Engine.adm b c e = true)
    (h3 : Engine.adm a b f = true) (h4 : Engine.adm c d f = true) (k : ℤ) :
    tetProperSummand A a b e c d f k = properSummandZ A a b e c d f k := by
  let h := tetHalfParams a b e c d f
  have hab := tet_half_inequalities a b e c d f h1 h2 h3 h4
  have hp := tetP_eq_zeroExtended (A^2)
    (fun i : Fin 4 => h ⟨i.val, by omega⟩) (fun j : Fin 3 => h ⟨4+j.val, by omega⟩) hab
  have hk := tetK_eq_zeroExtended (A^2) (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) k
    (by change 0 ≤ (((a+d+e)/2 : ℕ) : ℤ); omega)
  change _ * _ = _ * _
  exact congrArg₂ (· * ·) hp hk

#print axioms properSummand_eq_zeroExtended
end
end JonesRec.Holonomic.PlatFactorialZ
