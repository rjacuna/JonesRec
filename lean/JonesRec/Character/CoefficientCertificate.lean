import JonesRec.Character.RileyData

/-! Exact polynomial multiplication certificates using integer coefficient lists. -/
namespace JonesRec.Character.Riley
open Polynomial

def mulCoeffs : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: as, bs => addCoeffs (scaleCoeffs a bs) (0 :: mulCoeffs as bs)

theorem evalCoeffs_mul {R : Type*} [CommRing R] (u : R) (as bs : List ℤ) :
    evalCoeffs u (mulCoeffs as bs) = evalCoeffs u as * evalCoeffs u bs := by
  induction as with
  | nil => simp [mulCoeffs, evalCoeffs]
  | cons a as ih =>
    rw [mulCoeffs, evalCoeffs_add, evalCoeffs_scale]
    simp only [evalCoeffs, Int.cast_zero, zero_add, ih]
    ring

theorem evalCoeffs_zero {R : Type*} [CommRing R] (u : R) (as : List ℤ)
    (ha : ∀ a ∈ as, a = 0) : evalCoeffs u as = 0 := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    have hz : a = 0 := ha a (by simp)
    have hs : ∀ b ∈ as, b = 0 := fun b hb => ha b (by simp [hb])
    simp [evalCoeffs, hz, ih hs]

def multiplicationResidual (p : ℤ) (f a b c q h : List ℤ) : List ℤ :=
  addCoeffs (mulCoeffs a b) (scaleCoeffs (-1)
    (addCoeffs (mulCoeffs f q) (addCoeffs c (scaleCoeffs p h))))

theorem multiplication_identity (p : ℤ) (f a b c q h : List ℤ)
    (hc : ∀ v ∈ multiplicationResidual p f a b c q h, v = 0) :
    evalCoeffs (X : ℤ[X]) a * evalCoeffs X b =
      evalCoeffs X f * evalCoeffs X q + evalCoeffs X c + C p * evalCoeffs X h := by
  have he := evalCoeffs_zero (X : ℤ[X]) _ hc
  simp only [multiplicationResidual, evalCoeffs_add, evalCoeffs_scale,
    evalCoeffs_mul, Int.cast_neg, Int.cast_one, neg_one_mul] at he
  rw [show (C p : ℤ[X]) = (p : ℤ[X]) from C_eq_intCast p]
  linear_combination he

end JonesRec.Character.Riley

#print axioms JonesRec.Character.Riley.multiplication_identity
