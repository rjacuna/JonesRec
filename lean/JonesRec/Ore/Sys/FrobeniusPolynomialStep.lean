import JonesRec.Ore.Sys.FrobeniusNatStep

/-! The sparse quotient can have ten thousand coefficients. Keep its
polynomial image opaque, without constructing a second mapped coefficient
list solely for the quotient that disappears in the ideal quotient. -/
namespace JonesRec.Ore.Native
open Polynomial JonesRec.Ore.Sys

theorem sparse_mod_poly_of_nat_integer_identity {p : ℕ}
    (a f b quotient plus minus : List ℕ)
    (h : Polynomial.expand ℤ p (liftedNatPoly a) =
      liftedNatPoly quotient * liftedNatPoly f + liftedNatPoly b +
        C (p : ℤ) * (liftedNatPoly plus - liftedNatPoly minus)) :
    Polynomial.expand (ZMod p) p (polyL (a.map (Nat.cast : ℕ → ZMod p))) =
      (liftedNatPoly quotient).map (Int.castRingHom (ZMod p)) *
        polyL (f.map (Nat.cast : ℕ → ZMod p)) +
      polyL (b.map (Nat.cast : ℕ → ZMod p)) := by
  have hmod := expand_mod_of_integer_identity (p := p)
    (liftedNatPoly a) (liftedNatPoly f) (liftedNatPoly b)
    (liftedNatPoly quotient) (liftedNatPoly plus - liftedNatPoly minus) h
  rw [liftedNatPoly_mod a, liftedNatPoly_mod f, liftedNatPoly_mod b] at hmod
  exact hmod

theorem phiM_sparse_polynomial_frobenius_step {p : ℕ} [Fact p.Prime]
    {f a b : List (ZMod p)} {quotient : Polynomial (ZMod p)} {j : ℕ}
    (hprev : phiM f a = phiM f [0,1] ^ (p ^ j))
    (hstep : Polynomial.expand (ZMod p) p (polyL a) =
      quotient * polyL f + polyL b) :
    phiM f b = phiM f [0,1] ^ (p ^ (j+1)) := by
  have hf : phiM f f = 0 := (phiM_eq_zero_iff f f).2 dvd_rfl
  have hs := congrArg (Ideal.Quotient.mk (Ideal.span {polyL f})) hstep
  rw [expand_zmod_eq_pow, map_pow, map_add, map_mul] at hs
  change (phiM f a) ^ p = Ideal.Quotient.mk _ quotient * phiM f f + phiM f b at hs
  rw [hf, mul_zero, zero_add] at hs
  rw [← hs, hprev, ← pow_mul, ← pow_succ]

end JonesRec.Ore.Native
#print axioms JonesRec.Ore.Native.sparse_mod_poly_of_nat_integer_identity
#print axioms JonesRec.Ore.Native.phiM_sparse_polynomial_frobenius_step
