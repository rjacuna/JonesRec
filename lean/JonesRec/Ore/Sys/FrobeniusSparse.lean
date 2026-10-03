import JonesRec.Ore.Sys.FrobeniusCheckpoints
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.FieldTheory.Finite.Basic

/-! Sparse Frobenius certificates. In the prime field, raising a polynomial
to p is exponent dilation, with no coefficient exponentiation. Integer
quotient identities can therefore replace kernel polynomial division and
modular exponentiation; their arithmetic can use the existing L9 checker.
-/
namespace JonesRec.Ore.Native
open Polynomial JonesRec.Ore.Sys

theorem expand_zmod_eq_pow {p : ℕ} [Fact p.Prime] (a : Polynomial (ZMod p)) :
    Polynomial.expand (ZMod p) p a = a ^ p := by
  have hf : frobenius (ZMod p) p = RingHom.id (ZMod p) := by
    ext x
    exact ZMod.pow_card x
  simpa only [hf, Polynomial.map_id] using
    (Polynomial.map_frobenius_expand (R := ZMod p) p a)

/-- A producer supplies an integer identity. The p-multiple disappears
after reduction; no modular division algorithm is part of this proof. -/
theorem expand_mod_of_integer_identity {p : ℕ}
    (a f b quotient correction : Polynomial ℤ)
    (h : Polynomial.expand ℤ p a = quotient * f + b + C (p : ℤ) * correction) :
    Polynomial.expand (ZMod p) p (a.map (Int.castRingHom (ZMod p))) =
      quotient.map (Int.castRingHom (ZMod p)) * f.map (Int.castRingHom (ZMod p)) +
        b.map (Int.castRingHom (ZMod p)) := by
  have hm := congrArg (Polynomial.map (Int.castRingHom (ZMod p))) h
  have hp : (Int.castRingHom (ZMod p)) (p : ℤ) = 0 := by
    rw [map_natCast]
    exact ZMod.natCast_self p
  simpa only [Polynomial.map_expand, Polynomial.map_add, Polynomial.map_mul,
    Polynomial.map_C, hp, C_0, zero_mul, add_zero] using hm

/-- Connect a checked sparse remainder identity to the Frobenius chain.
Neither monicity nor a remainder algorithm is needed for this step. -/
theorem phiM_sparse_frobenius_step {p : ℕ} [Fact p.Prime]
    {f a b quotient : List (ZMod p)} {j : ℕ}
    (hprev : phiM f a = phiM f [0,1] ^ (p ^ j))
    (hstep : Polynomial.expand (ZMod p) p (polyL a) =
      polyL quotient * polyL f + polyL b) :
    phiM f b = phiM f [0,1] ^ (p ^ (j+1)) := by
  have hf : phiM f f = 0 := (phiM_eq_zero_iff f f).2 dvd_rfl
  have hs := congrArg (Ideal.Quotient.mk (Ideal.span {polyL f})) hstep
  rw [expand_zmod_eq_pow, map_pow, map_add, map_mul] at hs
  change (phiM f a) ^ p = phiM f quotient * phiM f f + phiM f b at hs
  rw [hf, mul_zero, zero_add] at hs
  rw [← hs, hprev, ← pow_mul, ← pow_succ]

end JonesRec.Ore.Native
#print axioms JonesRec.Ore.Native.expand_zmod_eq_pow
#print axioms JonesRec.Ore.Native.expand_mod_of_integer_identity
#print axioms JonesRec.Ore.Native.phiM_sparse_frobenius_step
