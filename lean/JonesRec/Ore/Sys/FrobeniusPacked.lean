import JonesRec.Recon.PackedModularCircuit
import JonesRec.Ore.Sys.FrobeniusCheckpoints
import Mathlib.Algebra.Polynomial.Expand

/-! One carry-free Nat equality certifies an exact sparse integer Frobenius
identity. Positive and negative correction parts are separated before packing.
There is no modular exponentiation or per-coefficient digit search. -/
namespace JonesRec.Ore.Native
open Polynomial JonesRec.Ore.PackedNat JonesRec.Ore.Sys

noncomputable def liftedNatPoly (l : List ℕ) : ℤ[X] :=
  (JonesRec.Ore.PackedNat.poly l).map (Nat.castRingHom ℤ)

lemma liftedNatPoly_mod {p : ℕ} (l : List ℕ) :
    (liftedNatPoly l).map (Int.castRingHom (ZMod p)) =
      polyL (l.map (Nat.cast : ℕ → ZMod p)) := by
  ext i
  simp [liftedNatPoly, coeff_polyL, JonesRec.Ore.PackedNat.coeff_poly,
    Polynomial.coeff_map]
  cases l[i]? <;> simp

lemma packedNat_eval_one (l : List ℕ) :
    (JonesRec.Ore.PackedNat.poly l).eval 1 = l.sum := by
  induction l with
  | nil => simp [JonesRec.Ore.PackedNat.poly]
  | cons c l ih => simp [JonesRec.Ore.PackedNat.poly, ih]

/-- Equality at a carry-free base determines all polynomial coefficients. -/
theorem nat_poly_eq_of_packed_eval {P Q : ℕ[X]} {base : ℕ}
    (hb : 0 < base) (hP : P.eval 1 < base) (hQ : Q.eval 1 < base)
    (he : P.eval base = Q.eval base) : P = Q := by
  ext i
  rw [coeff_eq_digit P base hb (fun k => lt_of_le_of_lt
      (Recon.PolynomialCircuit.nat_coeff_le_eval_one P k) hP),
    coeff_eq_digit Q base hb (fun k => lt_of_le_of_lt
      (Recon.PolynomialCircuit.nat_coeff_le_eval_one Q k) hQ), he]

/-- Check the split identity using one big-natural multiplication. All lists
are nonnegative; signed correction is reconstructed only after mapping to Z. -/
theorem sparse_integer_identity_of_packed (p base : ℕ)
    (a f b quotient correctionPlus correctionMinus : List ℕ)
    (hb : 0 < base)
    (hleft : a.sum + p * correctionMinus.sum < base)
    (hright : quotient.sum * f.sum + b.sum + p * correctionPlus.sum < base)
    (hpack : Nat.ofDigits (base ^ p) a + p * Nat.ofDigits base correctionMinus =
      Nat.ofDigits base quotient * Nat.ofDigits base f + Nat.ofDigits base b +
        p * Nat.ofDigits base correctionPlus) :
    Polynomial.expand ℤ p (liftedNatPoly a) =
      liftedNatPoly quotient * liftedNatPoly f + liftedNatPoly b +
        C (p : ℤ) * (liftedNatPoly correctionPlus - liftedNatPoly correctionMinus) := by
  let P := Polynomial.expand ℕ p (JonesRec.Ore.PackedNat.poly a) +
    C p * JonesRec.Ore.PackedNat.poly correctionMinus
  let Q := JonesRec.Ore.PackedNat.poly quotient * JonesRec.Ore.PackedNat.poly f +
    JonesRec.Ore.PackedNat.poly b + C p * JonesRec.Ore.PackedNat.poly correctionPlus
  have heval (l : List ℕ) (x : ℕ) :
      (Polynomial.expand ℕ p (JonesRec.Ore.PackedNat.poly l)).eval x =
        Nat.ofDigits (x ^ p) l := by
    rw [Polynomial.expand_eq_comp_X_pow, Polynomial.eval_comp]
    simp only [Polynomial.eval_pow, Polynomial.eval_X, eval_poly]
  have hPQ : P = Q := nat_poly_eq_of_packed_eval hb
    (by simpa [P, heval, ← eval_poly, packedNat_eval_one] using hleft)
    (by simpa [Q, packedNat_eval_one] using hright)
    (by simpa [P, Q, heval, eval_poly] using hpack)
  have hZ := congrArg (Polynomial.map (Nat.castRingHom ℤ)) hPQ
  change Polynomial.map (Nat.castRingHom ℤ) P = Polynomial.map (Nat.castRingHom ℤ) Q at hZ
  simp only [P, Q, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_expand,
    Polynomial.map_C] at hZ
  change Polynomial.expand ℤ p (liftedNatPoly a) + C (p : ℤ) * liftedNatPoly correctionMinus =
    liftedNatPoly quotient * liftedNatPoly f + liftedNatPoly b + C (p : ℤ) * liftedNatPoly correctionPlus at hZ
  linear_combination hZ
end JonesRec.Ore.Native
#print axioms JonesRec.Ore.Native.sparse_integer_identity_of_packed
