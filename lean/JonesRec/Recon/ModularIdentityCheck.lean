import JonesRec.Recon.PackedModularCircuit
import Mathlib.FieldTheory.Finite.Basic

/-!
Kernel checks of the symbolic modular checker, including deliberately false
identities, insufficient height/degree bounds and a truncated digit check.
Kept out of the umbrella library import, like Recon.Check.

The last two results distinguish a symbolic polynomial identity from an
identity of the periodic functions obtained by specializing q in a finite
field. No recurrence or sequence annihilation hypothesis occurs here.
-/

namespace JonesRec.Recon.ModularIdentityCheck

open PolynomialCircuit

def x : Expr 2 := .var 0
def y : Expr 2 := .var 1
def neg (e : Expr 2) : Expr 2 := .mul (.int (-1)) e
def binomial : Expr 2 :=
  .add (.pow (.add x y) 2)
    (neg (.add (.add (.pow x 2) (.mul (.int 2) (.mul x y))) (.pow y 2)))

example : check binomial 3 9 [5,7] 0 = true := by decide

/-- Checks the signed circuit and transports it to every commutative ring. -/
theorem binomial_identity {R : Type*} [CommRing R] (a b : R) :
    (a+b)^2 = a^2+2*a*b+b^2 := by
  have h := check_sound binomial 3 9 [5,7] 0 (by decide) ![a,b]
  simp only [binomial,x,y,neg,eval,Int.cast_neg,Int.cast_one,Int.cast_ofNat,
    Matrix.cons_val_zero,Matrix.cons_val_one] at h
  change (a+b)^2+(-1)*(a^2+2*(a*b)+b^2) = 0 at h
  rw [neg_one_mul,← sub_eq_add_neg] at h
  simpa only [mul_assoc] using sub_eq_zero.mp h

-- A changed constant must be rejected.
example : check (.add binomial (.int 1)) 3 10 [5,7] 20 = false := by decide

-- Zero residues alone do not prove an integer is zero: 35 is zero mod 5,7.
example : digitsCheck 36 5 1 35 0 = true := by decide
example : digitsCheck 36 7 1 35 0 = true := by decide
example : check (.int 35 : Expr 2) 1 36 [5,7] 1 = false := by decide

-- A packing collision is rejected by the degree guard.
example : packedParts 2 3 (.add y (neg (.pow x 3))) = (27,27) := by decide
example : check (.add y (neg (.pow x 3))) 2 3 [5] 0 = false := by decide

-- Treating a signed packed integer as one residue would accept 4-1 mod 3.
example : (4-1 : ℕ) % 3 = 0 := by decide
example : check (.add x (.int (-1))) 2 4 [3] 4 = false := by decide

-- Leading zero digits do not excuse a nonzero unexamined tail.
example : digitsCheck 2 3 1 4 0 = false := by decide
example : check (.pow x 2) 3 2 [3] 1 = false := by decide

-- Prime powers are allowed; pairwise coprimality is the actual requirement.
example : check binomial 3 9 [4,9] 0 = true := by decide
example : check binomial 3 9 [5,5] 0 = false := by decide

/-- An all-n finite-field identity can be an artifact of q's finite order. -/
theorem periodic_index_alias {p L : ℕ} [Fact p.Prime]
    (g : ZMod p) (hg : g ≠ 0) (hL : p-1 ∣ L) (n : ℕ) :
    g^(L*n)-1 = 0 := by
  obtain ⟨k,rfl⟩ := hL
  rw [Nat.mul_assoc,pow_mul,ZMod.pow_card_sub_one_eq_one hg,one_pow,sub_self]

/-- The same expression with an independent formal Q is nonzero. -/
theorem formal_index_not_zero (L : ℕ) (hL : 0 < L) :
    (Polynomial.X^L-1 : Polynomial ℤ) ≠ 0 := by
  intro h
  have hc := congrArg (fun P : Polynomial ℤ => P.coeff L) h
  simp [Polynomial.coeff_one,Nat.ne_of_gt hL] at hc

#print axioms binomial_identity
#print axioms periodic_index_alias
#print axioms formal_index_not_zero
#print axioms JonesRec.Recon.polynomial_mv_eq_zero_of_specializations
#print axioms JonesRec.Recon.PolynomialCircuit.check_sound

end JonesRec.Recon.ModularIdentityCheck
