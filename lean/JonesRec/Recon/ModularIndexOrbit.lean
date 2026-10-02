import JonesRec.Recon.ModularCircuitSpecialization
import Mathlib.GroupTheory.OrderOfElement

/-! Bounded symbolic identities from finite-field index orbits.

For a proved finite circuit H(q,Q), sufficiently many distinct powers of g
turn H(g,g^n)=0 into H(g,Q)=0. The existing q-interpolation and CRT theorem
then proves H=0. This does not identify H with an arbitrary sequence residual.
The degree and orbit guards are essential: short finite-field periods can
erase a nonzero operator for every sequence index.
-/
namespace JonesRec.Recon.ModularIndexOrbit
open PolynomialCircuit Polynomial ModularCircuitSpecialization
open scoped Matrix

noncomputable def inQ {R : Type*} [CommRing R] (e : Expr 2) (g : R) : Polynomial R :=
  PolynomialCircuit.eval ![C g,X] e

theorem inQ_degree {R : Type*} [CommRing R] (e : Expr 2) (g : R) :
    (inQ e g).natDegree ≤ PolynomialCircuit.degree e 1 := by
  induction e with
  | int c => simp [inQ,PolynomialCircuit.eval,PolynomialCircuit.degree]
  | var i =>
    fin_cases i <;> simp [inQ,PolynomialCircuit.eval,PolynomialCircuit.degree]
    exact natDegree_X_le
  | add a b ha hb => exact (natDegree_add_le _ _).trans (max_le_max ha hb)
  | mul a b ha hb => exact natDegree_mul_le.trans (Nat.add_le_add ha hb)
  | pow a n ha =>
    exact natDegree_pow_le.trans (by
      simpa [Nat.mul_comm,inQ,PolynomialCircuit.degree] using Nat.mul_le_mul_left n ha)

theorem eval_inQ {R : Type*} [CommRing R] (e : Expr 2) (g Q : R) :
    Polynomial.eval Q (inQ e g) = PolynomialCircuit.eval ![g,Q] e := by
  induction e with
  | int c => simp [inQ,PolynomialCircuit.eval]
  | var i => fin_cases i <;> simp [inQ,PolynomialCircuit.eval]
  | add a b ha hb => simpa [inQ,PolynomialCircuit.eval] using congrArg₂ (·+·) ha hb
  | mul a b ha hb => simpa [inQ,PolynomialCircuit.eval] using congrArg₂ (·*·) ha hb
  | pow a n ha => simpa [inQ,PolynomialCircuit.eval] using congrArg (·^n) ha

theorem powers_injective_of_order_gt {M : Type*} [Monoid M] (g : M) (d : ℕ)
    (horder : d < orderOf g) :
    Function.Injective (fun i : Fin (d+1) => g^i.val) := by
  intro i j h
  apply Fin.ext
  exact pow_injOn_Iio_orderOf
    ((Nat.le_of_lt_succ i.isLt).trans_lt horder)
    ((Nat.le_of_lt_succ j.isLt).trans_lt horder) h

/-- Checking degreeQ+1 distinct index powers retains the entire formal Q. -/
theorem formal_Q_zero_of_orbit {R : Type*} [CommRing R] [IsDomain R]
    (e : Expr 2) (g : R)
    (hseparate : Function.Injective
      (fun i : Fin (PolynomialCircuit.degree e 1 + 1) => g^i.val))
    (hzero : ∀ i : Fin (PolynomialCircuit.degree e 1 + 1),
      PolynomialCircuit.eval ![g,g^i.val] e = 0) : inQ e g = 0 := by
  apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hseparate
  · intro i
    rw [eval_inQ]
    exact hzero i
  · rw [Fintype.card_fin]
    exact (inQ_degree e g).trans_lt (Nat.lt_succ_self _)

/-- A finite deterministic q/Q identity check; no sequence or Ann premise. -/
theorem zero_of_power_orbits (e : Expr 2) (L : ℕ) (hL : 0 < L)
    (hdegree : ∀ i, PolynomialCircuit.degree e i < L) (ps : List ℕ)
    (hprime : ∀ p ∈ ps, p.Prime) (hnodup : ps.Nodup)
    (hmass : mass e < ps.prod) (points : ∀ p, Finset (ZMod p))
    (hpoints : ∀ p ∈ ps, PolynomialCircuit.degree e 0 < (points p).card)
    (hseparate : ∀ p ∈ ps, ∀ g ∈ points p,
      Function.Injective (fun i : Fin (PolynomialCircuit.degree e 1 + 1) => g^i.val))
    (hzero : ∀ p ∈ ps, ∀ g ∈ points p,
      ∀ i : Fin (PolynomialCircuit.degree e 1 + 1),
      PolynomialCircuit.eval ![g,g^i.val] e = 0) :
    ∀ {R : Type*} [CommRing R] (xs : Fin 2 → R), PolynomialCircuit.eval xs e = 0 := by
  apply zero_of_specializations e L hL hdegree ps hprime hnodup hmass points hpoints
  intro p hp g hg
  letI : Fact p.Prime := ⟨hprime p hp⟩
  exact formal_Q_zero_of_orbit e g (hseparate p hp g hg) (hzero p hp g hg)

#print axioms formal_Q_zero_of_orbit
#print axioms zero_of_power_orbits
end JonesRec.Recon.ModularIndexOrbit
