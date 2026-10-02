import JonesRec.Recon.CRT
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Polynomial.Roots

/-!
# Bounded symbolic identities from modular checks

After clearing rational denominators, integer polynomial coefficients can
be certified as zero by pairwise coprime moduli whose product exceeds their
proved absolute bound. No reconstruction algorithm is trusted.

`polynomial_mv_eq_zero_of_specializations` additionally permits specializing
one variable (usually q) while retaining every other variable symbolically.
It requires more distinct points than the proved degree in that variable.
One arbitrary point per prime is insufficient with only a coefficient-height
CRT bound; a separating integer point requires the stronger evaluated-height
bound (as in `PolynomialCircuit.zero_of_modular`). Checking only q^n in a
finite field also introduces a periodic index alias.
These theorems certify algebra; identifying the polynomial with a sequence
residual, denominator regularity and summation boundaries are separate.
-/

namespace JonesRec.Recon

open Polynomial

theorem int_eq_zero_of_moduli {ms : List ℕ} (co : ms.Pairwise Nat.Coprime)
    {a : ℤ} {B : ℕ} (hB : a.natAbs ≤ B) (hM : B < ms.prod)
    (hmod : ∀ m ∈ ms, (a : ZMod m) = 0) : a = 0 := by
  apply Int.eq_zero_of_abs_lt_dvd
    (list_prod_dvd_of_coprime co fun m hm =>
      (ZMod.intCast_zmod_eq_zero_iff_dvd a m).mp (hmod m hm))
  rw [Int.abs_eq_natAbs]
  exact_mod_cast lt_of_le_of_lt hB hM

/-- All variables remain symbolic in each modular polynomial check. -/
theorem mvPolynomial_eq_zero_of_moduli {σ : Type*} (P : MvPolynomial σ ℤ)
    {ms : List ℕ} (co : ms.Pairwise Nat.Coprime) {B : ℕ}
    (hB : ∀ e, (MvPolynomial.coeff e P).natAbs ≤ B) (hM : B < ms.prod)
    (hmod : ∀ m ∈ ms, MvPolynomial.map (Int.castRingHom (ZMod m)) P = 0) :
    P = 0 := by
  apply MvPolynomial.ext
  intro e
  rw [MvPolynomial.coeff_zero]
  apply int_eq_zero_of_moduli co (hB e) hM
  intro m hm
  have h := congrArg (MvPolynomial.coeff e) (hmod m hm)
  simpa only [MvPolynomial.coeff_map, Int.coe_castRingHom,
    MvPolynomial.coeff_zero] using h

/-- A singled-out variable with arbitrary symbolic polynomial parameters. -/
theorem polynomial_mv_eq_zero_of_moduli {σ : Type*}
    (P : Polynomial (MvPolynomial σ ℤ)) {ms : List ℕ}
    (co : ms.Pairwise Nat.Coprime) {B : ℕ}
    (hB : ∀ k e, (MvPolynomial.coeff e (P.coeff k)).natAbs ≤ B)
    (hM : B < ms.prod)
    (hmod : ∀ m ∈ ms,
      P.map (MvPolynomial.map (Int.castRingHom (ZMod m))) = 0) : P = 0 := by
  apply Polynomial.ext
  intro k
  rw [Polynomial.coeff_zero]
  apply mvPolynomial_eq_zero_of_moduli (P.coeff k) co (hB k) hM
  intro m hm
  have h := congrArg (fun T => T.coeff k) (hmod m hm)
  simpa only [Polynomial.coeff_map, Polynomial.coeff_zero] using h

/-- More than d distinct q-values per prime plus a coefficient-height bound
prove a symbolic characteristic-zero identity. Other variables are never
sampled. The finite-field points must be distinct in that field. -/
theorem polynomial_mv_eq_zero_of_specializations {σ : Type*}
    (P : Polynomial (MvPolynomial σ ℤ)) {ps : List ℕ}
    (hp : ∀ p ∈ ps, p.Prime) (hnd : ps.Nodup) {B d : ℕ}
    (hB : ∀ k e, (MvPolynomial.coeff e (P.coeff k)).natAbs ≤ B)
    (hM : B < ps.prod) (hd : P.natDegree ≤ d)
    (points : ∀ p : ℕ, Finset (ZMod p))
    (hpoints : ∀ p ∈ ps, d < (points p).card)
    (heval : ∀ p ∈ ps, ∀ g ∈ points p,
      (P.map (MvPolynomial.map (Int.castRingHom (ZMod p)))).eval
        (MvPolynomial.C g) = 0) : P = 0 := by
  apply polynomial_mv_eq_zero_of_moduli P (pairwise_coprime_of_primes hp hnd) hB hM
  intro p hpm
  letI : Fact p.Prime := ⟨hp p hpm⟩
  apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
    (f := fun g : points p => MvPolynomial.C g.val)
    ((MvPolynomial.C_injective σ (ZMod p)).comp Subtype.val_injective)
  · intro g
    exact heval p hpm g.val g.property
  · rw [Fintype.card_coe]
    exact lt_of_le_of_lt (Polynomial.natDegree_map_le.trans hd) (hpoints p hpm)

end JonesRec.Recon
