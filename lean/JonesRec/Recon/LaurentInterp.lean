import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Int.Interval

/-!
# Interpolation of Laurent polynomials: uniqueness, the band Vandermonde, reduction mod p

The solver (`aj/qhsolve.py`, `vandermonde_solve`) recovers a Laurent polynomial whose exponents lie in a band
`lo, lo+1, …, lo+n-1` from its values at points `q_i` of `GF(p)`.  It builds `V[i, t] = q_i^(lo+t)`, solves on the
first `n` points by one Gaussian elimination (raising "singular Vandermonde system" if a pivot is missing), and
checks the remaining points.  `_vandermonde_fast` does the same by dividing the values by `q_i^lo`, which turns the
Laurent fit into ordinary polynomial interpolation of degree `< n`.  This file states the mathematics those steps
rely on, as thin wrappers over Mathlib.

* **Band.**  `InBand P lo n` says every exponent of `P` lies in `[lo, lo+n)`; `SupportedIn P lo hi` says the
  support of the underlying `Finsupp` lies in `Finset.Icc lo hi`.  Then `P = T lo * toLaurent (bandPoly P lo n)`
  with `degree (bandPoly P lo n) < n` (`eq_T_mul_toLaurent_bandPoly`, `degree_bandPoly_lt`), and evaluating at a
  unit `x` gives `x^lo * (bandPoly P lo n)(x)` (`eval₂_eq_of_inBand`) — the division by `q^es[0]` of the fast path.
* **Lagrange uniqueness** (`eq_of_inBand_of_eval_eq`, `eq_of_supportedIn_of_eval_eq`).  Over an integral domain,
  two Laurent polynomials in the same band `[lo, hi]` that agree at more than `hi - lo` distinct units are equal.
  The proof is Mathlib's `Polynomial.eq_of_degrees_lt_of_eval_index_eq` after the shift above.
* **Vandermonde form** (`bandVandermonde`, `bandVandermonde_mulVec_injective`, `det_bandVandermonde_ne_zero`,
  `bandVandermonde_solve_unique`).  The matrix `V[i, t] = q_i^(lo+t)` of the Python, as a map from coefficient
  vectors to value vectors, is injective when the points are distinct units and `#points ≥ #exponents`; its square
  block on the first `n` points has nonzero determinant, so over `ZMod p` the elimination never meets the
  "singular" branch and its solution is the only one.  The proof is Mathlib's
  `Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero` after the same shift; `bandVandermonde_mulVec_eq_eval₂`
  identifies the matrix product with Laurent evaluation.  Only consecutive exponents are covered: the Python's
  non-consecutive branch is a generalised Vandermonde, which can be singular over a finite field, and there the
  runtime pivot check is the guard.
* **Reduction mod p** (`reduceMod`, `eval₂_reduceMod`, `reduceMod_eq_of_inBand_of_eval_eq`,
  `coeff_modEq_of_supportedIn_of_eval_eq`).  Reducing the coefficients of `P : ℤ[T;T⁻¹]` and then evaluating at
  `g : (ZMod p)ˣ` is evaluating `P` in `ZMod p` at `g`; and two integral Laurent polynomials in the band `[lo, hi]`
  whose values agree at `hi - lo + 1` distinct units of `ZMod p` are coefficientwise congruent mod `p`.  This is the
  statement the per-prime interpolation gives to the CRT step: the residues it hands on are the residues of the
  true integer coefficients.
* **The solved vector is the reduced coefficients** (`bandVandermonde_solve_eq_coeff`,
  `bandVandermonde_solve_eq_coeff_zmod`).  If `P` is in the band `[lo, lo + n)` and `c` solves
  `V c = (P(q_i))_i` on `m ≥ n` distinct units, then `c t` is the image of the coefficient `P.coeff (lo + t)`; over
  `ZMod p` it is `(P.coeff (lo + t) : ZMod p)`.  This is the output of `vandermonde_solve` that CRT consumes.

Nothing here mentions the Jones polynomial.  `JonesRec/Recon/Pipeline.lean` supplies the band and the values for
`J_K(N)`, under the integrality hypothesis it names there.
-/

namespace JonesRec.Recon

open LaurentPolynomial Finset
open scoped Polynomial Matrix
open Polynomial (monomial toLaurent mem_degreeLT degree_monomial_le toLaurent_C_mul_T)

section Band

variable {R : Type*} [CommSemiring R]

/-- Every exponent of `P` lies in the band `[lo, lo + n)`. -/
def InBand (P : R[T;T⁻¹]) (lo : ℤ) (n : ℕ) : Prop :=
  ∀ e, P.coeff e ≠ 0 → lo ≤ e ∧ e < lo + n

/-- The support of the underlying `Finsupp` of `P` lies in `[lo, hi]`. -/
def SupportedIn (P : R[T;T⁻¹]) (lo hi : ℤ) : Prop :=
  P.coeff.support ⊆ Finset.Icc lo hi

theorem SupportedIn.inBand {P : R[T;T⁻¹]} {lo hi : ℤ} (h : SupportedIn P lo hi) :
    InBand P lo (hi + 1 - lo).toNat := by
  intro e he
  have := Finset.mem_Icc.mp (h (Finsupp.mem_support_iff.mpr he))
  omega

/-- The ordinary polynomial `∑_{t<n} c_{lo+t} X^t` read off the band `[lo, lo + n)` of `P`. -/
noncomputable def bandPoly (P : R[T;T⁻¹]) (lo : ℤ) (n : ℕ) : R[X] :=
  ∑ t ∈ range n, monomial t (P.coeff (lo + t))

theorem coeff_C_mul_T (a : R) (m e : ℤ) :
    (C a * T m : R[T;T⁻¹]).coeff e = if m = e then a else 0 := by
  rw [← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

/-- A Laurent polynomial in the band `[lo, lo + n)` is the sum of its `n` band monomials. -/
theorem eq_sum_of_inBand {P : R[T;T⁻¹]} {lo : ℤ} {n : ℕ} (h : InBand P lo n) :
    P = ∑ t ∈ range n, C (P.coeff (lo + t)) * T (lo + t) := by
  ext e
  rw [AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
  simp only [coeff_C_mul_T]
  by_cases he : lo ≤ e ∧ e < lo + n
  · rw [Finset.sum_eq_single (e - lo).toNat]
    · have : lo + ((e - lo).toNat : ℤ) = e := by omega
      rw [if_pos this, this]
    · intro b _ hb
      have : lo + (b : ℤ) ≠ e := by omega
      simp [this]
    · intro hn; exfalso; apply hn; simp; omega
  · have h0 : P.coeff e = 0 := by
      by_contra hne; exact he (h e hne)
    rw [h0]
    refine (Finset.sum_eq_zero fun t _ => ?_).symm
    split_ifs with ht
    · rw [ht, h0]
    · rfl

/-- The shift: a band Laurent polynomial is `T lo` times an ordinary polynomial. -/
theorem eq_T_mul_toLaurent_bandPoly {P : R[T;T⁻¹]} {lo : ℤ} {n : ℕ} (h : InBand P lo n) :
    P = T lo * toLaurent (bandPoly P lo n) := by
  conv_lhs => rw [eq_sum_of_inBand h]
  simp only [bandPoly, map_sum, toLaurent_C_mul_T, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [T_add, mul_left_comm]

theorem degree_bandPoly_lt [Nontrivial R] (P : R[T;T⁻¹]) (lo : ℤ) (n : ℕ) :
    (bandPoly P lo n).degree < n := by
  rw [← mem_degreeLT]
  refine Submodule.sum_mem _ fun t ht => ?_
  rw [mem_degreeLT]
  refine lt_of_le_of_lt (degree_monomial_le _ _) ?_
  exact_mod_cast Finset.mem_range.mp ht

variable {S : Type*} [CommSemiring S]

/-- Evaluating a band Laurent polynomial at a unit `x` is `x^lo` times the shifted polynomial at `x`: the division
by `q^es[0]` in `_vandermonde_fast`. -/
theorem eval₂_eq_of_inBand (f : R →+* S) (x : Sˣ) {P : R[T;T⁻¹]} {lo : ℤ} {n : ℕ}
    (h : InBand P lo n) :
    eval₂ f x P = (x ^ lo : Sˣ).val * (bandPoly P lo n).eval₂ f (x : S) := by
  conv_lhs => rw [eq_T_mul_toLaurent_bandPoly h]
  rw [map_mul, eval₂_T, eval₂_toLaurent]

end Band

section Domain

variable {F : Type*} [CommRing F] [IsDomain F]

/-- **Lagrange uniqueness for Laurent polynomials.**  Two Laurent polynomials over an integral domain in the band
`[lo, lo + n)` that agree at `n` distinct units are equal. -/
theorem eq_of_inBand_of_eval_eq {P Q : F[T;T⁻¹]} {lo : ℤ} {n : ℕ}
    (hP : InBand P lo n) (hQ : InBand Q lo n) (s : Finset Fˣ) (hs : n ≤ s.card)
    (heval : ∀ x ∈ s, eval₂ (RingHom.id F) x P = eval₂ (RingHom.id F) x Q) : P = Q := by
  have hpq : bandPoly P lo n = bandPoly Q lo n := by
    refine Polynomial.eq_of_degrees_lt_of_eval_index_eq (v := fun x : Fˣ => (x : F)) s
      Units.val_injective.injOn
      (lt_of_lt_of_le (degree_bandPoly_lt P lo n) (by exact_mod_cast hs))
      (lt_of_lt_of_le (degree_bandPoly_lt Q lo n) (by exact_mod_cast hs)) fun x hx => ?_
    have := heval x hx
    rw [eval₂_eq_of_inBand _ _ hP, eval₂_eq_of_inBand _ _ hQ] at this
    exact (Units.isUnit _).mul_left_cancel this
  rw [eq_T_mul_toLaurent_bandPoly hP, eq_T_mul_toLaurent_bandPoly hQ, hpq]

/-- **Lagrange uniqueness, support form.**  Supports in `[lo, hi]`, agreement at more than `hi - lo` distinct
units. -/
theorem eq_of_supportedIn_of_eval_eq {P Q : F[T;T⁻¹]} {lo hi : ℤ}
    (hP : SupportedIn P lo hi) (hQ : SupportedIn Q lo hi) (s : Finset Fˣ)
    (hs : hi - lo < s.card)
    (heval : ∀ x ∈ s, eval₂ (RingHom.id F) x P = eval₂ (RingHom.id F) x Q) : P = Q :=
  eq_of_inBand_of_eval_eq hP.inBand hQ.inBand s (by omega) heval

end Domain

section Vandermonde

variable {F : Type*} [CommRing F]

/-- The Python matrix `V[i, t] = q_i^(lo+t)`: coefficient vectors on the exponents `lo, …, lo+n-1` to values at
the points `q_0, …, q_{m-1}`. -/
noncomputable def bandVandermonde (lo : ℤ) {m n : ℕ} (q : Fin m → Fˣ) : Matrix (Fin m) (Fin n) F :=
  Matrix.of fun i t => ((q i) ^ (lo + (t : ℕ) : ℤ) : Fˣ).val

/-- The matrix product is Laurent evaluation of `∑_t c_t T^(lo+t)` at each point. -/
theorem bandVandermonde_mulVec_eq_eval₂ (lo : ℤ) {m n : ℕ} (q : Fin m → Fˣ) (c : Fin n → F)
    (i : Fin m) :
    (bandVandermonde lo q *ᵥ c) i =
      eval₂ (RingHom.id F) (q i) (∑ t : Fin n, C (c t) * T (lo + (t : ℕ))) := by
  simp only [Matrix.mulVec, dotProduct, bandVandermonde, Matrix.of_apply, map_sum,
    eval₂_C_mul_T, RingHom.id_apply]
  exact Finset.sum_congr rfl fun t _ => mul_comm _ _

variable [IsDomain F]

theorem bandVandermonde_mulVec_eq_zero {lo : ℤ} {m n : ℕ} {q : Fin m → Fˣ}
    (hq : Function.Injective q) (hnm : n ≤ m) {v : Fin n → F}
    (hv : bandVandermonde lo q *ᵥ v = 0) : v = 0 := by
  let w : Fin n → F := fun i => (q (Fin.castLE hnm i) : F)
  have hw : Function.Injective w :=
    Units.val_injective.comp (hq.comp (Fin.castLE_injective hnm))
  refine Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero hw fun j => ?_
  have h := congrFun hv (Fin.castLE hnm j)
  simp only [Matrix.mulVec, dotProduct, bandVandermonde, Matrix.of_apply, Pi.zero_apply] at h
  have hsplit : ∀ t : Fin n, ((q (Fin.castLE hnm j)) ^ (lo + (t : ℕ) : ℤ) : Fˣ).val * v t =
      ((q (Fin.castLE hnm j)) ^ lo : Fˣ).val * (v t * w j ^ (t : ℕ)) := by
    intro t
    rw [zpow_add, zpow_natCast, Units.val_mul, Units.val_pow_eq_pow_val]
    ring
  simp only [hsplit, ← Finset.mul_sum] at h
  exact (mul_eq_zero.mp h).resolve_left (Units.ne_zero _)

/-- **The band Vandermonde map is injective** for distinct units and `#points ≥ #exponents`. -/
theorem bandVandermonde_mulVec_injective {lo : ℤ} {m n : ℕ} {q : Fin m → Fˣ}
    (hq : Function.Injective q) (hnm : n ≤ m) :
    Function.Injective (bandVandermonde lo q *ᵥ · : (Fin n → F) → Fin m → F) := by
  intro c c' h
  have : bandVandermonde lo q *ᵥ (c - c') = 0 := by
    rw [Matrix.mulVec_sub]; exact sub_eq_zero.mpr h
  exact sub_eq_zero.mp (bandVandermonde_mulVec_eq_zero hq hnm this)

theorem ker_bandVandermonde_mulVecLin {lo : ℤ} {m n : ℕ} {q : Fin m → Fˣ}
    (hq : Function.Injective q) (hnm : n ≤ m) :
    LinearMap.ker (bandVandermonde (F := F) (n := n) lo q).mulVecLin = ⊥ :=
  LinearMap.ker_eq_bot.mpr (bandVandermonde_mulVec_injective hq hnm)

/-- The square system on `n` distinct units is nonsingular: `vandermonde_solve` restricted to its first `len(es)`
points (`q ∘ Fin.castLE`) never reaches "singular Vandermonde system". -/
theorem det_bandVandermonde_ne_zero (lo : ℤ) {n : ℕ} {q : Fin n → Fˣ}
    (hq : Function.Injective q) : (bandVandermonde (F := F) lo q).det ≠ 0 := by
  intro h0
  obtain ⟨v, hv, hmv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  exact hv (bandVandermonde_mulVec_eq_zero hq le_rfl hmv)

/-- **At most one solution** of the solve in `vandermonde_solve`. -/
theorem bandVandermonde_solve_unique {lo : ℤ} {m n : ℕ} {q : Fin m → Fˣ}
    (hq : Function.Injective q) (hnm : n ≤ m) {y : Fin m → F} {c c' : Fin n → F}
    (hc : bandVandermonde lo q *ᵥ c = y) (hc' : bandVandermonde lo q *ᵥ c' = y) : c = c' :=
  bandVandermonde_mulVec_injective hq hnm (hc.trans hc'.symm)

/-- **The solved vector is the coefficient vector.**  If `P` is in the band `[lo, lo + n)`, the points are `m ≥ n`
distinct units and `V c` is the vector of values of `P` (evaluated along `f`), then `c t = f (P.coeff (lo + t))`. -/
theorem bandVandermonde_solve_eq_coeff {R : Type*} [CommSemiring R] (f : R →+* F) {P : R[T;T⁻¹]} {lo : ℤ}
    {m n : ℕ} (hP : InBand P lo n) {q : Fin m → Fˣ} (hq : Function.Injective q) (hnm : n ≤ m)
    {c : Fin n → F} (hc : bandVandermonde lo q *ᵥ c = fun i => eval₂ f (q i) P) (t : Fin n) :
    c t = f (P.coeff (lo + (t : ℕ))) := by
  refine congrFun (bandVandermonde_solve_unique (c' := fun t : Fin n => f (P.coeff (lo + (t : ℕ)))) hq hnm hc ?_) t
  funext i
  rw [bandVandermonde_mulVec_eq_eval₂]
  conv_rhs => rw [eq_sum_of_inBand hP]
  simp only [map_sum, eval₂_C_mul_T, RingHom.id_apply]
  exact Fin.sum_univ_eq_sum_range (fun k => f (P.coeff (lo + (k : ℕ))) * ((q i) ^ (lo + (k : ℕ)) : Fˣ).val) n

end Vandermonde

section Reduction

variable {R S : Type*} [CommSemiring R] [CommSemiring S]

/-- Mapping the coefficients along `f` and evaluating in `S` is evaluating along `f`. -/
theorem eval₂_map (f : R →+* S) (x : Sˣ) (P : R[T;T⁻¹]) :
    eval₂ (RingHom.id S) x (AddMonoidAlgebra.mapRingHom ℤ f P) = eval₂ f x P := by
  induction P using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | C_mul_T n a =>
    rw [← single_eq_C_mul_T, AddMonoidAlgebra.mapRingHom_single, single_eq_C_mul_T,
      single_eq_C_mul_T, eval₂_C_mul_T, eval₂_C_mul_T, RingHom.id_apply]

theorem InBand.map (f : R →+* S) {P : R[T;T⁻¹]} {lo : ℤ} {n : ℕ} (h : InBand P lo n) :
    InBand (AddMonoidAlgebra.mapRingHom ℤ f P) lo n := by
  intro e he
  rw [AddMonoidAlgebra.coeff_mapRingHom] at he
  exact h e fun h0 => he (by rw [h0, map_zero])

/-- Reduction of an integral Laurent polynomial mod `p`, coefficientwise. -/
noncomputable def reduceMod (p : ℕ) : ℤ[T;T⁻¹] →+* (ZMod p)[T;T⁻¹] :=
  AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom (ZMod p))

theorem coeff_reduceMod (p : ℕ) (P : ℤ[T;T⁻¹]) (e : ℤ) :
    (reduceMod p P).coeff e = (P.coeff e : ZMod p) :=
  AddMonoidAlgebra.coeff_mapRingHom _ _ _

/-- The image mod `p` evaluated at `g` is `P` evaluated in `ZMod p` at `g`. -/
theorem eval₂_reduceMod (p : ℕ) (g : (ZMod p)ˣ) (P : ℤ[T;T⁻¹]) :
    eval₂ (RingHom.id (ZMod p)) g (reduceMod p P) = eval₂ (Int.castRingHom (ZMod p)) g P :=
  eval₂_map _ _ _

variable {p : ℕ} [Fact p.Prime]

theorem reduceMod_eq_of_inBand_of_eval_eq {P Q : ℤ[T;T⁻¹]} {lo : ℤ} {n : ℕ}
    (hP : InBand P lo n) (hQ : InBand Q lo n) (s : Finset (ZMod p)ˣ) (hs : n ≤ s.card)
    (heval : ∀ g ∈ s, eval₂ (Int.castRingHom (ZMod p)) g P =
      eval₂ (Int.castRingHom (ZMod p)) g Q) :
    reduceMod p P = reduceMod p Q :=
  eq_of_inBand_of_eval_eq (hP.map _) (hQ.map _) s hs fun g hg => by
    rw [eval₂_reduceMod, eval₂_reduceMod]; exact heval g hg

/-- **Per-prime interpolation determines the residues.**  Integral Laurent polynomials supported in `[lo, hi]`
that agree at `hi - lo + 1` distinct units of `ZMod p` are coefficientwise congruent mod `p`. -/
theorem coeff_modEq_of_supportedIn_of_eval_eq {P Q : ℤ[T;T⁻¹]} {lo hi : ℤ}
    (hP : SupportedIn P lo hi) (hQ : SupportedIn Q lo hi) (s : Finset (ZMod p)ˣ)
    (hs : hi - lo < s.card)
    (heval : ∀ g ∈ s, eval₂ (Int.castRingHom (ZMod p)) g P =
      eval₂ (Int.castRingHom (ZMod p)) g Q) (e : ℤ) :
    P.coeff e ≡ Q.coeff e [ZMOD p] := by
  have h := congrArg (fun R => R.coeff e)
    (reduceMod_eq_of_inBand_of_eval_eq hP.inBand hQ.inBand s (by omega) heval)
  simp only [coeff_reduceMod] at h
  exact (ZMod.intCast_eq_intCast_iff _ _ _).mp h

/-- **What `vandermonde_solve` hands to CRT**, over `GF(p)`: if `P : ℤ[T;T⁻¹]` is in the band `[lo, lo + n)`, the
points `q_i` are `m ≥ n` distinct units of `ZMod p`, and `V c = (P(q_i))_i`, then `c t` is the residue of the true
integer coefficient `P.coeff (lo + t)`. -/
theorem bandVandermonde_solve_eq_coeff_zmod {P : ℤ[T;T⁻¹]} {lo : ℤ} {m n : ℕ} (hP : InBand P lo n)
    {q : Fin m → (ZMod p)ˣ} (hq : Function.Injective q) (hnm : n ≤ m) {c : Fin n → ZMod p}
    (hc : bandVandermonde lo q *ᵥ c = fun i => eval₂ (Int.castRingHom (ZMod p)) (q i) P) (t : Fin n) :
    c t = (P.coeff (lo + (t : ℕ)) : ZMod p) :=
  bandVandermonde_solve_eq_coeff _ hP hq hnm hc t

end Reduction

end JonesRec.Recon

#print axioms JonesRec.Recon.eq_T_mul_toLaurent_bandPoly
#print axioms JonesRec.Recon.eq_of_inBand_of_eval_eq
#print axioms JonesRec.Recon.eq_of_supportedIn_of_eval_eq
#print axioms JonesRec.Recon.bandVandermonde_mulVec_eq_eval₂
#print axioms JonesRec.Recon.bandVandermonde_mulVec_injective
#print axioms JonesRec.Recon.det_bandVandermonde_ne_zero
#print axioms JonesRec.Recon.bandVandermonde_solve_unique
#print axioms JonesRec.Recon.bandVandermonde_solve_eq_coeff
#print axioms JonesRec.Recon.bandVandermonde_solve_eq_coeff_zmod
#print axioms JonesRec.Recon.eval₂_reduceMod
#print axioms JonesRec.Recon.coeff_modEq_of_supportedIn_of_eval_eq
