import JonesRec.Ore.Rabin
import JonesRec.Ore.Divisors

/-!
# Kernel-checkable certificates over a finite field

Mathlib's `Polynomial` is not kernel-decidable, but `Matrix (Fin n) (Fin n) (ZMod p)` is (`decide +kernel`).  This
file turns the facts a d-curvature certificate needs (`JonesRec/Ore/DCurvGlue.lean`) into matrix identities over a
field `K` that the kernel can check, with the polynomial side reduced to evaluations at points.

**Headlines** (namespace `JonesRec.Ore.CertFp`).
* `det_eq_of_LU`: `L * A = U` with `L` unit lower and `U` upper triangular gives `det A = ∏ U i i`.
* `charpoly_eq_of_evals`: two monic polynomials of degree `n` that agree at `n` distinct points are equal; so
  `charpoly M = χ` follows from `χ(t) = det (t - M)` at `n` points, and `charpoly_eq_of_LU` takes those determinants
  from LU certificates.
* `pow_pow_of_chain`: `A ^ (q ^ j) = B j` along a chain `B (j + 1) = B j ^ q`, so `A ^ (q ^ e)` costs `e` checked
  `q`-th powers.
* `irreducible_of_chain_prime`: Rabin's test (`irreducible_of_frobenius_matrix`, `JonesRec/Ore/Rabin.lean`) for a
  prime degree `e`, with the Frobenius chain and an explicit inverse of `A ^ q - A` as the certificate.
* `natDegree_ne_of_not_mem_subsetSums`: a factorisation into irreducibles excludes every divisor degree outside the
  subset sums (`JonesRec/Ore/Divisors.lean`).
-/

namespace JonesRec.Ore.CertFp

open Polynomial

/-- **A determinant from an LU certificate**: `L * A = U` with `L` unit lower and `U` upper triangular. -/
theorem det_eq_of_LU {K : Type*} [CommRing K] {n : ℕ} (A L U : Matrix (Fin n) (Fin n) K)
    (hL : ∀ i j, i < j → L i j = 0) (hL1 : ∀ i, L i i = 1) (hU : ∀ i j, j < i → U i j = 0)
    (hLU : L * A = U) : A.det = ∏ i, U i i := by
  have h1 : L.det = 1 := by
    rw [Matrix.det_of_lowerTriangular L (fun i j hij => hL i j (by simpa using hij))]
    simp [hL1]
  rw [← Matrix.det_of_upperTriangular (fun i j hij => hU i j hij), ← hLU, Matrix.det_mul, h1, one_mul]

/-- **A characteristic polynomial from `n` values**: two monic polynomials of degree `n` that agree at `n` points
are equal. -/
theorem charpoly_eq_of_evals {K : Type*} [Field K] {n : ℕ} (M : Matrix (Fin n) (Fin n) K) (χ : K[X])
    (hχm : χ.Monic) (hχd : χ.natDegree = n) (ts : Fin n → K) (hts : Function.Injective ts)
    (hev : ∀ i, χ.eval (ts i) = (Matrix.scalar (Fin n) (ts i) - M).det) : M.charpoly = χ := by
  classical
  by_cases heq : M.charpoly = χ
  · exact heq
  refine eq_of_degree_sub_lt_of_eval_index_eq (s := Finset.univ) (v := ts) hts.injOn ?_ ?_
  · rw [Finset.card_univ, Fintype.card_fin]
    have hcm := Matrix.charpoly_monic M
    have hcd := Matrix.charpoly_natDegree_eq_dim M
    rw [Fintype.card_fin] at hcd
    have hlt := degree_sub_lt (p := M.charpoly) (q := χ)
      (by rw [degree_eq_natDegree hcm.ne_zero, degree_eq_natDegree hχm.ne_zero, hcd, hχd]) hcm.ne_zero
      (by rw [hcm.leadingCoeff, hχm.leadingCoeff])
    rwa [degree_eq_natDegree hcm.ne_zero, hcd] at hlt
  · intro i _
    rw [Matrix.eval_charpoly, hev i]

/-- The two lemmas together: the certificate is `n` points with an LU factorisation of `t - M` at each. -/
theorem charpoly_eq_of_LU {K : Type*} [Field K] {n : ℕ} (M : Matrix (Fin n) (Fin n) K) (χ : K[X])
    (hχm : χ.Monic) (hχd : χ.natDegree = n) (ts : Fin n → K) (hts : Function.Injective ts)
    (Ls Us : Fin n → Matrix (Fin n) (Fin n) K)
    (hL : ∀ k i j, i < j → Ls k i j = 0) (hL1 : ∀ k i, Ls k i i = 1) (hU : ∀ k i j, j < i → Us k i j = 0)
    (hLU : ∀ k, Ls k * (Matrix.scalar (Fin n) (ts k) - M) = Us k) (hev : ∀ k, χ.eval (ts k) = ∏ i, Us k i i) :
    M.charpoly = χ :=
  charpoly_eq_of_evals M χ hχm hχd ts hts fun k => by
    rw [hev k, det_eq_of_LU _ _ _ (hL k) (hL1 k) (hU k) (hLU k)]

/-- `A ^ (q ^ j) = B j` along a chain `B (j + 1) = B j ^ q`. -/
theorem pow_pow_of_chain {R : Type*} [Monoid R] (A : R) (q m : ℕ) (B : Fin (m + 1) → R) (h0 : B 0 = A)
    (hs : ∀ j : Fin m, B j.succ = B j.castSucc ^ q) : ∀ j : Fin (m + 1), A ^ (q ^ (j : ℕ)) = B j := by
  intro j
  induction j using Fin.induction with
  | zero => simp [h0]
  | succ j ih => rw [hs j, ← ih, Fin.val_succ, pow_succ, pow_mul, Fin.val_castSucc]


/-- **Rabin's test for a prime degree, as a certificate.**  `charpoly A = f` with `f` monic of prime degree `e` over
a field with `q` elements, a chain `B 0 = A`, `B (j + 1) = B j ^ q` ending at `B e = A`, and an inverse of
`B 1 - A = A ^ q - A`. -/
theorem irreducible_of_chain_prime {K : Type*} [Field K] [Fintype K] [DecidableEq K] (q : ℕ)
    (hq : Fintype.card K = q) {e : ℕ} (he : e.Prime) (f : K[X]) (hfm : f.Monic) (hfd : f.natDegree = e)
    (A : Matrix (Fin e) (Fin e) K) (hA : A.charpoly = f) (B : Fin (e + 1) → Matrix (Fin e) (Fin e) K)
    (h0 : B 0 = A) (hs : ∀ j : Fin e, B j.succ = B j.castSucc ^ q) (hlast : B (Fin.last e) = A)
    (Binv : Matrix (Fin e) (Fin e) K) (hinv : (B ⟨1, Nat.succ_lt_succ he.pos⟩ - A) * Binv = 1) :
    Irreducible f := by
  have hchain := pow_pow_of_chain A q e B h0 hs
  refine irreducible_of_frobenius_matrix he.one_le f hfm hfd A hA ?_ ?_
  · have h := hchain (Fin.last e)
    rw [Fin.val_last] at h
    rw [hq, h, hlast]
  · intro ℓ hℓ hdvd
    have hℓe : ℓ = e := (Nat.prime_dvd_prime_iff_eq hℓ he).1 hdvd
    have h1 : A ^ (q ^ 1) = B ⟨1, Nat.succ_lt_succ he.pos⟩ := hchain ⟨1, Nat.succ_lt_succ he.pos⟩
    rw [hq, hℓe, Nat.div_self he.pos, h1]
    exact (Matrix.isUnit_det_of_right_inverse hinv).ne_zero

/-- **Excluded divisor degrees.**  If `P = c ∏ pᵢ ^ mᵢ` with every `pᵢ` irreducible and `P ≠ 0`, no divisor of `P`
has a degree outside the subset sums of the `(deg pᵢ, mᵢ)`. -/
theorem natDegree_ne_of_not_mem_subsetSums {k : Type*} [Field k] (P : k[X]) (c : k) (Ps : List (k[X] × ℕ))
    (hfac : P = C c * (Ps.map fun pm => pm.1 ^ pm.2).prod) (hirr : ∀ pm ∈ Ps, Irreducible pm.1)
    (hP : P ≠ 0) {s : ℕ} (hs : s ∉ subsetSums (Ps.map fun pm => (pm.1.natDegree, pm.2))) :
    ∀ Dv : k[X], Dv ∣ P → Dv.natDegree ≠ s :=
  fun _ hD he => hs (he ▸ natDegree_dvd_mem_subsetSums' P c Ps hfac hirr hP hD)

end JonesRec.Ore.CertFp
