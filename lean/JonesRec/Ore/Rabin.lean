import Mathlib

/-!
# Rabin's irreducibility test, with a matrix in place of `𝔽_q[X] / (f)`

Over a finite field `K` with `q` elements, let `A` be an `e × e` matrix with `charpoly A = f`.  If `A ^ (q ^ e) = A`
and `A ^ (q ^ (e / ℓ)) - A` has nonzero determinant for every prime `ℓ ∣ e`, then `f` is irreducible.  Every
hypothesis is a matrix identity or a nonzero determinant over `K`, which the kernel checks with `decide +kernel`
(`A` is typically the companion matrix of `f`, and `A ^ (q ^ e)` is computed along a chain of `q`-th powers supplied
as a certificate, `JonesRec/Ore/CertFp.lean`).  The determinant condition plays the role of the gcd condition
`gcd(f, X^{q^{e/ℓ}} - X) = 1` of Rabin's test, without polynomial arithmetic in the kernel.

**Headline** (namespace `JonesRec.Ore`).
* `irreducible_of_frobenius_matrix`.

**The proof.**  An irreducible factor `π` of `f` has a root `α` in the finite field `L = K[X] / (π)`, and `α` is an
eigenvalue of `A` over `L`, with an eigenvector `v`.  `A ^ m = A` forces `α ^ m = α`.  So `π ∣ X ^ (q ^ e) - X`, and
`deg π ∣ e` (Mathlib's `Irreducible.natDegree_dvd_of_dvd_X_pow_card_pow_sub_X`).  If `deg π < e`, then
`deg π ∣ e / ℓ` for a prime `ℓ ∣ e`, `α ^ (q ^ (e / ℓ)) = α` (`L` has `q ^ deg π` elements), and `v` is killed by
`A ^ (q ^ (e / ℓ)) - A`, whose determinant would vanish.
-/

namespace JonesRec.Ore

open Polynomial

/-- **Rabin's test, matrix form.**  If `charpoly A = f` (monic of degree `e ≥ 1`) over a finite field with `q`
elements, `A ^ (q ^ e) = A`, and `det (A ^ (q ^ (e / ℓ)) - A) ≠ 0` for every prime `ℓ ∣ e`, then `f` is
irreducible. -/

theorem irreducible_of_frobenius_matrix {K : Type*} [Field K] [Fintype K] [DecidableEq K] {e : ℕ} (he : 1 ≤ e)
    (f : K[X]) (hfm : f.Monic) (hfd : f.natDegree = e) (A : Matrix (Fin e) (Fin e) K) (hA : A.charpoly = f)
    (h1 : A ^ (Fintype.card K ^ e) = A)
    (h2 : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ e → (A ^ (Fintype.card K ^ (e / ℓ)) - A).det ≠ 0) :
    Irreducible f := by
  have hf0 : f ≠ 0 := hfm.ne_zero
  have hfu : ¬ IsUnit f := fun h => by
    have := natDegree_eq_zero_of_isUnit h; omega
  obtain ⟨π, hπ, hπf⟩ := WfDvdMonoid.exists_irreducible_factor hfu hf0
  haveI : Fact (Irreducible π) := ⟨hπ⟩
  have hπ0 : π ≠ 0 := hπ.ne_zero
  -- the finite field `L = K[X] / (π)` and the root `α`
  set L := AdjoinRoot π
  set α : L := AdjoinRoot.root π
  haveI : Module.Finite K L := (AdjoinRoot.powerBasis hπ0).finite
  haveI : Finite L := Module.finite_of_finite K
  letI : Fintype L := Fintype.ofFinite L
  have hcardL : Fintype.card L = Fintype.card K ^ π.natDegree := by
    rw [Module.card_eq_pow_finrank (K := K), (AdjoinRoot.powerBasis hπ0).finrank, AdjoinRoot.powerBasis_dim]
  set ι := algebraMap K L
  have hinj : Function.Injective ι := ι.injective
  -- `α` is an eigenvalue of `A` over `L`
  have hroot : (f.map ι).eval α = 0 := by
    obtain ⟨g, rfl⟩ := hπf
    rw [Polynomial.map_mul, eval_mul]
    have : (π.map ι).eval α = 0 := by
      have h := AdjoinRoot.isRoot_root π
      rwa [IsRoot, ← AdjoinRoot.algebraMap_eq] at h
    rw [this, zero_mul]
  have hdet : (Matrix.scalar (Fin e) α - A.map ι).det = 0 := by
    rw [← Matrix.eval_charpoly, Matrix.charpoly_map, hA, hroot]
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  have hAv : (A.map ι).mulVec v = α • v := by
    rw [Matrix.sub_mulVec, sub_eq_zero] at hv
    rw [← hv]
    ext i
    simp [Matrix.mulVec, dotProduct, Matrix.scalar_apply, Matrix.diagonal_apply]
  have hpow : ∀ m : ℕ, ((A ^ m).map ι).mulVec v = α ^ m • v := by
    intro m
    induction m with
    | zero => simp [Matrix.map_one ι ι.map_zero ι.map_one]
    | succ m ih =>
      have hm : (A ^ (m + 1)).map ι = (A ^ m).map ι * A.map ι := by
        rw [pow_succ, Matrix.map_mul]
      rw [hm, ← Matrix.mulVec_mulVec, hAv, Matrix.mulVec_smul, ih, smul_smul, pow_succ, mul_comm]
  have hfix : ∀ m : ℕ, α ^ m = α → ((A ^ m - A).map ι).mulVec v = 0 := by
    intro m hm
    rw [Matrix.map_sub _ (map_sub ι), Matrix.sub_mulVec, hpow, hAv, hm, sub_self]
  have hfix' : ∀ m : ℕ, A ^ m = A → α ^ m = α := by
    intro m hm
    have h := hpow m
    rw [hm, hAv] at h
    by_contra hne
    apply hv0
    have : (α - α ^ m) • v = 0 := by rw [sub_smul, h, sub_self]
    exact (smul_eq_zero.1 this).resolve_left (sub_ne_zero.2 (Ne.symm hne))
  -- `deg π ∣ e`
  have hαN : α ^ (Fintype.card K ^ e) = α := hfix' _ h1
  have hdvdX : π ∣ X ^ (Nat.card K) ^ e - X := by
    rw [Nat.card_eq_fintype_card]
    have hmin : minpoly K α ∣ X ^ (Fintype.card K) ^ e - X :=
      minpoly.dvd K α (by simp [hαN])
    rw [AdjoinRoot.minpoly_root hπ0] at hmin
    exact dvd_trans (Dvd.intro _ rfl) hmin
  have hk : π.natDegree ∣ e := hπ.natDegree_dvd_of_dvd_X_pow_card_pow_sub_X hdvdX
  have hπe : π.natDegree = e := by
    by_contra hne
    have hkpos : 0 < π.natDegree := Irreducible.natDegree_pos hπ
    have hklt : π.natDegree < e := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hk) hne
    obtain ⟨c, hc⟩ := hk
    have hc1 : c ≠ 1 := by rintro rfl; omega
    obtain ⟨ℓ, hℓ, hℓc⟩ := Nat.exists_prime_and_dvd hc1
    obtain ⟨t, ht⟩ := hℓc
    have hℓe : ℓ ∣ e := ⟨π.natDegree * t, by rw [hc, ht]; ring⟩
    have heℓ : e / ℓ = π.natDegree * t := by
      rw [hc, ht, show π.natDegree * (ℓ * t) = ℓ * (π.natDegree * t) by ring,
        Nat.mul_div_cancel_left _ hℓ.pos]
    have hαM : α ^ (Fintype.card K ^ (e / ℓ)) = α := by
      rw [heℓ, pow_mul, ← hcardL]
      exact FiniteField.pow_card_pow t α
    apply h2 ℓ hℓ hℓe
    have h0 := Matrix.exists_mulVec_eq_zero_iff.1 ⟨v, hv0, hfix _ hαM⟩
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det] at h0
    exact (map_eq_zero_iff ι hinj).1 h0
  -- so `f` is a unit multiple of `π`
  obtain ⟨g, hg⟩ := hπf
  have hg0 : g ≠ 0 := by rintro rfl; rw [mul_zero] at hg; exact hf0 hg
  have hgd : g.natDegree = 0 := by
    have := natDegree_mul hπ0 hg0
    rw [← hg, hfd, hπe] at this; omega
  rw [natDegree_eq_zero] at hgd
  obtain ⟨c, rfl⟩ := hgd
  have hc : c ≠ 0 := by rintro rfl; exact hg0 (by simp)
  rw [hg]
  exact (irreducible_mul_isUnit (isUnit_C.2 (Ne.isUnit hc))).2 hπ

end JonesRec.Ore
