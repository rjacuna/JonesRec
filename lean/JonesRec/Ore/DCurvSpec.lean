import Mathlib

/-!
# Specialising a monic factor of a characteristic polynomial

`M` is a square matrix over an integrally closed domain `R`, `K = Frac R`, and `ev : R →+* k` a ring hom to a field.
For the d-curvature (`JonesRec/Ore/DCurv.lean`, `JonesRec/Ore/DCurvGlue.lean`): `R = 𝔽_p[x]`, `M = Φ₀ = Δ Φ_d` the
scaled d-curvature matrix, and `ev` the evaluation at a point `x₀ ∈ 𝔽_p`.  A monic factor of degree `s` of
`charpoly M` over `K` has coefficients in `R` (Gauss's lemma for monic divisors over an integrally closed domain,
Mathlib's `IsIntegrallyClosed.eq_map_mul_C_of_dvd`), so it specialises to a monic factor of degree `s` of
`charpoly (ev M)`.  No condition on `x₀` is needed.

**Headlines** (namespace `JonesRec.Ore.DCurv`).
* `exists_monic_factor_map`: a monic factor of degree `s` of `charpoly (M.map (algebraMap R K))` gives one of
  `charpoly (M.map ev)`.
* `no_monic_factor_of_map`: the contrapositive, the form a certificate over `k` is used in.
-/

namespace JonesRec.Ore.DCurv

open Polynomial

/-- **Specialisation of a monic factor.**  A monic factor of degree `s` of the characteristic polynomial of `M` over
`Frac R` gives a monic factor of degree `s` of the characteristic polynomial of `ev M`. -/
theorem exists_monic_factor_map {R K k : Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [Field K]
    [Algebra R K] [IsFractionRing R K] [Field k] (ev : R →+* k) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι R) {s : ℕ}
    (h : ∃ f : K[X], f.Monic ∧ f.natDegree = s ∧ f ∣ (M.map (algebraMap R K)).charpoly) :
    ∃ f : k[X], f.Monic ∧ f.natDegree = s ∧ f ∣ (M.map ev).charpoly := by
  obtain ⟨f, hfm, hfd, hdvd⟩ := h
  rw [Matrix.charpoly_map] at hdvd
  obtain ⟨g, hg⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd K (Matrix.charpoly_monic M) hdvd
  rw [hfm.leadingCoeff, C_1, mul_one] at hg
  have hinj : Function.Injective (algebraMap R K) := IsFractionRing.injective R K
  have hgm : g.Monic := monic_of_injective hinj (hg ▸ hfm)
  have hgd : g.natDegree = s := by rw [← hfd, ← hg, natDegree_map_eq_of_injective hinj]
  have hgdvd : g ∣ M.charpoly := (map_dvd_map _ hinj hgm).1 (hg ▸ hdvd)
  refine ⟨g.map ev, hgm.map ev, by rw [hgm.natDegree_map, hgd], ?_⟩
  rw [Matrix.charpoly_map]
  exact Polynomial.map_dvd ev hgdvd

/-- The certificate side: if `charpoly (ev M)` has no monic factor of degree `s` over `k`, neither has
`charpoly M` over `Frac R`. -/
theorem no_monic_factor_of_map {R K k : Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [Field K]
    [Algebra R K] [IsFractionRing R K] [Field k] (ev : R →+* k) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι R) {s : ℕ}
    (hno : ∀ f : k[X], f.Monic → f ∣ (M.map ev).charpoly → f.natDegree ≠ s) :
    ∀ f : K[X], f.Monic → f ∣ (M.map (algebraMap R K)).charpoly → f.natDegree ≠ s := by
  intro f hfm hdvd hfd
  obtain ⟨f', h1, h2, h3⟩ := exists_monic_factor_map (K := K) ev M ⟨f, hfm, hfd, hdvd⟩
  exact hno f' h1 h3 h2

/-- The instance used: `𝔽_p[x]` is integrally closed with fraction field `𝔽_p(x)`, and `ev` is evaluation at a
point. -/
example (p : ℕ) [Fact p.Prime] (x₀ : ZMod p) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι (ZMod p)[X]) {s : ℕ}
    (hno : ∀ f : (ZMod p)[X], f.Monic → f ∣ (M.map (evalRingHom x₀)).charpoly → f.natDegree ≠ s) :
    ∀ f : (RatFunc (ZMod p))[X], f.Monic → f ∣ (M.map (algebraMap _ (RatFunc (ZMod p)))).charpoly →
      f.natDegree ≠ s :=
  no_monic_factor_of_map (evalRingHom x₀) M hno

end JonesRec.Ore.DCurv
