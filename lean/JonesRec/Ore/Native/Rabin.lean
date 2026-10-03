import JonesRec.Ore.Native.PolyMod

/-!
# Rabin's irreducibility test over `𝔽_p`, in polynomial form, as a computable check

`JonesRec/Ore/Rabin.lean` states Rabin's test with a matrix in place of `𝔽_q[X] / (f)`, for `decide +kernel`.  Here
it is stated for the polynomial itself (`irreducible_of_rabin`): over a finite field `K` with `q` elements, a monic
`f` of degree `e ≥ 1` is irreducible if `f ∣ X^(q^e) - X` and `f` is coprime to `X^(q^(e/ℓ)) - X` for every prime
`ℓ ∣ e`.  The check `RabinOK p f e` computes `X^(p^j) mod f` on coefficient lists over `ZMod p` (`frobL`, binary
exponentiation modulo `f`, `JonesRec/Ore/Native/PolyMod.lean`) and verifies a Bézout identity `u f + v (r - X) = 1`
whose cofactors are computed by an (untrusted, unverified) extended Euclidean algorithm `xgcdL`: only the identity
is checked.

**Headlines** (namespace `JonesRec.Ore.Native`).
* **`irreducible_of_rabin`** (any finite field).
* `frobL`, `xgcdL`, `BezOK`, **`RabinOK`** (decidable), **`irreducible_of_rabinOK`**: `RabinOK p f e` and `p`
  prime give `Irreducible (polyL f)` over `ZMod p`.

No `native_decide` here.
-/

namespace JonesRec.Ore.Native

open Polynomial JonesRec.Ore JonesRec.Ore.Sys

/-- **Rabin's test.**  Over a finite field with `q` elements, a monic `f` of degree `e ≥ 1` with
`f ∣ X^(q^e) - X` and `IsCoprime f (X^(q^(e/ℓ)) - X)` for every prime `ℓ ∣ e` is irreducible. -/
theorem irreducible_of_rabin {K : Type*} [Field K] [Fintype K] {f : K[X]} (hfm : f.Monic) {e : ℕ} (he : 1 ≤ e)
    (hfd : f.natDegree = e) (h1 : f ∣ X ^ (Fintype.card K ^ e) - X)
    (h2 : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ e → IsCoprime f (X ^ (Fintype.card K ^ (e / ℓ)) - X)) : Irreducible f := by
  classical
  have hf0 : f ≠ 0 := hfm.ne_zero
  have hfu : ¬ IsUnit f := fun h => by
    have := natDegree_eq_zero_of_isUnit h; omega
  obtain ⟨π, hπ, hπf⟩ := WfDvdMonoid.exists_irreducible_factor hfu hf0
  haveI : Fact (Irreducible π) := ⟨hπ⟩
  have hπ0 : π ≠ 0 := hπ.ne_zero
  have hdvdX : π ∣ X ^ (Nat.card K) ^ e - X := by
    rw [Nat.card_eq_fintype_card]; exact dvd_trans hπf h1
  have hk : π.natDegree ∣ e := hπ.natDegree_dvd_of_dvd_X_pow_card_pow_sub_X hdvdX
  have hπe : π.natDegree = e := by
    by_contra hne
    have hkpos : 0 < π.natDegree := Irreducible.natDegree_pos hπ
    obtain ⟨c, hc⟩ := hk
    have hc1 : c ≠ 1 := by rintro rfl; omega
    obtain ⟨ℓ, hℓ, hℓc⟩ := Nat.exists_prime_and_dvd hc1
    obtain ⟨t, ht⟩ := hℓc
    have hℓe : ℓ ∣ e := ⟨π.natDegree * t, by rw [hc, ht]; ring⟩
    have heℓ : e / ℓ = π.natDegree * t := by
      rw [hc, ht, show π.natDegree * (ℓ * t) = ℓ * (π.natDegree * t) by ring, Nat.mul_div_cancel_left _ hℓ.pos]
    -- the root `α` of `π` in `L = K[X] / (π)` satisfies `α ^ (q ^ (e / ℓ)) = α`
    set L := AdjoinRoot π
    set α : L := AdjoinRoot.root π
    haveI : Module.Finite K L := (AdjoinRoot.powerBasis hπ0).finite
    haveI : Finite L := Module.finite_of_finite K
    letI : Fintype L := Fintype.ofFinite L
    have hcardL : Fintype.card L = Fintype.card K ^ π.natDegree := by
      rw [Module.card_eq_pow_finrank (K := K), (AdjoinRoot.powerBasis hπ0).finrank, AdjoinRoot.powerBasis_dim]
    have hαM : α ^ (Fintype.card K ^ (e / ℓ)) = α := by
      rw [heℓ, pow_mul, ← hcardL]
      exact FiniteField.pow_card_pow t α
    have hmin : minpoly K α ∣ X ^ (Fintype.card K ^ (e / ℓ)) - X := minpoly.dvd K α (by simp [hαM])
    rw [AdjoinRoot.minpoly_root hπ0] at hmin
    have hπd : π ∣ X ^ (Fintype.card K ^ (e / ℓ)) - X := dvd_trans (Dvd.intro _ rfl) hmin
    exact hπ.not_isUnit ((h2 ℓ hℓ hℓe).isUnit_of_dvd' hπf hπd)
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

/-! ## Coefficient lists: degree and leading coefficient -/

section Monic

variable {R : Type*} [CommRing R]

lemma natDegree_polyL_le {l : List R} {e : ℕ} (hl : l.length ≤ e + 1) : (polyL l).natDegree ≤ e := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro i hi
  rw [coeff_polyL, List.getD_eq_default _ _ (by omega)]

theorem monic_polyL [Nontrivial R] {l : List R} {e : ℕ} (h : MonicL l e) :
    (polyL l).Monic ∧ (polyL l).natDegree = e := by
  have hd : (polyL l).natDegree = e := by
    refine le_antisymm (natDegree_polyL_le h.1.le) (le_natDegree_of_ne_zero ?_)
    rw [coeff_polyL, h.2]; exact one_ne_zero
  refine ⟨?_, hd⟩
  rw [Monic, leadingCoeff, hd, coeff_polyL, h.2]

lemma polyL_X : polyL ([0, 1] : List R) = X := by simp [polyL]

lemma polyL_one : polyL ([1] : List R) = 1 := by simp [polyL]

lemma polyL_X_sub (l : List R) : polyL (paddL l [0, -1]) = polyL l - X := by
  rw [polyL_paddL]; simp [polyL]; ring

end Monic

/-! ## The check over `ZMod p` -/

section Check

variable (p : ℕ)

/-- `X^(p^j) mod f` (`f` monic of degree `e`), by binary exponentiation modulo `f`. -/
def frobL (f : List (ZMod p)) (e j : ℕ) : List (ZMod p) :=
  powModL f e (Nat.log2 (p ^ j) + 1) [0, 1] (p ^ j) [1]

/-- Trailing zeros removed. -/
def trimL (l : List (ZMod p)) : List (ZMod p) := (l.reverse.dropWhile (· = 0)).reverse

/-- Division with remainder by `b` (untrusted helper of `xgcdL`: its output is never trusted). -/
def divModL (b : List (ZMod p)) : ℕ → List (ZMod p) → List (ZMod p) → List (ZMod p) × List (ZMod p)
  | 0, qt, a => (qt, a)
  | fuel + 1, qt, a =>
    let a := trimL p a
    let b := trimL p b
    if b = [] ∨ a.length < b.length then (qt, a) else
      let c := a.getLast! * (b.getLast!)⁻¹
      let s := a.length - b.length
      let mono := List.replicate s 0 ++ [c]
      divModL b fuel (paddL qt mono) (paddL a (negL (pmulL mono b)))

/-- The extended Euclidean algorithm (untrusted): `(u, v)` with, when all goes well, `u a + v b = 1`. -/
def xgcdAux : ℕ → List (ZMod p) → List (ZMod p) → List (ZMod p) → List (ZMod p) → List (ZMod p) →
    List (ZMod p) → List (ZMod p) × List (ZMod p)
  | 0, _, _, u0, v0, _, _ => (u0, v0)
  | fuel + 1, r0, r1, u0, v0, u1, v1 =>
    if trimL p r1 = [] then
      let c := (trimL p r0).getLast!⁻¹
      (u0.map (c * ·), v0.map (c * ·))
    else
      let qr := divModL p r1 (r0.length + 1) [] r0
      xgcdAux fuel r1 qr.2 u1 v1 (paddL u0 (negL (pmulL qr.1 u1))) (paddL v0 (negL (pmulL qr.1 v1)))

/-- Bézout cofactors of `a` and `b` (untrusted). -/
def xgcdL (a b : List (ZMod p)) : List (ZMod p) × List (ZMod p) :=
  xgcdAux p (a.length + b.length + 2) a b [1] [] [] [1]

/-- The Bézout identity `u a + v b = 1` with the cofactors of `xgcdL` (the only part that is trusted: checked). -/
def BezOK (a b : List (ZMod p)) : Prop :=
  PEq (paddL (pmulL (xgcdL p a b).1 a) (pmulL (xgcdL p a b).2 b)) [1]

instance (a b : List (ZMod p)) : Decidable (BezOK p a b) := by unfold BezOK; infer_instance

/-- **Rabin's test as a check** on the coefficient list `f` over `ZMod p`: `f` monic of degree `e ≥ 1`,
`X^(p^e) ≡ X mod f`, and a Bézout identity between `f` and `X^(p^(e/ℓ)) - X mod f` for every prime `ℓ ∣ e`. -/
def RabinOK (f : List (ZMod p)) (e : ℕ) : Prop :=
  1 ≤ e ∧ MonicL f e ∧ PEq (frobL p f e e) [0, 1] ∧
    ∀ ℓ < e + 1, ℓ.Prime → ℓ ∣ e → BezOK p f (paddL (frobL p f e (e / ℓ)) [0, -1])

instance (f : List (ZMod p)) (e : ℕ) : Decidable (RabinOK p f e) := by unfold RabinOK; infer_instance

variable {p}

lemma isCoprime_of_bezOK {a b : List (ZMod p)} (h : BezOK p a b) : IsCoprime (polyL a) (polyL b) := by
  have := polyL_eq_of_PEq h
  rw [polyL_paddL, polyL_pmulL, polyL_pmulL, polyL_one] at this
  exact ⟨_, _, this⟩

lemma mk_frobL [Fact p.Prime] {f : List (ZMod p)} {e : ℕ} (hM : MonicL f e) (j : ℕ) :
    phiM f (frobL p f e j) = phiM f [0, 1] ^ (p ^ j) := by
  rw [frobL, phiM_powModL hM _ _ _ _ Nat.lt_log2_self, phiM, polyL_one, map_one, one_mul]

/-- `f ∣ X^(p^j) - polyL (frobL f e j)`. -/
lemma dvd_frobL [Fact p.Prime] {f : List (ZMod p)} {e : ℕ} (hM : MonicL f e) (j : ℕ) :
    polyL f ∣ X ^ (p ^ j) - polyL (frobL p f e j) := by
  have h := mk_frobL hM j
  rw [phiM, phiM, polyL_X, ← map_pow, eq_comm, Ideal.Quotient.eq, Ideal.mem_span_singleton] at h
  exact h

/-- **Rabin's check is sound**: `RabinOK p f e` with `p` prime gives `Irreducible (polyL f)` over `ZMod p`. -/
theorem irreducible_of_rabinOK [Fact p.Prime] {f : List (ZMod p)} {e : ℕ} (h : RabinOK p f e) :
    Irreducible (polyL f) := by
  obtain ⟨he, hM, hX, hB⟩ := h
  obtain ⟨hmon, hdeg⟩ := monic_polyL hM
  have hcard : Fintype.card (ZMod p) = p := ZMod.card p
  refine irreducible_of_rabin hmon he hdeg ?_ ?_
  · rw [hcard]
    have h1 := dvd_frobL hM e
    rw [polyL_eq_of_PEq hX, polyL_X] at h1
    exact h1
  · intro ℓ hℓ hℓe
    rw [hcard]
    have hle : ℓ ≤ e := Nat.le_of_dvd (by omega) hℓe
    have hc := isCoprime_of_bezOK (hB ℓ (by omega) hℓ hℓe)
    rw [polyL_X_sub] at hc
    obtain ⟨z, hz⟩ := dvd_frobL hM (e / ℓ)
    have : X ^ (p ^ (e / ℓ)) - X = (polyL (frobL p f e (e / ℓ)) - X) + polyL f * z := by
      rw [← hz]; ring
    rw [this]
    exact hc.add_mul_left_right z

end Check

end JonesRec.Ore.Native
