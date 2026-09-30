import JonesRec.Ore.Skew

/-!
# A Gauss lemma for skew polynomials

`F` is a field with a `Multiplicative ℕ`-action and `O ⊂ F` a subring such that every `z ∈ F` has `z ∈ O` or
`z⁻¹ ∈ O` (a valuation ring of `F`; no discreteness is needed).  A ring hom `ρ : O →+* k` to a field `k` whose
nonzero values are exactly the units of `O` (`inv_mem`), and which commutes with the twist (`stable`,
`equivariant`), reduces skew polynomials with coefficients in `O` to `k[E; σ̄]`.  The Gauss lemma says that a
factorisation `P = Y * G` over `F` of an integral `P` whose leading coefficient reduces to a unit can be rescaled so
that both factors are integral, and then reduces to a factorisation of `P̄` in which `Ḡ` keeps the order of `G`.
This is the common core of the reductions `q ↦ g` (M4) and `q ↦ 1` (M5), `JonesRec/Ore/Reduce.lean`.

**Headlines** (namespace `JonesRec.Ore`, structure `GaussData F k`).
* `GaussData.red`: `ρ` extended by `0` outside `O`; `GaussData.map P`: the coefficientwise reduction of `P`, with
  `coeff_map : (Γ.map P).coeff n = Γ.red (P.coeff n)`.
* `GaussData.Integral P`: every coefficient of `P` lies in `O`.  `Integral.mul` and `map_mul`: integral skew
  polynomials are closed under products and `map` is multiplicative on them.
* `exists_normalizer`: every `G ≠ 0` has a scalar `u ≠ 0` with `C u * G` integral and primitive
  (`Γ.map (C u * G) ≠ 0`): scale by the inverse of a coefficient that divides all the others in `O`.
* `gauss_rightFactor`: **the Gauss lemma.**  If `P` is integral of exact order `r` with `Γ.red (P.coeff r) ≠ 0`, and
  `P = Y * G` with `G` of exact order `s`, then for some `u ≠ 0` both `C u * G` and `Y * C u⁻¹` are integral,
  `Γ.map P = Γ.map (Y * C u⁻¹) * Γ.map (C u * G)`, and `Γ.map (C u * G)` has exact order `s`.

**The proof.**  Primitive times primitive is primitive, because `k[E; σ̄]` has no zero divisors; so if the cofactor,
made primitive by a scalar `v`, needed `v ∉ Oˣ`, the reduction of `C v * P` would vanish.  The order of `Ḡ` is read
off the top coefficient of `P̄ = Ȳ * Ḡ`, which is where the unit leading coefficient of `P` is used.  The trailing
coefficient is not used.
-/

namespace JonesRec.Ore

open SkewPolynomial Multiplicative

/-- **Reduction data.**  `O` is a valuation ring of `F` (`val`), `ρ : O →+* k` has kernel the non-units of `O`
(`inv_mem`), and `O` and `ρ` are compatible with the twists (`stable`, `equivariant`). -/
structure GaussData (F k : Type*) [Field F] [Field k] [MulSemiringAction (Multiplicative ℕ) F]
    [MulSemiringAction (Multiplicative ℕ) k] where
  /-- The valuation ring. -/
  O : Subring F
  /-- Every element or its inverse is integral. -/
  val : ∀ z : F, z ∈ O ∨ z⁻¹ ∈ O
  /-- The reduction map. -/
  ρ : O →+* k
  /-- An element with nonzero reduction is a unit of `O`. -/
  inv_mem : ∀ z : O, ρ z ≠ 0 → (z : F)⁻¹ ∈ O
  /-- `O` is stable under the twist. -/
  stable : ∀ z ∈ O, (ofAdd (1 : ℕ) • z) ∈ O
  /-- The reduction commutes with the twists. -/
  equivariant : ∀ z : O, ρ ⟨ofAdd (1 : ℕ) • (z : F), stable _ z.2⟩ = ofAdd (1 : ℕ) • ρ z

namespace GaussData

variable {F k : Type*} [Field F] [Field k] [MulSemiringAction (Multiplicative ℕ) F]
  [MulSemiringAction (Multiplicative ℕ) k] (Γ : GaussData F k)

/-! ## The reduction of scalars -/

open Classical in
/-- `ρ`, extended by `0` outside `O`. -/
noncomputable def red (z : F) : k := if h : z ∈ Γ.O then Γ.ρ ⟨z, h⟩ else 0

lemma red_of_mem {z : F} (h : z ∈ Γ.O) : Γ.red z = Γ.ρ ⟨z, h⟩ := by
  classical
  simp only [red, dif_pos h]

@[simp] lemma red_zero : Γ.red 0 = 0 := by
  rw [Γ.red_of_mem Γ.O.zero_mem]; exact Γ.ρ.map_zero

@[simp] lemma red_one : Γ.red 1 = 1 := by
  rw [Γ.red_of_mem Γ.O.one_mem]; exact Γ.ρ.map_one

lemma red_add {a b : F} (ha : a ∈ Γ.O) (hb : b ∈ Γ.O) : Γ.red (a + b) = Γ.red a + Γ.red b := by
  rw [Γ.red_of_mem (Γ.O.add_mem ha hb), Γ.red_of_mem ha, Γ.red_of_mem hb, ← map_add]; rfl

lemma red_mul {a b : F} (ha : a ∈ Γ.O) (hb : b ∈ Γ.O) : Γ.red (a * b) = Γ.red a * Γ.red b := by
  rw [Γ.red_of_mem (Γ.O.mul_mem ha hb), Γ.red_of_mem ha, Γ.red_of_mem hb, ← map_mul]; rfl

lemma red_sum {ι : Type*} (s : Finset ι) (f : ι → F) (h : ∀ i ∈ s, f i ∈ Γ.O) :
    Γ.red (∑ i ∈ s, f i) = ∑ i ∈ s, Γ.red (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      Γ.red_add (h i (by simp)) (Γ.O.sum_mem fun j hj => h j (by simp [hj])),
      ih fun j hj => h j (by simp [hj])]

lemma stable_pow (n : ℕ) {z : F} (hz : z ∈ Γ.O) : (ofAdd n • z) ∈ Γ.O := by
  induction n with
  | zero => simpa using hz
  | succ n ih =>
    rw [show (ofAdd (n + 1) : Multiplicative ℕ) = ofAdd 1 * ofAdd n by rw [← ofAdd_add, add_comm], mul_smul]
    exact Γ.stable _ ih

lemma red_smul (n : ℕ) {z : F} (hz : z ∈ Γ.O) : Γ.red (ofAdd n • z) = ofAdd n • Γ.red z := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    rw [show (ofAdd (n + 1) : Multiplicative ℕ) = ofAdd 1 * ofAdd n by rw [← ofAdd_add, add_comm], mul_smul,
      mul_smul, ← ih hz, Γ.red_of_mem (Γ.stable _ (Γ.stable_pow n hz)), Γ.red_of_mem (Γ.stable_pow n hz)]
    exact Γ.equivariant ⟨_, Γ.stable_pow n hz⟩

/-- A nonzero reduction means a unit of `O`. -/
lemma inv_mem_of_red {z : F} (hz : z ∈ Γ.O) (h : Γ.red z ≠ 0) : z⁻¹ ∈ Γ.O :=
  Γ.inv_mem ⟨z, hz⟩ (by rwa [← Γ.red_of_mem hz])

/-! ## Coefficientwise reduction of skew polynomials -/

/-- Every coefficient lies in `O`. -/
def Integral (P : SkewPolynomial F) : Prop := ∀ j, P.coeff j ∈ Γ.O

/-- The coefficientwise reduction `F[E; σ] → k[E; σ̄]` (a ring hom on integral elements, `map_mul`). -/
noncomputable def map (P : SkewPolynomial F) : SkewPolynomial k :=
  ⟨Finsupp.mapRange Γ.red Γ.red_zero (SkewMonoidAlgebra.coeff P)⟩

@[simp] lemma coeff_map (P : SkewPolynomial F) (n : ℕ) : (Γ.map P).coeff n = Γ.red (P.coeff n) := rfl

lemma OrdLT.gaussMap {P : SkewPolynomial F} {m : ℕ} (h : OrdLT P m) : OrdLT (Γ.map P) m :=
  fun i hi => by rw [coeff_map, h i hi, red_zero]

lemma coeff_C_mul (c : F) (P : SkewPolynomial F) (j : ℕ) : (C c * P).coeff j = c * P.coeff j := by
  rw [← monomial_zero_left, coeff_monomial_mul, if_pos (Nat.zero_le j), Nat.sub_zero]
  simp

lemma integral_C (c : F) (hc : c ∈ Γ.O) : Γ.Integral (C c) := fun j => by
  rw [coeff_C]; split_ifs
  exacts [hc, Γ.O.zero_mem]

lemma Integral.mul {P Q : SkewPolynomial F} (hP : Γ.Integral P) (hQ : Γ.Integral Q) : Γ.Integral (P * Q) :=
  fun j => by
    rw [coeff_mul]
    exact Γ.O.sum_mem fun i _ => Γ.O.mul_mem (hP i) (Γ.stable_pow i (hQ _))

/-- `map` is multiplicative on integral skew polynomials. -/
theorem map_mul {P Q : SkewPolynomial F} (hP : Γ.Integral P) (hQ : Γ.Integral Q) :
    Γ.map (P * Q) = Γ.map P * Γ.map Q := SkewPolynomial.ext fun j => by
  rw [coeff_map, coeff_mul, coeff_mul,
    Γ.red_sum _ _ fun i _ => Γ.O.mul_mem (hP i) (Γ.stable_pow i (hQ _))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Γ.red_mul (hP i) (Γ.stable_pow i (hQ _)), Γ.red_smul i (hQ _), coeff_map, coeff_map]

/-! ## Primitive rescaling -/

/-- Among `c 0, …, c (n-1)` there is one, `d`, dividing all the others in `O` (`c j / d ∈ O`); `d = 0` only if all
vanish. -/
lemma exists_dominant (c : ℕ → F) (n : ℕ) :
    ∃ d : F, (∀ j < n, c j / d ∈ Γ.O) ∧ (d = 0 → ∀ j < n, c j = 0) ∧ (d ≠ 0 → ∃ j < n, c j = d) := by
  induction n with
  | zero => exact ⟨0, fun j hj => absurd hj (Nat.not_lt_zero j), fun _ j hj => absurd hj (Nat.not_lt_zero j),
      fun h => absurd rfl h⟩
  | succ n ih =>
    obtain ⟨d, h1, h2, h3⟩ := ih
    by_cases hcn : c n = 0
    · refine ⟨d, fun j hj => ?_, fun hd j hj => ?_, fun hd => ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
        · exact h1 j hj
        · rw [hcn, zero_div]; exact Γ.O.zero_mem
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
        · exact h2 hd j hj
        · exact hcn
      · obtain ⟨j, hj, e⟩ := h3 hd; exact ⟨j, by omega, e⟩
    have hswitch : (∀ j < n, c j / c n ∈ Γ.O) →
        ∃ d : F, (∀ j < n + 1, c j / d ∈ Γ.O) ∧ (d = 0 → ∀ j < n + 1, c j = 0) ∧
          (d ≠ 0 → ∃ j < n + 1, c j = d) := by
      intro h
      refine ⟨c n, fun j hj => ?_, fun hd => absurd hd hcn, fun _ => ⟨n, by omega, rfl⟩⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · exact h j hj
      · rw [div_self hcn]; exact Γ.O.one_mem
    by_cases hd : d = 0
    · refine hswitch fun j hj => ?_
      rw [h2 hd j hj, zero_div]; exact Γ.O.zero_mem
    rcases Γ.val (c n / d) with hv | hv
    · refine ⟨d, fun j hj => ?_, fun h => absurd h hd, fun _ => ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
        · exact h1 j hj
        · exact hv
      · obtain ⟨j, hj, e⟩ := h3 hd; exact ⟨j, by omega, e⟩
    · refine hswitch fun j hj => ?_
      have : c j / c n = c j / d * (c n / d)⁻¹ := by field_simp
      rw [this]
      exact Γ.O.mul_mem (h1 j hj) hv

/-- **Primitive rescaling**: a nonzero `G` has a scalar multiple `C u * G` that is integral with nonzero
reduction. -/
theorem exists_normalizer {G : SkewPolynomial F} (hG : G ≠ 0) :
    ∃ u : F, u ≠ 0 ∧ Γ.Integral (C u * G) ∧ Γ.map (C u * G) ≠ 0 := by
  obtain ⟨n, hn⟩ := exists_ordLT G
  obtain ⟨d, h1, h2, h3⟩ := Γ.exists_dominant G.coeff n
  have hd : d ≠ 0 := by
    intro hd
    apply hG
    refine SkewPolynomial.ext fun j => ?_
    by_cases hj : j < n
    · rw [h2 hd j hj]; rfl
    · rw [hn j (by omega)]; rfl
  obtain ⟨j₀, _, hj₀⟩ := h3 hd
  refine ⟨d⁻¹, inv_ne_zero hd, fun j => ?_, fun h0 => ?_⟩
  · rw [coeff_C_mul]
    by_cases hj : j < n
    · rw [inv_mul_eq_div]; exact h1 j hj
    · rw [hn j (by omega), mul_zero]; exact Γ.O.zero_mem
  · have := congrArg (fun P => P.coeff j₀) h0
    simp only [coeff_map, coeff_C_mul, hj₀, inv_mul_cancel₀ hd, red_one] at this
    exact one_ne_zero this

/-! ## The Gauss lemma -/

/-- **Gauss lemma for skew polynomials.**  Let `P` be integral of exact order `r` with leading coefficient a unit of
`O`, and `P = Y * G` over `F` with `G` of exact order `s`.  Then for some `u ≠ 0` the factors `Y * C u⁻¹` and
`C u * G` are integral, their reductions multiply to `P̄`, and `C u * G` reduces to an element of exact order `s`. -/
theorem gauss_rightFactor (P Y G : SkewPolynomial F) (r s : ℕ) (hPO : Γ.Integral P) (hP : ExactOrd P r)
    (hlc : Γ.red (P.coeff r) ≠ 0) (hG : ExactOrd G s) (hfac : P = Y * G) :
    ∃ u : F, u ≠ 0 ∧ Γ.Integral (C u * G) ∧ Γ.Integral (Y * C u⁻¹) ∧
      Γ.map P = Γ.map (Y * C u⁻¹) * Γ.map (C u * G) ∧ ExactOrd (Γ.map (C u * G)) s := by
  obtain ⟨u, hu, hGO, hGp⟩ := Γ.exists_normalizer hG.ne_zero
  set G' := C u * G with hG'
  set Y' := Y * C u⁻¹ with hY'
  have hfac' : P = Y' * G' := by
    rw [hfac, hY', hG', mul_assoc, ← mul_assoc (C u⁻¹), ← C_mul, inv_mul_cancel₀ hu, C_1, one_mul]
  have hG's : ExactOrd G' s :=
    ⟨fun i hi => by rw [hG', coeff_C_mul, hG.1 i hi, mul_zero], by rw [hG', coeff_C_mul]; exact mul_ne_zero hu hG.2⟩
  have hY0 : Y' ≠ 0 := by rintro h; rw [h, zero_mul] at hfac'; exact hP.ne_zero hfac'
  obtain ⟨v, hv, hYO', hYp⟩ := Γ.exists_normalizer hY0
  -- `v⁻¹ ∈ O`: otherwise the reduction of `C v * P = (C v * Y') * G'` would vanish
  have hvinv : v⁻¹ ∈ Γ.O := by
    rcases Γ.val v with hvO | hvO
    · by_contra hni
      have hred : Γ.red v = 0 := by
        by_contra h; exact hni (Γ.inv_mem_of_red hvO h)
      have hprod : Γ.map ((C v * Y') * G') = Γ.map (C v * Y') * Γ.map G' := Γ.map_mul hYO' hGO
      have hzero : Γ.map ((C v * Y') * G') = 0 := by
        refine SkewPolynomial.ext fun j => ?_
        rw [mul_assoc, ← hfac', coeff_map, coeff_C_mul, Γ.red_mul hvO (hPO j), hred, zero_mul]; rfl
      rw [hzero] at hprod
      exact mul_ne_zero' hYp hGp hprod.symm
    · exact hvO
  have hYO : Γ.Integral Y' := fun j => by
    have h := Γ.O.mul_mem hvinv (hYO' j)
    rwa [coeff_C_mul, ← mul_assoc, inv_mul_cancel₀ hv, one_mul] at h
  have hmap : Γ.map P = Γ.map Y' * Γ.map G' := by rw [hfac', Γ.map_mul hYO hGO]
  refine ⟨u, hu, hGO, hYO, hmap, (OrdLT.gaussMap Γ hG's.1), fun h0 => hlc ?_⟩
  -- the top coefficient of `P̄ = Ȳ * Ḡ`
  obtain ⟨hsr, hYr⟩ := ExactOrd.of_mul (hfac' ▸ hP) hG's
  have htop := coeff_mul_top (OrdLT.gaussMap Γ hYr.1) (OrdLT.gaussMap Γ hG's.1)
  rw [← coeff_map, hmap, ← Nat.sub_add_cancel hsr, htop, h0, smul_zero, mul_zero]

end GaussData

end JonesRec.Ore
