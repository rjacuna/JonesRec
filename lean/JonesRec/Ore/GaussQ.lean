import JonesRec.Ore.Gauss
import JonesRec.Ore.QShift

/-!
# The reductions `q ↦ g` of `ℚ(q)(x)`

The operator ring `Dq = ℚ(q)(x)[E; x ↦ q x]` (`JonesRec/Ore/QShift.lean`) reduces at a point `q = g ∈ ℚ`, `g ≠ 0`,
to `Dg g = ℚ(x)[E; x ↦ g x]`.  The reduction is an instance of the abstract Gauss lemma
(`JonesRec/Ore/Gauss.lean`):

* `O_g = Og g` is the set of fractions `a / b` with `a, b ∈ ℚ[q][x]` and `b(g, x) ≠ 0` in `ℚ[x]`, and
  `ρ_g (a / b) = a(g, x) / b(g, x)` (`redq_eq`).  (It is the valuation ring of the Gauss valuation of `q - g`;
  what is proved and used is the valuation-ring property.)  Every nonzero `a ∈ ℚ[q][x]` is `(q - g)ⁿ a'` with
  `a'(g, x) ≠ 0` (`exists_pow_mul`), and every element of `ℚ(q)(x)` is a fraction of two elements of `ℚ[q][x]`
  (`exists_frac`); together these give `z ∈ O_g` or `z⁻¹ ∈ O_g`.  `Γg g hg : GaussData` packages it; the twist `x ↦ q x` reduces to `x ↦ g x`.
* `IntCoeffs A`: every coefficient of `A ∈ Dq` is the image of an integral polynomial `a ∈ ℤ[q][x]` (`ιZ`).  Such
  coefficients lie in every `O_g`.
* `specAt g A`: coefficientwise `q ↦ g` (`coeff_specAt_of`: on `ιZ a` it is `a(g, x)`).
* At `g = 1` the twist is trivial (`smul_trivial_one`), so `Dg 1 ≅ ℚ(x)[L]` by `trivialEquiv`;
  `eps A : ℚ(x)[L]` is `specAt 1 A` read as an ordinary polynomial (`coeff_eps`).

**Fractions.**  `ℚ(q)(x)` is `RatFunc (RatFunc ℚ)`, the fraction field of `ℚ(q)[x]`, not of `ℚ[q][x]`.
`exists_frac` clears the denominators of the numerator and denominator of `z` with Mathlib's
`IsLocalization.integerNormalization`, so the field is not redefined.
-/

namespace JonesRec.Ore

open Polynomial Multiplicative

/-! ## `ℚ[q][x]` inside `ℚ(q)(x)` -/

section Frac

/-- `ℚ[q][x] → ℚ(q)(x)`: the outer variable is `x`, the inner one `q`. -/
noncomputable def ιq : ℚ[X][X] →+* RatFunc (RatFunc ℚ) :=
  (algebraMap (RatFunc ℚ)[X] (RatFunc (RatFunc ℚ))).comp (Polynomial.mapRingHom (algebraMap ℚ[X] (RatFunc ℚ)))

lemma ιq_apply (a : ℚ[X][X]) :
    ιq a = algebraMap (RatFunc ℚ)[X] (RatFunc (RatFunc ℚ)) (a.map (algebraMap ℚ[X] (RatFunc ℚ))) := rfl

lemma ιq_injective : Function.Injective ιq :=
  (RatFunc.algebraMap_injective (RatFunc ℚ)).comp (Polynomial.map_injective _ (RatFunc.algebraMap_injective ℚ))

lemma ιq_ne_zero {b : ℚ[X][X]} (hb : b ≠ 0) : ιq b ≠ 0 := (map_ne_zero_iff _ ιq_injective).2 hb

/-- **Every element of `ℚ(q)(x)` is a fraction of two elements of `ℚ[q][x]`.** -/
theorem exists_frac (z : RatFunc (RatFunc ℚ)) : ∃ a b : ℚ[X][X], b ≠ 0 ∧ z = ιq a / ιq b := by
  obtain ⟨β₁, hβ₁, h₁⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℚ[X]) z.num
  obtain ⟨β₂, hβ₂, h₂⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℚ[X]) z.denom
  set a₁ := IsLocalization.integerNormalization (nonZeroDivisors ℚ[X]) z.num
  set b₁ := IsLocalization.integerNormalization (nonZeroDivisors ℚ[X]) z.denom
  have hβ₁0 : β₁ ≠ 0 := nonZeroDivisors.ne_zero hβ₁
  have hβ₂0 : β₂ ≠ 0 := nonZeroDivisors.ne_zero hβ₂
  have hb₁ : b₁ ≠ 0 := fun h => z.denom_ne_zero (IsFractionRing.integerNormalization_eq_zero_iff.1 h)
  refine ⟨C β₂ * a₁, C β₁ * b₁, mul_ne_zero (C_ne_zero.2 hβ₁0) hb₁, ?_⟩
  set φ := algebraMap ℚ[X] (RatFunc ℚ)
  set AM := algebraMap (RatFunc ℚ)[X] (RatFunc (RatFunc ℚ))
  have e₁ : ιq (C β₂ * a₁) = AM (C (φ β₂)) * (AM (C (φ β₁)) * AM z.num) := by
    rw [ιq_apply, Polynomial.map_mul, Polynomial.map_C, h₁, Algebra.smul_def, Polynomial.algebraMap_apply]
    simp only [map_mul]; rfl
  have e₂ : ιq (C β₁ * b₁) = AM (C (φ β₁)) * (AM (C (φ β₂)) * AM z.denom) := by
    rw [ιq_apply, Polynomial.map_mul, Polynomial.map_C, h₂, Algebra.smul_def, Polynomial.algebraMap_apply]
    simp only [map_mul]; rfl
  have hc₁ : AM (C (φ β₁)) ≠ 0 :=
    RatFunc.algebraMap_ne_zero (C_ne_zero.2 (RatFunc.algebraMap_ne_zero hβ₁0))
  have hc₂ : AM (C (φ β₂)) ≠ 0 :=
    RatFunc.algebraMap_ne_zero (C_ne_zero.2 (RatFunc.algebraMap_ne_zero hβ₂0))
  rw [e₁, e₂, ← mul_assoc, ← mul_assoc, mul_comm (AM (C (φ β₂))), mul_div_mul_left _ _ (mul_ne_zero hc₁ hc₂)]
  exact (RatFunc.num_div_denom z).symm

end Frac

/-! ## `q ↦ g` on `ℚ[q][x]`, and the q-shift -/

section Eval

/-- `a(q, x) ↦ a(g, x)`, `ℚ[q][x] → ℚ[x]`. -/
noncomputable def evg (g : ℚ) : ℚ[X][X] →+* ℚ[X] := Polynomial.mapRingHom (evalRingHom g)

lemma evg_apply (g : ℚ) (a : ℚ[X][X]) : evg g a = a.map (evalRingHom g) := rfl

lemma ne_zero_of_evg {g : ℚ} {b : ℚ[X][X]} (h : evg g b ≠ 0) : b ≠ 0 := by
  rintro rfl; exact h (map_zero _)

/-- `a(q, x) ↦ a(q, q x)` on `ℚ[q][x]`. -/
noncomputable def shiftQX (a : ℚ[X][X]) : ℚ[X][X] := a.comp (C X * X)

lemma qShift_ιq (a : ℚ[X][X]) : qShift (RatFunc ℚ) RatFunc.X (ιq a) = ιq (shiftQX a) := by
  rw [ιq_apply, ιq_apply, qShift_algebraMap qX_ne_zero, shiftQX, Polynomial.map_comp]
  simp [RatFunc.algebraMap_X]

lemma evg_shiftQX (g : ℚ) (a : ℚ[X][X]) : evg g (shiftQX a) = (evg g a).comp (C g * X) := by
  simp [evg_apply, shiftQX, Polynomial.map_comp]

lemma evg_shiftQX_ne_zero {g : ℚ} (hg : g ≠ 0) {a : ℚ[X][X]} (h : evg g a ≠ 0) : evg g (shiftQX a) ≠ 0 := by
  rw [evg_shiftQX, ← polyShift_apply ℚ g hg]
  exact (EmbeddingLike.map_ne_zero_iff).2 h

/-- The `(q - g)`-part of an element of `ℚ[q][x]`: **every nonzero `a` is `(q - g)ⁿ a'` with `a'(g, x) ≠ 0`.** -/
theorem exists_pow_mul (g : ℚ) {a : ℚ[X][X]} (ha : a ≠ 0) :
    ∃ n a', a = C (X - C g) ^ n * a' ∧ evg g a' ≠ 0 := by
  induction hd : a.leadingCoeff.natDegree using Nat.strong_induction_on generalizing a with
  | _ d ih =>
    by_cases h0 : evg g a = 0
    · have hmem : a ∈ Ideal.map (C : ℚ[X] →+* ℚ[X][X]) (Ideal.span {X - C g}) := by
        rw [Ideal.mem_map_C_iff]
        intro n
        rw [Ideal.mem_span_singleton, dvd_iff_isRoot]
        have := congrArg (fun p => Polynomial.coeff p n) h0
        simpa [evg_apply, Polynomial.coeff_map, IsRoot] using this
      rw [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton'] at hmem
      obtain ⟨a₁, ha₁⟩ := hmem
      have ha₁0 : a₁ ≠ 0 := by rintro rfl; rw [zero_mul] at ha₁; exact ha ha₁.symm
      have hlt : a₁.leadingCoeff.natDegree < d := by
        rw [← hd, ← ha₁, leadingCoeff_mul, leadingCoeff_C,
          natDegree_mul (leadingCoeff_ne_zero.2 ha₁0) (X_sub_C_ne_zero g), natDegree_X_sub_C]
        omega
      obtain ⟨n, a', h1, h2⟩ := ih _ hlt ha₁0 rfl
      exact ⟨n + 1, a', by rw [← ha₁, h1, pow_succ]; ring, h2⟩
    · exact ⟨0, a, by simp, h0⟩

end Eval

/-! ## The valuation ring `O_g` and the reduction `ρ_g` -/

/-- The coefficient field of `Dq`: `ℚ(q)(x)` with the action `x ↦ q x`. -/
abbrev Fq := QRat (RatFunc ℚ) (RatFunc.X : RatFunc ℚ)

/-- The identification `ℚ(q)(x) = RatFunc (RatFunc ℚ) ≃+* Fq`. -/
noncomputable abbrev ofX : RatFunc (RatFunc ℚ) ≃+* Fq := QRat.ofRat _

/-- **`O_g`**: the fractions `a / b` with `a, b ∈ ℚ[q][x]` and `b(g, x) ≠ 0`. -/
def Og (g : ℚ) : Subring Fq where
  carrier := {z | ∃ a b : ℚ[X][X], evg g b ≠ 0 ∧ z = ofX (ιq a / ιq b)}
  mul_mem' := by
    rintro _ _ ⟨a, b, hb, rfl⟩ ⟨a', b', hb', rfl⟩
    exact ⟨a * a', b * b', by rw [map_mul]; exact mul_ne_zero hb hb',
      by rw [← map_mul, map_mul ιq, map_mul ιq, div_mul_div_comm]⟩
  one_mem' := ⟨1, 1, by simp, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a, b, hb, rfl⟩ ⟨a', b', hb', rfl⟩
    refine ⟨a * b' + b * a', b * b', by rw [map_mul]; exact mul_ne_zero hb hb', ?_⟩
    rw [← map_add, div_add_div _ _ (ιq_ne_zero (ne_zero_of_evg hb)) (ιq_ne_zero (ne_zero_of_evg hb'))]
    simp only [map_add, map_mul]
  zero_mem' := ⟨0, 1, by simp, by simp⟩
  neg_mem' := by
    rintro _ ⟨a, b, hb, rfl⟩
    exact ⟨-a, b, hb, by rw [map_neg ιq, neg_div, map_neg]⟩

lemma mem_Og_iff {g : ℚ} {z : Fq} : z ∈ Og g ↔ ∃ a b : ℚ[X][X], evg g b ≠ 0 ∧ z = ofX (ιq a / ιq b) :=
  Iff.rfl

lemma frac_mem_Og {g : ℚ} (a : ℚ[X][X]) {b : ℚ[X][X]} (hb : evg g b ≠ 0) : ofX (ιq a / ιq b) ∈ Og g :=
  ⟨a, b, hb, rfl⟩

open Classical in
/-- `a / b ↦ a(g, x) / b(g, x)` on `O_g` (by a choice of representation, `redq_eq`), and `0` outside. -/
noncomputable def redq (g : ℚ) (z : Fq) : RatFunc ℚ :=
  if h : z ∈ Og g then
    algebraMap ℚ[X] (RatFunc ℚ) (evg g (mem_Og_iff.1 h).choose) /
      algebraMap ℚ[X] (RatFunc ℚ) (evg g (mem_Og_iff.1 h).choose_spec.choose)
  else 0

/-- **The reduction is well defined**: it does not depend on the representation `a / b`. -/
theorem redq_eq {g : ℚ} (a : ℚ[X][X]) {b : ℚ[X][X]} (hb : evg g b ≠ 0) :
    redq g (ofX (ιq a / ιq b)) = algebraMap ℚ[X] (RatFunc ℚ) (evg g a) / algebraMap ℚ[X] (RatFunc ℚ) (evg g b) := by
  have hmem := frac_mem_Og a hb
  rw [redq, dif_pos hmem]
  obtain ⟨hb₀, hz⟩ := (mem_Og_iff.1 hmem).choose_spec.choose_spec
  have hz' := ofX.injective hz
  rw [div_eq_div_iff (ιq_ne_zero (ne_zero_of_evg hb)) (ιq_ne_zero (ne_zero_of_evg hb₀)), ← map_mul,
    ← map_mul] at hz'
  have h := congrArg (evg g) (ιq_injective hz')
  rw [map_mul, map_mul] at h
  rw [div_eq_div_iff (RatFunc.algebraMap_ne_zero hb₀) (RatFunc.algebraMap_ne_zero hb),
    ← map_mul (algebraMap ℚ[X] (RatFunc ℚ)), ← map_mul (algebraMap ℚ[X] (RatFunc ℚ)), ← h]

lemma redq_zero (g : ℚ) : redq g 0 = 0 := by
  have : (0 : Fq) = ofX (ιq 0 / ιq 1) := by simp
  rw [this, redq_eq 0 (by simp)]; simp

lemma redq_of_not_mem {g : ℚ} {z : Fq} (h : z ∉ Og g) : redq g z = 0 := by
  rw [redq, dif_neg h]

/-- `ρ_g : O_g →+* ℚ(x)` (valued in `QRat ℚ g`, the coefficient field of `Dg g`). -/
noncomputable def ρg (g : ℚ) : Og g →+* QRat ℚ g where
  toFun z := QRat.ofRat g (redq g z)
  map_one' := by
    have : ((1 : Og g) : Fq) = ofX (ιq 1 / ιq 1) := by simp
    show QRat.ofRat g (redq g ((1 : Og g) : Fq)) = 1
    rw [this, redq_eq 1 (by simp)]; simp
  map_mul' z w := by
    obtain ⟨a, b, hb, hz⟩ := z.2
    obtain ⟨a', b', hb', hw⟩ := w.2
    have hb'' : evg g (b * b') ≠ 0 := by rw [map_mul]; exact mul_ne_zero hb hb'
    have : ((z * w : Og g) : Fq) = ofX (ιq (a * a') / ιq (b * b')) := by
      rw [Subring.coe_mul, hz, hw, ← map_mul, map_mul ιq, map_mul ιq, div_mul_div_comm]
    show QRat.ofRat g (redq g ((z * w : Og g) : Fq)) = QRat.ofRat g (redq g z) * QRat.ofRat g (redq g w)
    rw [this, redq_eq _ hb'', hz, redq_eq _ hb, hw, redq_eq _ hb', ← map_mul]
    congr 1
    rw [map_mul, map_mul, map_mul, map_mul, div_mul_div_comm]
  map_zero' := by
    show QRat.ofRat g (redq g ((0 : Og g) : Fq)) = 0
    rw [Subring.coe_zero, redq_zero, map_zero]
  map_add' z w := by
    obtain ⟨a, b, hb, hz⟩ := z.2
    obtain ⟨a', b', hb', hw⟩ := w.2
    have hb'' : evg g (b * b') ≠ 0 := by rw [map_mul]; exact mul_ne_zero hb hb'
    have : ((z + w : Og g) : Fq) = ofX (ιq (a * b' + b * a') / ιq (b * b')) := by
      rw [Subring.coe_add, hz, hw, ← map_add,
        div_add_div _ _ (ιq_ne_zero (ne_zero_of_evg hb)) (ιq_ne_zero (ne_zero_of_evg hb'))]
      simp only [map_add, map_mul]
    show QRat.ofRat g (redq g ((z + w : Og g) : Fq)) = QRat.ofRat g (redq g z) + QRat.ofRat g (redq g w)
    rw [this, redq_eq _ hb'', hz, redq_eq _ hb, hw, redq_eq _ hb', ← map_add]
    congr 1
    rw [div_add_div _ _ (RatFunc.algebraMap_ne_zero hb) (RatFunc.algebraMap_ne_zero hb')]
    simp only [map_add, map_mul]

lemma ρg_apply {g : ℚ} (z : Og g) : ρg g z = QRat.ofRat g (redq g z) := rfl

/-- `ofX (ιq (t^m a) / ιq (t^n b))` with `n ≤ m` lies in `O_g`, where `t = q - g`. -/
lemma pow_frac_mem_Og {g : ℚ} (a b : ℚ[X][X]) (hb : evg g b ≠ 0) {m n : ℕ} (hnm : n ≤ m) :
    ofX (ιq (C (X - C g) ^ m * a) / ιq (C (X - C g) ^ n * b)) ∈ Og g := by
  have ht : ιq (C (X - C g) ^ n) ≠ 0 := ιq_ne_zero (pow_ne_zero _ (C_ne_zero.2 (X_sub_C_ne_zero g)))
  refine ⟨C (X - C g) ^ (m - n) * a, b, hb, ?_⟩
  congr 1
  rw [show C (X - C g) ^ m * a = C (X - C g) ^ n * (C (X - C g) ^ (m - n) * a) by
      rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hnm],
    map_mul ιq (C (X - C g) ^ n), map_mul ιq (C (X - C g) ^ n), mul_div_mul_left _ _ ht]

/-- **The Gauss data at `q = g`**, for `g ≠ 0`. -/
noncomputable def Γg (g : ℚ) (hg : g ≠ 0) : GaussData Fq (QRat ℚ g) where
  O := Og g
  val z := by
    obtain ⟨a, b, hb, hz⟩ := exists_frac (ofX.symm z)
    have hz' : z = ofX (ιq a / ιq b) := by rw [← hz]; exact (ofX.apply_symm_apply z).symm
    by_cases ha : a = 0
    · left; rw [hz', ha, map_zero, zero_div, map_zero]; exact (Og g).zero_mem
    obtain ⟨m, a', rfl, ha'⟩ := exists_pow_mul g ha
    obtain ⟨n, b', rfl, hb'⟩ := exists_pow_mul g hb
    rcases le_total n m with hnm | hmn
    · left; rw [hz']; exact pow_frac_mem_Og a' b' hb' hnm
    · right; rw [hz', ← map_inv₀, inv_div]; exact pow_frac_mem_Og b' a' ha' hmn
  ρ := ρg g
  inv_mem z hz := by
    obtain ⟨a, b, hb, hz'⟩ := z.2
    rw [ρg_apply, hz', redq_eq _ hb] at hz
    have ha : evg g a ≠ 0 := by
      intro h; apply hz; rw [h, map_zero, zero_div, map_zero]
    rw [hz', ← map_inv₀, inv_div]
    exact frac_mem_Og b ha
  stable z hz := by
    obtain ⟨a, b, hb, rfl⟩ := hz
    rw [QRat.smul_one_ofRat, map_div₀, qShift_ιq, qShift_ιq]
    exact frac_mem_Og _ (evg_shiftQX_ne_zero hg hb)
  equivariant z := by
    obtain ⟨a, b, hb, hz⟩ := z.2
    show QRat.ofRat g (redq g (ofAdd (1 : ℕ) • (z : Fq))) = ofAdd (1 : ℕ) • QRat.ofRat g (redq g z)
    rw [hz, QRat.smul_one_ofRat, map_div₀ (qShift (RatFunc ℚ) RatFunc.X), qShift_ιq, qShift_ιq,
      redq_eq _ (evg_shiftQX_ne_zero hg hb), redq_eq _ hb, QRat.smul_one_ofRat, map_div₀ (qShift ℚ g),
      qShift_algebraMap hg, qShift_algebraMap hg, evg_shiftQX, evg_shiftQX]

lemma Γg_O (g : ℚ) (hg : g ≠ 0) : (Γg g hg).O = Og g := rfl

lemma Γg_red (g : ℚ) (hg : g ≠ 0) (z : Fq) : (Γg g hg).red z = QRat.ofRat g (redq g z) := by
  by_cases h : z ∈ Og g
  · exact (Γg g hg).red_of_mem h
  · classical
    rw [GaussData.red, dif_neg (show z ∉ (Γg g hg).O from h), redq_of_not_mem h, map_zero]

/-! ## Coefficientwise reduction, integral coefficients, `specAt` and `eps` -/

/-- Coefficientwise `q ↦ g`, `Dq → Dg g` (defined for every `g`; a ring hom on integral elements by
`GaussData.map_mul`, through `Γg_map`). -/
noncomputable def redMap (g : ℚ) (P : Dq) : Dg g :=
  ⟨Finsupp.mapRange (fun z => QRat.ofRat g (redq g z)) (by simp [redq_zero]) (SkewMonoidAlgebra.coeff P)⟩

@[simp] lemma coeff_redMap (g : ℚ) (P : Dq) (n : ℕ) :
    (redMap g P).coeff n = QRat.ofRat g (redq g (P.coeff n)) := rfl

lemma Γg_map (g : ℚ) (hg : g ≠ 0) (P : Dq) : (Γg g hg).map P = redMap g P :=
  SkewPolynomial.ext fun n => by rw [GaussData.coeff_map, Γg_red, coeff_redMap]

/-- `ℤ[q][x] → ℚ[q][x]`. -/
noncomputable def zToQ : ℤ[X][X] →+* ℚ[X][X] := Polynomial.mapRingHom (Polynomial.mapRingHom (Int.castRingHom ℚ))

/-- An integral polynomial `a ∈ ℤ[q][x]` as a coefficient of `Dq`. -/
noncomputable def ιZ (a : ℤ[X][X]) : Fq := ofX (ιq (zToQ a))

/-- Every coefficient of `A` is an integral polynomial in `q` and `x`. -/
def IntCoeffs (A : Dq) : Prop := ∀ j, ∃ a : ℤ[X][X], A.coeff j = ιZ a

lemma ιZ_eq (a : ℤ[X][X]) : ιZ a = ofX (ιq (zToQ a) / ιq 1) := by rw [map_one, div_one]; rfl

lemma ιZ_mem (g : ℚ) (a : ℤ[X][X]) : ιZ a ∈ Og g := by
  rw [ιZ_eq]; exact frac_mem_Og _ (by simp)

lemma IntCoeffs.mem {A : Dq} (h : IntCoeffs A) (g : ℚ) (j : ℕ) : A.coeff j ∈ Og g := by
  obtain ⟨a, ha⟩ := h j
  rw [ha]; exact ιZ_mem g a

lemma IntCoeffs.integral {A : Dq} (h : IntCoeffs A) (g : ℚ) (hg : g ≠ 0) : (Γg g hg).Integral A :=
  h.mem g

/-- `q ↦ g`, coefficientwise, on an operator with integral coefficients. -/
noncomputable def specAt (g : ℚ) (A : {A : Dq // IntCoeffs A}) : Dg g := redMap g A.1

/-- On an integral coefficient `a(q, x)`, `specAt g` gives `a(g, x)`. -/
lemma coeff_specAt_of (g : ℚ) (A : {A : Dq // IntCoeffs A}) {j : ℕ} {a : ℤ[X][X]} (h : A.1.coeff j = ιZ a) :
    (specAt g A).coeff j = QRat.ofRat g (algebraMap ℚ[X] (RatFunc ℚ) (evg g (zToQ a))) := by
  rw [specAt, coeff_redMap, h, ιZ_eq, redq_eq _ (by simp), map_one, map_one, div_one]

/-- At `q = 1` the shift is the identity. -/
theorem qShift_one (c : RatFunc ℚ) : qShift ℚ 1 c = c := by
  rw [← RatFunc.num_div_denom c, map_div₀, qShift_algebraMap one_ne_zero, qShift_algebraMap one_ne_zero]
  simp

/-- **At `q = 1` the twist is trivial.** -/
theorem smul_trivial_one (n : Multiplicative ℕ) (c : QRat ℚ 1) : n • c = c := by
  obtain ⟨c, rfl⟩ := (QRat.ofRat (1 : ℚ)).surjective c
  rw [← ofAdd_toAdd n, QRat.smul_ofRat]
  congr 1
  exact Function.iterate_fixed (qShift_one c) _

/-- `Dg 1 ≃ ℚ(x)[L]`, `E ↦ L`, as a ring hom. -/
noncomputable def epsHom : Dg 1 →+* (RatFunc ℚ)[X] :=
  (Polynomial.mapRingHom (QRat.ofRat (1 : ℚ)).symm.toRingHom).comp (trivialEquiv smul_trivial_one).toRingHom

@[simp] lemma coeff_epsHom (P : Dg 1) (n : ℕ) : (epsHom P).coeff n = (QRat.ofRat (1 : ℚ)).symm (P.coeff n) := by
  simp [epsHom]

/-- **`ε(A)`**: `q ↦ 1`, with `E ↦ L`, as an element of `ℚ(x)[L]`. -/
noncomputable def eps (A : {A : Dq // IntCoeffs A}) : (RatFunc ℚ)[X] := epsHom (specAt 1 A)

lemma coeff_eps (A : {A : Dq // IntCoeffs A}) (n : ℕ) : (eps A).coeff n = redq 1 (A.1.coeff n) := by
  rw [eps, coeff_epsHom, specAt, coeff_redMap]; rfl

end JonesRec.Ore
