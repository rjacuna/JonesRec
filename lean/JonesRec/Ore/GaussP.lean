import JonesRec.Ore.Gauss
import JonesRec.Ore.QShiftPow

/-!
# The reduction mod `p` of `ℚ(x)[E; x ↦ g x]`

For `g ∈ ℤ` and a prime `p ∤ g`, the operator ring `Dg g = ℚ(x)[E; x ↦ g x]` (`JonesRec/Ore/QShift.lean`) reduces
mod `p` to `𝔽_p(x)[E; x ↦ ḡ x]` (`QWeyl (ZMod p) ḡ`).  The reduction is an instance of the abstract Gauss lemma
(`JonesRec/Ore/Gauss.lean`); `JonesRec/Ore/GaussQ.lean` (the reduction `q ↦ g`) is the template.

* `O_p = Op g p` is the set of fractions `a / b` with `a, b ∈ ℤ[x]` and `b̄ ≠ 0` in `𝔽_p[x]`, and
  `ρ_p (a / b) = ā / b̄` (`redp_eq`).  (It is the valuation ring of the Gauss valuation at `p`; what is proved and
  used is the valuation-ring property.)  Every nonzero `a ∈ ℤ[x]` is `pⁿ a'` with `ā' ≠ 0` (`exists_pow_mul_p`, the
  content decomposition), and every element of `ℚ(x)` is a fraction of two elements of `ℤ[x]` (`exists_fracZ`);
  together these give `z ∈ O_p` or `z⁻¹ ∈ O_p`.  `O_p` is stable under `x ↦ g x` and `ρ_p` carries it to
  `x ↦ ḡ x`, because `p ∤ g` (`redZ_shift_ne_zero`).  `Γp g p hgp : GaussData` packages it.
* `ιZx g a`: an integral polynomial `a ∈ ℤ[x]` as a coefficient of `Dg g`; it lies in `O_p` and reduces to `ā`
  (`red_ιZx`).  `redZ p : ℤ[x] →+* 𝔽_p[x]` is the coefficientwise reduction.
* `exists_rightFactor_modp`: **the Gauss lemma mod `p`.**  If `R ∈ Dg g` has exact order `n`, coefficients
  `ιZx g (rᵢ)` with `rᵢ ∈ ℤ[x]`, and `r̄_n ≠ 0`, then a right factor of `R` of exact order `k` over `ℚ(x)` gives a
  right factor of exact order `k` over `𝔽_p(x)` of the reduction `R̄` (coefficients `r̄ᵢ`, exact order `n`).  No
  sequence is involved.
-/

namespace JonesRec.Ore

open Polynomial Multiplicative

/-! ## `ℤ[x]` inside `ℚ(x)`, and the content decomposition -/

section IntPoly

/-- `ℤ[x] → ℚ(x)`. -/
noncomputable def ιZ1 : ℤ[X] →+* RatFunc ℚ :=
  (algebraMap ℚ[X] (RatFunc ℚ)).comp (Polynomial.mapRingHom (Int.castRingHom ℚ))

lemma ιZ1_apply (a : ℤ[X]) : ιZ1 a = algebraMap ℚ[X] (RatFunc ℚ) (a.map (Int.castRingHom ℚ)) := rfl

lemma ιZ1_injective : Function.Injective ιZ1 :=
  (RatFunc.algebraMap_injective ℚ).comp (Polynomial.map_injective _ (Int.castRingHom ℚ).injective_int)

lemma ιZ1_ne_zero {b : ℤ[X]} (hb : b ≠ 0) : ιZ1 b ≠ 0 := (map_ne_zero_iff _ ιZ1_injective).2 hb

/-- **Every element of `ℚ(x)` is a fraction of two elements of `ℤ[x]`.** -/
theorem exists_fracZ (z : RatFunc ℚ) : ∃ a b : ℤ[X], b ≠ 0 ∧ z = ιZ1 a / ιZ1 b := by
  obtain ⟨β₁, hβ₁, h₁⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) z.num
  obtain ⟨β₂, hβ₂, h₂⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) z.denom
  set a₁ := IsLocalization.integerNormalization (nonZeroDivisors ℤ) z.num
  set b₁ := IsLocalization.integerNormalization (nonZeroDivisors ℤ) z.denom
  have hβ₁0 : β₁ ≠ 0 := nonZeroDivisors.ne_zero hβ₁
  have hβ₂0 : β₂ ≠ 0 := nonZeroDivisors.ne_zero hβ₂
  have hb₁ : b₁ ≠ 0 := fun h => z.denom_ne_zero (IsFractionRing.integerNormalization_eq_zero_iff.1 h)
  refine ⟨C β₂ * a₁, C β₁ * b₁, mul_ne_zero (C_ne_zero.2 hβ₁0) hb₁, ?_⟩
  rw [algebraMap_int_eq] at h₁ h₂
  set AM := algebraMap ℚ[X] (RatFunc ℚ)
  have e₁ : ιZ1 (C β₂ * a₁) = AM (Polynomial.C ((β₂ : ℚ) * β₁)) * AM z.num := by
    rw [ιZ1_apply, Polynomial.map_mul, Polynomial.map_C, h₁, zsmul_eq_mul, ← C_eq_intCast, eq_intCast,
      ← mul_assoc, ← Polynomial.C_mul, map_mul]
  have e₂ : ιZ1 (C β₁ * b₁) = AM (Polynomial.C ((β₂ : ℚ) * β₁)) * AM z.denom := by
    rw [ιZ1_apply, Polynomial.map_mul, Polynomial.map_C, h₂, zsmul_eq_mul, ← C_eq_intCast, eq_intCast,
      ← mul_assoc, ← Polynomial.C_mul, map_mul, mul_comm (β₁ : ℚ)]
  have hc : AM (Polynomial.C ((β₂ : ℚ) * β₁)) ≠ 0 :=
    RatFunc.algebraMap_ne_zero (C_ne_zero.2 (mul_ne_zero (Int.cast_ne_zero.2 hβ₂0) (Int.cast_ne_zero.2 hβ₁0)))
  rw [e₁, e₂, mul_div_mul_left _ _ hc]
  exact (RatFunc.num_div_denom z).symm

/-- The coefficientwise reduction `ℤ[x] → 𝔽_p[x]`. -/
noncomputable def redZ (p : ℕ) : ℤ[X] →+* (ZMod p)[X] := Polynomial.mapRingHom (Int.castRingHom (ZMod p))

lemma redZ_apply (p : ℕ) (a : ℤ[X]) : redZ p a = a.map (Int.castRingHom (ZMod p)) := rfl

lemma ne_zero_of_redZ {p : ℕ} {b : ℤ[X]} (h : redZ p b ≠ 0) : b ≠ 0 := by
  rintro rfl; exact h (map_zero _)

/-- **The content decomposition**: every nonzero `a ∈ ℤ[x]` is `pⁿ a'` with `ā' ≠ 0` in `𝔽_p[x]`. -/
theorem exists_pow_mul_p (p : ℕ) [Fact p.Prime] {a : ℤ[X]} (ha : a ≠ 0) :
    ∃ n a', a = C (p : ℤ) ^ n * a' ∧ redZ p a' ≠ 0 := by
  induction hd : a.leadingCoeff.natAbs using Nat.strong_induction_on generalizing a with
  | _ d ih =>
    by_cases h0 : redZ p a = 0
    · have hdvd : C (p : ℤ) ∣ a := by
        rw [Polynomial.C_dvd_iff_dvd_coeff]
        intro i
        have := congrArg (fun q => Polynomial.coeff q i) h0
        simp only [redZ_apply, coeff_map, eq_intCast, coeff_zero] at this
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 this
      obtain ⟨a₁, ha₁⟩ := hdvd
      have ha₁0 : a₁ ≠ 0 := by rintro rfl; rw [mul_zero] at ha₁; exact ha ha₁
      have hlt : a₁.leadingCoeff.natAbs < d := by
        have hp := (Fact.out : p.Prime).two_le
        have hpos := Int.natAbs_pos.2 (leadingCoeff_ne_zero.2 ha₁0)
        rw [← hd, ha₁, leadingCoeff_mul, leadingCoeff_C, Int.natAbs_mul, Int.natAbs_natCast]
        nlinarith
      obtain ⟨n, a', h1, h2⟩ := ih _ hlt ha₁0 rfl
      exact ⟨n + 1, a', by rw [ha₁, h1, pow_succ']; ring, h2⟩
    · exact ⟨0, a, by simp, h0⟩

/-- `a(x) ↦ a(g x)` on `ℤ[x]`, seen in `ℚ(x)`. -/
lemma qShift_ιZ1 {g : ℤ} (hg : (g : ℚ) ≠ 0) (a : ℤ[X]) :
    qShift ℚ (g : ℚ) (ιZ1 a) = ιZ1 (a.comp (C g * X)) := by
  rw [ιZ1_apply, ιZ1_apply, qShift_algebraMap hg, Polynomial.map_comp]
  simp

/-- `a(x) ↦ a(g x)` on `ℤ[x]`, reduced mod `p`. -/
lemma redZ_shift (p : ℕ) (g : ℤ) (a : ℤ[X]) :
    redZ p (a.comp (C g * X)) = (redZ p a).comp (C (g : ZMod p) * X) := by
  rw [redZ_apply, redZ_apply, Polynomial.map_comp]
  simp

lemma redZ_shift_ne_zero {p : ℕ} [Fact p.Prime] {g : ℤ} (hgp : (g : ZMod p) ≠ 0) {a : ℤ[X]} (h : redZ p a ≠ 0) :
    redZ p (a.comp (C g * X)) ≠ 0 := by
  rw [redZ_shift, ← polyShift_apply (ZMod p) _ hgp]
  exact (EmbeddingLike.map_ne_zero_iff).2 h

lemma intCast_ne_zero_of_zmod {p : ℕ} {g : ℤ} (hgp : (g : ZMod p) ≠ 0) : (g : ℚ) ≠ 0 := by
  rintro h
  rw [Int.cast_eq_zero] at h
  exact hgp (by rw [h, Int.cast_zero])

end IntPoly

/-! ## The valuation ring `O_p` and the reduction `ρ_p` -/

section Val

variable (g : ℤ) (p : ℕ) [Fact p.Prime]

/-- **`O_p`**: the fractions `a / b` with `a, b ∈ ℤ[x]` and `b̄ ≠ 0` in `𝔽_p[x]`. -/
def Op : Subring (QRat ℚ (g : ℚ)) where
  carrier := {z | ∃ a b : ℤ[X], redZ p b ≠ 0 ∧ z = QRat.ofRat (g : ℚ) (ιZ1 a / ιZ1 b)}
  mul_mem' := by
    rintro _ _ ⟨a, b, hb, rfl⟩ ⟨a', b', hb', rfl⟩
    exact ⟨a * a', b * b', by rw [map_mul]; exact mul_ne_zero hb hb',
      by rw [← map_mul, map_mul ιZ1, map_mul ιZ1, div_mul_div_comm]⟩
  one_mem' := ⟨1, 1, by simp, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a, b, hb, rfl⟩ ⟨a', b', hb', rfl⟩
    refine ⟨a * b' + b * a', b * b', by rw [map_mul]; exact mul_ne_zero hb hb', ?_⟩
    rw [← map_add, div_add_div _ _ (ιZ1_ne_zero (ne_zero_of_redZ hb)) (ιZ1_ne_zero (ne_zero_of_redZ hb'))]
    simp only [map_add, map_mul]
  zero_mem' := ⟨0, 1, by simp, by simp⟩
  neg_mem' := by
    rintro _ ⟨a, b, hb, rfl⟩
    exact ⟨-a, b, hb, by rw [map_neg ιZ1, neg_div, map_neg]⟩

variable {g p}

lemma mem_Op_iff {z : QRat ℚ (g : ℚ)} :
    z ∈ Op g p ↔ ∃ a b : ℤ[X], redZ p b ≠ 0 ∧ z = QRat.ofRat (g : ℚ) (ιZ1 a / ιZ1 b) := Iff.rfl

lemma frac_mem_Op (a : ℤ[X]) {b : ℤ[X]} (hb : redZ p b ≠ 0) :
    QRat.ofRat (g : ℚ) (ιZ1 a / ιZ1 b) ∈ Op g p := ⟨a, b, hb, rfl⟩

variable (g p)

open Classical in
/-- `a / b ↦ ā / b̄` on `O_p` (by a choice of representation, `redp_eq`), and `0` outside. -/
noncomputable def redp (z : QRat ℚ (g : ℚ)) : QRat (ZMod p) (g : ZMod p) :=
  if h : z ∈ Op g p then
    ιQ _ (redZ p (mem_Op_iff.1 h).choose) / ιQ _ (redZ p (mem_Op_iff.1 h).choose_spec.choose)
  else 0

variable {g p}

/-- **The reduction is well defined**: it does not depend on the representation `a / b`. -/
theorem redp_eq (a : ℤ[X]) {b : ℤ[X]} (hb : redZ p b ≠ 0) :
    redp g p (QRat.ofRat (g : ℚ) (ιZ1 a / ιZ1 b)) =
      ιQ (g : ZMod p) (redZ p a) / ιQ (g : ZMod p) (redZ p b) := by
  have hmem := frac_mem_Op (g := g) a hb
  rw [redp, dif_pos hmem]
  obtain ⟨hb₀, hz⟩ := (mem_Op_iff.1 hmem).choose_spec.choose_spec
  have hz' := (QRat.ofRat (g : ℚ)).injective hz
  rw [div_eq_div_iff (ιZ1_ne_zero (ne_zero_of_redZ hb)) (ιZ1_ne_zero (ne_zero_of_redZ hb₀)), ← map_mul,
    ← map_mul] at hz'
  have h := congrArg (redZ p) (ιZ1_injective hz')
  rw [map_mul, map_mul] at h
  rw [div_eq_div_iff (ιQ_ne_zero hb₀) (ιQ_ne_zero hb), ← map_mul (ιQ (g : ZMod p)),
    ← map_mul (ιQ (g : ZMod p)), ← h]

lemma redp_zero : redp g p 0 = 0 := by
  have : (0 : QRat ℚ (g : ℚ)) = QRat.ofRat (g : ℚ) (ιZ1 0 / ιZ1 1) := by simp
  rw [this, redp_eq 0 (by simp)]; simp

lemma redp_of_not_mem {z : QRat ℚ (g : ℚ)} (h : z ∉ Op g p) : redp g p z = 0 := by
  rw [redp, dif_neg h]

variable (g p)

/-- `ρ_p : O_p →+* 𝔽_p(x)` (valued in `QRat (ZMod p) ḡ`, the coefficient field of the reduced ring). -/
noncomputable def ρp : Op g p →+* QRat (ZMod p) (g : ZMod p) where
  toFun z := redp g p z
  map_one' := by
    have : ((1 : Op g p) : QRat ℚ (g : ℚ)) = QRat.ofRat (g : ℚ) (ιZ1 1 / ιZ1 1) := by simp
    show redp g p ((1 : Op g p) : QRat ℚ (g : ℚ)) = 1
    rw [this, redp_eq 1 (by simp)]; simp
  map_mul' z w := by
    obtain ⟨a, b, hb, hz⟩ := z.2
    obtain ⟨a', b', hb', hw⟩ := w.2
    have hb'' : redZ p (b * b') ≠ 0 := by rw [map_mul]; exact mul_ne_zero hb hb'
    have : ((z * w : Op g p) : QRat ℚ (g : ℚ)) = QRat.ofRat (g : ℚ) (ιZ1 (a * a') / ιZ1 (b * b')) := by
      rw [Subring.coe_mul, hz, hw, ← map_mul, map_mul ιZ1, map_mul ιZ1, div_mul_div_comm]
    show redp g p ((z * w : Op g p) : QRat ℚ (g : ℚ)) = redp g p z * redp g p w
    rw [this, redp_eq _ hb'', hz, redp_eq _ hb, hw, redp_eq _ hb', map_mul, map_mul, map_mul, map_mul,
      div_mul_div_comm]
  map_zero' := by
    show redp g p ((0 : Op g p) : QRat ℚ (g : ℚ)) = 0
    rw [Subring.coe_zero, redp_zero]
  map_add' z w := by
    obtain ⟨a, b, hb, hz⟩ := z.2
    obtain ⟨a', b', hb', hw⟩ := w.2
    have hb'' : redZ p (b * b') ≠ 0 := by rw [map_mul]; exact mul_ne_zero hb hb'
    have : ((z + w : Op g p) : QRat ℚ (g : ℚ)) =
        QRat.ofRat (g : ℚ) (ιZ1 (a * b' + b * a') / ιZ1 (b * b')) := by
      rw [Subring.coe_add, hz, hw, ← map_add,
        div_add_div _ _ (ιZ1_ne_zero (ne_zero_of_redZ hb)) (ιZ1_ne_zero (ne_zero_of_redZ hb'))]
      simp only [map_add, map_mul]
    show redp g p ((z + w : Op g p) : QRat ℚ (g : ℚ)) = redp g p z + redp g p w
    rw [this, redp_eq _ hb'', hz, redp_eq _ hb, hw, redp_eq _ hb',
      div_add_div _ _ (ιQ_ne_zero hb) (ιQ_ne_zero hb')]
    simp only [map_add, map_mul]

variable {g p}

lemma ρp_apply (z : Op g p) : ρp g p z = redp g p z := rfl

/-- `p^m a / (p^n b)` with `n ≤ m` lies in `O_p`. -/
lemma pow_frac_mem_Op (a b : ℤ[X]) (hb : redZ p b ≠ 0) {m n : ℕ} (hnm : n ≤ m) :
    QRat.ofRat (g : ℚ) (ιZ1 (C (p : ℤ) ^ m * a) / ιZ1 (C (p : ℤ) ^ n * b)) ∈ Op g p := by
  have hp0 : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have ht : ιZ1 (C (p : ℤ) ^ n) ≠ 0 := ιZ1_ne_zero (pow_ne_zero _ (C_ne_zero.2 hp0))
  refine ⟨C (p : ℤ) ^ (m - n) * a, b, hb, ?_⟩
  congr 1
  rw [show C (p : ℤ) ^ m * a = C (p : ℤ) ^ n * (C (p : ℤ) ^ (m - n) * a) by
      rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hnm],
    map_mul ιZ1 (C (p : ℤ) ^ n), map_mul ιZ1 (C (p : ℤ) ^ n), mul_div_mul_left _ _ ht]

/-- The shift of a fraction. -/
lemma smul_one_frac (hg : (g : ℚ) ≠ 0) (a b : ℤ[X]) :
    (ofAdd (1 : ℕ) • QRat.ofRat (g : ℚ) (ιZ1 a / ιZ1 b) : QRat ℚ (g : ℚ)) =
      QRat.ofRat (g : ℚ) (ιZ1 (a.comp (C g * X)) / ιZ1 (b.comp (C g * X))) := by
  rw [QRat.smul_one_ofRat, map_div₀, qShift_ιZ1 hg, qShift_ιZ1 hg]

variable (g p)

/-- **The Gauss data at `p`**, for a prime `p ∤ g`. -/
noncomputable def Γp (hgp : (g : ZMod p) ≠ 0) :
    GaussData (QRat ℚ (g : ℚ)) (QRat (ZMod p) (g : ZMod p)) where
  O := Op g p
  val z := by
    obtain ⟨a, b, hb, hz⟩ := exists_fracZ ((QRat.ofRat (g : ℚ)).symm z)
    have hz' : z = QRat.ofRat (g : ℚ) (ιZ1 a / ιZ1 b) := by
      rw [← hz]; exact ((QRat.ofRat (g : ℚ)).apply_symm_apply z).symm
    by_cases ha : a = 0
    · left; rw [hz', ha, map_zero, zero_div, map_zero]; exact (Op g p).zero_mem
    obtain ⟨m, a', rfl, ha'⟩ := exists_pow_mul_p p ha
    obtain ⟨n, b', rfl, hb'⟩ := exists_pow_mul_p p hb
    rcases le_total n m with hnm | hmn
    · left; rw [hz']; exact pow_frac_mem_Op a' b' hb' hnm
    · right; rw [hz', ← map_inv₀, inv_div]; exact pow_frac_mem_Op b' a' ha' hmn
  ρ := ρp g p
  inv_mem z hz := by
    obtain ⟨a, b, hb, hz'⟩ := z.2
    rw [ρp_apply, hz', redp_eq _ hb] at hz
    have ha : redZ p a ≠ 0 := by
      intro h; apply hz; rw [h, map_zero, zero_div]
    rw [hz', ← map_inv₀, inv_div]
    exact frac_mem_Op b ha
  stable z hz := by
    obtain ⟨a, b, hb, rfl⟩ := hz
    rw [smul_one_frac (intCast_ne_zero_of_zmod hgp)]
    exact frac_mem_Op _ (redZ_shift_ne_zero hgp hb)
  equivariant z := by
    obtain ⟨a, b, hb, hz⟩ := z.2
    show redp g p (ofAdd (1 : ℕ) • (z : QRat ℚ (g : ℚ))) = ofAdd (1 : ℕ) • redp g p z
    rw [hz, smul_one_frac (intCast_ne_zero_of_zmod hgp), redp_eq _ (redZ_shift_ne_zero hgp hb),
      redp_eq _ hb, QRat.smul_def, map_div₀, ← QRat.smul_def, ← QRat.smul_def, smul_ιQ hgp, smul_ιQ hgp,
      pow_one, redZ_shift, redZ_shift]

lemma Γp_O (hgp : (g : ZMod p) ≠ 0) : (Γp g p hgp).O = Op g p := rfl

lemma Γp_red (hgp : (g : ZMod p) ≠ 0) (z : QRat ℚ (g : ℚ)) :
    (Γp g p hgp).red z = redp g p z := by
  by_cases h : z ∈ Op g p
  · exact (Γp g p hgp).red_of_mem h
  · classical
    rw [GaussData.red, dif_neg (show z ∉ (Γp g p hgp).O from h), redp_of_not_mem h]

end Val

/-! ## Integral coefficients and the Gauss lemma mod `p` -/

section Coeffs

variable (g : ℤ)

/-- An integral polynomial `a ∈ ℤ[x]` as a coefficient of `Dg g`. -/
noncomputable def ιZx (a : ℤ[X]) : QRat ℚ (g : ℚ) := QRat.ofRat (g : ℚ) (ιZ1 a)

variable {g} {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
lemma ιZx_eq (a : ℤ[X]) : ιZx g a = QRat.ofRat (g : ℚ) (ιZ1 a / ιZ1 1) := by
  rw [map_one, div_one]; rfl

lemma ιZx_mem (a : ℤ[X]) : ιZx g a ∈ Op g p := by
  rw [ιZx_eq]; exact frac_mem_Op _ (by simp)

lemma ιZx_ne_zero {a : ℤ[X]} (ha : a ≠ 0) : ιZx g a ≠ 0 :=
  (QRat.ofRat (g : ℚ)).map_ne_zero_iff.2 (ιZ1_ne_zero ha)

/-- `ιZx g a` reduces to `ā`. -/
theorem red_ιZx (hgp : (g : ZMod p) ≠ 0) (a : ℤ[X]) :
    (Γp g p hgp).red (ιZx g a) = ιQ (g : ZMod p) (redZ p a) := by
  rw [Γp_red, ιZx_eq, redp_eq _ (by simp), map_one, map_one, div_one]

/-- An operator of order `≤ n` whose coefficients `0, …, n` are integral polynomials is integral for `O_p`. -/
theorem integral_of_coeffs (hgp : (g : ZMod p) ≠ 0) {R : Dg (g : ℚ)} {n : ℕ} (rZ : ℕ → ℤ[X])
    (hRc : ∀ i ≤ n, R.coeff i = ιZx g (rZ i)) (hR : OrdLT R (n + 1)) : (Γp g p hgp).Integral R := fun i => by
  by_cases hi : i ≤ n
  · rw [hRc i hi]; exact ιZx_mem _
  · rw [hR i (by omega)]; exact (Op g p).zero_mem

/-- **The Gauss lemma mod `p`.**  Let `R ∈ Dg g` have exact order `n` and coefficients `ιZx g (rZ i)` (`i ≤ n`) with
`rZ i ∈ ℤ[x]` and `r̄_n ≠ 0` mod `p`, for a prime `p ∤ g`.  If `R = Q * A` over `ℚ(x)` with `A` of exact order `k`,
then the reduction `R̄` (coefficients `r̄ᵢ`, exact order `n`) is `Q̄ * Ā` over `𝔽_p(x)` with `Ā` of exact order
`k`. -/
theorem exists_rightFactor_modp (hgp : (g : ZMod p) ≠ 0) (R Q A : Dg (g : ℚ)) (n k : ℕ)
    (rZ : ℕ → ℤ[X]) (hRc : ∀ i ≤ n, R.coeff i = ιZx g (rZ i)) (hR : ExactOrd R n) (hlc : redZ p (rZ n) ≠ 0)
    (hA : ExactOrd A k) (hfac : R = Q * A) :
    ∃ Rb Qb Ab : QWeyl (ZMod p) (g : ZMod p), (∀ i ≤ n, Rb.coeff i = ιQ (g : ZMod p) (redZ p (rZ i))) ∧
      ExactOrd Rb n ∧ ExactOrd Ab k ∧ Rb = Qb * Ab := by
  set Γ := Γp g p hgp
  have hRO : Γ.Integral R := integral_of_coeffs hgp rZ hRc hR.1
  have hlcr : Γ.red (R.coeff n) ≠ 0 := by
    rw [hRc n le_rfl, red_ιZx hgp]; exact ιQ_ne_zero hlc
  obtain ⟨u, -, -, -, hmap, hord⟩ := Γ.gauss_rightFactor R Q A n k hRO hR hlcr hA hfac
  refine ⟨Γ.map R, _, _, fun i hi => ?_, ⟨GaussData.OrdLT.gaussMap Γ hR.1, ?_⟩, hord, hmap⟩
  · rw [GaussData.coeff_map, hRc i hi, red_ιZx hgp]
  · rw [GaussData.coeff_map]; exact hlcr

end Coeffs

end JonesRec.Ore
