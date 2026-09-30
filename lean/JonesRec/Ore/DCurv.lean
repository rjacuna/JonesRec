import JonesRec.Ore.Skew

/-!
# The d-curvature: a twist of finite order and the matrix of `E^d`

`F` is a field with a `Multiplicative ℕ`-action, `σ = ofAdd 1 • ·`, and `D = F[E; σ]`.  When `σ^d = id` (for the
d-curvature: `F = 𝔽_p(x)`, `σ(x) = ḡ x` and `ḡ^d = 1`), `E^d` is central, so it acts `F`-linearly on `D / D P`, and
a right factor of `P` of exact order `s` makes the characteristic polynomial of that action have a monic factor of
degree `s`.  In coordinates the action is the matrix `Φ_d = C σ(C) ⋯ σ^{d-1}(C)`, `C` the companion matrix of `P` in
the column convention (`C[j+1, j] = 1`, `C[k, n-1] = -p_k/p_n`); the other product order with the row companion is
not the matrix of `E^d` and is unsound as a test.

**Headlines** (namespace `JonesRec.Ore.DCurv`).
* `charpoly_dvd_of_surj`: an intertwining surjection `π : V → W` (`π ∘ T = T' ∘ π`) gives
  `charpoly T' ∣ charpoly T` (linear algebra, not in Mathlib).
* `monomial_central`: `E^d` is central when `σ^d = id`; `C_mul_monomial_central`: so is `c E^d` when `σ c = c`.
* `D / D P ≅ Fⁿ` for `P` of exact order `n`, through the remainder of right division: `rem` (unique:
  `rem_unique`), `coords`, `ofVec`.  A central `z` acts on it by `tmap`; the quotient map `proj` onto `D / D G`
  intertwines the actions when `P = Y * G` (`proj_tmap`), so `charpoly_dvd_of_rightFactor` and
  `exists_monic_factor`: a monic factor of degree `s = ord G` of `charpoly (tmap P z)`.
* `comp P n` (the column companion) and `dmat P n m = comp P n * σ(dmat P n (m - 1))`;
  `coords_X_mul_ofVec`: `E` acts by `v ↦ C σ(v)`; `coords_X_pow_mul_ofVec`, `tmap_monomial`: `E^d` acts by `Φ_d`.
* `exists_monic_factor_dmat`: **the d-curvature criterion**, a right factor of exact order `s` gives a monic factor
  of degree `s` of `charpoly Φ_d`.  `exists_monic_factor_smul_dmat`: the same for `c • Φ_d` with `σ c = c`, the form
  used with `c = Δ = ∏_{i<d} σⁱ(lc P)`, which makes the matrix polynomial (`JonesRec/Ore/DCurvGlue.lean`).
-/

namespace JonesRec.Ore.DCurv

open SkewPolynomial Multiplicative JonesRec.Ore

/-! ## The linear-algebra lemma -/

section LA

open Module

/-- If `π : V → W` is surjective and intertwines `T` and `T'`, then `charpoly T' ∣ charpoly T`. -/
theorem charpoly_dvd_of_surj {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (T : V →ₗ[K] V) (T' : W →ₗ[K] W) (π : V →ₗ[K] W) (hπ : Function.Surjective π)
    (hc : π ∘ₗ T = T' ∘ₗ π) : T'.charpoly ∣ T.charpoly := by
  classical
  set N := LinearMap.ker π
  obtain ⟨U, hU⟩ := Submodule.exists_isCompl N
  set e := Submodule.prodEquivOfIsCompl N U hU
  have hTN : ∀ n ∈ N, T n ∈ N := fun n hn => by
    rw [LinearMap.mem_ker] at hn ⊢
    have := LinearMap.congr_fun hc n
    simp only [LinearMap.coe_comp, Function.comp_apply] at this
    rw [this, hn, map_zero]
  set Tt : Module.End K (N × U) := e.symm.conj T
  have hTt : Tt.charpoly = T.charpoly := LinearEquiv.charpoly_conj e.symm T
  have hTt_apply : ∀ x, Tt x = e.symm (T (e x)) := fun x => by
    simp [Tt, LinearEquiv.conj_apply]
  set bN := Module.Free.chooseBasis K N
  set bU := Module.Free.chooseBasis K U
  set b := bN.prod bU
  set M := LinearMap.toMatrix b b Tt
  have h21 : M.toBlocks₂₁ = 0 := by
    ext i j
    simp only [M, Matrix.toBlocks₂₁, Matrix.of_apply, LinearMap.toMatrix_apply, Matrix.zero_apply]
    rw [Basis.prod_repr_inr, hTt_apply]
    have hb : b (Sum.inl j) = (bN j, 0) := by
      ext <;> simp [b, Basis.prod_apply]
    rw [hb]
    have he : e (bN j, 0) = (bN j : V) := by simp [e]
    rw [he, Submodule.prodEquivOfIsCompl_symm_apply_left N U hU ⟨T (bN j), hTN _ (bN j).2⟩]
    simp
  have hM : M = Matrix.fromBlocks M.toBlocks₁₁ M.toBlocks₁₂ 0 M.toBlocks₂₂ := by
    rw [← h21, Matrix.fromBlocks_toBlocks]
  set D : Module.End K U := (LinearMap.snd K N U) ∘ₗ Tt ∘ₗ (LinearMap.inr K N U)
  have hD : M.toBlocks₂₂ = LinearMap.toMatrix bU bU D := by
    ext i j
    have hb : b (Sum.inr j) = (0, bU j) := by
      ext <;> simp [b, Basis.prod_apply]
    simp only [M, D, Matrix.toBlocks₂₂, Matrix.of_apply, LinearMap.toMatrix_apply,
      LinearMap.coe_comp, Function.comp_apply, LinearMap.inr_apply, LinearMap.snd_apply, hb]
    rw [Basis.prod_repr_inr]
  set f : U →ₗ[K] W := π ∘ₗ U.subtype
  have hf_inj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro u hu
    rw [LinearMap.mem_ker] at hu
    have hN : (u : V) ∈ N := hu
    have := hU.1.le_bot ⟨hN, u.2⟩
    ext; simpa using this
  have hf_surj : Function.Surjective f := by
    intro w
    obtain ⟨v, rfl⟩ := hπ w
    refine ⟨(e.symm v).2, ?_⟩
    have hv : v = ((e.symm v).1 : V) + ((e.symm v).2 : V) := by
      conv_lhs => rw [← e.apply_symm_apply v]
      simp [e]
    simp only [f, LinearMap.coe_comp, Submodule.coe_subtype, Function.comp_apply]
    conv_rhs => rw [hv, map_add]
    have : π ((e.symm v).1 : V) = 0 := (e.symm v).1.2
    rw [this, zero_add]
  set fe := LinearEquiv.ofBijective f ⟨hf_inj, hf_surj⟩
  have hDT : fe.conj D = T' := by
    apply LinearMap.ext; intro w
    obtain ⟨u, rfl⟩ := fe.surjective w
    rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
    show π ((D u : U) : V) = T' (π u)
    have hsplit : ((e.symm (T u)).1 : V) + ((e.symm (T u)).2 : V) = T u := by
      conv_rhs => rw [← e.apply_symm_apply (T u)]
      simp [e]
    have hDu : (D u : V) = ((e.symm (T u)).2 : V) := by
      simp only [D, LinearMap.coe_comp, Function.comp_apply, LinearMap.inr_apply, LinearMap.snd_apply,
        hTt_apply]
      congr 3
      simp [e]
    rw [hDu]
    have h1 : π ((e.symm (T u)).1 : V) = 0 := (e.symm (T u)).1.2
    have h2 := LinearMap.congr_fun hc (u : V)
    simp only [LinearMap.coe_comp, Function.comp_apply] at h2
    calc π ((e.symm (T u)).2 : V) = π ((e.symm (T u)).1 : V) + π ((e.symm (T u)).2 : V) := by
          rw [h1, zero_add]
      _ = π (T u) := by rw [← map_add, hsplit]
      _ = T' (π u) := h2
  have hDc : D.charpoly = T'.charpoly := by rw [← hDT, LinearEquiv.charpoly_conj]
  have hcp : M.charpoly = M.toBlocks₁₁.charpoly * M.toBlocks₂₂.charpoly := by
    conv_lhs => rw [hM]
    exact Matrix.charpoly_fromBlocks_zero₂₁ _ _ _
  refine ⟨M.toBlocks₁₁.charpoly, ?_⟩
  rw [← hTt, ← LinearMap.charpoly_toMatrix Tt b, show LinearMap.toMatrix b b Tt = M from rfl, hcp,
    hD, LinearMap.charpoly_toMatrix, hDc, mul_comm]

end LA

/-! ## `E^d` is central -/

section Central

variable {R : Type*} [Semiring R] [MulSemiringAction (Multiplicative ℕ) R]

/-- **`E^d` is central** when `σ^d = id`. -/
theorem monomial_central (d : ℕ) (hd : ∀ a : R, (ofAdd d • a : R) = a) (A : SkewPolynomial R) :
    monomial d 1 * A = A * monomial d 1 := by
  induction A using SkewPolynomial.induction with
  | h0 => simp
  | ha n r q _ _ ih =>
    rw [mul_add, add_mul, ih, monomial_mul_monomial, monomial_mul_monomial, φ_iterate_apply, φ_iterate_apply,
      hd, smul_one, one_mul, mul_one, add_comm d n]

/-- `c E^d` is central when `σ^d = id` and `σ c = c`. -/
theorem C_mul_monomial_central {R : Type*} [CommSemiring R] [MulSemiringAction (Multiplicative ℕ) R]
    (d : ℕ) (hd : ∀ a : R, (ofAdd d • a : R) = a) (c : R)
    (hc : (ofAdd 1 • c : R) = c) (A : SkewPolynomial R) :
    (C c * monomial d 1) * A = A * (C c * monomial d 1) := by
  have hcn : ∀ n : ℕ, (ofAdd n • c : R) = c := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show (ofAdd (n + 1) : Multiplicative ℕ) = ofAdd 1 * ofAdd n by rw [← ofAdd_add, add_comm],
        mul_smul, ih, hc]
  have hC : ∀ B : SkewPolynomial R, C c * B = B * C c := fun B => by
    induction B using SkewPolynomial.induction with
    | h0 => simp
    | ha n r q _ _ ih =>
      rw [mul_add, add_mul, ih, C_mul_monomial, monomial_mul_C, φ_iterate_apply, hcn, mul_comm]
  rw [mul_assoc, monomial_central d hd, ← mul_assoc, hC, mul_assoc]

end Central

/-! ## `D / D P` in coordinates -/

section Rem

variable {F : Type*} [Field F] [MulSemiringAction (Multiplicative ℕ) F]

omit [MulSemiringAction (Multiplicative ℕ) F] in
lemma coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → SkewPolynomial F) (i : ℕ) :
    (∑ j ∈ s, f j).coeff i = ∑ j ∈ s, (f j).coeff i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, SkewPolynomial.coeff_add, ih]

lemma coeff_C_mul' (c : F) (A : SkewPolynomial F) (j : ℕ) : (C c * A).coeff j = c * A.coeff j := by
  rw [← monomial_zero_left, coeff_monomial_mul, if_pos (Nat.zero_le j), Nat.sub_zero]
  simp

lemma OrdLT.C_mul {A : SkewPolynomial F} {m : ℕ} (h : OrdLT A m) (c : F) : OrdLT (C c * A) m :=
  fun i hi => by rw [coeff_C_mul', h i hi, mul_zero]

open Classical in
/-- The remainder of right division by `P`, when `P` has exact order `n` (and `0` otherwise). -/
noncomputable def rem (P : SkewPolynomial F) (n : ℕ) (A : SkewPolynomial F) : SkewPolynomial F :=
  if h : ExactOrd P n then (exists_rightDiv P n h A).choose_spec.choose else 0

variable {P : SkewPolynomial F} {n : ℕ}

lemma rem_spec (hP : ExactOrd P n) (A : SkewPolynomial F) :
    A = (exists_rightDiv P n hP A).choose * P + rem P n A ∧ OrdLT (rem P n A) n := by
  classical
  rw [rem, dif_pos hP]
  exact (exists_rightDiv P n hP A).choose_spec.choose_spec

/-- **Uniqueness of the remainder.** -/
lemma rem_unique (hP : ExactOrd P n) {A Q R : SkewPolynomial F} (h : A = Q * P + R) (hR : OrdLT R n) :
    rem P n A = R := by
  obtain ⟨h1, h2⟩ := rem_spec hP A
  set Q' := (exists_rightDiv P n hP A).choose
  have hd : (Q - Q') * P = rem P n A - R := by
    rw [sub_mul, sub_eq_sub_iff_add_eq_add, ← h, add_comm, ← h1]
  by_cases hQ : Q - Q' = 0
  · rw [hQ, zero_mul] at hd
    exact (sub_eq_zero.1 hd.symm)
  · obtain ⟨t, ht⟩ := exists_exactOrd hQ
    have := (ht.mul hP).lt_of_ordLT (hd ▸ h2.sub hR)
    omega

lemma rem_of_ordLT (hP : ExactOrd P n) {A : SkewPolynomial F} (hA : OrdLT A n) : rem P n A = A :=
  rem_unique hP (by rw [zero_mul, zero_add]) hA

lemma rem_spec' (hP : ExactOrd P n) (A : SkewPolynomial F) :
    ∃ Q, A = Q * P + rem P n A ∧ OrdLT (rem P n A) n := ⟨_, rem_spec hP A⟩

lemma rem_add (hP : ExactOrd P n) (A B : SkewPolynomial F) : rem P n (A + B) = rem P n A + rem P n B := by
  obtain ⟨QA, hA, hA'⟩ := rem_spec' hP A
  obtain ⟨QB, hB, hB'⟩ := rem_spec' hP B
  refine rem_unique hP (Q := QA + QB) ?_ (hA'.add hB')
  conv_lhs => rw [hA, hB]
  rw [add_mul]; abel

lemma rem_C_mul (hP : ExactOrd P n) (c : F) (A : SkewPolynomial F) : rem P n (C c * A) = C c * rem P n A := by
  obtain ⟨QA, hA, hA'⟩ := rem_spec' hP A
  refine rem_unique hP (Q := C c * QA) ?_ (OrdLT.C_mul hA' c)
  conv_lhs => rw [hA]
  rw [mul_add, mul_assoc]

/-- `rem (B * A) = rem (B * rem A)`. -/
lemma rem_mul_rem (hP : ExactOrd P n) (B A : SkewPolynomial F) : rem P n (B * rem P n A) = rem P n (B * A) := by
  obtain ⟨QA, hA, -⟩ := rem_spec' hP A
  obtain ⟨QB, hB, hB'⟩ := rem_spec' hP (B * rem P n A)
  symm
  refine rem_unique hP (Q := B * QA + QB) ?_ hB'
  conv_lhs => rw [hA]
  rw [mul_add, add_mul, add_assoc, ← hB, mul_assoc]

/-- A right factor: `rem G (rem P A) = rem G A` when `P = Y * G`. -/
lemma rem_rem_of_factor {G Y : SkewPolynomial F} {s : ℕ} (hP : ExactOrd P n) (hG : ExactOrd G s)
    (hfac : P = Y * G) (A : SkewPolynomial F) : rem G s (rem P n A) = rem G s A := by
  obtain ⟨QA, hA, -⟩ := rem_spec' hP A
  obtain ⟨QB, hB, hB'⟩ := rem_spec' hG (rem P n A)
  symm
  refine rem_unique hG (Q := QA * Y + QB) ?_ hB'
  conv_lhs => rw [hA]
  rw [add_mul, add_assoc, ← hB, hfac, mul_assoc]

/-- The element `∑ vⱼ Eʲ` with coordinates `v`. -/
noncomputable def ofVec {m : ℕ} (v : Fin m → F) : SkewPolynomial F := ∑ j : Fin m, monomial (j : ℕ) (v j)

omit [MulSemiringAction (Multiplicative ℕ) F] in
lemma coeff_ofVec {m : ℕ} (v : Fin m → F) (i : ℕ) :
    (ofVec v).coeff i = if h : i < m then v ⟨i, h⟩ else 0 := by
  classical
  rw [ofVec, coeff_finset_sum]
  simp only [coeff_monomial]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨i, h⟩]
    · simp
    · intro j _ hj
      rw [if_neg]; intro h'; exact hj (Fin.ext h')
    · simp
  · refine Finset.sum_eq_zero fun j _ => ?_
    rw [if_neg]; intro h'; exact h (h' ▸ j.2)

omit [MulSemiringAction (Multiplicative ℕ) F] in
lemma ordLT_ofVec {m : ℕ} (v : Fin m → F) : OrdLT (ofVec v) m := fun i hi => by
  rw [coeff_ofVec, dif_neg (by omega)]

omit [MulSemiringAction (Multiplicative ℕ) F] in
lemma ofVec_add {m : ℕ} (v w : Fin m → F) : ofVec (v + w) = ofVec v + ofVec w :=
  SkewPolynomial.ext fun i => by
    rw [SkewPolynomial.coeff_add, coeff_ofVec, coeff_ofVec, coeff_ofVec]
    split_ifs <;> simp

lemma ofVec_smul {m : ℕ} (c : F) (v : Fin m → F) : ofVec (c • v) = C c * ofVec v :=
  SkewPolynomial.ext fun i => by
    rw [coeff_C_mul', coeff_ofVec, coeff_ofVec]
    split_ifs <;> simp

/-- The coordinates of the remainder. -/
noncomputable def coords (P : SkewPolynomial F) (n : ℕ) (A : SkewPolynomial F) : Fin n → F :=
  fun j => (rem P n A).coeff j

lemma ofVec_coords (hP : ExactOrd P n) (A : SkewPolynomial F) : ofVec (coords P n A) = rem P n A :=
  SkewPolynomial.ext fun i => by
    rw [coeff_ofVec]
    split_ifs with h
    · rfl
    · exact ((rem_spec hP A).2 i (by omega)).symm

lemma coords_ofVec (hP : ExactOrd P n) (v : Fin n → F) : coords P n (ofVec v) = v := funext fun j => by
  simp only [coords, rem_of_ordLT hP (ordLT_ofVec v), coeff_ofVec, dif_pos j.2]

lemma coords_add (hP : ExactOrd P n) (A B : SkewPolynomial F) :
    coords P n (A + B) = coords P n A + coords P n B := funext fun j => by
  simp only [coords, rem_add hP, SkewPolynomial.coeff_add, Pi.add_apply]

lemma coords_C_mul (hP : ExactOrd P n) (c : F) (A : SkewPolynomial F) :
    coords P n (C c * A) = c • coords P n A := funext fun j => by
  simp only [coords, rem_C_mul hP, coeff_C_mul', Pi.smul_apply, smul_eq_mul]

/-- **A central element acts `F`-linearly on `D / D P ≅ Fⁿ`.** -/
noncomputable def tmap (hP : ExactOrd P n) (z : SkewPolynomial F) (hz : ∀ A, z * A = A * z) :
    (Fin n → F) →ₗ[F] (Fin n → F) where
  toFun v := coords P n (z * ofVec v)
  map_add' v w := by rw [ofVec_add, mul_add, coords_add hP]
  map_smul' c v := by
    rw [ofVec_smul, ← mul_assoc, hz (C c), mul_assoc, coords_C_mul hP]; rfl

lemma tmap_apply (hP : ExactOrd P n) (z : SkewPolynomial F) (hz : ∀ A, z * A = A * z) (v : Fin n → F) :
    tmap hP z hz v = coords P n (z * ofVec v) := rfl

/-- The quotient map `D / D P → D / D G`, in coordinates. -/
noncomputable def proj {G : SkewPolynomial F} {s : ℕ} (hG : ExactOrd G s) (n : ℕ) :
    (Fin n → F) →ₗ[F] (Fin s → F) where
  toFun v := coords G s (ofVec v)
  map_add' v w := by rw [ofVec_add, coords_add hG]
  map_smul' c v := by rw [ofVec_smul, coords_C_mul hG]; rfl

/-- The quotient map intertwines the actions of a central element. -/
theorem proj_tmap {G Y : SkewPolynomial F} {s : ℕ} (hP : ExactOrd P n) (hG : ExactOrd G s)
    (hfac : P = Y * G) (z : SkewPolynomial F) (hz : ∀ A, z * A = A * z) :
    proj hG n ∘ₗ tmap hP z hz = tmap hG z hz ∘ₗ proj hG n := by
  apply LinearMap.ext; intro v
  show coords G s (ofVec (coords P n (z * ofVec v))) = coords G s (z * ofVec (coords G s (ofVec v)))
  rw [ofVec_coords hP, ofVec_coords hG]
  unfold coords
  rw [rem_rem_of_factor hP hG hfac, rem_mul_rem hG]

theorem proj_surjective {G : SkewPolynomial F} {s : ℕ} (hG : ExactOrd G s) {n : ℕ} (hsn : s ≤ n) :
    Function.Surjective (proj hG n) := by
  intro w
  refine ⟨fun j => if h : (j : ℕ) < s then w ⟨j, h⟩ else 0, ?_⟩
  have : ofVec (fun j : Fin n => if h : (j : ℕ) < s then w ⟨j, h⟩ else 0) = ofVec w :=
    SkewPolynomial.ext fun i => by
      rw [coeff_ofVec, coeff_ofVec]
      by_cases h1 : i < s
      · have h2 : i < n := by omega
        simp [h1, h2]
      · simp only [dif_neg h1]
        split_ifs with h2
        · simp
        · rfl
  show coords G s (ofVec _) = w
  rw [this, coords_ofVec hG]

/-- **A right factor of order `s` divides the characteristic polynomial.**  If `P = Y * G` with `G` of exact order
`s`, the characteristic polynomial of a central `z` on `D / D G` divides the one on `D / D P`. -/
theorem charpoly_dvd_of_rightFactor {G Y : SkewPolynomial F} {s : ℕ} (hP : ExactOrd P n) (hG : ExactOrd G s)
    (hfac : P = Y * G) (z : SkewPolynomial F) (hz : ∀ A, z * A = A * z) :
    (tmap hG z hz).charpoly ∣ (tmap hP z hz).charpoly :=
  charpoly_dvd_of_surj _ _ (proj hG n) (proj_surjective hG (ExactOrd.of_mul (hfac ▸ hP) hG).1)
    (proj_tmap hP hG hfac z hz)

/-- **The d-curvature criterion, abstract form.**  A right factor of exact order `s` gives a monic factor of degree
`s` of the characteristic polynomial of any central element acting on `D / D P`. -/
theorem exists_monic_factor {G Y : SkewPolynomial F} {s : ℕ} (hP : ExactOrd P n) (hG : ExactOrd G s)
    (hfac : P = Y * G) (z : SkewPolynomial F) (hz : ∀ A, z * A = A * z) :
    ∃ h : Polynomial F, h.Monic ∧ h.natDegree = s ∧ h ∣ (tmap hP z hz).charpoly :=
  ⟨_, LinearMap.charpoly_monic _, by rw [LinearMap.charpoly_natDegree, Module.finrank_fin_fun],
    charpoly_dvd_of_rightFactor hP hG hfac z hz⟩

end Rem

/-! ## The matrix of `E^d`: the d-curvature -/

section Matrix

variable {F : Type*} [Field F] [MulSemiringAction (Multiplicative ℕ) F]

/-- The twist `σ = ofAdd 1 • ·` as a ring hom. -/
noncomputable abbrev σF : F →+* F := MulSemiringAction.toRingHom (Multiplicative ℕ) F (ofAdd 1)

/-- The companion matrix of `P` at order `n`, column convention: `E · Eʲ = Eʲ⁺¹` for `j + 1 < n` and
`E · Eⁿ⁻¹ ≡ -∑ₖ (pₖ / pₙ) Eᵏ` modulo `D P`. -/
noncomputable def comp (P : SkewPolynomial F) (n : ℕ) : Matrix (Fin n) (Fin n) F :=
  Matrix.of fun i j => if (j : ℕ) + 1 < n then (if (i : ℕ) = j + 1 then 1 else 0) else -(P.coeff i / P.coeff n)

/-- `Φ_m = C σ(C) ⋯ σ^{m-1}(C)`: `Φ_0 = 1`, `Φ_{m+1} = C · σ(Φ_m)`. -/
noncomputable def dmat (P : SkewPolynomial F) (n : ℕ) : ℕ → Matrix (Fin n) (Fin n) F
  | 0 => 1
  | m + 1 => comp P n * (dmat P n m).map σF

variable {P : SkewPolynomial F} {n : ℕ}

lemma coeff_X_mul (A : SkewPolynomial F) (i : ℕ) :
    (SkewPolynomial.X * A).coeff i = if 1 ≤ i then σF (A.coeff (i - 1)) else 0 := by
  rw [← monomial_one_one_eq_X, coeff_monomial_mul]
  split_ifs <;> simp

/-- **One step: `E` acts on `D / D P ≅ Fⁿ` by `v ↦ C σ(v)`.** -/
theorem coords_X_mul_ofVec (hP : ExactOrd P n) (v : Fin n → F) :
    coords P n (SkewPolynomial.X * ofVec v) = (comp P n).mulVec (σF ∘ v) := by
  rcases n with _ | m
  · funext i; exact i.elim0
  set last : Fin (m + 1) := Fin.last m
  set c : F := σF (v last) / P.coeff (m + 1)
  set R : SkewPolynomial F := SkewPolynomial.X * ofVec v - C c * P
  have hcoeffX : ∀ i, (SkewPolynomial.X * ofVec v).coeff i =
      if h : 1 ≤ i ∧ i - 1 < m + 1 then σF (v ⟨i - 1, h.2⟩) else 0 := fun i => by
    rw [coeff_X_mul, coeff_ofVec]
    by_cases h1 : 1 ≤ i
    · by_cases h2 : i - 1 < m + 1
      · rw [if_pos h1, dif_pos h2, dif_pos ⟨h1, h2⟩]
      · rw [if_pos h1, dif_neg h2, dif_neg (fun h => h2 h.2), map_zero]
    · rw [if_neg h1, dif_neg (fun h => h1 h.1)]
  have hR : OrdLT R (m + 1) := by
    intro i hi
    simp only [R, SkewPolynomial.coeff_sub, coeff_C_mul', hcoeffX]
    rcases Nat.eq_or_lt_of_le hi with rfl | hlt
    · rw [dif_pos ⟨by omega, by omega⟩]
      have hl : (⟨m + 1 - 1, by omega⟩ : Fin (m + 1)) = last := Fin.ext (by simp [last])
      rw [hl, div_mul_cancel₀ _ hP.2, sub_self]
    · rw [dif_neg (by omega), hP.1 i (by omega), mul_zero, sub_zero]
  have hrem : rem P (m + 1) (SkewPolynomial.X * ofVec v) = R :=
    rem_unique hP (Q := C c) (by simp only [R]; abel) hR
  funext i
  simp only [coords, hrem, R, SkewPolynomial.coeff_sub, coeff_C_mul', hcoeffX]
  simp only [Matrix.mulVec, dotProduct, comp, Matrix.of_apply, Function.comp_apply]
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last, lt_irrefl, if_false,
    show ∀ j : Fin m, (j : ℕ) + 1 < m + 1 from fun j => by omega, if_true, ite_mul, one_mul, zero_mul]
  have hlast : Fin.last m = last := rfl
  rw [hlast]
  by_cases hi : 1 ≤ (i : ℕ)
  · rw [dif_pos ⟨hi, by omega⟩, Finset.sum_eq_single ⟨(i : ℕ) - 1, by omega⟩]
    · rw [if_pos (by simp; omega)]
      have : (Fin.castSucc (⟨(i : ℕ) - 1, by omega⟩ : Fin m)) = ⟨(i : ℕ) - 1, by omega⟩ := rfl
      rw [this]; simp only [c]; ring
    · intro j _ hj
      rw [if_neg]; intro h; exact hj (Fin.ext (by simp; omega))
    · simp
  · rw [dif_neg (fun h => hi h.1), Finset.sum_eq_zero fun j _ => by rw [if_neg (by omega)]]
    simp only [c]; ring

/-- `σ` commutes with `ofAdd m • ·` shifts. -/
lemma σF_smul (m : ℕ) (a : F) : σF (ofAdd m • a) = ofAdd (m + 1) • a := by
  rw [MulSemiringAction.toRingHom_apply, ← mul_smul, ← ofAdd_add, add_comm]

/-- **`Eᵐ` acts on `D / D P ≅ Fⁿ` by `v ↦ Φ_m σᵐ(v)`.** -/
theorem coords_X_pow_mul_ofVec (hP : ExactOrd P n) (m : ℕ) (v : Fin n → F) :
    coords P n (SkewPolynomial.X ^ m * ofVec v) = (dmat P n m).mulVec (fun j => ofAdd m • v j) := by
  induction m with
  | zero => simp [dmat, coords_ofVec hP]
  | succ m ih =>
    have h1 : coords P n (SkewPolynomial.X ^ (m + 1) * ofVec v) =
        coords P n (SkewPolynomial.X * ofVec (coords P n (SkewPolynomial.X ^ m * ofVec v))) := by
      rw [ofVec_coords hP]
      unfold coords
      rw [rem_mul_rem hP, pow_succ', mul_assoc]
    rw [h1, coords_X_mul_ofVec hP, ih, dmat, ← Matrix.mulVec_mulVec]
    congr 1
    funext i
    rw [Function.comp_apply, RingHom.map_mulVec]
    congr 1
    funext j
    simp only [Function.comp_apply]
    exact σF_smul m (v j)

/-- **The matrix of `E^d` is `Φ_d`** when `σ^d = id`. -/
theorem tmap_monomial (hP : ExactOrd P n) (d : ℕ) (hd : ∀ a : F, (ofAdd d • a : F) = a)
    (hz : ∀ A, monomial d (1 : F) * A = A * monomial d 1) :
    tmap hP (monomial d 1) hz = Matrix.toLin' (dmat P n d) := by
  apply LinearMap.ext; intro v
  rw [tmap_apply, Matrix.toLin'_apply, monomial_one_right_eq_X_pow, coords_X_pow_mul_ofVec hP]
  simp [hd]

/-- **The d-curvature criterion, matrix form.**  If `σ^d = id` and `P` (exact order `n`) has a right factor of
exact order `s`, then the characteristic polynomial of `Φ_d = C σ(C) ⋯ σ^{d-1}(C)` has a monic factor of degree
`s`. -/
theorem exists_monic_factor_dmat {G Y : SkewPolynomial F} {s : ℕ} (d : ℕ) (hd : ∀ a : F, (ofAdd d • a : F) = a)
    (hP : ExactOrd P n) (hG : ExactOrd G s) (hfac : P = Y * G) :
    ∃ h : Polynomial F, h.Monic ∧ h.natDegree = s ∧ h ∣ (dmat P n d).charpoly := by
  obtain ⟨h, hm, hdeg, hdvd⟩ := exists_monic_factor hP hG hfac (monomial d 1) (monomial_central d hd)
  rw [tmap_monomial hP d hd, Matrix.charpoly_toLin'] at hdvd
  exact ⟨h, hm, hdeg, hdvd⟩

/-- The scaled form, for the specialisation: with `c` fixed by `σ`, the matrix of `c E^d` is `c Φ_d`. -/
theorem exists_monic_factor_smul_dmat {G Y : SkewPolynomial F} {s : ℕ} (d : ℕ)
    (hd : ∀ a : F, (ofAdd d • a : F) = a) (c : F) (hc : (ofAdd 1 • c : F) = c)
    (hP : ExactOrd P n) (hG : ExactOrd G s) (hfac : P = Y * G) :
    ∃ h : Polynomial F, h.Monic ∧ h.natDegree = s ∧ h ∣ (c • dmat P n d).charpoly := by
  obtain ⟨h, hm, hdeg, hdvd⟩ :=
    exists_monic_factor hP hG hfac (C c * monomial d 1) (C_mul_monomial_central d hd c hc)
  have : tmap hP (C c * monomial d 1) (C_mul_monomial_central d hd c hc) = Matrix.toLin' (c • dmat P n d) := by
    apply LinearMap.ext; intro v
    rw [tmap_apply, mul_assoc, coords_C_mul hP, ← tmap_apply hP _ (monomial_central d hd),
      tmap_monomial hP d hd, Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.smul_mulVec]
  rw [this, Matrix.charpoly_toLin'] at hdvd
  exact ⟨h, hm, hdeg, hdvd⟩

end Matrix

end JonesRec.Ore.DCurv
