import JonesRec.Ore.GaussQ
import JonesRec.Ore.Seq

/-!
# Reductions of right factors: `q ↦ g` (M4) and `q ↦ 1` (M5)

`A ∈ Dq = ℚ(q)(x)[E; x ↦ q x]` has integral coefficients (`IntCoeffs`) and exact order `r`, and `f : ℕ → ℤ[q^±]`.
The Gauss lemma (`GaussData.gauss_rightFactor`, instantiated at `q = g` by `Γg`, `JonesRec/Ore/GaussQ.lean`) turns a
right factor `G` of `A` over `ℚ(q)(x)` into a right factor `Ḡ` of `specAt g A` over `ℚ(x)` of the same order,
provided the leading coefficient of `A` does not vanish at `q = g`.

**Headlines** (namespace `JonesRec.Ore`).
* Germ compatibility, `(G • f)_g = Ḡ • f_g`: for `G` with coefficients in `O_g`, the value at `N` of `G • f`
  (an element of `ℚ(q)`) specialises at `q ↦ g` to the value at `N` of `redMap g G • f_g`, for all large `N`
  (`sp_smul_germQ`).  Hence `G • germQ f = 0` implies `redMap g G • f_g = 0` (`redMap_smul_eq_zero`).  Each
  coefficient `a / b` with `b(g, x) ≠ 0` has a value `a(q, qᴺ) / b(q, qᴺ)` that specialises to `a(g, gᴺ) / b(g, gᴺ)`
  once `b(g, gᴺ) ≠ 0`, which holds for all large `N` (`sp_evq_of_mem`); the values `f N (q)` specialise to `f N (g)`
  for every `N` because `f N` is an integral Laurent polynomial (`sp_fAt`).
* (M4) `no_rightFactor_of_spec`: if `(specAt g A).coeff r ≠ 0` and no right factor of `specAt g A` of exact order
  `s` kills `f_g`, then no right factor of `A` of exact order `s` kills `germQ f`.
* (M5) `rightFactor_order_dvd_eps`: if `ε(A)` has degree `r` in `L`, the order `s` of every right factor of `A` is
  the degree of a divisor of `ε(A)` in `ℚ(x)[L]`.

`g` enters through `[QGeneric g]`, which `QGeneric.of_rat` supplies for `g ∉ {0, 1, -1}`.  M5 uses only the Gauss
lemma at `g = 1`, where the twist is trivial, and no germs.
-/

namespace JonesRec.Ore

open Filter Polynomial Multiplicative

/-! ## Values at `x = qᴺ` -/

/-- `a(g, gᴺ)` computed either way. -/
lemma eval_eval_pow (g : ℚ) (a : ℚ[X][X]) (N : ℕ) : (a.eval (X ^ N)).eval g = (evg g a).eval (g ^ N) := by
  rw [evg_apply, eval_map, show g ^ N = evalRingHom g (X ^ N) by simp, eval₂_at_apply, coe_evalRingHom]

/-- `a(q, qᴺ)` computed in `ℚ(q)`. -/
lemma eval_map_pow (a : ℚ[X][X]) (N : ℕ) :
    (a.map (algebraMap ℚ[X] (RatFunc ℚ))).eval (RatFunc.X ^ N) = algebraMap ℚ[X] (RatFunc ℚ) (a.eval (X ^ N)) := by
  rw [eval_map, show (RatFunc.X : RatFunc ℚ) ^ N = algebraMap ℚ[X] (RatFunc ℚ) (X ^ N) by
    rw [map_pow, RatFunc.algebraMap_X], eval₂_at_apply]

/-- **A coefficient in `O_g` specialises pointwise**: for all large `N`, its value at `x = qᴺ` (in `ℚ(q)`)
specialises at `q ↦ g` to the value of its reduction at `x = gᴺ`. -/
theorem sp_evq_of_mem (g : ℚ) [QGeneric g] {z : Fq} (hz : z ∈ Og g) :
    ∀ᶠ N in atTop, Recon.Specialise.Sp g (evq RatFunc.X N ((QRat.ofRat _).symm z)) (evq g N (redq g z)) := by
  obtain ⟨a, b, hb, rfl⟩ := hz
  filter_upwards [eventually_eval_ne_zero g hb] with N hN
  have hr : (b.eval (X ^ N)).eval g ≠ 0 := by rwa [eval_eval_pow]
  have hr' : (b.map (algebraMap ℚ[X] (RatFunc ℚ))).eval (RatFunc.X ^ N) ≠ 0 := by
    rw [eval_map_pow]
    exact RatFunc.algebraMap_ne_zero fun h => hr (by rw [h, eval_zero])
  rw [redq_eq a hb, RingEquiv.symm_apply_apply]
  simp only [evq]
  rw [ιq_apply, ιq_apply, eval_div_of_ne hr', eval_map_pow, eval_map_pow, eval_div_of_ne hN,
    ← eval_eval_pow, ← eval_eval_pow]
  exact ⟨_, _, hr, rfl, rfl⟩

/-! ## Germ compatibility -/

/-- **`(G • f)_g = Ḡ • f_g`, pointwise.**  For `G` with coefficients in `O_g`, the value at `N` of `G • f` (a sum
in `ℚ(q)`) specialises at `q ↦ g` to the value at `N` of `redMap g G • f_g`, for all large `N`. -/
theorem sp_smul_germQ (g : ℚ) [QGeneric g] (f : ℕ → LaurentPolynomial ℤ) (G : Dq)
    (hG : ∀ j, G.coeff j ∈ Og g) (m : ℕ) :
    ∀ᶠ N in atTop, Recon.Specialise.Sp g
      (∑ i ∈ Finset.range m, coeffAt RatFunc.X G i N * ofLaurent (f (N + i)))
      (∑ i ∈ Finset.range m, coeffAt g (redMap g G) i N * fAt g f (N + i)) := by
  filter_upwards [(eventually_all_finset (Finset.range m)).2 fun i _ => sp_evq_of_mem g (hG i)] with N hN
  refine Recon.Specialise.sp_finset_sum _ fun i hi => Recon.Specialise.sp_mul ?_ (sp_fAt QGeneric.ne_zero f _)
  have h := hN i hi
  rwa [coeffAt, coeffAt, coeff_redMap, RingEquiv.symm_apply_apply]

/-- **A right factor that kills `f` reduces to one that kills `f_g`.** -/
theorem redMap_smul_eq_zero (g : ℚ) [QGeneric g] (f : ℕ → LaurentPolynomial ℤ) (G : Dq)
    (hG : ∀ j, G.coeff j ∈ Og g) (hGf : G • germQ f = 0) : redMap g G • (fAt g f : Gm ℚ) = 0 := by
  obtain ⟨m, hm⟩ := exists_ordLT G
  have hm' : OrdLT (redMap g G) m := fun i hi => by rw [coeff_redMap, hm i hi, redq_zero, map_zero]
  rw [germQ, smul_germ_apply _ G m hm, germ_eq_zero_iff] at hGf
  rw [smul_germ_apply g _ m hm', germ_eq_zero_iff]
  filter_upwards [hGf, sp_smul_germQ g f G hG m] with N h1 h2
  rw [h1] at h2
  exact (Recon.Specialise.sp_unique Recon.Specialise.sp_zero h2).symm

/-! ## (M4) and (M5) -/

/-- **(M4) Reduction at `q = g`.**  Let `A` have integral coefficients and exact order `r`, with leading
coefficient nonzero at `q = g`.  If no right factor of `specAt g A` of exact order `s` kills `f_g`, then no right
factor of `A` of exact order `s` kills `f`. -/
theorem no_rightFactor_of_spec (g : ℚ) [QGeneric g] (f : ℕ → LaurentPolynomial ℤ)
    (A : {A : Dq // IntCoeffs A}) (r s : ℕ) (hr : ExactOrd A.1 r) (hlc : (specAt g A).coeff r ≠ 0)
    (Hs : ∀ Yb Gb : Dg g, ExactOrd Gb s → specAt g A = Yb * Gb → Gb • (fAt g f : Gm ℚ) ≠ 0) :
    ∀ Y G : Dq, ExactOrd G s → A.1 = Y * G → G • germQ f ≠ 0 := by
  intro Y G hG hfac hGf
  have hg : g ≠ 0 := QGeneric.ne_zero
  have hlc' : (Γg g hg).red (A.1.coeff r) ≠ 0 := by rw [Γg_red]; exact hlc
  obtain ⟨u, _, hGO, _, hmap, hord⟩ :=
    (Γg g hg).gauss_rightFactor A.1 Y G r s (A.2.integral g hg) hr hlc' hG hfac
  refine Hs _ _ hord (by rw [specAt, ← Γg_map g hg, hmap]) ?_
  rw [Γg_map]
  exact redMap_smul_eq_zero g f _ hGO (by rw [mul_smul, hGf, smul_zero])

/-- **(M5) Reduction at `q = 1`.**  If `ε(A)` has degree `r = ord A` in `L`, then every right factor of `A` of
exact order `s` gives a divisor of `ε(A)` in `ℚ(x)[L]` of degree `s`. -/
theorem rightFactor_order_dvd_eps (A : {A : Dq // IntCoeffs A}) (r s : ℕ) (hr : ExactOrd A.1 r)
    (hlc1 : (eps A).natDegree = r) (Y G : Dq) (hG : ExactOrd G s) (hfac : A.1 = Y * G) :
    ∃ Dv : (RatFunc ℚ)[X], Dv ∣ eps A ∧ Dv.natDegree = s := by
  have hsr := (ExactOrd.of_mul (hfac ▸ hr) hG).1
  by_cases he : eps A = 0
  · rw [he, natDegree_zero] at hlc1
    exact ⟨1, one_dvd _, by rw [natDegree_one]; omega⟩
  have hlc' : (Γg 1 one_ne_zero).red (A.1.coeff r) ≠ 0 := by
    rw [Γg_red, map_ne_zero_iff _ (QRat.ofRat (1 : ℚ)).injective, ← coeff_eps, ← hlc1]
    exact leadingCoeff_ne_zero.2 he
  obtain ⟨u, _, _, _, hmap, hord⟩ :=
    (Γg 1 one_ne_zero).gauss_rightFactor A.1 Y G r s (A.2.integral 1 one_ne_zero) hr hlc' hG hfac
  refine ⟨epsHom ((Γg 1 one_ne_zero).map (SkewPolynomial.C u * G)),
    ⟨epsHom ((Γg 1 one_ne_zero).map (Y * SkewPolynomial.C u⁻¹)), ?_⟩, ?_⟩
  · rw [eps, specAt, ← Γg_map 1 one_ne_zero, hmap, map_mul, mul_comm]
  · apply natDegree_eq_of_le_of_coeff_ne_zero
    · rw [natDegree_le_iff_coeff_eq_zero]
      intro N hN
      rw [coeff_epsHom, hord.1 N (by omega), map_zero]
    · rw [coeff_epsHom]
      exact (map_ne_zero_iff _ (QRat.ofRat (1 : ℚ)).symm.injective).2 hord.2

end JonesRec.Ore
