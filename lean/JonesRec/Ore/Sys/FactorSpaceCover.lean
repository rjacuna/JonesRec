import JonesRec.Ore.Sys.Thm7
import JonesRec.Ore.Sys.PlErase

/-! # Polynomial coefficient rectangles from the existing class completeness theorem

The normalized polynomial Plücker vector gives a scalar representative of the
right factor with the same coefficient degree bound. No Plücker equations need
be imposed on the rectangle when it is used as an over-cover for exclusion.
-/
namespace JonesRec.Ore.Sys
open SkewPolynomial Multiplicative JonesRec.Ore JonesRec.Ore.DCurv
variable {K : Type*} [Field K] {q : K}

/-- A finite polynomial coefficient rectangle, with E-order at most `k`. -/
def InFactorRectangle (G : QWeyl K q) (k d : ℕ) : Prop :=
  OrdLT G (k + 1) ∧ ∀ j, ∃ p : Polynomial K, p.natDegree ≤ d ∧ G.coeff j = ιQ q p

/-- Reading adjacent coordinates preserves the polynomial degree bound. -/
theorem plOp_inFactorRectangle {n k d : ℕ} (hkn : k < n)
    (w : Incr k n → Polynomial K) (hw : ∀ I, (w I).natDegree ≤ d) :
    InFactorRectangle (plOp hkn (fun I => ιQ q (w I))) k d := by
  constructor
  · intro j hj
    rw [coeff_plOp, dif_neg (by omega)]
  · intro j
    by_cases hj : j < k + 1
    · refine ⟨Polynomial.C ((-1 : K) ^ (k - j)) * w (eraseIncr hkn ⟨j, hj⟩), ?_, ?_⟩
      · exact (Polynomial.natDegree_mul_le).trans (by simpa using hw (eraseIncr hkn ⟨j, hj⟩))
      · rw [coeff_plOp, dif_pos hj, map_mul, map_pow, map_neg, map_one]
        simp only [map_pow, map_neg, map_one]
    · refine ⟨0, by simp, ?_⟩
      rw [coeff_plOp, dif_neg hj, map_zero]

/-- A polynomial gauge of the canonical Plücker vector covers the factor up to
nonzero left scalar. The scalar does not change E-order or germ annihilation. -/
theorem factorRectangle_of_polynomialGauge {G : QWeyl K q} {n k d : ℕ}
    (hG : ExactOrd G k) (hkn : k < n) (w : Incr k n → Polynomial K)
    (hw : ∀ I, (w I).natDegree ≤ d) (a : QRat K q) (ha : a ≠ 0)
    (hscale : ∀ I, ιQ q (w I) = a * pl G k n I) :
    ∃ b : QRat K q, b ≠ 0 ∧ InFactorRectangle (C b * G) k d := by
  refine ⟨a * (G.coeff k)⁻¹, mul_ne_zero ha (inv_ne_zero hG.2), ?_⟩
  have hs : (fun I => ιQ q (w I)) = a • pl G k n := by
    funext I
    exact hscale I
  have he : plOp hkn (fun I => ιQ q (w I)) = C (a * (G.coeff k)⁻¹) * G := by
    rw [hs, plOp_smul, plOp_pl hG, ← mul_assoc, ← C_mul]
  rw [← he]
  exact plOp_inFactorRectangle hkn w hw

variable {α β γ : Type*}

/-- The existing Theorem 7 yields a complete class-indexed polynomial factor cover. -/
theorem exists_class_factorRectangle (hq : q ≠ 0) {P Y G : QWeyl K q} {n k : ℕ} (hP : ExactOrd P n)
    (htc : P.coeff 0 ≠ 0) (hk : k < n) (hG : ExactOrd G k) (hfac : P = Y * G)
    {C0 : Set α} {gamma0 : α → ℤ} {phi0 : α → K} {mu : α → ℤ}
    {CI : Set β} {gammaI : β → ℤ} {phiI : β → K} {delta : β → ℤ}
    {GV : Set γ} {Om : γ → QRat K q} {shift : γ → ℤ} {rho : γ → K} {Dp : γ → Polynomial K} {dcl : γ → α → ℤ}
    (hOm : ∀ gv ∈ GV, OmOK (Om gv) (shift gv) (rho gv))
    (hD : ∀ gv ∈ GV, (Dp gv).coeff 0 ≠ 0)
    (hdcl : ∀ gv ∈ GV, ∀ t0 ∈ C0, ClassDegOK CI gammaI phiI delta q (gamma0 t0) (phi0 t0) (mu t0)
      (Dp gv).natDegree (shift gv) (rho gv) (dcl gv t0))
    (hS7 : FinOrbitNF GV Om Dp (comp G k).det (pl G k n))
    (hS0 : EdgeAt0 C0 gamma0 phi0 mu (comp G k).det (pl G k n))
    (hSI : EdgeAtInf CI gammaI phiI delta (comp G k).det (pl G k n)) :
    ∃ gv ∈ GV, ∃ t0 ∈ C0, ∃ b : QRat K q, b ≠ 0 ∧
      InFactorRectangle (C b * G) k (dcl gv t0).toNat := by
  obtain ⟨gv, hgv, t0, ht0, F, hF, _, w, _, hw, _, hscale⟩ :=
    exists_class_solution_gauge hq hP htc (Nat.le_of_lt hk) hG hfac hOm hD hdcl hS7 hS0 hSI
  have hDn : Dp gv ≠ 0 := fun hz => hD gv hgv (by rw [hz, Polynomial.coeff_zero])
  obtain ⟨b, hb, hrect⟩ := factorRectangle_of_polynomialGauge (d := (dcl gv t0).toNat) hG hk w
    (fun I => by have h := hw I; omega)
    (ιQ q (Dp gv) / F) (div_ne_zero (ιQ_ne_zero hDn) hF)
    (fun I => by rw [hscale I]; ring)
  exact ⟨gv, hgv, t0, ht0, b, hb, hrect⟩

end JonesRec.Ore.Sys
