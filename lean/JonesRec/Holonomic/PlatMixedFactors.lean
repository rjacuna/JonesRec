import JonesRec.Holonomic.PlatProperFlat

/-! Actual metric and cup factors expressed using numerator factorials and
reciprocal factorials. Admissibility guards justify each half-coordinate. -/
namespace JonesRec.Holonomic.PlatMixedFactors
open JonesRec.Engine JonesRec.Engine.Plat JonesRec.QSeries JonesRec.TLC
open PlatProperAtoms PlatFactorialZ
noncomputable section
variable {K : Type*} [Field K]

def thetaZ (A : K) (m n p : ℤ) : K :=
  (-1 : K)^(m+n+p) * factorialZ (A^2) (m+n+p+1) * factorialZ (A^2) m *
  factorialZ (A^2) n * factorialZ (A^2) p * rf (A^2) (m+n) *
  rf (A^2) (n+p) * rf (A^2) (m+p)

def thetaInvZ (A : K) (m n p : ℤ) : K :=
  (-1 : K)^(m+n+p) * factorialZ (A^2) (m+n) * factorialZ (A^2) (n+p) *
  factorialZ (A^2) (m+p) * rf (A^2) (m+n+p+1) *
  rf (A^2) m * rf (A^2) n * rf (A^2) p

theorem theta_half_Z (A : K) (m n p : ℕ) :
    theta A (m+p) (m+n) (n+p) = thetaZ A m n p := by
  rw [theta_half]
  simp [thetaZ, factorialZ, show ¬((m : ℤ)+n+p+1 < 0) by omega]
  norm_cast

theorem theta_half_inv_Z (A : K) (m n p : ℕ) :
    (theta A (m+p) (m+n) (n+p))⁻¹ = thetaInvZ A m n p := by
  rw [theta_half_inv]
  simp [thetaInvZ, factorialZ, show ¬((m : ℤ)+n < 0) by omega,
    show ¬((n : ℤ)+p < 0) by omega, show ¬((m : ℤ)+p < 0) by omega]
  norm_cast
  simp

def halfM (a b c : ℕ) : ℤ := ((a : ℤ)+b-c)/2

def thetaMixed (A : K) (a b c : ℕ) : K :=
  thetaZ A (halfM a b c) (halfM b c a) (halfM a c b)

def thetaInvMixed (A : K) (a b c : ℕ) : K :=
  thetaInvZ A (halfM a b c) (halfM b c a) (halfM a c b)

theorem theta_eq_mixed (A : K) (a b c : ℕ) (ha : adm a b c = true) :
    theta A a b c = thetaMixed A a b c := by
  obtain ⟨m,n,p,rfl,rfl,rfl⟩ := (adm_iff_half a b c).mp ha
  have hm : halfM (m+p) (m+n) (n+p) = m := by unfold halfM; omega
  have hn : halfM (m+n) (n+p) (m+p) = n := by unfold halfM; omega
  have hp : halfM (m+p) (n+p) (m+n) = p := by unfold halfM; omega
  simpa only [thetaMixed, hm, hn, hp] using theta_half_Z A m n p

theorem theta_inv_eq_mixed (A : K) (a b c : ℕ) (ha : adm a b c = true) :
    (theta A a b c)⁻¹ = thetaInvMixed A a b c := by
  obtain ⟨m,n,p,rfl,rfl,rfl⟩ := (adm_iff_half a b c).mp ha
  have hm : halfM (m+p) (m+n) (n+p) = m := by unfold halfM; omega
  have hn : halfM (m+n) (n+p) (m+p) = n := by unfold halfM; omega
  have hp : halfM (m+p) (n+p) (m+n) = p := by unfold halfM; omega
  simpa only [thetaInvMixed, hm, hn, hp] using theta_half_inv_Z A m n p

def loopZ (A : K) (m : ℤ) : K :=
  (-1 : K)^m * factorialZ (A^2) (m+1) * rf (A^2) m

def loopInvZ (A : K) (m : ℤ) : K :=
  (-1 : K)^m * factorialZ (A^2) m * rf (A^2) (m+1)

theorem loop_eq_mixed (A : K) (m : ℕ) (hm : qfac (A^2) m ≠ 0) :
    loop A m = loopZ A m := by
  have he : (m : ℤ)+1 = ((m+1 : ℕ) : ℤ) := by omega
  simp only [loopZ, loop, Table.engine_qint_eq', he]
  simp only [factorialZ, not_lt.mpr (Int.natCast_nonneg _), if_false,
    Int.toNat_natCast, rf_nat, zpow_natCast, qfac_succ]
  field_simp
  simp

theorem loop_inv_eq_mixed (A : K) (m : ℕ) (hm : qfac (A^2) m ≠ 0) :
    (loop A m)⁻¹ = loopInvZ A m := by
  rw [loop_eq_mixed A m hm]
  simp only [loopZ, loopInvZ]
  rw [show (m : ℤ)+1 = ((m+1 : ℕ) : ℤ) by omega]
  simp only [factorialZ, not_lt.mpr (Int.natCast_nonneg _), if_false, Int.toNat_natCast,
    rf_nat, zpow_natCast, mul_inv_rev, inv_inv, ← inv_pow, inv_neg, inv_one]
  ring

theorem qfac_ne_zero_all (A : K) (hq : ∀ m : ℕ, qn (A^2) (m+1) ≠ 0) :
    ∀ m : ℕ, qfac (A^2) m ≠ 0
  | 0 => by simp [qfac]
  | m+1 => by rw [qfac_succ]; exact mul_ne_zero (qfac_ne_zero_all A hq m) (hq m)

def metricMixed (A : K) (n L : ℕ) (p : List ℕ) : K :=
  ((List.range L).map fun m => thetaMixed A (lab p m) n (lab p (m+1)) *
    loopInvZ A (lab p (m+1))).prod

/-- Every norm factor in an admissible path is a mixed factorial product;
there is no inverse of an arbitrary theta sequence left. -/
theorem metric_eq_mixed (A : K) (hq : ∀ m : ℕ, qn (A^2) (m+1) ≠ 0)
    (n L : ℕ) (p : List ℕ) (hp : AP n L p) :
    metric A n L p = metricMixed A n L p := by
  unfold metric metricMixed
  congr 1
  apply List.map_congr_left
  intro m hm
  have ha : adm (lab p m) n (lab p (m+1)) = true :=
    (Engine.adm_iff _ _ _).mpr (hp.2.2.1 m (List.mem_range.mp hm))
  rw [div_eq_mul_inv, theta_eq_mixed A _ _ _ ha,
    loop_inv_eq_mixed A _ (qfac_ne_zero_all A hq _)]

def wEMixed (A : K) (x n z e : ℕ) : K :=
  thetaMixed A x e z * thetaMixed A n n e * loopInvZ A e

def dYMixed (A : K) (x n z y : ℕ) : K :=
  loopZ A y * thetaInvMixed A x n y * thetaInvMixed A y n z

theorem wE_eq_mixed (A : K) (hq : ∀ m : ℕ, qn (A^2) (m+1) ≠ 0)
    (x n z e : ℕ) (h1 : adm x e z = true) (h2 : adm n n e = true) :
    wE A x n z e = wEMixed A x n z e := by
  simp only [wE, wEMixed, div_eq_mul_inv, theta_eq_mixed A _ _ _ h1,
    theta_eq_mixed A _ _ _ h2, loop_inv_eq_mixed A _ (qfac_ne_zero_all A hq _)]

theorem dY_eq_mixed (A : K) (hq : ∀ m : ℕ, qn (A^2) (m+1) ≠ 0)
    (x n z y : ℕ) (h1 : adm x n y = true) (h2 : adm y n z = true) :
    dY A x n z y = dYMixed A x n z y := by
  simp only [dY, dYMixed, div_eq_mul_inv, mul_inv_rev,
    theta_inv_eq_mixed A _ _ _ h1, theta_inv_eq_mixed A _ _ _ h2,
    loop_eq_mixed A _ (qfac_ne_zero_all A hq _)]
  ring

def recoupleMixed (A : K) (a b i c d j : ℕ) (k : ℤ) : K :=
  if adm a b i && adm c d i && adm a d j && adm b c j then
    properSummandZ A a d i c b j k * loopZ A j *
      thetaInvMixed A a d j * thetaInvMixed A b c j
  else 0

/-- Guarded 6j summands have only factorialZ, rf and sign factors. -/
theorem recoupleSummand_eq_mixed (A : K) (hq : ∀ m : ℕ, qn (A^2) (m+1) ≠ 0)
    (a b i c d j : ℕ) (k : ℤ) :
    recoupleProperSummand A a b i c d j k = recoupleMixed A a b i c d j k := by
  by_cases h : (adm a b i && adm c d i && adm a d j && adm b c j) = true
  · have hs := h
    simp only [Bool.and_eq_true] at hs
    rcases hs with ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩
    have h2' : adm d c i = true := by
      rw [Engine.adm_iff] at h2 ⊢; omega
    have h4' : adm c b j = true := by
      rw [Engine.adm_iff] at h4 ⊢; omega
    simp only [recoupleProperSummand, recoupleMixed, h, if_true, div_eq_mul_inv,
      mul_inv_rev, properSummand_eq_zeroExtended A a d i c b j h1 h2' h3 h4',
      loop_eq_mixed A _ (qfac_ne_zero_all A hq _),
      theta_inv_eq_mixed A _ _ _ h3, theta_inv_eq_mixed A _ _ _ h4]
    ring
  · simp [recoupleProperSummand, recoupleMixed, h]

def cupMixedSummand (A : K) (n x y : ℕ) (k : ℤ) : K :=
  wEMixed A x n x 0 * recoupleMixed A x n y n x 0 k * dYMixed A x n x y

theorem cupSlotSummand_eq_mixed (A : K) (hq : ∀ m : ℕ, qn (A^2) (m+1) ≠ 0)
    (n x y : ℕ) (h1 : adm x n y = true) (h2 : adm y n x = true) (k : ℤ) :
    PlatProperFlat.cupSlotSummand A n (x,y) k = cupMixedSummand A n x y k := by
  have hx : adm x 0 x = true := by rw [Engine.adm_iff]; omega
  have hn : adm n n 0 = true := by rw [Engine.adm_iff]; omega
  simp only [PlatProperFlat.cupSlotSummand, cupMixedSummand,
    wE_eq_mixed A hq x n x 0 hx hn, recoupleSummand_eq_mixed A hq,
    dY_eq_mixed A hq x n x y h1 h2]

/-- The cup identity also holds off its admissible domain, where the
recoupling guard forces both expressions to vanish. -/
theorem cupSlotSummand_eq_mixed_all (A : K) (hq : ∀ m : ℕ, qn (A^2) (m+1) ≠ 0)
    (n x y : ℕ) (k : ℤ) :
    PlatProperFlat.cupSlotSummand A n (x,y) k = cupMixedSummand A n x y k := by
  by_cases h1 : adm x n y = true
  · by_cases h2 : adm y n x = true
    · exact cupSlotSummand_eq_mixed A hq n x y h1 h2 k
    · have h2' : ¬adm n x y = true := by
        intro h
        apply h2
        rw [Engine.adm_iff] at h ⊢
        omega
      simp [PlatProperFlat.cupSlotSummand, cupMixedSummand, recoupleProperSummand,
        recoupleMixed, h2']
  · simp [PlatProperFlat.cupSlotSummand, cupMixedSummand, recoupleProperSummand,
      recoupleMixed, h1]

theorem cupAmp_eq_finsum_mixed (A : K) (hq : ∀ m : ℕ, qn (A^2) (m+1) ≠ 0)
    (n x y : ℕ) : cupAmp A n x y = ∑ᶠ k : ℤ, cupMixedSummand A n x y k := by
  rw [PlatProperSource.cupAmp_eq_finsum]
  apply finsum_congr
  intro k
  exact cupSlotSummand_eq_mixed_all A hq n x y k

theorem cupMixedSummand_finiteSupport (A : K) (hq : ∀ m : ℕ, qn (A^2) (m+1) ≠ 0)
    (n x y : ℕ) : Function.HasFiniteSupport (cupMixedSummand A n x y) := by
  have he : cupMixedSummand A n x y = PlatProperFlat.cupSlotSummand A n (x,y) := by
    funext k
    exact (cupSlotSummand_eq_mixed_all A hq n x y k).symm
  rw [he]
  exact PlatProperFlat.cupSlotSummand_finiteSupport A n (x,y)

/-- The complete cup vector, with the same exact cup matching guard,
now uses only mixed factorial summands in its fixed integer tuple sum. -/
theorem cupVec_eq_tuple_mixed (A : K) (hq : ∀ m : ℕ, qn (A^2) (m+1) ≠ 0)
    (n : ℕ) (plan p : List ℕ) :
    cupVec A n plan p = if PlatProperSource.cupGuard plan p then
      (∑ᶠ t : Fin (PlatProperFlat.cupSlots plan p).length → ℤ,
        ∏ j : Fin (PlatProperFlat.cupSlots plan p).length,
          let xy := (PlatProperFlat.cupSlots plan p)[j.val]
          cupMixedSummand A n xy.1 xy.2 (t j)) else 0 := by
  rw [PlatProperFlat.cupVec_eq_tuple_sum]
  congr 1
  apply finsum_congr
  intro t
  apply Finset.prod_congr rfl
  intro j hj
  exact cupSlotSummand_eq_mixed_all A hq n _ _ _

#print axioms cupVec_eq_tuple_mixed
#print axioms cupAmp_eq_finsum_mixed
#print axioms cupMixedSummand_finiteSupport
#print axioms metric_eq_mixed
#print axioms recoupleSummand_eq_mixed
#print axioms cupSlotSummand_eq_mixed
#print axioms theta_eq_mixed
#print axioms theta_inv_eq_mixed
#print axioms loop_eq_mixed
#print axioms loop_inv_eq_mixed
end
end JonesRec.Holonomic.PlatMixedFactors
