import JonesRec.Ore.Minimization
import JonesRec.Ore.Sys.PlErase

/-!
# The cyclic Casoratian branch of the production minimality checker

This binds the observation matrix, its unique rational lift, the Plücker
tests, and the residual test. A candidate scalar solution cannot be discarded
merely because an ansatz failed. An injective observation map makes its lift
unique; the existing Plücker reconstruction then identifies the factor.
-/

namespace JonesRec.Ore.Minimization

open SkewPolynomial Multiplicative DCurv

variable {K : Type*} [Field K] {q : K} [QGeneric q]

noncomputable def observations (P : QWeyl K q) (r k d : ℕ)
    (v : Incr k r → QRat K q) : Fin d → QRat K q :=
  fun t => ∑ I, casVec q P r k t I * v I

noncomputable def observationMatrix (P : QWeyl K q) (r k d : ℕ) :
    Matrix (Fin d) (Incr k r) (QRat K q) := fun t I => casVec q P r k t I

omit [QGeneric q] in
/-- The cyclicity hypothesis is supplied by an exact matrix identity. -/
theorem observations_injective (P : QWeyl K q) (r k d : ℕ)
    (inverse : Matrix (Incr k r) (Fin d) (QRat K q))
    (h : inverse * observationMatrix P r k d = 1) :
    Function.Injective (observations P r k d) := by
  classical
  have hleft : Function.LeftInverse inverse.mulVec (observations P r k d) := by
    intro v
    change inverse.mulVec ((observationMatrix P r k d).mulVec v) = v
    rw [Matrix.mulVec_mulVec, h, Matrix.one_mulVec]
  exact hleft.injective

noncomputable def ratioValues (a : QRat K q) : ℕ → QRat K q
  | 0 => 1
  | t+1 => a * σF (ratioValues a t)

def Invariant (P : QWeyl K q) (r k : ℕ) (a : QRat K q)
    (v : Incr k r → QRat K q) : Prop :=
  ∀ J, ∑ I, v I * wedgeMat (comp P r) k I J = a * σF (v J)

def Decomposable {r k : ℕ} (v : Incr k r → QRat K q) : Prop :=
  ∃ Z : Matrix (Fin k) (Fin r) (QRat K q), ∀ I, (Z.submatrix id I.1).det = v I

omit [QGeneric q] in
theorem observation_zero (P : QWeyl K q) (r k : ℕ) (hkr : k ≤ r)
    (v : Incr k r → QRat K q) :
    (∑ I, casVec q P r k 0 I * v I) = v ⟨Fin.castLE hkr, Fin.strictMono_castLE hkr⟩ := by
  classical
  let first : Incr k r := ⟨Fin.castLE hkr, Fin.strictMono_castLE hkr⟩
  rw [Finset.sum_eq_single first]
  · simp [casVec, first]
  · intro I _ hI
    have hnot : ¬ ∀ j : Fin k, (I.1 j : ℕ) = j := by
      intro h
      apply hI
      apply Subtype.ext
      funext j
      exact Fin.ext (h j)
    simp [casVec, hnot]
  · simp

omit [QGeneric q] in
theorem observation_step (P : QWeyl K q) (r k t : ℕ)
    (a : QRat K q) (v : Incr k r → QRat K q) (h : Invariant P r k a v) :
    (∑ I, casVec q P r k (t+1) I * v I) =
      a * σF (∑ I, casVec q P r k t I * v I) := by
  classical
  have hcomp : companion q P r = comp P r := rfl
  unfold Invariant at h
  simp only [casVec_succ, Finset.sum_mul, hcomp]
  rw [Finset.sum_comm]
  calc
    _ = ∑ J, (ofAdd 1 • casVec q P r k t J) *
        (∑ I, v I * wedgeMat (comp P r) k I J) := by
          apply Finset.sum_congr rfl
          intro J _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro I _
          ring
    _ = ∑ J, σF (casVec q P r k t J) * (a * σF (v J)) := by
          simp only [h, σF, MulSemiringAction.toRingHom_apply]
    _ = a * σF (∑ I, casVec q P r k t I * v I) := by
          simp only [map_sum, map_mul, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro I _
          ring

omit [QGeneric q] in
theorem factor_observations (P T G : QWeyl K q) (r k d : ℕ)
    (hP : ExactOrd P r) (hG : ExactOrd G k) (hkr : k ≤ r)
    (hproduct : P = T * G) :
    observations P r k d (pl G k r) = fun t : Fin d => ratioValues (comp G k).det t := by
  have hinv : Invariant P r k (comp G k).det (pl G k r) := by
    intro J
    exact pl_hyper hP hG hproduct J
  have h : ∀ t, (∑ I, casVec q P r k t I * pl G k r I) = ratioValues (comp G k).det t := by
    intro t
    induction t with
    | zero =>
      rw [observation_zero P r k hkr, pl_first hG hkr]
      rfl
    | succ t ih => rw [observation_step P r k t _ _ hinv, ih]; rfl
  funext t
  exact h t

omit [QGeneric q] in
theorem det_comp_eq_casCoeff (G : QWeyl K q) (k : ℕ) (hk : 1 ≤ k) :
    (comp G k).det = casCoeff q G k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [det_comp]
  simp only [casCoeff, mul_div_assoc]

omit [QGeneric q] in
/-- A cyclic observation matrix identifies the actual factor's entire
Plücker vector, not merely its scalar observations. -/
theorem lift_eq_factor (P T G : QWeyl K q) (r k d : ℕ)
    (hP : ExactOrd P r) (hG : ExactOrd G k) (hkr : k ≤ r)
    (hproduct : P = T * G) (a : QRat K q) (ha : (comp G k).det = a)
    (v : Incr k r → QRat K q)
    (hinj : Function.Injective (observations P r k d))
    (hv : observations P r k d v = fun t : Fin d => ratioValues a t) : v = pl G k r := by
  apply hinj
  rw [hv, factor_observations P T G r k d hP hG hkr hproduct, ha]

/-- All three accepted rejection branches in `cyclic_lift`/`pipeline.run`. -/
theorem cyclic_candidate_excluded (P T G : QWeyl K q) (r k d : ℕ)
    (hP : ExactOrd P r) (hG : ExactOrd G k) (hkr : k < r)
    (hproduct : P = T * G) (a : QRat K q) (ha : (comp G k).det = a)
    (u : Gm K) (v : Incr k r → QRat K q)
    (hinj : Function.Injective (observations P r k d))
    (hv : observations P r k d v = fun t : Fin d => ratioValues a t)
    (hreject : (¬ Invariant P r k a v) ∨ (¬ Decomposable v) ∨
      (Sys.plOp hkr v • u ≠ 0)) : G • u ≠ 0 := by
  have heq := lift_eq_factor P T G r k d hP hG (Nat.le_of_lt hkr) hproduct a ha v hinj hv
  subst v
  rcases hreject with hbad | hbad | hnonzero
  · exact (hbad (by intro J; rw [← ha]; exact pl_hyper hP hG hproduct J)).elim
  · exact (hbad ⟨projMat G k r, fun _ => rfl⟩).elim
  · intro hzero
    rw [Sys.plOp_pl hG hkr, mul_smul, hzero, smul_zero] at hnonzero
    exact hnonzero rfl

/-- Compose universal reconstruction, complete scalar-factor search, cyclic
lifting, and all residual exclusions into one proper-order certificate. -/
def OrderCheck.cyclic (P : QWeyl K q) (u : Gm K) (r k d : ℕ)
    (hP : ExactOrd P r) (hk : 1 ≤ k) (hkr : k < r) (htc : P.coeff 0 ≠ 0)
    (W : Universal P k) (ratios : List (QRat K q))
    (hcomplete : ∀ a : QRat K q, ∀ T : QWeyl K q,
      W.operator = T * (monomial 1 1 - C a) → a ∈ ratios)
    (lift : QRat K q → Incr k r → QRat K q)
    (inverse : Matrix (Incr k r) (Fin d) (QRat K q))
    (hinverse : inverse * observationMatrix P r k d = 1)
    (hobserve : ∀ a ∈ ratios, observations P r k d (lift a) = fun t : Fin d => ratioValues a t)
    (hreject : ∀ a ∈ ratios, (¬ Invariant P r k a (lift a)) ∨
      (¬ Decomposable (lift a)) ∨ (Sys.plOp hkr (lift a) • u ≠ 0)) : OrderCheck P u := by
  refine ⟨k, fun T G hG hproduct => ?_⟩
  have hGtc : G.coeff 0 ≠ 0 := by
    intro h
    apply htc
    rw [hproduct, coeff_mul_zero, h, mul_zero]
  obtain ⟨A, hA⟩ := extPow_rightFactor_casCoeff q P T G W.operator k hk hG hGtc hproduct W.sound
  have hmem := hcomplete _ A hA
  exact cyclic_candidate_excluded P T G r k d hP hG hkr hproduct
    (casCoeff q G k) (det_comp_eq_casCoeff G k hk) u _
    (observations_injective P r k d inverse hinverse) (hobserve _ hmem) (hreject _ hmem)

#print axioms factor_observations
#print axioms OrderCheck.cyclic

end JonesRec.Ore.Minimization
