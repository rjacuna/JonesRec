import JonesRec.Ore.PointwiseMinimal
import JonesRec.Ore.Ann
import JonesRec.Ore.QShiftPow

/-! A complete localized right-factor exclusion is a stronger lower bound
than needed for pointwise E-order minimality. The candidate's all-index
annihilation remains a separate explicit premise; it is never inferred from
a germ proof. Coefficient localization and its action compatibility are proved. -/
namespace JonesRec.Ore.PointwiseMinimal
open JonesRec.Holonomic JonesRec.Holonomic.PolynomialOreAction
open Polynomial SkewPolynomial Multiplicative
variable {K : Type*} [Field K]
noncomputable section

def coefficientLocalization (q : K) : QPolynomial K q →+* QRat K q :=
  (ιQ q).comp (QPolynomial.ofPoly q).symm.toRingHom

lemma coefficientLocalization_injective (q : K) : Function.Injective (coefficientLocalization q) :=
  (ιQ_injective q).comp (QPolynomial.ofPoly q).symm.injective

lemma coefficientLocalization_smul (q : K) (hq : q ≠ 0) (p : QPolynomial K q) :
    coefficientLocalization q (ofAdd 1 • p) = ofAdd 1 • coefficientLocalization q p := by
  obtain ⟨p,rfl⟩ := (QPolynomial.ofPoly q).surjective p
  rw [QPolynomial.smul_one q hq]
  simp only [coefficientLocalization,RingHom.comp_apply,RingEquiv.toRingHom_eq_coe,
    RingEquiv.coe_toRingHom,RingEquiv.symm_apply_apply]
  rw [smul_ιQ hq,pow_one]

/-- The faithful coefficient localization from K[Q][E] to K(Q)[E]. -/
def localize (q : K) (hq : q ≠ 0) : Op q →+* QWeyl K q :=
  JonesRec.Ore.mapRingHom (coefficientLocalization q) (coefficientLocalization_smul q hq)

@[simp] lemma localize_coeff (q : K) (hq : q ≠ 0) (P : Op q) (i : ℕ) :
    (localize q hq P).coeff i = coefficientLocalization q (P.coeff i) := rfl

lemma localize_injective (q : K) (hq : q ≠ 0) : Function.Injective (localize q hq) := by
  intro P B he
  apply SkewPolynomial.ext_iff.mpr
  intro i
  exact coefficientLocalization_injective q (congrArg (fun R : QWeyl K q => R.coeff i) he)

lemma localize_ordLT (q : K) (hq : q ≠ 0) (P : Op q) (r : ℕ) (h : OrdLT P r) :
    OrdLT (localize q hq P) r := by
  intro i hi
  rw [localize_coeff,h i hi,map_zero]

lemma localize_exactOrd (q : K) (hq : q ≠ 0) (P : Op q) (r : ℕ) (h : ExactOrd P r) :
    ExactOrd (localize q hq P) r := by
  refine ⟨localize_ordLT q hq P _ h.1,?_⟩
  rw [localize_coeff]
  exact (map_ne_zero_iff _ (coefficientLocalization_injective q)).mpr h.2

lemma localize_monomial (q : K) (hq : q ≠ 0) (i : ℕ) (p : QPolynomial K q) :
    localize q hq (SkewPolynomial.monomial i p) =
      SkewPolynomial.monomial i (coefficientLocalization q p) :=
  JonesRec.Ore.mapRingHom_monomial _ _ _ _

lemma localize_monomial_smul (q : K) [QGeneric q] (hq : q ≠ 0)
    (i : ℕ) (p : QPolynomial K q) (f : ℕ → K) :
    localize q hq (SkewPolynomial.monomial i p) • (f : Gm K) =
      ((fun n => QPolynomial.eval q p n*f (n+i) : ℕ → K) : Gm K) := by
  rw [localize_monomial,monomial_smul,shiftG_iterate_coe]
  have he : evQ q (coefficientLocalization q p) =
      ((fun n => QPolynomial.eval q p n : ℕ → K) : Gm K) := by
    change ((fun n => evq q n (algebraMap K[X] (RatFunc K) ((QPolynomial.ofPoly q).symm p)) : ℕ → K) : Gm K) = _
    congr 1
    funext n
    simp [evq,RatFunc.eval_algebraMap,QPolynomial.eval]
  rw [he]
  rfl

/-- Exact action compatibility. Only rational coefficients use germ semantics;
the polynomial operator on the right acts at every sequence index. -/
theorem localize_smul (q : K) [QGeneric q] (hq : q ≠ 0) (P : Op q) (f : ℕ → K) :
    localize q hq P • (f : Gm K) = ((PolynomialOreAction.act q hq P f : ℕ → K) : Gm K) := by
  induction P using SkewPolynomial.induction with
  | h0 => simp
  | ha i p P _ _ ih =>
    rw [map_add,add_smul,localize_monomial_smul,ih,←Filter.Germ.coe_add]
    congr 1
    funext n
    change QPolynomial.eval q p n*f (n+i)+PolynomialOreAction.act q hq P f n = _
    rw [map_add]
    change _ = PolynomialOreAction.act q hq (SkewPolynomial.monomial i p) f n+
      PolynomialOreAction.act q hq P f n
    rw [PolynomialOreAction.act_monomial]

/-- All-index annihilation implies localized annihilation, in this direction. -/
theorem AnnAll.localize_annihilates (q : K) [QGeneric q] (hq : q ≠ 0)
    (f : ℕ → K) (P : Op q) (h : AnnAll q hq f P) :
    localize q hq P • (f : Gm K) = 0 := by
  rw [localize_smul]
  have he : PolynomialOreAction.act q hq P f = 0 := funext h
  rw [he]
  rfl

/-- Complete right-factor exclusion in the localized ring implies pointwise
minimal E-order, provided the proposed polynomial operator annihilates the
entire sequence. All factor orders below r, including order zero, are covered. -/
theorem minimal_of_localized_right_factor_exclusion
    (q : K) [QGeneric q] (hq : q ≠ 0) (f : ℕ → K) (P : Op q) (r : ℕ)
    (horder : ExactOrd P r) (hann : AnnAll q hq f P)
    (hno : ∀ s < r, ∀ Y G : QWeyl K q, ExactOrd G s →
      localize q hq P = Y*G → G • (f : Gm K) ≠ 0) :
    Minimal q hq f P r := by
  have hlower := no_lower_of_no_rightFactor (localize q hq P) r
    (hann.localize_annihilates q hq f P) hno
  apply minimal_of_rejectsBelow q hq f P r horder hann
  intro B hB hBo
  by_contra hz
  push Not at hz
  have hBg : localize q hq B • (f : Gm K) = 0 :=
    AnnAll.localize_annihilates q hq f B hz
  have hzero := hlower (localize q hq B) (localize_ordLT q hq B r hBo) hBg
  exact hB (localize_injective q hq (hzero.trans (map_zero _).symm))

end
end JonesRec.Ore.PointwiseMinimal
#print axioms JonesRec.Ore.PointwiseMinimal.localize_smul
#print axioms JonesRec.Ore.PointwiseMinimal.minimal_of_localized_right_factor_exclusion
