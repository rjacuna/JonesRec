import JonesRec.Holonomic.TowerBaseTransport
import JonesRec.Holonomic.QuantitativeGeneratingSpecialization
import JonesRec.Holonomic.ParameterTowerSwap

/-! Specialization of finite Laurent generating sources preserves E-order,
Q-degree and onset. Only a finite common-denominator height cost is incurred. -/
namespace JonesRec.Holonomic
open Polynomial JonesRec.Ore
open scoped LaurentPolynomial
set_option backward.isDefEq.respectTransparency false
noncomputable section
variable {K ι α : Type*} [Field K] [Fintype ι] {t : ℕ}

/-- A coefficient band over the lower tower, carried faithfully into its field. -/
def towerSpecializationBand (t D H : ℕ) : AddSubgroup (Polynomial (TowerBaseHeight.field K t)) :=
  (polynomialBand (TowerBaseHeight.band (K:=K) t H) ⊓
    degreeBand (PolyTower.ring K[X] t) D).map
      (Polynomial.mapRingHom (TowerBaseHeight.embedding t)).toAddMonoidHom

theorem exists_specialized_tower_polynomial_relation
    (p : ι → Polynomial (RatFunc (TowerBaseHeight.field K t))) (hp : ∃ i, p i ≠ 0)
    (D H : ℕ) (hD : ∀ i, (p i).natDegree ≤ D)
    (hH : ∀ i (j : Fin (D+1)), TowerBaseHeight.Bounded (t+1)
      (TowerBaseHeight.embedding (t+1)) ((p i).coeff j.val) H)
    (u : α → TowerBaseHeight.field K t)
    (F : α → ι → Polynomial (TowerBaseHeight.field K t))
    (hrel : ∀ n, ∑ i, (p i).eval (RatFunc.C (u n)) *
      algebraMap (Polynomial (TowerBaseHeight.field K t)) (RatFunc (TowerBaseHeight.field K t)) (F n i) = 0) :
    ∃ c : ι → Polynomial (TowerBaseHeight.field K t), (∃ i, c i ≠ 0) ∧
      (∀ i, (c i).natDegree ≤ D) ∧
      (∀ i j, TowerBaseHeight.Bounded t (TowerBaseHeight.embedding t) ((c i).coeff j)
        (Fintype.card ι*(D+1)*H)) ∧
      ∀ n, ∑ i, (c i).eval (u n)*(F n i).eval 1 = 0 := by
  classical
  obtain ⟨d,hd,_,b,hbD,hbH,hclear⟩ := TowerBaseHeight.clear_polynomial_family
    (TowerBaseHeight.embedding (K:=K) (t+1)) p D H hD hH
  let φ := TowerBaseHeight.embedding (K:=K) t
  let dm : Polynomial (TowerBaseHeight.field K t) := d.map φ
  let bm : ι → Polynomial (Polynomial (TowerBaseHeight.field K t)) :=
    fun i => (b i).map (Polynomial.mapRingHom φ)
  have hdm : dm ≠ 0 := by
    intro hz
    apply hd
    change algebraMap _ (RatFunc (TowerBaseHeight.field K t)) dm = 0
    rw [hz,map_zero]
  have hbm : ∀ i, (bm i).map (algebraMap _ (RatFunc (TowerBaseHeight.field K t))) =
      C (algebraMap _ (RatFunc (TowerBaseHeight.field K t)) dm)*p i := by
    intro i
    change ((b i).map (Polynomial.mapRingHom φ)).map _ = _
    rw [Polynomial.map_map]
    exact hclear i
  have hband : ∀ i j, (Polynomial.Bivariate.swap (bm i)).coeff j ∈
      towerSpecializationBand (K:=K) t D (Fintype.card ι*(D+1)*H) := by
    intro i j
    let c0 : Polynomial (PolyTower.ring K[X] t) := (Polynomial.Bivariate.swap (b i)).coeff j
    have hc0 : c0 ∈ polynomialBand (TowerBaseHeight.band (K:=K) t (Fintype.card ι*(D+1)*H)) ⊓
        degreeBand (PolyTower.ring K[X] t) D := by
      constructor
      · intro k
        change ((Polynomial.Bivariate.swap (b i)).coeff j).coeff k ∈ _
        rw [ParameterTowerSwap.generic_coeff_coeff_swap]
        exact hbH i k j
      · change c0.natDegree ≤ D
        apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
        intro k hk
        change ((Polynomial.Bivariate.swap (b i)).coeff j).coeff k = 0
        rw [ParameterTowerSwap.generic_coeff_coeff_swap,
          Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hbD i) hk),Polynomial.coeff_zero]
    refine ⟨c0,hc0,?_⟩
    change c0.map φ = (Polynomial.Bivariate.swap (bm i)).coeff j
    ext k
    rw [Polynomial.coeff_map]
    change φ (((Polynomial.Bivariate.swap (b i)).coeff j).coeff k) = _
    rw [ParameterTowerSwap.generic_coeff_coeff_swap,ParameterTowerSwap.generic_coeff_coeff_swap]
    simp only [bm,Polynomial.coeff_map,Polynomial.coe_mapRingHom]
  obtain ⟨c,hc,hcB,hr⟩ := exists_specialized_rational_generating_relation_mem_of_cleared
    p hp dm hdm bm hbm (towerSpecializationBand (K:=K) t D (Fintype.card ι*(D+1)*H)) hband u F
    (by simpa only [RatFunc.algebraMap_C] using hrel)
  refine ⟨c,hc,?_,?_,hr⟩
  · intro i
    obtain ⟨p0,hp0,he⟩ := hcB i
    rw [←he]
    exact Polynomial.natDegree_map_le.trans hp0.2
  · intro i j
    obtain ⟨p0,hp0,he⟩ := hcB i
    rw [←he]
    change TowerBaseHeight.Bounded t (TowerBaseHeight.embedding t) ((p0.map φ).coeff j) _
    rw [Polynomial.coeff_map]
    exact TowerBaseHeight.polynomial φ _ (hp0.1 j)

/-- Translating Laurent support to polynomial support does not change any
coefficient budget. The shift is source-side and cancels at x=1. -/
theorem exists_specialized_tower_laurent_relation
    (p : ι → Polynomial (RatFunc (TowerBaseHeight.field K t))) (hp : ∃ i, p i ≠ 0)
    (D H : ℕ) (hD : ∀ i, (p i).natDegree ≤ D)
    (hH : ∀ i (j : Fin (D+1)), TowerBaseHeight.Bounded (t+1)
      (TowerBaseHeight.embedding (t+1)) ((p i).coeff j.val) H)
    (u : α → TowerBaseHeight.field K t)
    (T : α → ι → (TowerBaseHeight.field K t)[T;T⁻¹])
    (hrel : ∀ n, ∑ i, (p i).eval (RatFunc.C (u n))*rationalLaurent (T n i) = 0) :
    ∃ c : ι → Polynomial (TowerBaseHeight.field K t), (∃ i, c i ≠ 0) ∧
      (∀ i, (c i).natDegree ≤ D) ∧
      (∀ i j, TowerBaseHeight.Bounded t (TowerBaseHeight.embedding t) ((c i).coeff j)
        (Fintype.card ι*(D+1)*H)) ∧
      ∀ n, ∑ i, (c i).eval (u n)*LaurentPolynomial.eval₂ (RingHom.id _) 1 (T n i) = 0 := by
  classical
  choose M F hF using fun n => exists_common_polynomial_sources (T n)
  have hmap : ∀ n i, algebraMap _ (RatFunc (TowerBaseHeight.field K t)) (F n i) =
      rationalLaurent (T n i)*rationalLaurent (LaurentPolynomial.T (M n:ℤ)) := by
    intro n i
    rw [←rationalLaurent_toLaurent,hF,map_mul]
  have hpoly : ∀ n, ∑ i, (p i).eval (RatFunc.C (u n))*
      algebraMap _ (RatFunc (TowerBaseHeight.field K t)) (F n i) = 0 := by
    intro n
    simp_rw [hmap,←mul_assoc]
    rw [←Finset.sum_mul,hrel,zero_mul]
  obtain ⟨c,hc,hD,hH,hr⟩ := exists_specialized_tower_polynomial_relation p hp D H hD hH u F hpoly
  refine ⟨c,hc,hD,hH,?_⟩
  intro n
  have hev : ∀ i, (F n i).eval 1 = LaurentPolynomial.eval₂ (RingHom.id _) 1 (T n i) :=
    fun i => polynomial_source_eval_one (T n i) (F n i) (M n) (hF n i)
  simpa only [hev] using hr n

namespace TowerOre
open PolynomialOreAction

def specializationBudget (b : RecurrenceBudget) : RecurrenceBudget :=
  { b with height := (b.order+1)*(b.qDegree+1)*b.height }

/-- Quantitative descent from the actual finite Laurent generating sequence.
Poles or common coefficient zeros at x=1 are handled by uniform Taylor
extraction, not by substituting into rational recurrence coefficients. -/
theorem HasRecurrenceBudget.specialize_laurent
    (q : TowerBaseHeight.field K t) (hq : q ≠ 0)
    (T : ℕ → (TowerBaseHeight.field K t)[T;T⁻¹]) (b : RecurrenceBudget)
    (h : HasRecurrenceBudget (TowerBaseHeight.embedding (t+1)) (RatFunc.C q)
      (by simpa only [map_zero] using RatFunc.C_injective.ne hq) (fun n => rationalLaurent (T n)) b) :
    HasRecurrenceBudget (TowerBaseHeight.embedding t) q hq
      (fun n => LaurentPolynomial.eval₂ (RingHom.id _) 1 (T n)) (specializationBudget b) := by
  classical
  obtain ⟨p,hp,hD,hH,hr⟩ := h.coefficients (by simpa only [map_zero] using RatFunc.C_injective.ne hq)
  obtain ⟨c,hc,hcD,hcH,hcr⟩ := exists_specialized_tower_laurent_relation
    p hp b.qDegree b.height hD (fun i j => hH i j.val)
    (fun n : {n : ℕ // b.onset ≤ n} => q^n.val)
    (fun n i => T (n.val+i.val))
    (by intro n; simpa only [map_pow] using hr n.val n.property)
  refine ⟨ofCoefficients q c,ofCoefficients_ne_zero _ c hc,ofCoefficients_ordLT _ c,
    ofCoefficients_CoeffQBound _ c hcD,?_,?_⟩
  · exact ofCoefficients_coefficient_height c _ (by simpa only [Fintype.card_fin,specializationBudget] using hcH)
  · intro n hn
    rw [act_ofCoefficients]
    exact hcr ⟨n,hn⟩

end TowerOre
end
end JonesRec.Holonomic
#print axioms JonesRec.Holonomic.TowerOre.HasRecurrenceBudget.specialize_laurent
