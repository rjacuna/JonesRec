import JonesRec.Holonomic.TowerRecurrenceBudget
import JonesRec.Holonomic.BudgetRecurrenceWindow

namespace JonesRec.Holonomic.TowerBaseHeight
open Polynomial
variable {K : Type*} [Field K]

theorem rank_zero_iff (f : RatFunc K) (B : ℕ) :
    Bounded 0 (algebraMap K[X] (RatFunc K)) f B ↔ RatFuncHeight.Bounded f B := by
  constructor
  · rintro ⟨p,d,hd,hp,hD,he⟩
    exact ⟨p,d,fun hz => hd (by subst d; exact (algebraMap K[X] (RatFunc K)).map_zero),hp,hD,he⟩
  · rintro ⟨p,d,hd,hp,hD,he⟩
    exact ⟨p,d,RatFunc.algebraMap_ne_zero hd,hp,hD,he⟩
end JonesRec.Holonomic.TowerBaseHeight

namespace JonesRec.Holonomic.TowerOre
open Polynomial PolynomialOreAction
variable {K : Type*} [Field K] {q : RatFunc K}

theorem HasRecurrenceBudget.rank_zero (hq : q ≠ 0)
    {f : ℕ → RatFunc K} {b : RecurrenceBudget}
    (h : HasRecurrenceBudget (K:=K) (r:=0) (algebraMap K[X] (RatFunc K)) q hq f b) :
    PolynomialOreAction.HasRecurrenceBudget q hq f b := by
  obtain ⟨P,hP,hPo,hPD,hPH,hPf⟩ := h
  exact ⟨P,hP,hPo,hPD,fun j k => (TowerBaseHeight.rank_zero_iff _ _).mp (hPH j k),hPf⟩
end JonesRec.Holonomic.TowerOre

namespace JonesRec.Holonomic.RatFuncRecurrenceWindow
open Polynomial PolynomialOreAction JonesRec.Ore

theorem guessed_operator_iff_tower_budget_windows
    (f : ℕ → F) (b : RecurrenceBudget)
    (hsource : TowerOre.HasRecurrenceBudget (K:=ℚ) (r:=0) (algebraMap ℚ[X] F) q q_ne_zero f b)
    (G : Op (K:=F) q) (gOrder gDegree gHeight : ℕ)
    (hGo : OrdLT G (gOrder+1)) (hGD : CoeffQBound G gDegree)
    (hGH : ∀ j k, RatFuncHeight.Bounded
      (((QPolynomial.ofPoly q).symm (G.coeff j)).coeff k) gHeight) :
    (∀ n, act q q_ne_zero G f n = 0) ↔
      ∀ n < budgetCutoff (b.applyOperator 4 gOrder gDegree gHeight),
        act q q_ne_zero G f n = 0 :=
  guessed_operator_iff_budget_windows f b (hsource.rank_zero q_ne_zero) G
    gOrder gDegree gHeight hGo hGD hGH
end JonesRec.Holonomic.RatFuncRecurrenceWindow
#print axioms JonesRec.Holonomic.RatFuncRecurrenceWindow.guessed_operator_iff_tower_budget_windows
