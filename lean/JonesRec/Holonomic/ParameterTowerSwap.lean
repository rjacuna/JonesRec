import JonesRec.Holonomic.QuantitativeGeneratingSpecialization

/-! Move the distinguished quantum parameter to the outer polynomial
variable without changing any auxiliary generating variables. -/
namespace JonesRec.Holonomic.ParameterTowerSwap
open Polynomial JonesRec.Ore
variable {K : Type*} [CommRing K]
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section

def swap : (r : ℕ) → PolyTower.ring (Polynomial K) r ≃+* Polynomial (PolyTower.ring K r)
  | 0 => RingEquiv.refl _
  | r+1 => (Polynomial.mapEquiv (swap r)).trans Polynomial.Bivariate.swap.toRingEquiv

theorem generic_coeff_coeff_swap {R : Type*} [CommRing R] (p : Polynomial (Polynomial R)) (i j : ℕ) :
    ((Polynomial.Bivariate.swap p).coeff i).coeff j = (p.coeff j).coeff i := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add,coeff_add,hp,hq]
  | monomial n p =>
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add,coeff_add,hp,hq]
    | monomial m a =>
      rw [Polynomial.Bivariate.swap_monomial_monomial]
      by_cases hn : n=j <;> by_cases hm : m=i <;> simp [coeff_monomial,hn,hm]

theorem coefficient_swap (r : ℕ) (p : PolyTower.ring (Polynomial K) (r+1)) (i j : ℕ) :
    ((swap (r+1) p).coeff i).coeff j = (swap r (p.coeff j)).coeff i := by
  let p' : Polynomial (PolyTower.ring (Polynomial K) r) := p
  change ((Polynomial.Bivariate.swap (p'.map (swap r).toRingHom)).coeff i).coeff j =
    (swap r (p'.coeff j)).coeff i
  have he := generic_coeff_coeff_swap (p'.map (swap r).toRingHom) i j
  have hc : (p'.map (swap r).toRingHom).coeff j = (swap r).toRingHom (p'.coeff j) :=
    Polynomial.coeff_map _ _
  exact he.trans (congrArg (fun z : Polynomial (PolyTower.ring K r) => z.coeff i) hc)


/-- A bound on A-coefficients through every auxiliary polynomial layer is
exactly a bound on the degree of A after rearranging the variables. -/
theorem band_iff_degree (r B : ℕ) (p : PolyTower.ring (Polynomial K) r) :
    p ∈ towerBand (degreeBand K B) r ↔ (swap r p).natDegree ≤ B := by
  induction r with
  | zero => rfl
  | succ r ih =>
    change (∀ j, p.coeff j ∈ towerBand (degreeBand K B) r) ↔ _
    constructor
    · intro hp
      apply natDegree_le_iff_coeff_eq_zero.mpr
      intro i hi
      apply Polynomial.ext
      intro j
      rw [coefficient_swap,coeff_zero]
      exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt ((ih _).mp (hp j)) hi)
    · intro hp j
      apply (ih _).mpr
      apply natDegree_le_iff_coeff_eq_zero.mpr
      intro i hi
      rw [←coefficient_swap]
      rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp hi)]
      change (0 : Polynomial (PolyTower.ring K r)).coeff j = 0
      exact Polynomial.coeff_zero j

end
end JonesRec.Holonomic.ParameterTowerSwap
#print axioms JonesRec.Holonomic.ParameterTowerSwap.band_iff_degree
