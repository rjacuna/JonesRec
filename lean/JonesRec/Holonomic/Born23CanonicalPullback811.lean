import JonesRec.Holonomic.Born23FluxTransport811
import JonesRec.Holonomic.Born23IndexRational811

/-! Actual pullback against the literal canceled incident row.
Strict interior scalar cancellation and the singular terminal definition
give the same polynomial matrix row on the full finite old range. -/
namespace JonesRec.Holonomic.Born23CanonicalPullback811
open Born23FluxTransport811 Born23IncidentTelescope811 Born23IncidentIndex811
open scoped Matrix
noncomputable section
variable {K : Type*} [Field K]

def canonicalRow (v N X : K) (r : Fin 3) : Fin 2 → K :=
  (-Born23FluxTransport811.dividedFlux v N X r) ᵥ*
    Born23IndexRational811.matrix v N X-Born23FluxFactors811.flux v N X r

private theorem interior_denominator_ne (v : K) [Ore.QGeneric v]
    (n k : ℕ) (hk : k < n) : ChannelFluxFace811.indexDenominator v n k ≠ 0 := by
  have hq (m : ℤ) (hm : 0 < m) : QSeries.qn v m ≠ 0 := by
    have h := QSeries.RacahNewton.quantum_generic v m.toNat m.toNat (by omega) le_rfl
    simpa only [Int.toNat_of_nonneg (by omega : 0 ≤ m)] using h
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (hq _ (by omega))) (hq _ (by omega)))
    (hq _ (by omega))

private theorem shifted_actual (v : K) [Ore.QGeneric v] (n k : ℕ) (hk : k ≤ n)
    (r : Fin 3) : actualFlux v n r (k+1)=fun i =>
      ChannelFluxFace811.indexDenominator v n k*
        Born23FluxTransport811.dividedFlux v (v^n) ((v^k)^2) r i := by
  funext c
  unfold actualFlux
  rw [show (v^(k+1))^2=v^2*(v^k)^2 by rw [pow_succ]; ring,
    RankFourPrimitive811.denominator_at]
  exact shifted_factor _ _ _ (Born23FluxFactors811.regular_at v n k (by omega))
    (RankFourPrimitiveBinding811.lower_pole_ne v n k hk) r c

theorem actual_pullback (v : K) [Ore.QGeneric v] (n k : ℕ) (hk : k ≤ n)
    (r : Fin 3) :
    pullback v n (actualFlux v n r) (actualTerminal v n r) k=
      canonicalRow v (v^n) ((v^k)^2) r := by
  by_cases hkn : k < n
  · have hratio : ChannelFluxFace811.indexDenominator v n k*
        WeightedChannelState811.indexRatio v n k=(-1 : K) := by
      change _*(-1/ChannelFluxFace811.indexDenominator v n k)=_
      field_simp [interior_denominator_ne v n k hkn]
    rw [pullback,if_pos hkn,shifted_actual v n k hk r]
    funext c
    simp only [canonicalRow,weightedMatrix,actualFlux,Pi.sub_apply,
      Matrix.vecMul,dotProduct,Fin.sum_univ_two,Pi.neg_apply,
      Born23IndexRational811.matrix_at]
    linear_combination
      (Born23FluxTransport811.dividedFlux v (v^n) ((v^k)^2) r 0*
        Born23IndexRational811.matrix v (v^n) ((v^k)^2) 0 c+
       Born23FluxTransport811.dividedFlux v (v^n) ((v^k)^2) r 1*
        Born23IndexRational811.matrix v (v^n) ((v^k)^2) 1 c)*hratio
  · have heq : k=n := by omega
    subst k
    simp only [pullback,lt_self_iff_false,if_false,canonicalRow,actualTerminal,actualFlux,
      Born23IndexRational811.matrix_at]

#print axioms actual_pullback
end
end JonesRec.Holonomic.Born23CanonicalPullback811
