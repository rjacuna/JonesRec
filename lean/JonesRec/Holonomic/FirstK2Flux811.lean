import JonesRec.Holonomic.SecondSourceDirectBinding811

/-! First-index primitives for the two retained incident rows whose K2 law
has nonzero first-index flux. The scalar first-edge denominator is retained;
its canceled flux never uses X1 ≠ N². The original support omits component3,
so the actual top-top defect is killed by support at the first endpoint. -/
namespace JonesRec.Holonomic.FirstK2Flux811
open QSeries QSeries.RacahNewton RankFourPrimitive811
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 2000000

def beta (v N Y : K) : K :=
  v^3*N^2*Y^2*(v^2-1)^2/((v^2*Y-1)^2*(N^2-Y)*(v^4*N^2*Y-1))
def nodeRatio (v N Y : K) : K :=
  v^4*N^2*(v^2*N^2-Y)/(v^6*N^4-1)
def gamma (v N X w : K) : K :=
  -w*v^2*N^2*X^2*(v^2-1)^4/((v^2*X-1)^2*(v^4*N^2*X-1))

def incidentFlux (v N X Y : K) : Matrix (Fin 2) (Fin 4) K :=
  ![![beta v N Y*(X-v^2*N^2),beta v N Y*nodeRatio v N Y*(X-v^2*N^2),0,0],
    ![0,0,beta v N Y*(X-v^2*N^2),0]]
def incidentDividedFlux (v N X Y : K) : Matrix (Fin 2) (Fin 4) K :=
  ![![gamma v N X (beta v N Y),gamma v N X (beta v N Y*nodeRatio v N Y),0,0],
    ![0,0,gamma v N X (beta v N Y),0]]

theorem gamma_factor (v N X w : K) (hv : v ≠ 0) (hN : N ≠ 0) (hX : X ≠ 0)
    (hS : v^2-1 ≠ 0) (hR : v^2*X-1 ≠ 0) (hH : v^4*N^2*X-1 ≠ 0) :
    w*(v^2*X-v^2*N^2)=denominator v N X*gamma v N X w := by
  unfold RankFourPrimitive811.denominator gamma
  have hh : -1+X*N^2*v^4 ≠ 0 := by convert hH using 1 <;> ring
  field_simp [hv,hN,hX,hS,hR,hH]
  ring_nf
  field_simp [hh]
  ring

theorem shifted_incident_factor (v N X Y : K) (h : RankFourPrimitive811.Regular v N X)
    (r : Fin 2) (c : Fin 4) :
    incidentFlux v N (v^2*X) Y r c=
      denominator v N X*incidentDividedFlux v N X Y r c := by
  fin_cases r <;> fin_cases c <;>
    simp [incidentFlux,incidentDividedFlux,gamma_factor v N X _ h.v_ne h.N_ne
      h.X_ne h.quantum h.self h.mixed]

theorem incident_future_zero (v N Y : K) (r : Fin 2) (c : Fin 4) :
    incidentFlux v N (v^2*N^2) Y r c=0 := by
  fin_cases r <;> fin_cases c <;> simp [incidentFlux]

theorem incident_top_top_zero (v N X Y : K) (r : Fin 2) :
    incidentDividedFlux v N X Y r 3=0 := by
  fin_cases r <;> simp [incidentDividedFlux]

def physicalFlux (v N X Y Z : K) (r : Fin 2) (t : Fin 4)
    (c : WeightedChannelState811.Coordinate) : K :=
  incidentFlux v N X Y r (finProdFinEquiv (c 0,c 1))*
    ThirdSourceIndex811.nodeFlat v N Z Y (Boundary13State811.tailBits t).1 (c 2)*
    (if (Boundary13State811.tailBits t).2=c 3 then 1 else 0)
def physicalDividedFlux (v N X Y Z : K) (r : Fin 2) (t : Fin 4)
    (c : WeightedChannelState811.Coordinate) : K :=
  incidentDividedFlux v N X Y r (finProdFinEquiv (c 0,c 1))*
    ThirdSourceIndex811.nodeFlat v N Z Y (Boundary13State811.tailBits t).1 (c 2)*
    (if (Boundary13State811.tailBits t).2=c 3 then 1 else 0)

theorem shifted_physical_factor (v N X Y Z : K) (h : RankFourPrimitive811.Regular v N X)
    (r : Fin 2) (t : Fin 4) :
    physicalFlux v N (v^2*X) Y Z r t=
      fun c => denominator v N X*physicalDividedFlux v N X Y Z r t c := by
  funext c
  unfold physicalFlux physicalDividedFlux
  rw [shifted_incident_factor v N X Y h]
  ring

theorem physical_future_zero (v N Y Z : K) (r : Fin 2) (t : Fin 4) :
    physicalFlux v N (v^2*N^2) Y Z r t=0 := by
  funext c
  simp [physicalFlux,incident_future_zero]

theorem physical_top_mask (v N X Y Z : K) (r : Fin 2) (t : Fin 4)
    (c : WeightedChannelState811.Coordinate)
    (hc : physicalDividedFlux v N X Y Z r t c ≠ 0) :
    c 0=0 ∨ c 1=0 := by
  by_contra hh
  have h0 : c 0=1 := Fin.eq_one_of_ne_zero _ (fun hz => hh (Or.inl hz))
  have h1 : c 1=1 := Fin.eq_one_of_ne_zero _ (fun hz => hh (Or.inr hz))
  apply hc
  unfold physicalDividedFlux
  rw [h0,h1]
  change incidentDividedFlux v N X Y r 3 * _ * _ = 0
  rw [incident_top_top_zero,zero_mul,zero_mul]

theorem actual_upper_defect_zero (v : K) (n k2 k3 : ℕ) (r : Fin 2) (t : Fin 4) :
    dotProduct (physicalDividedFlux v (v^n) ((v^n)^2) ((v^k2)^2) ((v^k3)^2) r t)
      (ChannelState811.tensor v n (n+1) k2 k3)=0 := by
  apply ChannelFluxFace811.correction_k1_zero
  exact physical_top_mask _ _ _ _ _ _ _

def actualFlux (v : K) (n k1 k2 k3 : ℕ) (r : Fin 2) (t : Fin 4) : K :=
  dotProduct (physicalFlux v (v^n) ((v^k1)^2) ((v^k2)^2) ((v^k3)^2) r t)
    (WeightedChannelState811.state v n k1 k2 k3)
def actualDifferenceRow (v : K) (n k1 k2 k3 : ℕ) (r : Fin 2) (t : Fin 4) :
    WeightedChannelState811.Coordinate → K :=
  (-physicalDividedFlux v (v^n) ((v^k1)^2) ((v^k2)^2) ((v^k3)^2) r t) ᵥ*
    ChannelTensorState.tensorMatrix (ChannelState811.matricesK1 v n k1 k2 k3) -
      physicalFlux v (v^n) ((v^k1)^2) ((v^k2)^2) ((v^k3)^2) r t

private theorem actual_shifted_factor (v : K) [Ore.QGeneric v] (n k1 k2 k3 : ℕ)
    (r : Fin 2) (t : Fin 4) :
    physicalFlux v (v^n) ((v^(k1+1))^2) ((v^k2)^2) ((v^k3)^2) r t=
      fun c => ChannelFluxFace811.indexDenominator v n k1*
        physicalDividedFlux v (v^n) ((v^k1)^2) ((v^k2)^2) ((v^k3)^2) r t c := by
  rw [show (v^(k1+1))^2=v^2*(v^k1)^2 by rw [pow_succ]; ring,
    shifted_physical_factor v (v^n) ((v^k1)^2) ((v^k2)^2) ((v^k3)^2)
      (regular_lattice v n k1),← denominator_at]

theorem actual_first_flux_endpoint (v : K) [Ore.QGeneric v] (n k2 k3 : ℕ)
    (r : Fin 2) (t : Fin 4) :
    actualFlux v n (n+1) k2 k3 r t-actualFlux v n n k2 k3 r t=
      dotProduct (actualDifferenceRow v n n k2 k3 r t)
        (WeightedChannelState811.state v n n k2 k3) := by
  unfold actualFlux actualDifferenceRow
  rw [ChannelFluxFace811.actual_k1_face v n k2 k3 _ _ _
    (actual_shifted_factor v n n k2 k3 r t),actual_upper_defect_zero,mul_zero,add_zero]

private theorem first_denominator_ne (v : K) [Ore.QGeneric v] (n k : ℕ) (hk : k < n) :
    ChannelFluxFace811.indexDenominator v n k ≠ 0 := by
  have hq (m : ℤ) (hm : 0 < m) : qn v m ≠ 0 := by
    have h := quantum_generic v m.toNat m.toNat (by omega) le_rfl
    simpa only [Int.toNat_of_nonneg (by omega : 0 ≤ m)] using h
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (hq _ (by omega)))
    (hq _ (by omega))) (hq _ (by omega))

theorem actual_first_flux_point (v : K) [Ore.QGeneric v] (n k1 k2 k3 : ℕ)
    (h1 : k1 ≤ n) (r : Fin 2) (t : Fin 4) :
    actualFlux v n (k1+1) k2 k3 r t-actualFlux v n k1 k2 k3 r t=
      dotProduct (actualDifferenceRow v n k1 k2 k3 r t)
        (WeightedChannelState811.state v n k1 k2 k3) := by
  by_cases hi : k1 < n
  · have hw : ChannelFluxFace811.indexDenominator v n k1*
        WeightedChannelState811.scalar v n (k1+1) k2 k3+
        WeightedChannelState811.scalar v n k1 k2 k3=0 := by
      rw [WeightedChannelState811.scalar_k1 v n k1 k2 k3 hi]
      change ChannelFluxFace811.indexDenominator v n k1 *
        ((-1 / ChannelFluxFace811.indexDenominator v n k1) *
          WeightedChannelState811.scalar v n k1 k2 k3) +
          WeightedChannelState811.scalar v n k1 k2 k3 = 0
      field_simp [first_denominator_ne v n k1 hi]
      ring
    have h := ChannelFluxFace811.cleared_row_defect
      (ChannelTensorState.tensorMatrix (ChannelState811.matricesK1 v n k1 k2 k3))
      (ChannelState811.tensor v n k1 k2 k3) (ChannelState811.tensor v n (k1+1) k2 k3)
      (physicalFlux v (v^n) ((v^k1)^2) ((v^k2)^2) ((v^k3)^2) r t)
      (physicalFlux v (v^n) ((v^(k1+1))^2) ((v^k2)^2) ((v^k3)^2) r t)
      (physicalDividedFlux v (v^n) ((v^k1)^2) ((v^k2)^2) ((v^k3)^2) r t)
      (ChannelFluxFace811.indexDenominator v n k1)
      (WeightedChannelState811.scalar v n k1 k2 k3)
      (WeightedChannelState811.scalar v n (k1+1) k2 k3)
      (ChannelState811.tensor_k1 v n k1 k2 k3) (actual_shifted_factor v n k1 k2 k3 r t)
    rw [hw,zero_mul,add_zero] at h
    exact h
  · have he : k1=n := by omega
    subst k1
    exact actual_first_flux_endpoint v n k2 k3 r t

theorem actual_first_flux_finite (v : K) [Ore.QGeneric v] (n k2 k3 : ℕ)
    (r : Fin 2) (t : Fin 4) :
    (∑ k1 ∈ Finset.range (n+1), dotProduct (actualDifferenceRow v n k1 k2 k3 r t)
      (WeightedChannelState811.state v n k1 k2 k3))=-actualFlux v n 0 k2 k3 r t := by
  have he : actualFlux v n (n+1) k2 k3 r t=0 := by
    unfold actualFlux
    rw [show (v^(n+1))^2=v^2*(v^n)^2 by rw [pow_succ]; ring,physical_future_zero,zero_dotProduct]
  calc
    _ = ∑ k1 ∈ Finset.range (n+1),
        (actualFlux v n (k1+1) k2 k3 r t-actualFlux v n k1 k2 k3 r t) := by
      apply Finset.sum_congr rfl
      intro k hk
      exact (actual_first_flux_point v n k k2 k3 (by have h := Finset.mem_range.mp hk; omega) r t).symm
    _ = _ := by
      simpa only [he,zero_sub] using
        Finset.sum_range_sub (fun k => actualFlux v n k k2 k3 r t) (n+1)

#print axioms gamma_factor
#print axioms shifted_incident_factor
#print axioms incident_future_zero
#print axioms incident_top_top_zero
#print axioms shifted_physical_factor
#print axioms physical_future_zero
#print axioms physical_top_mask
#print axioms actual_upper_defect_zero
#print axioms actual_first_flux_endpoint
#print axioms actual_first_flux_point
#print axioms actual_first_flux_finite
end
end JonesRec.Holonomic.FirstK2Flux811
