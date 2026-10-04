import JonesRec.Skein.K811Color2MovingPoleSecondRow811

/-! Canceled general second-axis transport separates retained and tail factors.
This uses the actual forty-four-state law, not its born-endpoint specialization. -/
namespace JonesRec.Skein.K811Color2MovingPoleSecondTransport811
open Holonomic SecondSourceAssembly811 SecondSourceDirectBinding811
open K811Color2MovingPoleBornCanceledMatrix811 K811Color2MovingPoleBornReducedReadout811
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option autoImplicit false
set_option maxHeartbeats 3000000

def tail (v N Y Z : K) : Matrix (Fin 4) (Fin 4) K :=
  SecondSourceDirectVolume811.tailNodeMatrix (ThirdSourceIndex811.nodeFlat v N Z Y)

theorem direct_factor (v N V W : K) (h : ThirdSourceIndex811.Regular v N 1 (V^2))
    (i : Fin 8) (j : Fin 11) (t d : Fin 4) :
    (N^2-V^2)*directRow v N V W i t (j,d) =
      direct v N (V^2) i j*tail v N (V^2) (W^2) t d := by
  have hn : ChannelLocalRational811.nodeKExpanded true v N V W =
      ThirdSourceIndex811.nodeFlat v N (W^2) (V^2) := rfl
  unfold directRow originalDirectMatrix direct
  split_ifs
  · rw [original_incident_binding v N (V^2) h,hn]
    change (N^2-V^2)*((ThirdSourceIndex811.indexFactor v N (V^2)*
      SecondSourceDirectVolume811.incidentMatrix v N (V^2) i _) * tail v N (V^2) (W^2) t d) = _
    simp only [← mul_assoc,index_binding v N (V^2) h.interior]
  · simp

theorem child_factor (v N Y Z : K) (hi : N^2-Y≠0) (j : Fin 11) (t d : Fin 4) :
    (N^2-Y)*childRow v N Y Z t (j,d) =
      (if j=10 then childScalar v N Y else 0)*tail v N Y Z t d := by
  unfold childRow SecondSourceChild811.flatChildMatrix tail SecondSourceDirectVolume811.tailNodeMatrix
  split_ifs <;> simp only [mul_zero,zero_mul,mul_one,← mul_assoc,child_binding v N Y hi]

/-- Exact canceled tensor factorization at every strict second index. -/
theorem actual_canceled_transport (v : K) [Ore.QGeneric v] (n k2 k3 : ℕ)
    (h2 : k2<n) (i j : Fin 11) (t d : Fin 4) :
    ((v^n)^2-(v^k2)^2)*sourceMatrix v n k2 k3 (i,t) (j,d) =
      core v (v^n) ((v^k2)^2) i j*tail v (v^n) ((v^k2)^2) ((v^k3)^2) t d := by
  have h : ThirdSourceIndex811.Regular v (v^n) 1 ((v^k2)^2) := by
    simpa only [pow_zero,one_pow] using ThirdSourceIndex811.regular_at v n 0 k2 h2
  have hr (r : Fin 2) :
      ((v^n)^2-(v^k2)^2)*FirstK2RemainingSource811.remainingMatrix v n k2 k3 (r,t) (j,d) =
        reduced v (v^n) ((v^k2)^2) r j*tail v (v^n) ((v^k2)^2) ((v^k3)^2) t d := by
    unfold FirstK2RemainingSource811.remainingMatrix
    rw [← mul_assoc,reduced_binding v (v^n) ((v^k2)^2) h.interior]
    rfl
  fin_cases i <;>
    simp [sourceMatrix,core,hr,direct_factor v (v^n) (v^k2) (v^k3) h,
      child_factor v (v^n) ((v^k2)^2) ((v^k3)^2) h.interior]

def flux44 (v N Y : K) (it : Fin 11 × Fin 4) : K :=
  K811Color2MovingPoleBornFutureFlux811.flux v N Y it.1

def raised44 (v N Y Z : K) (jd : Fin 11 × Fin 4) : K :=
  (K811Color2MovingPoleBornFutureFlux811.dividedShift v N Y ᵥ* core v N Y) jd.1 *
    ∑ t : Fin 4, tail v N Y Z t jd.2

/-- The actual shifted primitive contracts with the general source matrix. -/
theorem actual_shifted_product (v : K) [Ore.QGeneric v] (n k2 k3 : ℕ)
    (h2 : k2<n) :
    flux44 v (v^n) ((v^(k2+1))^2) ᵥ* sourceMatrix v n k2 k3 =
      raised44 v (v^n) ((v^k2)^2) ((v^k3)^2) := by
  ext jd
  simp only [Matrix.vecMul,dotProduct,Fintype.sum_prod_type,flux44,raised44,
    Finset.sum_mul,Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro t _
  change K811Color2MovingPoleBornFutureFlux811.flux v (v^n) ((v^(k2+1))^2) i *
    sourceMatrix v n k2 k3 (i,t) jd =
    K811Color2MovingPoleBornFutureFlux811.dividedShift v (v^n) ((v^k2)^2) i *
      core v (v^n) ((v^k2)^2) i jd.1 * tail v (v^n) ((v^k2)^2) ((v^k3)^2) t jd.2
  rw [K811Color2MovingPoleBornFutureFlux811.actual_shifted_factor v n k2 (by omega) i]
  have hh := actual_canceled_transport v n k2 k3 h2 i jd.1 t jd.2
  calc
    _ = K811Color2MovingPoleBornFutureFlux811.dividedShift v (v^n) ((v^k2)^2) i *
        (((v^n)^2-(v^k2)^2)*sourceMatrix v n k2 k3 (i,t) jd) := by ring
    _ = _ := by rw [hh]; ring

theorem actual_interior_flux (v : K) [Ore.QGeneric v] (n k2 k3 : ℕ)
    (h2 : k2<n) :
    dotProduct (raised44 v (v^n) ((v^k2)^2) ((v^k3)^2)-flux44 v (v^n) ((v^k2)^2))
      (ThirdEndpointSource811.source44 v n k2 k3) =
    dotProduct (flux44 v (v^n) ((v^(k2+1))^2)) (ThirdEndpointSource811.source44 v n (k2+1) k3) -
      dotProduct (flux44 v (v^n) ((v^k2)^2)) (ThirdEndpointSource811.source44 v n k2 k3) := by
  rw [← actual_shifted_product v n k2 k3 h2,sub_dotProduct,← Matrix.dotProduct_mulVec,
    ← actual_source_k2 v n k2 k3 h2]

#print axioms actual_shifted_product
#print axioms actual_interior_flux
#print axioms actual_canceled_transport
end
end JonesRec.Skein.K811Color2MovingPoleSecondTransport811
