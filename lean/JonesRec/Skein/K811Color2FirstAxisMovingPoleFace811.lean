import JonesRec.Skein.K811Color2FirstAxisMovingPoleRegularized811
import JonesRec.Skein.K811Color2FirstAxisMovingPoleLower811

/-! Bind the actual old upper moving-pole flux to its cleared source row.
The singular scalar connection is never evaluated. The independently proved
second zero in the joint-top flux kills precisely the real face correction. -/
namespace JonesRec.Skein.K811Color2FirstAxisMovingPoleFace811
open Holonomic K811Color2FirstAxisOriginalVector811
open K811Color2FirstAxisVectorTransport811
open K811Color2FirstAxisMovingPoleProducts811
open K811Color2FirstAxisMovingPoleRegularized811
open Holonomic.Boundary13State811 (tailBits)
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 2000000

def row (a b : Fin 2) (f : Fin 4 → K) : (Fin 4 → Fin 2) → K :=
  ∑ r : Fin 4, Pi.single
    (FirstAxisSourceRow811.coord (tailBits r).1 (tailBits r).2 a b) (f r)

private theorem row_scale (a b : Fin 2) (d : K) (f : Fin 4 → K) :
    row a b (fun r => d*f r) = fun c => d*row a b f c := by
  classical
  funext c
  simp only [row,Finset.sum_apply,Pi.single_apply,mul_ite,mul_zero,Finset.mul_sum]

def originalRow (v : K) (n k1 k2 : ℕ) (a b : Fin 2) : (Fin 4 → Fin 2) → K :=
  row a b (fun r => originalFlux v (v^n) ((v^k1)^2) ((v^k2)^2)
    (tailBits r).1 (tailBits r).2)

def dividedRow (v : K) (n k1 k2 : ℕ) (a b : Fin 2) : (Fin 4 → Fin 2) → K :=
  row a b (K811Color2FirstAxisMovingPoleRegularized811.dividedFlux
    v (v^n) ((v^k1)^2) ((v^k2)^2))

def differenceRow (v : K) (n k1 k2 k3 : ℕ) (a b : Fin 2) : (Fin 4 → Fin 2) → K :=
  (-dividedRow v n k1 k2 a b) ᵥ*
    ChannelTensorState.tensorMatrix (ChannelState811.matricesK1 v n k1 k2 k3) -
      originalRow v n k1 k2 a b

theorem original_row_dot (v : K) (n k1 k2 k3 : ℕ) (a b : Fin 2) :
    dotProduct (originalRow v n k1 k2 a b)
      (WeightedChannelState811.state v n k1 k2 k3) =
    originalFluxState v n k1 k2 k3 a b := by
  classical
  simp [originalRow,row,originalFluxState,fluxState,Fin.sum_univ_succ,
    tailBits,add_dotProduct,single_dotProduct] <;> ring

theorem actual_shifted_factor (v : K) [Ore.QGeneric v]
    (n k1 k2 : ℕ) (a b : Fin 2) :
    originalRow v n (k1+1) k2 a b =
      fun c => ChannelFluxFace811.indexDenominator v n k1 * dividedRow v n k1 k2 a b c := by
  change row a b _ = fun c => _ * row a b _ c
  rw [← row_scale]
  apply congrArg (row a b)
  funext r
  rw [show (v^(k1+1))^2 = v^2*(v^k1)^2 by rw [pow_succ]; ring,
    ← shifted_flux_alias,shifted_flux_divided _ _ _ _
      (RankFourPrimitive811.regular_lattice v n k1),
    ← RankFourPrimitive811.denominator_at]

/-- Only the joint-top source could survive at n+1, and its coefficient is
zero after regularization. This proves the correction, rather than omitting it. -/
theorem actual_correction_zero (v : K) (n k2 k3 : ℕ) (a b : Fin 2) :
    dotProduct (dividedRow v n n k2 a b)
      (ChannelState811.tensor v n (n+1) k2 k3) = 0 := by
  classical
  apply ChannelFluxFace811.correction_k1_zero
  intro c hc
  by_contra hh
  have h0 : c 0 = 1 := Fin.eq_one_of_ne_zero _ (fun hz => hh (Or.inl hz))
  have h1 : c 1 = 1 := Fin.eq_one_of_ne_zero _ (fun hz => hh (Or.inr hz))
  have hn0 (j : Fin 2) : FirstAxisSourceRow811.coord 0 j a b ≠ c := by
    intro he
    have h := congrArg (fun d => d 0) he
    simp [FirstAxisSourceRow811.coord,h0] at h
  have hn1 : FirstAxisSourceRow811.coord 1 0 a b ≠ c := by
    intro he
    have h := congrArg (fun d => d 1) he
    simp [FirstAxisSourceRow811.coord,h1] at h
  apply hc
  simp [dividedRow,row,Fin.sum_univ_succ,tailBits,Pi.single_apply,
    Ne.symm (hn0 0),Ne.symm (hn0 1),Ne.symm hn1,divided_joint_top_zero]

/-- Actual endpoint balance through k1=n, obtained from unweighted channel
transport and the proved face correction. No division by X-N² occurs. -/
theorem actual_endpoint_balance (v : K) [Ore.QGeneric v]
    (n k2 k3 : ℕ) (a b : Fin 2) :
    originalFluxState v n (n+1) k2 k3 a b - originalFluxState v n n k2 k3 a b =
      dotProduct (differenceRow v n n k2 k3 a b)
        (WeightedChannelState811.state v n n k2 k3) := by
  have h := ChannelFluxFace811.actual_k1_face v n k2 k3
    (originalRow v n n k2 a b) (originalRow v n (n+1) k2 a b)
    (dividedRow v n n k2 a b) (actual_shifted_factor v n n k2 a b)
  rw [actual_correction_zero,mul_zero,add_zero,original_row_dot,original_row_dot] at h
  exact h

/-- The old endpoint is accounted for by the actual cleared row; the n+1
zero is used only after the missing endpoint identity has been proved. -/
theorem actual_old_upper_readout (v : K) [Ore.QGeneric v]
    (n k2 k3 : ℕ) (a b : Fin 2) :
    originalFluxState v n n k2 k3 a b =
      -dotProduct (differenceRow v n n k2 k3 a b)
        (WeightedChannelState811.state v n n k2 k3) := by
  have h := actual_endpoint_balance v n k2 k3 a b
  rw [actual_original_upper_state_zero,zero_sub] at h
  exact neg_eq_iff_eq_neg.mp h

#print axioms actual_shifted_factor
#print axioms actual_correction_zero
#print axioms actual_endpoint_balance
#print axioms actual_old_upper_readout
end
end JonesRec.Skein.K811Color2FirstAxisMovingPoleFace811
