import JonesRec.Holonomic.LowerSymmetryFourCoefficients811

/-! The two active middle-channel entries of the genuine endpoint-safe
direct source transport. All rational identities are proved under the
regular future domain, which includes the old top Y=N². -/
namespace JonesRec.Holonomic.LowerSymmetryFourMatrix811
open LowerSymmetryFourCoefficients811 LowerSymmetryFutureRational811
open SecondSourceDirectVolume811
open RankFourPrimitive811 (topMultiplier)
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 2000000

theorem active_zero_zero (v N Y : K) (h : LowerSymmetryFourCoefficients811.Regular v N Y) :
    safeFactor v N Y*topMultiplier v N Y*(-v*(v^2*Y-1)/(v^2-1)^2)=u00 v Y := by
  unfold safeFactor topMultiplier u00 R
  field_simp [h.v_ne,h.N_ne,h.Y_ne,h.quantum,h.self,h.mixed,h.future]
  all_goals ring

theorem active_zero_one (v N Y : K) (h : LowerSymmetryFourCoefficients811.Regular v N Y) :
    safeFactor v N Y*topMultiplier v N Y*
      ((v^2*N^2-Y)*(v^2*N^2-1)/(N^2*Y*v*(v^2-1)^2*(v^6*N^4-1)))=u01 v N Y := by
  have hc : v^6*N^4-1 ≠ 0 := h.color3
  unfold safeFactor topMultiplier u01 A C R
  field_simp [h.v_ne,h.N_ne,h.Y_ne,h.quantum,h.self,h.mixed,h.future,hc]
  all_goals ring

theorem active_one_one (v N Y : K) (h : LowerSymmetryFourCoefficients811.Regular v N Y) :
    safeFactor v N Y*topMultiplier v N Y*topMultiplier v N Y=u11 v N Y := by
  unfold safeFactor topMultiplier u11 R H
  field_simp [h.v_ne,h.N_ne,h.Y_ne,h.quantum,h.self,h.mixed,h.future]
  all_goals ring

theorem incident_diagonal (v N Y : K) (r : Fin 4) (j : Fin 10) :
    incidentMatrix v N Y (directIndex r) j=
      if j=incidentIndex r then topMultiplier v N Y else 0 := by
  fin_cases r <;> fin_cases j <;> simp [incidentMatrix,directIndex,incidentIndex]

theorem flat_closed_row (v N Y : K) (h : LowerSymmetryFourCoefficients811.Regular v N Y)
    (r : Fin 4) (c : Fin 10 × Fin 4) :
    flatSafeMatrix v N Y 1 (directIndex r,closedTail r) c=
      (if c=(incidentIndex r,closedTail r) then u00 v Y else 0)+
      (if c=(incidentIndex r,topTail r) then u01 v N Y else 0) := by
  rcases c with ⟨j,d⟩
  by_cases hj : j=incidentIndex r
  · rw [hj]
    fin_cases r <;> fin_cases d
    all_goals first
      | simpa [flatSafeMatrix,incidentMatrix,incidentIndex,directIndex,closedTail,topTail,
          tailNodeMatrix,ThirdSourceIndex811.nodeFlat,ChannelState811.upper,Boundary13State811.tailBits] using active_zero_zero v N Y h
      | simpa [flatSafeMatrix,incidentMatrix,incidentIndex,directIndex,closedTail,topTail,
          tailNodeMatrix,ThirdSourceIndex811.nodeFlat,ChannelState811.upper,Boundary13State811.tailBits] using active_zero_one v N Y h
      | simp [flatSafeMatrix,incidentMatrix,incidentIndex,directIndex,closedTail,topTail,
          tailNodeMatrix,ThirdSourceIndex811.nodeFlat,ChannelState811.upper,Boundary13State811.tailBits]
  · simp [flatSafeMatrix,incident_diagonal,hj,Prod.mk.injEq]

theorem flat_top_row (v N Y : K) (h : LowerSymmetryFourCoefficients811.Regular v N Y)
    (r : Fin 4) (c : Fin 10 × Fin 4) :
    flatSafeMatrix v N Y 1 (directIndex r,topTail r) c=
      if c=(incidentIndex r,topTail r) then u11 v N Y else 0 := by
  rcases c with ⟨j,d⟩
  by_cases hj : j=incidentIndex r
  · rw [hj]
    fin_cases r <;> fin_cases d
    all_goals first
      | simpa [flatSafeMatrix,incidentMatrix,incidentIndex,directIndex,topTail,
          tailNodeMatrix,ThirdSourceIndex811.nodeFlat,ChannelState811.upper,Boundary13State811.tailBits,topMultiplier] using active_one_one v N Y h
      | simp [flatSafeMatrix,incidentMatrix,incidentIndex,directIndex,topTail,
          tailNodeMatrix,ThirdSourceIndex811.nodeFlat,ChannelState811.upper,Boundary13State811.tailBits]
  · simp [flatSafeMatrix,incident_diagonal,hj,Prod.mk.injEq]

theorem flat_closed_action (v N Y : K) (h : LowerSymmetryFourCoefficients811.Regular v N Y)
    (r : Fin 4) (f : Fin 10 × Fin 4 → K) :
    (∑ c, flatSafeMatrix v N Y 1 (directIndex r,closedTail r) c*f c)=
      u00 v Y*f (incidentIndex r,closedTail r)+u01 v N Y*f (incidentIndex r,topTail r) := by
  simp_rw [flat_closed_row v N Y h r]
  simp [add_mul,Finset.sum_add_distrib,ite_mul]

theorem flat_top_action (v N Y : K) (h : LowerSymmetryFourCoefficients811.Regular v N Y)
    (r : Fin 4) (f : Fin 10 × Fin 4 → K) :
    (∑ c, flatSafeMatrix v N Y 1 (directIndex r,topTail r) c*f c)=
      u11 v N Y*f (incidentIndex r,topTail r) := by
  simp_rw [flat_top_row v N Y h r]
  simp [ite_mul]

#print axioms active_zero_zero
#print axioms active_zero_one
#print axioms active_one_one
#print axioms incident_diagonal
#print axioms flat_closed_row
#print axioms flat_top_row
#print axioms flat_closed_action
#print axioms flat_top_action
end
end JonesRec.Holonomic.LowerSymmetryFourMatrix811
