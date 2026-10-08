import Mathlib
/-! Exact scalar certificate for the terminating symmetric q-Racah
Newton expansion. This proves interior algebra only; support and the
comparison with the engine tetrahedron are separate obligations. -/
namespace JonesRec.QSeries.RacahNewton
variable {K : Type*} [Field K]
set_option maxHeartbeats 1000000

noncomputable def rise (q C N : K) : K :=
  (1-q*C)*(N-C)*(1-q^2*N*C)/(N*(1-q*C^2)*(1+q*C))
noncomputable def fall (q C N : K) : K :=
  (1-C)*(1-q*N*C)*(q*N-C)/(N*(1+C)*(1-q*C^2))
noncomputable def eigen (q E : K) : K := (1-E)*(1-q*E)/E
noncomputable def nextRatio (q C V : K) : K :=
  (q*C-1)*(1-q*C*V)/((q*C-V)*(1-q*C))
noncomputable def prevRatio (C V : K) : K :=
  (C-V)*(1-C)/((C-1)*(1-C*V))
noncomputable def fluxRatio (q C N V : K) : K :=
  (1-V)^2*(q*N-V)*(1-q*N*V)*C/(N*V*(q*C-V)*(1-C*V))
noncomputable def shiftedFluxRatio (q E V : K) : K :=
  (E-V)*(1-q*E*V)/(E*V)

/-- The recurrence defect is exactly a difference of certificate terms. -/
theorem scalar (q C E N V : K)
    (hN : N ≠ 0) (hE : E ≠ 0) (hV : V ≠ 0)
    (hCC : 1-q*C^2 ≠ 0) (hCp : 1+q*C ≠ 0) (hCm : 1-q*C ≠ 0)
    (hC1 : C-1 ≠ 0) (hCplus : 1+C ≠ 0)
    (hCV : 1-C*V ≠ 0) (hnext : q*C-V ≠ 0) :
    rise q C N * (nextRatio q C V-1) +
      fall q C N * (prevRatio C V-1) - eigen q E =
    shiftedFluxRatio q E V - fluxRatio q C N V := by
  unfold rise fall eigen nextRatio prevRatio shiftedFluxRatio fluxRatio
  field_simp
  ring

/-- Common product envelope weights; no divisor depends on the summation index. -/
noncomputable def weight (q C V : K) : K :=
  (q*C-V)*(1-C*V)/((q*C-1)*(1-C))
noncomputable def nextWeight (q C V : K) : K :=
  (1-C*V)*(1-q*C*V)/((1-C)*(1-q*C))
noncomputable def prevWeight (q C V : K) : K :=
  (q*C-V)*(C-V)/((q*C-1)*(C-1))
noncomputable def regularFlux (q C N V : K) : K :=
  (1-V)^2*(q*N-V)*(1-q*N*V)*C/(N*V*(q*C-1)*(1-C))

/-- Regular envelope identity remains valid at V=q*C and V=1/C,
where dividing an individual summand would create an artificial pole. -/
theorem regular_scalar (q C E N V : K)
    (hN : N ≠ 0) (hE : E ≠ 0) (hV : V ≠ 0)
    (hCC : 1-q*C^2 ≠ 0) (hCp : 1+q*C ≠ 0) (hCm : 1-q*C ≠ 0)
    (hC1 : C-1 ≠ 0) (hCplus : 1+C ≠ 0)
    (hqC : q*C-1 ≠ 0) (hC : 1-C ≠ 0) :
    rise q C N * nextWeight q C V + fall q C N * prevWeight q C V -
      (rise q C N + fall q C N + eigen q E) * weight q C V =
    weight q C V * shiftedFluxRatio q E V - regularFlux q C N V := by
  unfold rise fall eigen weight nextWeight prevWeight shiftedFluxRatio regularFlux
  field_simp
  ring

#print axioms scalar
#print axioms regular_scalar
end JonesRec.QSeries.RacahNewton
