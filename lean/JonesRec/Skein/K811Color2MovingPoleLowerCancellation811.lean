import JonesRec.Skein.K811Color2MovingPoleLowerFactors811

/-! Algebraic cancellation of the retained lower correction. -/
namespace JonesRec.Skein.K811Color2MovingPoleLowerCancellation811
open Holonomic K811Color2MovingPoleLowerFactors811
open K811Color2FirstAxisMovingPoleProducts811
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option autoImplicit false
set_option maxHeartbeats 4000000

def lower (v N Y : K) : Fin 2 → K :=
  let f := compactFlux v N Y
  let a := f 0 0+f 0 1*FirstK2Lower811.negativeRatio v N Y
  let b := f 1 0+f 1 1*FirstK2Lower811.negativeRatio v N Y
  ![-a/(v^2-1),v^2/(v^2-1)*(a+(v^6*N^4-1)*b)]

theorem lower_binding (v N V : K) (hv : v≠0) (hN : N≠0) (hV : V≠0)
    (hq : v^2-1≠0) (ha : v^2*N^2-V^2≠0) (r : Fin 2) :
    K811Color2FirstAxisMovingPoleLower811.lowerCoefficient v N V r=lower v N (V^2) r := by
  have hr := FirstK2Lower811.negative_ratio_binding v N V hv hN hV hq ha
  unfold K811Color2FirstAxisMovingPoleLower811.lowerCoefficient
  simp_rw [original_lower_flux,hr]
  have hd : v-v⁻¹≠0 := by
    have he : v*(v-v⁻¹)=v^2-1 := by field_simp
    intro hh
    rw [hh,mul_zero] at he
    exact hq he.symm
  fin_cases r <;>
    simp [lower,LowerFaceState811.positiveMatrix,RankFourPrimitiveBinding811.basisChange,
      Matrix.mul_apply,Fin.sum_univ_two] <;>
    field_simp [hv,hq,hd] <;> ring

theorem retained_cancellation (v N Y : K) (hv : v≠0) (hN : N≠0)
    (hq : v^2-1≠0) (hu : v^4*N^2-1≠0) (hc : v^6*N^4-1≠0)
    (hp : v^4*N^2+1≠0) (hf : Y-v^4*N^2≠0) (ha : v^2*N^2-Y≠0) :
    lower v N Y 0=0 ∧
      lower v N Y 1+savedCoefficient v N Y 12*RankFourPrimitiveBinding811.literalLower v N Y=0 := by
  have hd : coefficientDenominator12 v N Y =
      (v^6*N^4-1)^3*(Y-v^4*N^2)*(v^4*N^2+1) := by
    unfold coefficientDenominator12
    ring
  have hu' : 1-v^4*N^2≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hu))
  constructor
  · dsimp [lower,compactFlux,lowerNumerator0,lowerDenominator0,
      K811Color2FirstAxisMovingPole811.flux,FirstK2Lower811.negativeRatio]
    field_simp [hv,hN,hq,hu,hu',hc,hp,hf,ha]
    <;> ring
  · simp only [savedCoefficient,Matrix.cons_val,Matrix.cons_val_zero,Matrix.cons_val_succ]
    rw [hd]
    unfold RankFourPrimitiveBinding811.literalLower
    rw [RankFourPrimitiveBinding811.lower_den_factor]
    dsimp [lower,compactFlux,lowerNumerator0,lowerNumerator1,lowerNumerator2,
      lowerDenominator0,lowerDenominator1,lowerDenominator2,
      K811Color2FirstAxisMovingPole811.flux,FirstK2Lower811.negativeRatio]
    unfold coefficientNumerator12
    field_simp [hv,hN,hq,hu,hu',hc,hp,hf,ha]
    <;> ring

theorem actual_retained_lower_zero (v : K) [Ore.QGeneric v] (n k : ℕ) (hk : k≤n) :
    K811Color2MovingPoleRetained811.retainedLowerCoefficient v (v^n) (v^k)=0 := by
  have hv : v≠0 := Ore.QGeneric.ne_zero
  have h := RankFourPrimitive811.regular_lattice v n k
  have hc : v^6*(v^n)^4-1≠0 := by
    rw [← pow_mul,← pow_add]
    exact QSeries.RacahNewton.power_minus_ne v _ (by omega)
  have hp : v^4*(v^n)^2+1≠0 := by
    have hz : (v^4*(v^n)^2)^2-1≠0 := by
      simp only [mul_pow,← pow_mul,← pow_add]
      exact QSeries.RacahNewton.power_minus_ne v _ (by omega)
    intro hh
    apply hz
    calc
      _ = (v^4*(v^n)^2-1)*(v^4*(v^n)^2+1) := by ring
      _ = 0 := by rw [hh,mul_zero]
  have hf : (v^k)^2-v^4*(v^n)^2≠0 := by
    rw [← pow_mul,← pow_mul,← pow_add]
    exact QSeries.RacahNewton.power_difference_ne v _ _ (by omega)
  have ha := RankFourPrimitiveBinding811.lower_pole_ne v n k hk
  have hz := retained_cancellation v (v^n) ((v^k)^2) hv h.N_ne h.quantum h.color2 hc hp hf ha
  have hb := lower_binding v (v^n) (v^k) hv h.N_ne (pow_ne_zero _ hv) h.quantum ha
  ext r
  fin_cases r
  · simpa [K811Color2MovingPoleRetained811.retainedLowerCoefficient,hb,hz.1]
  · simp [K811Color2MovingPoleRetained811.retainedLowerCoefficient,
      Matrix.cons_val_one,Matrix.cons_val_zero,Pi.zero_apply,hb]
    linear_combination -hz.2

theorem actual_born_lower_row_zero (v : K) [Ore.QGeneric v] (n k : ℕ) (hk : k≤n) :
    K811Color2MovingPoleBornRows811.lowerRow v (v^n) (v^k)=0 := by
  unfold K811Color2MovingPoleBornRows811.lowerRow
  rw [actual_retained_lower_zero v n k hk,smul_zero]

/-- The complete physical born face is now a fixed-source readout. -/
theorem actual_born_face (frame future : ActualMomentSource811.Profile) (n : ℕ) :
    (∑ k ∈ Finset.range (n+1),
      K811Color2MovingPoleBornCompression811.compressedBornReadout ActualMomentSource811.v n k) =
    dotProduct (K811Color2MovingPoleBornFixedReadout811.completeRow1319 n)
      (ActualMomentSource811.source1319 frame future n) := by
  letI := TerminalFirstFormalSource811.parameter_generic
  rw [K811Color2MovingPoleBornFixedReadout811.actual_complete_born_face frame future n]
  have hz : (∑ k ∈ Finset.range (n+1),
      dotProduct (K811Color2MovingPoleBornRows811.lowerRow ActualMomentSource811.v
        (ActualMomentSource811.v^n) (ActualMomentSource811.v^k))
        (fun r => RankFourPrimitiveBinding811.solverReduced ActualMomentSource811.v n k n
          (r,Boundary13State811.tailBits 3))) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    rw [actual_born_lower_row_zero ActualMomentSource811.v n k (by
      have hh := Finset.mem_range.mp hk
      omega),zero_dotProduct]
  rw [hz,add_zero]

theorem actual_lower_row8_zero (v : K) [Ore.QGeneric v] (n k2 k3 : ℕ) (h2 : k2≤n) :
    K811Color2MovingPoleSourceRow811.lowerRow8 v n k2 k3=0 := by
  funext rt
  unfold K811Color2MovingPoleSourceRow811.lowerRow8
  rw [actual_retained_lower_zero v n k2 h2]
  simp

/-- The next-color coupled readout with the born face fully fixed and all
first-axis lower corrections canceled. Remaining second-axis faces are explicit. -/
theorem actual_coupled_readout (frame future : ActualMomentSource811.Profile) (n : ℕ) :
    (∑ k3 ∈ Finset.range (n+2), ThirdCoupledSource811.actualCoupled174 ActualMomentSource811.v (n+1) k3 2) =
    (∑ k3 ∈ Finset.range (n+1),
      ((∑ k2 ∈ Finset.range (n+1),
        dotProduct (K811Color2MovingPoleSourceRow811.sourceRow44 ActualMomentSource811.v n k2 k3)
          (ThirdEndpointSource811.source44 ActualMomentSource811.v n k2 k3)) +
        K811Color2MovingPoleBox811.secondFace ActualMomentSource811.v n k3)) +
    (dotProduct (K811Color2MovingPoleBornFixedReadout811.completeRow1319 n)
      (ActualMomentSource811.source1319 frame future n) +
      K811Color2MovingPoleBox811.secondFace ActualMomentSource811.v n (n+1)) := by
  letI := TerminalFirstFormalSource811.parameter_generic
  rw [K811Color2MovingPoleBornCompression811.actual_coupled_readout,
    actual_born_face frame future n]
  congr 1
  apply Finset.sum_congr rfl
  intro k3 _
  congr 1
  apply Finset.sum_congr rfl
  intro k2 hk2
  unfold K811Color2MovingPoleBox811.oldReadout
  rw [actual_lower_row8_zero ActualMomentSource811.v n k2 k3 (by
    have hh := Finset.mem_range.mp hk2
    omega),zero_dotProduct,add_zero]

#print axioms actual_coupled_readout
#print axioms actual_retained_lower_zero
#print axioms actual_born_face
#print axioms lower_binding
#print axioms retained_cancellation
end
end JonesRec.Skein.K811Color2MovingPoleLowerCancellation811
