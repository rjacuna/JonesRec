import JonesRec.Holonomic.TargetClosureBornZeroScalar811

/-! Six born-axis zero-resonance primitive relations share exactly the same scalar
coefficient leaves. Reuse their kernel proofs, then bind each actual channel.
No target recurrence or zero-source hypothesis is supplied. -/
namespace JonesRec.Holonomic.TargetClosureBornDiagonalZero811
open Born3SecondBinding811 ThirdEndpointSource811 TargetClosureBornSource811
open TargetClosureBornZeroScalar811 ActualMomentSource811
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

def channel : Fin 6 → Fin 11 := ![2,3,7,8,9,10]
def coefficientRow (v N : K) (r : Fin 6) : Fin 55 → K :=
  Pi.single (finProdFinEquiv ((0 : Fin 5),channel r)) (c0 v N) +
    Pi.single (finProdFinEquiv ((3 : Fin 5),channel r)) (c3 v N) +
    Pi.single (finProdFinEquiv ((4 : Fin 5),channel r)) (c4 v N)
def primitiveRow (v N Y : K) (r : Fin 6) : Fin 11 → K :=
  Pi.single (channel r) (primitive v N Y)
def terminalRow (v N : K) (r : Fin 6) : Fin 11 → K :=
  Pi.single (channel r) (upper v N)

theorem literal_strict_row (v N Y : K) (hv : v ≠ 0) (hN : N ≠ 0) (hY : Y ≠ 0)
    (hs : v^2*Y-1 ≠ 0) (hi : N^2-Y ≠ 0) (r : Fin 6) :
    Pi.single (channel r) (weight v N Y) =
      primitiveRow v N (v^2*Y) r ᵥ* originalMomentK11 v N Y - primitiveRow v N Y r := by
  classical
  rw [original_moment_matrix_binding]
  funext i
  simp only [primitiveRow,Matrix.single_vecMul,Pi.sub_apply]
  fin_cases r <;> fin_cases i <;>
    simp [channel,originalK11,originalRowIds,rowIds2,rowIds3,rowIds7,rowIds8,rowIds9,rowIds10,
      Pi.single_apply,originalValue,originalNumerator,originalDenominator,
      originalNumerator0,originalDenominator0,Recon.PolynomialCircuit.eval]
  all_goals exact literal_strict v N Y hv hN hY hs hi

theorem literal_terminal_row (v N : K) (hv : v ≠ 0) (hN : N ≠ 0)
    (hs : v^2*N^2-1 ≠ 0) (r : Fin 6) :
    Pi.single (channel r) (weight v N (N^2)) =
      terminalRow v N r - primitiveRow v N (N^2) r := by
  classical
  funext i
  by_cases hi : i=channel r
  · subst i
    simpa [terminalRow,primitiveRow] using literal_terminal v N hv hN hs
  · simp [terminalRow,primitiveRow,Pi.single_apply,hi]

theorem actual_moment_weight_row (n k : ℕ) (r : Fin 6) :
    momentWeight n k (coefficientRow v (v^n) r) =
      Pi.single (channel r) (weight v (v^n) ((v^k)^2)) := by
  classical
  funext i
  fin_cases r <;> fin_cases i <;>
    simp [momentWeight,coefficientRow,bornShape,channel,Fin.sum_univ_succ,
      finProdFinEquiv,Fin.divNat,Fin.modNat,Pi.single_apply,weight] <;>
    simp only [div_eq_mul_inv] <;> ring

theorem actual_serialized_row (frame future : Profile) (n : ℕ) (r : Fin 6) :
    dotProduct (sourceRow (coefficientRow v (v^n) r)
      (primitiveRow v (v^n) 1 r) (terminalRow v (v^n) r))
      (source1319 frame future n)=0 := by
  letI := TerminalFirstFormalSource811.parameter_generic
  have hv : v ≠ 0 := Ore.QGeneric.ne_zero
  have hN : v^n ≠ 0 := pow_ne_zero _ hv
  have hl (k : ℕ) (hk : k<n) : momentWeight n k (coefficientRow v (v^n) r) =
      primitiveRow v (v^n) ((v^(k+1))^2) r ᵥ* originalMomentK11 v (v^n) ((v^k)^2)-
        primitiveRow v (v^n) ((v^k)^2) r := by
    rw [actual_moment_weight_row]
    have h := ThirdSourceIndex811.regular_at v n 0 k hk
    have he : (v^(k+1))^2=v^2*(v^k)^2 := by rw [pow_succ]; ring
    rw [he]
    exact literal_strict_row v (v^n) ((v^k)^2) hv hN h.x3_ne h.self h.interior r
  have ht : momentWeight n n (coefficientRow v (v^n) r) =
      terminalRow v (v^n) r-primitiveRow v (v^n) ((v^n)^2) r := by
    rw [actual_moment_weight_row]
    exact literal_terminal_row v (v^n) hv hN (original_shape_denominators v n n).2 r
  have hh := actual_serialized_primitive frame future n (coefficientRow v (v^n) r)
    (fun k => primitiveRow v (v^n) ((v^k)^2) r) (terminalRow v (v^n) r) hl ht
  simpa only [pow_zero,one_pow] using hh

#print axioms literal_strict_row
#print axioms actual_serialized_row
end
end JonesRec.Holonomic.TargetClosureBornDiagonalZero811
