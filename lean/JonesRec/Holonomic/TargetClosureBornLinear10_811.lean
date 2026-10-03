import JonesRec.Holonomic.TargetClosureBornSource811
namespace JonesRec.Holonomic.TargetClosureBornLinear10_811
open Born3SecondBinding811 ThirdEndpointSource811 TargetClosureBornSource811
open Recon.PolynomialCircuit
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
def c10 (v N : K) : K := ((((-1 : K)) + ((2 : K)*v^2*N^2) + ((-1 : K)*v^6*N^4))/(((1 : K)*v^4*N^2)))
def c43 (v N : K) : K := ((((2 : K)) + ((-3 : K)*v^2*N^2) + ((-2 : K)*v^4*N^2) + ((4 : K)*v^6*N^4) + ((-1 : K)*v^10*N^6))/(((-1 : K)*v^6*N^2)))
def c54 (v N : K) : K := ((((1 : K)) + ((-1 : K)*v^2*N^2) + ((-2 : K)*v^4*N^2) + ((2 : K)*v^6*N^4) + ((1 : K)*v^8*N^4) + ((-1 : K)*v^10*N^6))/(((-1 : K)*v^8*N^2)))
def upper (v N : K) : K := ((((-1 : K)*N^2) + ((2 : K)*v^2*N^2) + ((-1 : K)*v^2*N^4) + ((-1 : K)*v^4*N^2) + ((2 : K)*v^4*N^4) + ((-1 : K)*v^6*N^4))/(1-v^2*N^2))
def weight (v N Y : K) : K := c10 v N+c43 v N/(Y-1/v^2)+c54 v N/(Y-1/v^2)^2

def coefficients (v N : K) (i : Fin 55) : K :=
  if i=10 then c10 v N else if i=43 then c43 v N else if i=54 then c54 v N else 0

def primitive (v N Y : K) : Fin 11 → K := Pi.single 10 (Y-v^2*N^2)
def upperRow (v N : K) : Fin 11 → K := Pi.single 10 (upper v N)

private theorem shifted_self_ne (v Y : K) (hv : v ≠ 0) (hs : v^2*Y-1 ≠ 0) :
    Y-1/v^2 ≠ 0 := by
  intro hz
  have he := sub_eq_zero.mp hz
  apply hs
  rw [he]
  field_simp [hv]
  ring

private theorem denominator13_ne (v N Y : K) (hv : v ≠ 0) (hN : N ≠ 0)
    (hs : v^2*Y-1 ≠ 0) (hi : N^2-Y ≠ 0) :
    eval ![v,N,Y] originalDenominator13 ≠ 0 := by
  have he : eval ![v,N,Y] originalDenominator13 = v^2*N^2*(N^2-Y)*(v^2*Y-1)^2 := by
    simp [originalDenominator13,eval]
    ring
  rw [he]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hv) (pow_ne_zero 2 hN)) hi) (pow_ne_zero 2 hs)

theorem literal_strict (v N Y : K) (hv : v ≠ 0) (hN : N ≠ 0)
    (hs : v^2*Y-1 ≠ 0) (hi : N^2-Y ≠ 0) :
    weight v N Y=(v^2*Y-v^2*N^2)*originalValue v N Y 13-(Y-v^2*N^2) := by
  have hS := shifted_self_ne v Y hv hs
  have hD := denominator13_ne v N Y hv hN hs hi
  unfold weight c10 c43 c54 originalValue
  change _ = (v^2*Y-v^2*N^2)*(eval ![v,N,Y] originalNumerator13/eval ![v,N,Y] originalDenominator13)-(Y-v^2*N^2)
  field_simp [hS,hD,hv,hN,hs]
  simp [originalNumerator13,originalDenominator13,eval]
  ring

theorem literal_terminal (v N : K) (hv : v ≠ 0) (hN : N ≠ 0)
    (hs : v^2*N^2-1 ≠ 0) :
    weight v N (N^2)=upper v N-(N^2-v^2*N^2) := by
  have hS := shifted_self_ne v (N^2) hv hs
  have hC : 1-v^2*N^2 ≠ 0 := by
    rw [show 1-v^2*N^2= -(v^2*N^2-1) by ring]
    exact neg_ne_zero.mpr hs
  unfold weight c10 c43 c54 upper
  field_simp [hS,hC,hv,hN,hs]
  field_simp [hC]
  ring

theorem literal_row_strict (v N Y : K) (hv : v ≠ 0) (hN : N ≠ 0)
    (hs : v^2*Y-1 ≠ 0) (hi : N^2-Y ≠ 0) :
    Pi.single 10 (weight v N Y) =
      primitive v N (v^2*Y) ᵥ* originalMomentK11 v N Y - primitive v N Y := by
  classical
  rw [original_moment_matrix_binding]
  funext i
  simp only [primitive,Matrix.single_vecMul,Pi.sub_apply]
  fin_cases i <;>
    simp [originalK11,originalRowIds,rowIds10,Pi.single_apply,
      originalValue,originalNumerator,originalDenominator,
      originalNumerator0,originalDenominator0,eval]
  exact literal_strict v N Y hv hN hs hi

theorem literal_row_terminal (v N : K) (hv : v ≠ 0) (hN : N ≠ 0)
    (hs : v^2*N^2-1 ≠ 0) :
    Pi.single 10 (weight v N (N^2)) = upperRow v N - primitive v N (N^2) := by
  classical
  funext i
  by_cases hi : i=10
  · subst i
    simpa [upperRow,primitive] using literal_terminal v N hv hN hs
  · simp [upperRow,primitive,Pi.single_apply,hi]

theorem actual_moment_weight (n k : ℕ) :
    momentWeight n k (coefficients ActualMomentSource811.v (ActualMomentSource811.v^n)) =
      Pi.single 10 (weight ActualMomentSource811.v (ActualMomentSource811.v^n)
        ((ActualMomentSource811.v^k)^2)) := by
  classical
  funext i
  fin_cases i <;>
    simp [momentWeight,coefficients,ActualMomentSource811.bornShape,
      Fin.sum_univ_succ,finProdFinEquiv,Fin.divNat,Fin.modNat,Pi.single_apply,weight] <;>
    simp only [div_eq_mul_inv] <;> ring

/-- The tenth linear primitive of the exact source bank, on actual sources
at every natural color. This is independent of the target annihilator. -/
theorem actual_serialized_row (frame future : ActualMomentSource811.Profile) (n : ℕ) :
    dotProduct
      (sourceRow (coefficients ActualMomentSource811.v (ActualMomentSource811.v^n))
        (primitive ActualMomentSource811.v (ActualMomentSource811.v^n) 1)
        (upperRow ActualMomentSource811.v (ActualMomentSource811.v^n)))
      (ActualMomentSource811.source1319 frame future n)=0 := by
  letI := TerminalFirstFormalSource811.parameter_generic
  let v := ActualMomentSource811.v
  have hv : v ≠ 0 := Ore.QGeneric.ne_zero
  have hN : v^n ≠ 0 := pow_ne_zero _ hv
  have hl (k : ℕ) (hk : k<n) :
      momentWeight n k (coefficients v (v^n)) =
        primitive v (v^n) ((v^(k+1))^2) ᵥ*
          originalMomentK11 v (v^n) ((v^k)^2)-primitive v (v^n) ((v^k)^2) := by
    rw [actual_moment_weight]
    have h := ThirdSourceIndex811.regular_at v n 0 k hk
    have he : (v^(k+1))^2=v^2*(v^k)^2 := by rw [pow_succ]; ring
    rw [he]
    exact literal_row_strict v (v^n) ((v^k)^2) hv hN h.self h.interior
  have ht : momentWeight n n (coefficients v (v^n)) =
      upperRow v (v^n)-primitive v (v^n) ((v^n)^2) := by
    rw [actual_moment_weight]
    exact literal_row_terminal v (v^n) hv hN (ThirdEndpointSource811.original_shape_denominators v n n).2
  have hh := actual_serialized_primitive frame future n
    (coefficients v (v^n)) (fun k => primitive v (v^n) ((v^k)^2)) (upperRow v (v^n)) hl ht
  simpa only [pow_zero,one_pow] using hh

#print axioms literal_strict
#print axioms literal_terminal
#print axioms actual_serialized_row
end
end JonesRec.Holonomic.TargetClosureBornLinear10_811
