import JonesRec.Holonomic.TargetClosureBornLinear10_811
namespace JonesRec.Holonomic.TargetClosureBornZeroScalar811
open Born3SecondBinding811 ThirdEndpointSource811
open Recon.PolynomialCircuit
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 3000000
def c0 (v N : K) : K := ((((1 : K)) + ((-1 : K)*v^2))/(((-1 : K)*v^4*N^2)))
def c3 (v N : K) : K := ((((1 : K)) + ((-2 : K)*v^2*N^2) + ((2 : K)*v^6*N^4) + ((-1 : K)*v^8*N^4))/(((1 : K)*v^8*N^4)))
def c4 (v N : K) : K := ((((-1 : K)) + ((1 : K)*v^2*N^2) + ((2 : K)*v^4*N^2) + ((-2 : K)*v^6*N^4) + ((-1 : K)*v^8*N^4) + ((1 : K)*v^10*N^6))/(((-1 : K)*v^10*N^4)))
def upper (v N : K) : K := ((((1 : K)) + ((-2 : K)*v^2) + ((1 : K)*v^2*N^2) + ((1 : K)*v^4) + ((-2 : K)*v^4*N^2) + ((1 : K)*v^6*N^2))/(v^4*N^2*(1-v^2*N^2)))
def primitive (v N Y : K) : K := 1/Y-1/(v^2*N^2)
def weight (v N Y : K) : K := c0 v N+c3 v N/(Y-1/v^2)+c4 v N/(Y-1/v^2)^2

private theorem shifted_self_ne (v Y : K) (hv : v ≠ 0) (hs : v^2*Y-1 ≠ 0) :
    Y-1/v^2 ≠ 0 := by
  intro hz
  apply hs
  rw [sub_eq_zero.mp hz]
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

theorem literal_strict (v N Y : K) (hv : v ≠ 0) (hN : N ≠ 0) (hY : Y ≠ 0)
    (hs : v^2*Y-1 ≠ 0) (hi : N^2-Y ≠ 0) :
    weight v N Y=primitive v N (v^2*Y)*originalValue v N Y 13-primitive v N Y := by
  have hS := shifted_self_ne v Y hv hs
  have hD := denominator13_ne v N Y hv hN hs hi
  unfold weight c0 c3 c4 primitive originalValue
  change _ = (1/(v^2*Y)-1/(v^2*N^2))*(eval ![v,N,Y] originalNumerator13/eval ![v,N,Y] originalDenominator13)-(1/Y-1/(v^2*N^2))
  field_simp [hS,hD,hv,hN,hY,hs]
  simp [originalNumerator13,originalDenominator13,eval]
  ring

theorem literal_terminal (v N : K) (hv : v ≠ 0) (hN : N ≠ 0)
    (hs : v^2*N^2-1 ≠ 0) :
    weight v N (N^2)=upper v N-primitive v N (N^2) := by
  have hS := shifted_self_ne v (N^2) hv hs
  have hC : 1-v^2*N^2 ≠ 0 := by
    rw [show 1-v^2*N^2= -(v^2*N^2-1) by ring]
    exact neg_ne_zero.mpr hs
  unfold weight c0 c3 c4 upper primitive
  field_simp [hS,hC,hv,hN,hs]
  field_simp [hC,hv,hN]
  ring
#print axioms literal_strict
#print axioms literal_terminal

end
end JonesRec.Holonomic.TargetClosureBornZeroScalar811
