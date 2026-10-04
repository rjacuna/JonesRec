import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
namespace JonesRec.Holonomic.ThirdSourceTensorUnitWeight99Cancellation811
variable {K : Type*} [Field K]
set_option maxHeartbeats 500000
theorem cancel_product (v N Y s m u H t : K)
    (hv : v≠0) (hN : N≠0) (hY : Y≠0) (hs : s≠0) (hm : m≠0) (hu : u≠0) :
    (-(v*N^2*Y*u^2*H)/(v^2*Y*N^2*(s^2*m))) *
      (t*m/(N^2*Y*v*u^2)) = -H*t/(v^2*N^2*Y*s^2) := by
  field_simp [hv,hN,hY,hs,hm,hu] <;> ring

theorem finish (v N Y s H t L : K)
    (hv : v≠0) (hN : N≠0) (hY : Y≠0) (hs : s≠0)
    (hH : H+s^2=v^2*Y*L) (ht : t=v^2*N^2-Y) :
    -H*t/(v^2*N^2*Y*s^2) - (1/Y-1/(v^2*N^2)) = -t*L/(N^2*s^2) := by
  subst t
  have hc : v^2*N^2≠0 := mul_ne_zero (pow_ne_zero _ hv) (pow_ne_zero _ hN)
  have he : Y*(v^2*N^2)≠0 := mul_ne_zero hY hc
  have hn : v^2*N^2*Y*s^2≠0 := by
    repeat' first | apply mul_ne_zero | apply pow_ne_zero | exact hv | exact hN | exact hY | exact hs
  have hr : N^2*s^2≠0 := mul_ne_zero (pow_ne_zero _ hN) (pow_ne_zero _ hs)
  rw [div_sub_div 1 1 hY hc,div_sub_div _ _ hn he]
  apply (div_eq_div_iff (mul_ne_zero hn he) hr).2
  linear_combination -(v^2*N^2-Y)*(Y*v^2*N^2)*(N^2*s^2)*hH
theorem cancel_direct (v N Y s m u t : K)
    (hv : v≠0) (hN : N≠0) (hY : Y≠0) (hs : s≠0) (hm : m≠0) (hu : u≠0) :
    (-Y*u^4/(v^2*s^2*m))*(-v^3*s/u^2)*(t*m/(N^2*Y*v*u^2)) = t/(N^2*s) := by
  field_simp [hv,hN,hY,hs,hm,hu] <;> ring
#print axioms cancel_direct

#print axioms cancel_product
#print axioms finish
end JonesRec.Holonomic.ThirdSourceTensorUnitWeight99Cancellation811
