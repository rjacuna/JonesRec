import JonesRec.Skein.K811Color2FirstAxisVectorTransport811
import JonesRec.Holonomic.Boundary13State811
/-! Complete saved basis, bundle SHA256 90f758921a08bd2895ad7765eaab4dcd63d9f759f05f9482563bbc867523a5b4. -/
namespace JonesRec.Skein.K811Color2FirstAxisSavedBasis811
open Holonomic.Boundary13State811 (tailBits incident shape)
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 2000000
set_option maxRecDepth 100000
def literal0 (v N X Y : K) : K := ((1 : K)) / ((1 : K))
def literal1 (v N X Y : K) : K := ((0 : K)) / ((1 : K))
def literal2 (v N X Y : K) : K := ((1 : K) * v^4 * N^2) / ((-1 : K) + (1 : K) * v^4 * N^2 * X^1)
def literal3 (v N X Y : K) : K := ((1 : K) * X^1) / ((1 : K))
def literal4 (v N X Y : K) : K := ((1 : K) * v^2) / ((-1 : K) + (1 : K) * v^2 * X^1)
def literal5 (v N X Y : K) : K := ((1 : K) * v^4) / ((1 : K) + (-2 : K) * v^2 * X^1 + (1 : K) * v^4 * X^2)
def savedBasis (v N X Y : K) : Matrix (Fin 13) (Fin 4) K := ![![literal0 v N X Y, literal1 v N X Y, literal1 v N X Y, literal1 v N X Y], ![literal2 v N X Y, literal1 v N X Y, literal1 v N X Y, literal1 v N X Y], ![literal1 v N X Y, literal0 v N X Y, literal1 v N X Y, literal1 v N X Y], ![literal1 v N X Y, literal3 v N X Y, literal1 v N X Y, literal1 v N X Y], ![literal1 v N X Y, literal2 v N X Y, literal1 v N X Y, literal1 v N X Y], ![literal1 v N X Y, literal1 v N X Y, literal0 v N X Y, literal1 v N X Y], ![literal1 v N X Y, literal1 v N X Y, literal2 v N X Y, literal1 v N X Y], ![literal1 v N X Y, literal1 v N X Y, literal4 v N X Y, literal1 v N X Y], ![literal1 v N X Y, literal1 v N X Y, literal1 v N X Y, literal0 v N X Y], ![literal1 v N X Y, literal1 v N X Y, literal1 v N X Y, literal3 v N X Y], ![literal1 v N X Y, literal1 v N X Y, literal1 v N X Y, literal2 v N X Y], ![literal1 v N X Y, literal1 v N X Y, literal1 v N X Y, literal4 v N X Y], ![literal1 v N X Y, literal1 v N X Y, literal1 v N X Y, literal5 v N X Y]]
private theorem inverse_shape (A X : K) (hA : A ≠ 0) :
    A/(-1+A*X) = 1/(X-1/A) := by
  calc
    A/(-1+A*X) = 1/((-1+A*X)/A) := by simp only [one_div,inv_div]
    _ = _ := by congr 1; field_simp [hA]; ring
theorem saved_basis_alias (v N X Y : K) (hv : v ≠ 0) (hN : N ≠ 0)
    (i : Fin 13) (j : Fin 4) :
    savedBasis v N X Y i j = if tailBits j = incident i then shape v N X i else 0 := by
  have hp : literal2 v N X Y = 1/(X-1/(v^4*N^2)) := by
    simpa [literal2] using inverse_shape (v^4*N^2) X
      (mul_ne_zero (pow_ne_zero _ hv) (pow_ne_zero _ hN))
  have hs : literal4 v N X Y = 1/(X-1/v^2) := by
    simpa [literal4] using inverse_shape (v^2) X (pow_ne_zero _ hv)
  have hsq : literal5 v N X Y = 1/(X-1/v^2)^2 := by
    have he : (1 : K) + (-2 : K)*v^2*X + v^4*X^2 = (-1+v^2*X)^2 := by ring
    have hn : v^4 = (v^2)^2 := by ring
    unfold literal5
    simp only [one_mul,pow_one]
    rw [he,hn,← div_pow,inverse_shape (v^2) X (pow_ne_zero _ hv)]
    simp only [div_pow,one_pow]
  fin_cases i <;> fin_cases j <;>
    simp [savedBasis,tailBits,incident,shape,literal0,literal1,literal3,hp,hs,hsq]
theorem actual_saved_basis (v : K) [Ore.QGeneric v] (n k1 k2 : ℕ)
    (i : Fin 13) (j : Fin 4) :
    savedBasis v (v^n) ((v^k1)^2) ((v^k2)^2) i j =
      if tailBits j = incident i then shape v (v^n) ((v^k1)^2) i else 0 := by
  exact saved_basis_alias _ _ _ _ Ore.QGeneric.ne_zero
    (pow_ne_zero _ Ore.QGeneric.ne_zero) i j
/-- Every saved basis row contracts the actual four first-pair coordinates
to its genuine weighted boundary13 source, without a transition premise. -/
theorem actual_saved_basis_state (v : K) [Ore.QGeneric v] (n k1 k2 k3 : ℕ)
    (i : Fin 13) (t : Fin 4) :
    (∑ j : Fin 4, savedBasis v (v^n) ((v^k1)^2) ((v^k2)^2) i j *
      Holonomic.WeightedChannelState811.state v n k1 k2 k3
        (Holonomic.FirstAxisSourceRow811.coord
          (tailBits j).1 (tailBits j).2 (tailBits t).1 (tailBits t).2)) =
      Holonomic.Boundary13State811.state v n k1 k2 k3 (i,t) := by
  simp_rw [actual_saved_basis v n k1 k2]
  fin_cases i <;> simp [Fin.sum_univ_succ,tailBits,incident,
    Holonomic.Boundary13State811.state,Holonomic.Boundary13State811.coordinate,
    Holonomic.FirstAxisSourceRow811.coord]
#print axioms saved_basis_alias
#print axioms actual_saved_basis
#print axioms actual_saved_basis_state
end
end JonesRec.Skein.K811Color2FirstAxisSavedBasis811
