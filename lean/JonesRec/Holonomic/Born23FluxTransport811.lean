import JonesRec.Holonomic.Born23FluxFactors811
import JonesRec.Holonomic.Born23IncidentTelescope811

/-! Cancelled shifted fluxes for the actual joint-born finite source.
The terminal factor is reconstructed before substitution; no transport pole
is divided at the terminal index. -/
namespace JonesRec.Holonomic.Born23FluxTransport811
open Born23FluxFactors811 Born23Incident811 Born23IncidentTelescope811
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 3000000

def Ps (v N X : K) : K := -v^10*N^6+v^6*N^4*X+2*v^2*N^2-N^2-X
def Qs (v N X : K) : K :=
  -2*v^16*N^8+v^14*N^8+v^14*N^6*X+v^10*N^6+3*v^8*N^4-v^6*N^4*X-
    2*v^6*N^4-2*v^6*N^2*X+v^4*N^2*X-2*v^2*N^2+N^2+X

def dividedFlux (v N X : K) : Fin 3 → Fin 2 → K := ![
  ![-X^2*(v^2-1)^4*(v^10*N^4-1)/
      (v^6*(v^2*X-1)*(v^4*N^2-1)*(X-v^2*N^2)*(v^6*N^4-1)*(v^4*N^2*X-1)),
    -X^2*(v^2-1)^3*(X-N^2)*(v^10*N^4-1)/
      (N^2*v^6*(v^2*X-1)^2*(X-v^2*N^2)*(v^6*N^4-1)*(v^4*N^2*X-1))],
  ![0,-X^2*(v^2-1)^2*(X-N^2)*(v^10*N^4-1)^2*Ps v N X/
      (v^2*(v^2*X-1)^2*(X-v^2*N^2)^2*(v^6*N^4-1)^2*(v^4*N^2*X-1))],
  ![0,-X^2*(v^2-1)^2*(X-N^2)*(v^10*N^4-1)^2*Qs v N X/
      ((v^2*X-1)^2*(X-v^2*N^2)^2*(v^6*N^2-1)^2*(v^6*N^4-1)^2*(v^4*N^2*X-1))]]

theorem shifted_factor (v N X : K) (h : Regular v N X)
    (hlower : v^2*N^2-X ≠ 0) (r : Fin 3) (c : Fin 2) :
    flux v N (v^2*X) r c=RankFourPrimitive811.denominator v N X*dividedFlux v N X r c := by
  have hs : v^2*X-v^4*N^2 ≠ 0 := by
    rw [show v^2*X-v^4*N^2=-(v^2)*(v^2*N^2-X) by ring]
    exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ h.v_ne)) hlower
  have hl : X-v^2*N^2 ≠ 0 := by
    intro he
    apply hlower
    linear_combination -he
  have hm : -1+X*N^2*v^4 ≠ 0 := by
    intro he
    apply h.mixed
    linear_combination he
  have hr : r=0 ∨ r=1 ∨ r=2 := by omega
  have hc : c=0 ∨ c=1 := by omega
  rcases hr with rfl | rfl | rfl <;> rcases hc with rfl | rfl <;>
    simp only [flux,dividedFlux,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons,numeratorZeroZero,denominatorZeroZero,
      numeratorZeroOne,denominatorZeroOne,numeratorOneOne,denominatorOneOne,
      numeratorTwoOne,denominatorTwoOne,P,Q,Ps,Qs,RankFourPrimitive811.denominator]
  all_goals field_simp [hs,hl,hm,h.v_ne,h.N_ne,h.X_ne,h.self,h.mixed,h.color2,h.odd,h.color3,h.quantum]
  all_goals ring_nf
  all_goals field_simp [hm]
  all_goals ring

theorem terminal_second_zero (v N : K) (r : Fin 3) : dividedFlux v N (N^2) r 1=0 := by
  have hr : r=0 ∨ r=1 ∨ r=2 := by omega
  rcases hr with rfl | rfl | rfl <;> simp [dividedFlux]

def actualFlux (v : K) (n : ℕ) (r : Fin 3) (k : ℕ) : Fin 2 → K :=
  flux v (v^n) ((v^k)^2) r
def actualTerminal (v : K) (n : ℕ) (r : Fin 3) : Fin 2 → K :=
  dividedFlux v (v^n) ((v^n)^2) r

theorem actual_terminal_factor (v : K) [Ore.QGeneric v] (n : ℕ) (r : Fin 3) :
    actualFlux v n r (n+1)=fun i => ChannelFluxFace811.indexDenominator v n n*actualTerminal v n r i := by
  funext c
  unfold actualFlux actualTerminal
  rw [show (v^(n+1))^2=v^2*(v^n)^2 by rw [pow_succ]; ring,
    RankFourPrimitive811.denominator_at]
  exact shifted_factor v (v^n) ((v^n)^2) (regular_at v n n (by omega))
    (RankFourPrimitiveBinding811.lower_pole_ne v n n le_rfl) r c

/-- The actual finite flux reduces to its actual lower endpoint. The
terminal second coordinate is proved zero after the cancelled face is used. -/
theorem finite_actual_flux (v : K) [Ore.QGeneric v] (n : ℕ) (r : Fin 3) :
    (∑ k ∈ Finset.range (n+1), dotProduct
      (pullback v n (actualFlux v n r) (actualTerminal v n r) k) (weighted v n k))=
      -dotProduct (actualFlux v n r 0) (weighted v n 0) := by
  rw [finite_flux_lower_child v n _ _ (actual_terminal_factor v n r)]
  simp only [actualTerminal,terminal_second_zero,mul_zero,zero_mul,add_zero]

theorem actual_canonical_terminal_zero (v : K) [Ore.QGeneric v] (n : ℕ) (r : Fin 3) :
    dotProduct ((-actualTerminal v n r) ᵥ* Born23IncidentIndex811.matrixIndex v n n)
      (weighted v n n)=0 := by
  have hf := Born23IncidentIndex811.actual_index_face_child v n 0
    (actualFlux v n r (n+1)) (actualTerminal v n r) (actual_terminal_factor v n r)
  have hz : actualFlux v n r (n+1)=0 := by
    funext c
    unfold actualFlux
    rw [show (v^(n+1))^2=v^2*(v^n)^2 by rw [pow_succ]; ring]
    exact terminal_shift_zero v (v^n) r c
  simpa [hz,actualTerminal,terminal_second_zero] using hf.symm

#print axioms shifted_factor
#print axioms terminal_second_zero
#print axioms actual_terminal_factor
#print axioms finite_actual_flux
#print axioms actual_canonical_terminal_zero
end
end JonesRec.Holonomic.Born23FluxTransport811
