import JonesRec.Holonomic.RankFourPrimitive811

/-! Literal coefficient and basis binding for the endpoint-safe source primitive.
The expanded numerators and denominators retain the portable JSON expressions. -/
namespace JonesRec.Holonomic.RankFourPrimitiveBinding811
open QSeries QSeries.RacahNewton RankFourPrimitive811
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 2000000

def lowerDen (v N Y : K) : K :=
  -v^12*N^6+v^10*N^6+v^10*N^4*Y-v^8*N^4*Y+2*v^8*N^4-2*v^6*N^4-
    2*v^6*N^2*Y+2*v^4*N^2*Y-v^4*N^2+v^2*N^2+v^2*Y-Y

def literalLower (v N Y : K) : K :=
  (-v^18*N^8+2*v^12*N^4-v^6)/lowerDen v N Y

def literalBirth (v N : K) : K :=
  (-v^11*N^4+v^9*N^4)/literalDen v N

theorem lower_den_factor (v N Y : K) :
    lowerDen v N Y = -(v^2-1)*(v^4*N^2-1)^2*(v^2*N^2-Y) := by
  unfold lowerDen
  ring

theorem lower_match (v N V : K) (h : Regular v N (V^2))
    (hp : v^2*N^2-V^2 ≠ 0) :
    lowerCoefficient v N V = literalLower v N (V^2) := by
  have hv : V ≠ 0 := fun hz => h.X_ne (by simp [hz])
  unfold lowerCoefficient fluxCoefficient C RankFourPrimitive811.common LowerFaceState811.negativeRatio Q literalLower
  rw [lower_den_factor]
  simp only [zpow_neg,zpow_ofNat]
  field_simp [h.v_ne,h.N_ne,hv,h.quantum,h.color1,h.color2,hp]
  ring

theorem birth_match (v : K) [Ore.QGeneric v] (n : ℕ) :
    birthCoefficient v n = literalBirth v (v^n) := by
  have hv : v ≠ 0 := Ore.QGeneric.ne_zero
  have h := regular_lattice v n n
  have h1 := TwistedChannel.qn_sum_nat v hv n 0 1
  have h2 := TwistedChannel.qn_sum_nat v hv n n 2
  simp only [Nat.cast_zero,add_zero,zpow_one,pow_zero,mul_one] at h1 h2
  unfold birthCoefficient
  rw [h1,show 2*(n:ℤ)+2=(n:ℤ)+n+2 by ring,h2]
  unfold dividedFlux C RankFourPrimitive811.common literalBirth
  rw [literal_denominator]
  unfold RankFourPrimitive811.common
  unfold Q
  simp only [zpow_ofNat]
  field_simp [hv,h.N_ne,h.quantum,h.color1,h.color2,h.mixed]
  ring_nf
  have hm : -1+v^4*v^(n*4) ≠ 0 := by
    convert h.mixed using 1 <;> ring
  field_simp [hm]
  ring

def T (v : K) (n : ℕ) : K := v^((2:ℤ)*n^2+4*n)
def solverBasis (v : K) (n : ℕ) : Fin 2 → K := ![1,T v n]
def basisChange (v : K) : Matrix (Fin 2) (Fin 2) K := !![0,v;1,0]

theorem zeta_eq (v : K) (hv : v ≠ 0) (n : ℕ) :
    LowerFaceState811.zeta v n = v*T v n := by
  unfold LowerFaceState811.zeta T
  rw [show (2:ℤ)*(n+1)^2-1=1+(2*n^2+4*n) by ring,zpow_add₀ hv,zpow_one]

theorem basis_change (v : K) (hv : v ≠ 0) (n : ℕ) :
    LowerFaceState811.positiveBasis v n = (basisChange v).mulVec (solverBasis v n) := by
  ext i
  fin_cases i <;> simp [LowerFaceState811.positiveBasis,basisChange,solverBasis,
    Matrix.mulVec,Fin.sum_univ_two,zeta_eq v hv n]

theorem lower_pole_ne (v : K) [Ore.QGeneric v] (n k : ℕ) (hk : k ≤ n) :
    v^2*(v^n)^2-(v^k)^2 ≠ 0 := by
  apply sub_ne_zero.mpr
  intro h
  have he : v^(2+n*2)=v^(k*2) := by simpa only [pow_add,pow_mul] using h
  have hi := Ore.qpow_injective v he
  omega

theorem original_denominators (v : K) [Ore.QGeneric v] (n k : ℕ) (hk : k ≤ n) :
    lowerDen v (v^n) ((v^k)^2) ≠ 0 ∧ literalDen v (v^n) ≠ 0 := by
  have h := regular_lattice v n k
  refine ⟨?_,(original_guards v (v^n) ((v^k)^2) h).1⟩
  rw [lower_den_factor]
  exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr h.quantum) (pow_ne_zero _ h.color2))
    (lower_pole_ne v n k hk)

def solverReduced (v : K) (n k2 k3 : ℕ) (c : LowerFaceState811.ReducedCoordinate) : K :=
  WeightedChannelState811.scalar v n 0 k2 k3*LowerFaceState811.negativeClosed v n k2*
    solverBasis v n c.1*LowerFaceState811.tail v n k2 k3 c.2

theorem lowerT_eq (v : K) [Ore.QGeneric v] (n k2 k3 : ℕ) (t : TailCoordinate) :
    lowerT v n k2 k3 t = solverReduced v n k2 k3 (1,t) := by
  have hv : v ≠ 0 := Ore.QGeneric.ne_zero
  unfold lowerT LowerFaceState811.reduced LowerFaceState811.positiveBasis solverReduced solverBasis
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one,zeta_eq v hv n]
  field_simp [hv]

theorem literal_source_constraint (v : K) [Ore.QGeneric v] (n k2 k3 : ℕ)
    (h2 : k2 ≤ n) (t : TailCoordinate) :
    (∑ k ∈ Finset.range (n+1), shape v (v^n) ((v^k)^2)*joint v n k k2 k3 t) +
      literalLower v (v^n) ((v^k2)^2)*solverReduced v n k2 k3 (1,t) +
      literalBirth v (v^n)*birth1 v n k2 k3 t = 0 := by
  have h := actual_source_constraint v n k2 k3 h2 t
  rw [lower_match v (v^n) (v^k2) (regular_lattice v n k2) (lower_pole_ne v n k2 h2),
    lowerT_eq,birth_match] at h
  exact h

#print axioms literal_source_constraint
#print axioms original_denominators
#print axioms lower_match
#print axioms birth_match
#print axioms basis_change
end
end JonesRec.Holonomic.RankFourPrimitiveBinding811
