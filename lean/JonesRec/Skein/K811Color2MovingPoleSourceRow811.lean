import JonesRec.Skein.K811Color2MovingPoleRetained811
import JonesRec.Holonomic.PhysicalFirstBorn811

/-! Complete physical first-index moving-pole sum in the actual retained
source44 plus lower8. The created k1=n+1 face is a proved born1 contraction. -/
namespace JonesRec.Skein.K811Color2MovingPoleSourceRow811
open Holonomic Holonomic.ThirdEndpointSource811 Holonomic.RankFourPrimitive811
open Holonomic.RankFourPrimitiveBinding811 K811Color2MovingPoleRetained811
open Holonomic.Boundary13State811 (tailBits)
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]

def bornCoefficient (v : K) (n k2 k3 : ℕ) : K :=
  PhysicalFirstBorn811.faceCoefficient v n k2 k3 /
    ((v^(n+1))^2-1/(v^6*(v^n)^2))

theorem created_denominator_ne (v : K) [Ore.QGeneric v] (n : ℕ) :
    (v^(n+1))^2-1/(v^6*(v^n)^2) ≠ 0 := by
  rw [show (v^(n+1))^2 = v^(2*(n+1)) by rw [← pow_mul, Nat.mul_comm]]
  exact ChannelPoleRegularity.negative_denominator_ne v n (n+1) 3 (by omega)

theorem actual_created_moving_pole (v : K) [Ore.QGeneric v]
    (n k2 k3 : ℕ) (h2 : k2≤n) (h3 : k3≤n) :
    (TwistedSource811.scale v (n+1)*ChannelNetwork811.term v (n+1) (n+1) k2 k3) /
      ((v^(n+1))^2-1/(v^6*(v^n)^2)) =
    bornCoefficient v n k2 k3 * ∑ t : Fin 4, birth1 v n k2 k3 (tailBits t) := by
  rw [PhysicalFirstBorn811.actual_created_children v n k2 k3 h2 h3]
  simp only [bornCoefficient,div_eq_mul_inv]
  ring

def sourceRow44 (v : K) (n k2 k3 : ℕ) (it : Fin 11 × Fin 4) : K :=
  FirstAxisColorOne811.remainingColor v (v^n) ((v^k2)^2) ((v^k3)^2) *
    retainedCoefficient v (v^n) ((v^k2)^2) it.1 +
      if it.1=10 then bornCoefficient v n k2 k3 else 0

def lowerSource8 (v : K) (n k2 k3 : ℕ) (rt : Fin 2 × Fin 4) : K :=
  solverReduced v n k2 k3 (rt.1,tailBits rt.2)

def lowerRow8 (v : K) (n k2 k3 : ℕ) (rt : Fin 2 × Fin 4) : K :=
  FirstAxisColorOne811.remainingColor v (v^n) ((v^k2)^2) ((v^k3)^2) *
    retainedLowerCoefficient v (v^n) (v^k2) rt.1

theorem source_rows_readout (v : K) (n k2 k3 : ℕ) :
    dotProduct (sourceRow44 v n k2 k3) (source44 v n k2 k3) +
      dotProduct (lowerRow8 v n k2 k3) (lowerSource8 v n k2 k3) =
    FirstAxisColorOne811.remainingColor v (v^n) ((v^k2)^2) ((v^k3)^2) *
      (∑ t : Fin 4,
        ((∑ j : Fin 11, retainedCoefficient v (v^n) ((v^k2)^2) j * source44 v n k2 k3 (j,t)) +
          ∑ r : Fin 2, retainedLowerCoefficient v (v^n) (v^k2) r *
            solverReduced v n k2 k3 (r,tailBits t))) +
      bornCoefficient v n k2 k3 * ∑ t : Fin 4, birth1 v n k2 k3 (tailBits t) := by
  let R := FirstAxisColorOne811.remainingColor v (v^n) ((v^k2)^2) ((v^k3)^2)
  have hm : (∑ j : Fin 11, ∑ t : Fin 4,
      R*retainedCoefficient v (v^n) ((v^k2)^2) j*source44 v n k2 k3 (j,t)) =
      R*∑ t : Fin 4, ∑ j : Fin 11,
        retainedCoefficient v (v^n) ((v^k2)^2) j*source44 v n k2 k3 (j,t) := by
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum,mul_assoc]
  have hl : (∑ r : Fin 2, ∑ t : Fin 4,
      R*retainedLowerCoefficient v (v^n) (v^k2) r*solverReduced v n k2 k3 (r,tailBits t)) =
      R*∑ t : Fin 4, ∑ r : Fin 2,
        retainedLowerCoefficient v (v^n) (v^k2) r*solverReduced v n k2 k3 (r,tailBits t) := by
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum,mul_assoc]
  have hb : (∑ j : Fin 11, ∑ t : Fin 4,
      (if j=10 then bornCoefficient v n k2 k3 else 0)*source44 v n k2 k3 (j,t)) =
      bornCoefficient v n k2 k3*∑ t : Fin 4, birth1 v n k2 k3 (tailBits t) := by
    rw [Finset.sum_comm]
    simp only [ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    rw [Finset.mul_sum]
    rfl
  simp only [sourceRow44,lowerRow8,lowerSource8,dotProduct,Fintype.sum_prod_type,
    add_mul,Finset.sum_add_distrib]
  change ((_)+(_))+(_) = _
  rw [hm,hb,hl]
  simp only [Finset.sum_add_distrib,mul_add]
  ring

/-- Complete first-index physical moving-pole contribution, including the
newly created index. All forty-four retained and eight lower coordinates have
their actual finite-source meaning. -/
theorem actual_complete_first_readout (v : K) [Ore.QGeneric v]
    (n k2 k3 : ℕ) (h2 : k2≤n) (h3 : k3≤n) :
    (∑ k ∈ Finset.range (n+2),
      (TwistedSource811.scale v (n+1)*ChannelNetwork811.term v (n+1) k k2 k3) /
        ((v^k)^2-1/(v^6*(v^n)^2))) =
    dotProduct (sourceRow44 v n k2 k3) (source44 v n k2 k3) +
      dotProduct (lowerRow8 v n k2 k3) (lowerSource8 v n k2 k3) := by
  rw [source_rows_readout,show n+2=(n+1)+1 by omega,Finset.sum_range_succ,
    actual_retained_readout v n k2 k3 h2 h3,actual_created_moving_pole v n k2 k3 h2 h3]

#print axioms created_denominator_ne
#print axioms actual_created_moving_pole
#print axioms source_rows_readout
#print axioms actual_complete_first_readout
end
end JonesRec.Skein.K811Color2MovingPoleSourceRow811
