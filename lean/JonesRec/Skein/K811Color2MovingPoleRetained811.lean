import JonesRec.Skein.K811Color2MovingPoleFullReadout811
import JonesRec.Holonomic.FirstK2RankFour811

/-! Eliminate the squared first-axis pole into the original retained forty-four
coordinates, retaining the actual lower source and the born1 correction. -/
namespace JonesRec.Skein.K811Color2MovingPoleRetained811
open Holonomic Holonomic.ThirdEndpointSource811 Holonomic.FirstK2RankFour811
open Holonomic.RankFourPrimitive811 Holonomic.RankFourPrimitiveBinding811
open K811Color2FirstAxisMovingPoleProducts811 K811Color2MovingPoleFullReadout811
open Holonomic.Boundary13State811 (tailBits)
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 2000000

def retainedCoefficient (v N Y : K) : Fin 11 → K :=
  let a := savedCoefficient v N Y
  ![a 0,a 1,a 2,a 4,a 5,a 6,a 7,
    a 8-a 12*gConst v N,a 10,a 11-a 12*gSelf v N,-a 12*literalBirth v N]

def retainedLowerCoefficient (v N V : K) : Fin 2 → K :=
  ![-K811Color2FirstAxisMovingPoleLower811.lowerCoefficient v N V 0,
    -K811Color2FirstAxisMovingPoleLower811.lowerCoefficient v N V 1-
      savedCoefficient v N (V^2) 12*literalLower v N (V^2)]

private theorem eliminate (a x : Fin 13 → K) (g0 gs l b b0 b1 z0 z1 zb : K)
    (h3 : a 3=0) (h9 : a 9=0)
    (hs : g0*x 8+gs*x 11+x 12+l*z1+b*zb=0) :
    -(b0*z0+b1*z1)+(∑ i : Fin 13, a i*x i) =
      (∑ j : Fin 11,
        (![a 0,a 1,a 2,a 4,a 5,a 6,a 7,a 8-a 12*g0,a 10,a 11-a 12*gs,-a 12*b] : Fin 11 → K) j *
        (![x 0,x 1,x 2,x 4,x 5,x 6,x 7,x 8,x 10,x 11,zb] : Fin 11 → K) j) +
      (-b0*z0+(-b1-a 12*l)*z1) := by
  simp only [Fin.sum_univ_succ,Matrix.cons_val_zero,Matrix.cons_val_succ,
    Fin.sum_univ_zero,add_zero]
  linear_combination (norm := ring!) a 12*hs+x 3*h3+x 9*h9

/-- The already proved literal thirteen-shape chart is the physical basis
used by the new full-box readout at every nonnegative first index. -/
theorem actual_full_volume (v : K) [Ore.QGeneric v]
    (n k2 k3 : ℕ) (i : Fin 13) (t : Fin 4) :
    (∑ k ∈ Finset.range (n+1), Boundary13State811.state v n k k2 k3 (i,t)) =
      fullVolume v n k2 k3 i t := by
  unfold fullVolume Boundary13State811.state
  simp_rw [FirstK2CoefficientRecipes811.shape13_at]

/-- Exact reduction of this moving-pole row into the actual retained source.
The eliminated squared pole contributes both born1 and lower corrections. -/
theorem actual_retained_balance (v : K) [Ore.QGeneric v]
    (n k2 k3 : ℕ) (h2 : k2≤n) (t : Fin 4) :
    -(∑ r : Fin 2,
      K811Color2FirstAxisMovingPoleLower811.lowerCoefficient v (v^n) (v^k2) r *
        solverReduced v n k2 k3 (r,tailBits t)) +
    (∑ i : Fin 13, savedCoefficient v (v^n) ((v^k2)^2) i *
      (∑ k ∈ Finset.range (n+1), Boundary13State811.state v n k k2 k3 (i,t))) =
    (∑ j : Fin 11, retainedCoefficient v (v^n) ((v^k2)^2) j * source44 v n k2 k3 (j,t)) +
      ∑ r : Fin 2, retainedLowerCoefficient v (v^n) (v^k2) r *
        solverReduced v n k2 k3 (r,tailBits t) := by
  have h3 : savedCoefficient v (v^n) ((v^k2)^2) 3=0 := by
    simp [savedCoefficient,coefficientNumerator3,coefficientDenominator3]
  have h9 : savedCoefficient v (v^n) ((v^k2)^2) 9=0 := by
    simp [savedCoefficient,coefficientNumerator9,coefficientDenominator9]
  have hw : (fun j : Fin 11 => source44 v n k2 k3 (j,t)) =
      ![fullVolume v n k2 k3 0 t,fullVolume v n k2 k3 1 t,fullVolume v n k2 k3 2 t,
        fullVolume v n k2 k3 4 t,fullVolume v n k2 k3 5 t,fullVolume v n k2 k3 6 t,
        fullVolume v n k2 k3 7 t,fullVolume v n k2 k3 8 t,fullVolume v n k2 k3 10 t,
        fullVolume v n k2 k3 11 t,birth1 v n k2 k3 (tailBits t)] := by
    funext j
    fin_cases j <;> rfl
  simp_rw [actual_full_volume,congrFun hw]
  simpa only [retainedCoefficient,retainedLowerCoefficient,Fin.sum_univ_two,
    Matrix.cons_val_zero,Matrix.cons_val_one] using
    eliminate (savedCoefficient v (v^n) ((v^k2)^2)) (fun i => fullVolume v n k2 k3 i t)
      (gConst v (v^n)) (gSelf v (v^n)) (literalLower v (v^n) ((v^k2)^2))
      (literalBirth v (v^n))
      (K811Color2FirstAxisMovingPoleLower811.lowerCoefficient v (v^n) (v^k2) 0)
      (K811Color2FirstAxisMovingPoleLower811.lowerCoefficient v (v^n) (v^k2) 1)
      (solverReduced v n k2 k3 (0,tailBits t)) (solverReduced v n k2 k3 (1,tailBits t))
      (birth1 v n k2 k3 (tailBits t)) h3 h9 (actual_source_constraint v n k2 k3 h2 t)

/-- Actual old-box physical contribution in the retained 44 and lower 8
coordinates. No lower term is discarded by quotient reduction. -/
theorem actual_retained_readout (v : K) [Ore.QGeneric v]
    (n k2 k3 : ℕ) (h2 : k2≤n) (h3 : k3≤n) :
    (∑ k ∈ Finset.range (n+1),
      (TwistedSource811.scale v (n+1)*ChannelNetwork811.term v (n+1) k k2 k3) /
        ((v^k)^2-1/(v^6*(v^n)^2))) =
    FirstAxisColorOne811.remainingColor v (v^n) ((v^k2)^2) ((v^k3)^2) *
      ∑ t : Fin 4,
        ((∑ j : Fin 11, retainedCoefficient v (v^n) ((v^k2)^2) j * source44 v n k2 k3 (j,t)) +
          ∑ r : Fin 2, retainedLowerCoefficient v (v^n) (v^k2) r *
            solverReduced v n k2 k3 (r,tailBits t)) := by
  rw [actual_full_moving_pole_readout v n k2 k3 h2 h3]
  simp_rw [actual_retained_balance v n k2 k3 h2]

#print axioms actual_full_volume
#print axioms actual_retained_balance
#print axioms actual_retained_readout
end
end JonesRec.Skein.K811Color2MovingPoleRetained811
