import JonesRec.Holonomic.FirstK2Lower811

/-! Actual elimination of the original first rank-four row. Both retained
volume coefficients and the genuine born1 child remain in the reduced row. -/
namespace JonesRec.Holonomic.FirstK2RankFour811
open QSeries FirstK2CoefficientRecipes811 RankFourPrimitive811 RankFourPrimitiveBinding811
open ThirdEndpointSource811 FirstK2Lower811
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 3000000

def fullVolume (v : K) (n k2 k3 : ℕ) (i : Fin 13) (t : Fin 4) : K :=
  ∑ k1 ∈ Finset.range (n+1), shape13 v (v^n) ((v^k1)^2) i*
    WeightedChannelState811.state v n k1 k2 k3 (Boundary13State811.coordinate i t)

theorem retained_volume (v : K) (n k2 k3 : ℕ) (i : Fin 10) (t : Fin 4) :
    fullVolume v n k2 k3 (originalIncident i) t=source44Volume v n k2 k3 i t := by
  fin_cases i <;> rfl

theorem rank_integrand (v : K) [Ore.QGeneric v] (n k1 k2 k3 : ℕ) (t : Fin 4) :
    shape v (v^n) ((v^k1)^2)*joint v n k1 k2 k3 (Boundary13State811.tailBits t)=
    gConst v (v^n)*shape13 v (v^n) ((v^k1)^2) 8*
      WeightedChannelState811.state v n k1 k2 k3 (Boundary13State811.coordinate 8 t)+
    gSelf v (v^n)*shape13 v (v^n) ((v^k1)^2) 11*
      WeightedChannelState811.state v n k1 k2 k3 (Boundary13State811.coordinate 11 t)+
    shape13 v (v^n) ((v^k1)^2) 12*
      WeightedChannelState811.state v n k1 k2 k3 (Boundary13State811.coordinate 12 t) := by
  have h := regular_lattice v n k1
  have hp := (original_guards v (v^n) ((v^k1)^2) h).2.2
  change (gConst v (v^n)+gSelf v (v^n)/((v^k1)^2-v^(-2 : ℤ))+
      1/((v^k1)^2-v^(-2 : ℤ))^2)*joint v n k1 k2 k3 (Boundary13State811.tailBits t)=
    gConst v (v^n)*1*joint v n k1 k2 k3 (Boundary13State811.tailBits t)+
    gSelf v (v^n)*(v^2/(v^2*(v^k1)^2-1))*joint v n k1 k2 k3 (Boundary13State811.tailBits t)+
    (v^4/(v^2*(v^k1)^2-1)^2)*joint v n k1 k2 k3 (Boundary13State811.tailBits t)
  have hf : (v^k1)^2-v^(-2 : ℤ)=(v^2*(v^k1)^2-1)/v^2 := by
    simp only [zpow_neg,zpow_ofNat]
    field_simp [h.v_ne]
  rw [hf]
  field_simp [h.v_ne,h.self] <;> ring

theorem actual_source_constraint (v : K) [Ore.QGeneric v] (n k2 k3 : ℕ)
    (h2 : k2 ≤ n) (t : Fin 4) :
    gConst v (v^n)*fullVolume v n k2 k3 8 t+
      gSelf v (v^n)*fullVolume v n k2 k3 11 t+fullVolume v n k2 k3 12 t+
      literalLower v (v^n) ((v^k2)^2)*solverReduced v n k2 k3 (1,Boundary13State811.tailBits t)+
      literalBirth v (v^n)*birth1 v n k2 k3 (Boundary13State811.tailBits t)=0 := by
  have hs := literal_source_constraint v n k2 k3 h2 (Boundary13State811.tailBits t)
  have he : (∑ k1 ∈ Finset.range (n+1), shape v (v^n) ((v^k1)^2)*
      joint v n k1 k2 k3 (Boundary13State811.tailBits t))=
      gConst v (v^n)*fullVolume v n k2 k3 8 t+
      gSelf v (v^n)*fullVolume v n k2 k3 11 t+fullVolume v n k2 k3 12 t := by
    unfold fullVolume
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k1 _
    simpa only [mul_assoc] using rank_integrand v n k1 k2 k3 t
  rw [he] at hs
  exact hs

def reducedCoefficients (v N Y : K) (r : Fin 2) : Fin 11 → K :=
  let a := coefficientMatrix v N Y r
  ![a 0,a 1,a 2,a 4,a 5,a 6,a 7,
    a 8-a 12*gConst v N,a 10,a 11-a 12*gSelf v N,-a 12*literalBirth v N]

theorem actual_rank4_elimination (v : K) [Ore.QGeneric v] (n k2 k3 : ℕ)
    (h2 : k2 ≤ n) (r : Fin 2) (t : Fin 4) :
    (∑ i : Fin 13, coefficientMatrix v (v^n) ((v^k2)^2) r i*fullVolume v n k2 k3 i t)+
      coefficientMatrix v (v^n) ((v^k2)^2) r 12*literalLower v (v^n) ((v^k2)^2)*
        solverReduced v n k2 k3 (1,Boundary13State811.tailBits t)=
    ∑ j : Fin 11, reducedCoefficients v (v^n) ((v^k2)^2) r j*source44 v n k2 k3 (j,t) := by
  have hs := actual_source_constraint v n k2 k3 h2 t
  have h3 : coefficientMatrix v (v^n) ((v^k2)^2) r 3=0 := by fin_cases r <;> rfl
  have h9 : coefficientMatrix v (v^n) ((v^k2)^2) r 9=0 := by fin_cases r <;> rfl
  have hw : (fun j : Fin 11 => source44 v n k2 k3 (j,t))=
      ![fullVolume v n k2 k3 0 t,fullVolume v n k2 k3 1 t,fullVolume v n k2 k3 2 t,
        fullVolume v n k2 k3 4 t,fullVolume v n k2 k3 5 t,fullVolume v n k2 k3 6 t,
        fullVolume v n k2 k3 7 t,fullVolume v n k2 k3 8 t,fullVolume v n k2 k3 10 t,
        fullVolume v n k2 k3 11 t,birth1 v n k2 k3 (Boundary13State811.tailBits t)] := by
    funext j
    fin_cases j <;> rfl
  simp_rw [congrFun hw]
  simp only [Fin.sum_univ_succ,reducedCoefficients,Matrix.cons_val_zero,Matrix.cons_val_succ,
    Fin.sum_univ_zero,add_zero]
  change coefficientMatrix v (v^n) ((v^k2)^2) r 0*fullVolume v n k2 k3 0 t+(coefficientMatrix v (v^n) ((v^k2)^2) r 1*fullVolume v n k2 k3 1 t+(coefficientMatrix v (v^n) ((v^k2)^2) r 2*fullVolume v n k2 k3 2 t+(coefficientMatrix v (v^n) ((v^k2)^2) r 3*fullVolume v n k2 k3 3 t+(coefficientMatrix v (v^n) ((v^k2)^2) r 4*fullVolume v n k2 k3 4 t+(coefficientMatrix v (v^n) ((v^k2)^2) r 5*fullVolume v n k2 k3 5 t+(coefficientMatrix v (v^n) ((v^k2)^2) r 6*fullVolume v n k2 k3 6 t+(coefficientMatrix v (v^n) ((v^k2)^2) r 7*fullVolume v n k2 k3 7 t+(coefficientMatrix v (v^n) ((v^k2)^2) r 8*fullVolume v n k2 k3 8 t+(coefficientMatrix v (v^n) ((v^k2)^2) r 9*fullVolume v n k2 k3 9 t+(coefficientMatrix v (v^n) ((v^k2)^2) r 10*fullVolume v n k2 k3 10 t+(coefficientMatrix v (v^n) ((v^k2)^2) r 11*fullVolume v n k2 k3 11 t+(coefficientMatrix v (v^n) ((v^k2)^2) r 12*fullVolume v n k2 k3 12 t))))))))))))+coefficientMatrix v (v^n) ((v^k2)^2) r 12*literalLower v (v^n) ((v^k2)^2)*solverReduced v n k2 k3 (1,Boundary13State811.tailBits t)=
    coefficientMatrix v (v^n) ((v^k2)^2) r 0*fullVolume v n k2 k3 0 t+(coefficientMatrix v (v^n) ((v^k2)^2) r 1*fullVolume v n k2 k3 1 t+(coefficientMatrix v (v^n) ((v^k2)^2) r 2*fullVolume v n k2 k3 2 t+(coefficientMatrix v (v^n) ((v^k2)^2) r 4*fullVolume v n k2 k3 4 t+(coefficientMatrix v (v^n) ((v^k2)^2) r 5*fullVolume v n k2 k3 5 t+(coefficientMatrix v (v^n) ((v^k2)^2) r 6*fullVolume v n k2 k3 6 t+(coefficientMatrix v (v^n) ((v^k2)^2) r 7*fullVolume v n k2 k3 7 t+((coefficientMatrix v (v^n) ((v^k2)^2) r 8-coefficientMatrix v (v^n) ((v^k2)^2) r 12*gConst v (v^n))*fullVolume v n k2 k3 8 t+(coefficientMatrix v (v^n) ((v^k2)^2) r 10*fullVolume v n k2 k3 10 t+((coefficientMatrix v (v^n) ((v^k2)^2) r 11-coefficientMatrix v (v^n) ((v^k2)^2) r 12*gSelf v (v^n))*fullVolume v n k2 k3 11 t+((-coefficientMatrix v (v^n) ((v^k2)^2) r 12*literalBirth v (v^n))*birth1 v n k2 k3 (Boundary13State811.tailBits t)))))))))))
  rw [h3,h9]
  linear_combination coefficientMatrix v (v^n) ((v^k2)^2) r 12*hs

theorem actual_lower (v : K) [Ore.QGeneric v] (n k2 k3 : ℕ) (h2 : k2 < n)
    (r : Fin 2) (t : Fin 4) :
    -FirstK2Flux811.actualFlux v n 0 k2 k3 r t=
      coefficientMatrix v (v^n) ((v^k2)^2) r 12*literalLower v (v^n) ((v^k2)^2)*
        (∑ d : Fin 4, tailMatrix v n k2 k3 t d*solverReduced v n k2 k3
          (1,Boundary13State811.tailBits d)) := by
  by_cases hr : r=0
  · subst r
    rw [actual_lower_zero v n k2 k3 (by omega) t]
    simp [coefficientMatrix]
  · have hr1 : r=1 := Fin.eq_one_of_ne_zero r hr
    subst r
    exact actual_lower_square v n k2 k3 h2 t

theorem actual_contracted_elimination (v : K) [Ore.QGeneric v] (n k2 k3 : ℕ)
    (h2 : k2 < n) (r : Fin 2) (t : Fin 4) :
    (∑ i : Fin 13, coefficientMatrix v (v^n) ((v^k2)^2) r i*
      ∑ d : Fin 4, tailMatrix v n k2 k3 t d*fullVolume v n k2 k3 i d)-
      FirstK2Flux811.actualFlux v n 0 k2 k3 r t=
    ∑ j : Fin 11, reducedCoefficients v (v^n) ((v^k2)^2) r j*
      ∑ d : Fin 4, tailMatrix v n k2 k3 t d*source44 v n k2 k3 (j,d) := by
  have he := congrArg (fun f : Fin 4 → K => ∑ d : Fin 4, tailMatrix v n k2 k3 t d*f d)
    (funext (fun d => actual_rank4_elimination v n k2 k3 (by omega) r d))
  rw [sub_eq_add_neg,actual_lower v n k2 k3 h2 r t]
  simp only [mul_add,Finset.mul_sum,Finset.sum_add_distrib] at he ⊢
  conv_lhs at he => arg 1; rw [Finset.sum_comm]
  conv_rhs at he => rw [Finset.sum_comm]
  simpa only [mul_assoc,mul_left_comm,mul_comm] using he

#print axioms retained_volume
#print axioms rank_integrand
#print axioms actual_source_constraint
#print axioms actual_rank4_elimination
#print axioms actual_lower
#print axioms actual_contracted_elimination
end
end JonesRec.Holonomic.FirstK2RankFour811
