import JonesRec.Holonomic.Born23State811

/-! Actual selected incident sources on the born{k2,k3} stratum.
The scalar `v` removed from the formal incident edge ratio is retained as a
separate gauge. Every color transition is derived from the defining sources. -/
namespace JonesRec.Holonomic.Born23Incident811
open QSeries QSeries.RacahNewton BirthStratumPrimitive811
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 2000000

def incidentEdgeGauge (v : K) : K := v
def fr (v N X : K) : K := (v^2*N^2-X)/(v^4*N^2*X-1)

private theorem edge_fraction (v N V : K) (hv : v ≠ 0) (hN : N ≠ 0)
    (hV : V ≠ 0) (hd : v-v⁻¹ ≠ 0) (hm : v^4*N^2*V^2-1 ≠ 0) :
    Q v (v*N/V)/Q v (v^2*N*V)=incidentEdgeGauge v*fr v N (V^2) := by
  have h2 : v^2-1 ≠ 0 := by
    have he : v^2-1=v*(v-v⁻¹) := by field_simp [hv]
    rw [he]
    exact mul_ne_zero hv hd
  unfold Q incidentEdgeGauge fr
  field_simp [hv,hN,hV,hd,hm,h2]

theorem edge_color_gauge (v : K) [Ore.QGeneric v] (n k : ℕ) (hk : k ≤ n) :
    NewtonSource811.edgeWeight v (n+1) k =
      (incidentEdgeGauge v*fr v (v^n) ((v^k)^2))*NewtonSource811.edgeWeight v n k := by
  have hv : v ≠ 0 := Ore.QGeneric.ne_zero
  have hm : v^4*(v^n)^2*(v^k)^2-1 ≠ 0 := by
    rw [← pow_mul,← pow_mul,← pow_add,← pow_add]
    exact power_minus_ne v _ (by omega)
  letI : Ore.QGeneric (v^2) := generic_power v 2 (by omega)
  have hd : v-v⁻¹ ≠ 0 := HabiroKernel.quantum_unit_ne_zero v
  have hb := TwistedChannel.qn_difference_nat v hv n k 1
  have ht := TwistedChannel.qn_sum_nat v hv n k 2
  simp only [zpow_ofNat,pow_one] at hb ht
  rw [show (n:ℤ)-k+1=(n:ℤ)+1-k by ring] at hb
  rw [ChannelNetwork811.edge_color v n k hk,hb,ht,
    edge_fraction v (v^n) (v^k) hv (pow_ne_zero _ hv) (pow_ne_zero _ hv) hd hm]

def leafRatio (p : Bool) (v : K) (n : ℕ) : K :=
  TwistedChannel.shiftWeight p v (v^(n+1))*qn v (2*(n:ℤ)+5)/qn v (2*(n:ℤ)+3)

theorem leaf_color (p : Bool) (v : K) [Ore.QGeneric v] (n : ℕ) :
    TwistedChannel.term p v 0 (n+1+1)=leafRatio p v n*TwistedChannel.term p v 0 (n+1) := by
  have hq : qn v ((n:ℤ)+2) ≠ 0 := by
    simpa only [Nat.cast_add,Nat.cast_ofNat] using
      quantum_generic v (n+2) (n+2) (by omega) le_rfl
  rw [TwistedChannel.top_forward p v n 0 (by omega)]
  congr 1
  unfold TwistedChannel.upperRatio leafRatio
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_zero,add_zero,sub_zero]
  rw [show 2*((n:ℤ)+1+1)+1=2*(n:ℤ)+5 by ring,
    show 2*((n:ℤ)+1)+1=2*(n:ℤ)+3 by ring,
    show (n:ℤ)+1+1=(n:ℤ)+2 by ring]
  field_simp [hq]

def outsideRatio (v : K) (n : ℕ) : K :=
  (v^(-((4:ℤ)*n+6))*qn v ((n:ℤ)+1)/qn v ((n:ℤ)+2))*
    (-qn v (2*(n:ℤ)+3)*qn v (2*(n:ℤ)+4)/qn v ((n:ℤ)+2)^2)^2*
    leafRatio true v n*leafRatio false v n

/-- The literal outside weight has no first-incident-index dependence. -/
theorem outside_color (v : K) [Ore.QGeneric v] (n : ℕ) :
    born23Outside v (n+1)=outsideRatio v n*born23Outside v n := by
  unfold born23Outside
  rw [ChannelNetwork811.scale_color,Born23State811.bornWeight_color,leaf_color,leaf_color]
  unfold outsideRatio
  ring

/-- This is the common outside factor in the retained original local laws.
Its extra `v` is the incident edge gauge, not part of the literal outside ratio. -/
def outsideColorFactor (v : K) (n : ℕ) : K := incidentEdgeGauge v*outsideRatio v n

def negativeTopRatio (v : K) (n k : ℕ) : K :=
  TwoIndexChannel.upperRatio false v k 0 (n+1)
def positiveTopRatio (v : K) (n k : ℕ) : K :=
  TwistedChannel.upperRatio true v k (n+1)

theorem negative_top_color (v : K) [Ore.QGeneric v] (n k : ℕ) (hk : k ≤ n+1) :
    NegativeFace811.leafTerm v k (n+1+1)=
      negativeTopRatio v n k*NegativeFace811.leafTerm v k (n+1) := by
  rw [← NegativeFace811.term_face,← NegativeFace811.term_face]
  exact TwoIndexChannel.top_forward false v n k 0 hk (by omega)

def selected (v : K) (n k : ℕ) : Fin 2 → K := ![
  TwistedChannel.source true v n k*NegativeFace811.leafTerm v k (n+1),
  TwistedChannel.term true v k (n+1)*NegativeFace811.leafTerm v k (n+1)]

theorem selected_color_zero (v : K) [Ore.QGeneric v] (n k : ℕ) (hk : k ≤ n+1) :
    selected v (n+1) k 0=negativeTopRatio v n k*(selected v n k 0+selected v n k 1) := by
  simp only [selected,Matrix.cons_val_zero,Matrix.cons_val_one]
  rw [TwistedChannel.source_n_succ,negative_top_color v n k hk]
  ring

theorem selected_color_one (v : K) [Ore.QGeneric v] (n k : ℕ) (hk : k ≤ n+1) :
    selected v (n+1) k 1=
      (positiveTopRatio v n k*negativeTopRatio v n k)*selected v n k 1 := by
  simp only [selected,Matrix.cons_val_one,Matrix.cons_val_zero]
  rw [TwistedChannel.top_forward true v n k hk,negative_top_color v n k hk]
  unfold positiveTopRatio
  ring

def weighted (v : K) (n k : ℕ) (c : Fin 2) : K :=
  born23Outside v n*NewtonSource811.edgeWeight v n k*selected v n k c

def colorScalar (v : K) (n k : ℕ) : K :=
  outsideColorFactor v n*fr v (v^n) ((v^k)^2)*negativeTopRatio v n k

theorem weighted_color_zero (v : K) [Ore.QGeneric v] (n k : ℕ) (hk : k ≤ n) :
    weighted v (n+1) k 0=colorScalar v n k*(weighted v n k 0+weighted v n k 1) := by
  unfold weighted
  rw [outside_color,edge_color_gauge v n k hk,selected_color_zero v n k (by omega)]
  unfold colorScalar outsideColorFactor
  ring

theorem weighted_color_one (v : K) [Ore.QGeneric v] (n k : ℕ) (hk : k ≤ n) :
    weighted v (n+1) k 1=
      colorScalar v n k*positiveTopRatio v n k*weighted v n k 1 := by
  unfold weighted
  rw [outside_color,edge_color_gauge v n k hk,selected_color_one v n k (by omega)]
  unfold colorScalar outsideColorFactor
  ring

theorem source_zero (v : K) (n : ℕ) :
    Born23State811.source v n 0=∑ k ∈ Finset.range (n+1), weighted v n k 0 := by
  simp only [Born23State811.source,Matrix.cons_val_zero]
  apply Finset.sum_congr rfl
  intro k _
  simp [weighted,selected,mul_assoc]

theorem source_one (v : K) [Ore.QGeneric v] (n : ℕ) :
    Born23State811.source v n 1=∑ k ∈ Finset.range (n+1), weighted v n k 1 := by
  simp only [Born23State811.source,Matrix.cons_val_one,Matrix.cons_val_zero]
  apply Finset.sum_congr rfl
  intro k _
  simp [weighted,selected,value,forced_incident,mul_assoc]

theorem source_two (v : K) [Ore.QGeneric v] (n : ℕ) :
    Born23State811.source v n 2=
      ∑ k ∈ Finset.range (n+1), weighted v n k 1/((v^k)^2-v^(-2:ℤ)) := by
  simp only [Born23State811.source,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
  apply Finset.sum_congr rfl
  intro k _
  simp [weighted,selected,value,forced_incident,mul_assoc]

private theorem positive_diagonal (v : K) [Ore.QGeneric v] (j : ℕ) :
    TwistedChannel.term true v j j=qfac v (2*j)*TwistedChannel.term true v 0 j := by
  have hf := ChannelBoundary811.factorial_reciprocal v j
  unfold TwistedChannel.term
  simp only [Nat.add_zero,Nat.cast_zero,sub_zero,sub_self,
    rf_of_nonneg v (by omega : (0:ℤ) ≤ 0),Int.toNat_zero,qfac_zero,inv_one,mul_one]
  rw [show j+j=2*j by omega]
  linear_combination -(TwistedChannel.weight true v j*qfac v (2*j)*qn v (2*(j:ℤ)+1))*hf

private theorem negative_diagonal (v : K) [Ore.QGeneric v] (j : ℕ) :
    NegativeFace811.leafTerm v j j=qfac v (2*j)*NegativeFace811.leafTerm v 0 j := by
  have hf := ChannelBoundary811.factorial_reciprocal v j
  unfold NegativeFace811.leafTerm
  simp only [Nat.add_zero,Nat.cast_zero,sub_zero,sub_self,
    rf_of_nonneg v (by omega : (0:ℤ) ≤ 0),Int.toNat_zero,qfac_zero,inv_one,mul_one]
  rw [show j+j=2*j by omega]
  linear_combination -((-1:K)^j*v^(-((j:ℤ)*(j+1)))*qfac v (2*j)*qn v (2*(j:ℤ)+1))*hf

private theorem edge_diagonal (v : K) [Ore.QGeneric v] (n : ℕ) :
    NewtonSource811.edgeWeight v (n+1) (n+1)*qfac v (2*n+2)^2=
      RankFourPrimitive811.bornWeight v n/qn v (2*(n:ℤ)+3) := by
  have hf (m : ℕ) : qfac v m ≠ 0 := qfac_ne_zero (quantum_generic v m) m le_rfl
  have hq : qn v (2*(n:ℤ)+3) ≠ 0 := by
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using
      quantum_generic v (2*n+3) (2*n+3) (by omega) le_rfl
  have he : qfac v (2*n+3)=qfac v (2*n+2)*qn v (2*(n:ℤ)+3) := by
    convert qfac_succ v (2*n+2) using 1 <;> push_cast <;> ring
  unfold NewtonSource811.edgeWeight RankFourPrimitive811.bornWeight
  rw [Nat.sub_self,qfac_zero,mul_one,
    show n+1+(n+1)+1=2*n+3 by omega,he]
  field_simp [hf (n+1),hf (2*n+2),hq]

def createdCoefficientZero (v : K) (n : ℕ) : K :=
  outsideRatio v n*negativeTopRatio v n (n+1)/qn v (2*(n:ℤ)+3)
def createdCoefficientOne (v : K) (n : ℕ) : K :=
  positiveTopRatio v n (n+1)*createdCoefficientZero v n

/-- The newly created first incident label is bound to the actual retained
all-three-born child, including the literal outside weight. -/
theorem created_zero (v : K) [Ore.QGeneric v] (n : ℕ) :
    weighted v (n+1) (n+1) 0=
      createdCoefficientZero v n*Born23State811.source v n 3 := by
  simp only [weighted,selected,Matrix.cons_val_zero]
  rw [outside_color,TwistedChannel.source_n_succ,
    TwistedChannel.source_support true v n (n+1) (by omega),zero_add,
    negative_top_color v n (n+1) le_rfl,positive_diagonal,negative_diagonal,
    show 2*(n+1)=2*n+2 by omega]
  calc
    _ = outsideRatio v n*born23Outside v n*negativeTopRatio v n (n+1)*
        TwistedChannel.term true v 0 (n+1)*NegativeFace811.leafTerm v 0 (n+1)*
        (NewtonSource811.edgeWeight v (n+1) (n+1)*qfac v (2*n+2)^2) := by ring
    _ = _ := by
      rw [edge_diagonal]
      change _=createdCoefficientZero v n*child v (born23Outside v n) n 0
      unfold createdCoefficientZero child
      ring

theorem created_one (v : K) [Ore.QGeneric v] (n : ℕ) :
    weighted v (n+1) (n+1) 1=
      createdCoefficientOne v n*Born23State811.source v n 3 := by
  have h : weighted v (n+1) (n+1) 1=
      positiveTopRatio v n (n+1)*weighted v (n+1) (n+1) 0 := by
    simp only [weighted,selected,Matrix.cons_val_one,Matrix.cons_val_zero]
    rw [TwistedChannel.source_n_succ,
      TwistedChannel.source_support true v n (n+1) (by omega),zero_add,
      TwistedChannel.top_forward true v n (n+1) le_rfl]
    unfold positiveTopRatio
    ring
  rw [h,created_zero]
  unfold createdCoefficientOne
  ring

theorem finite_color_zero (v : K) [Ore.QGeneric v] (n : ℕ) :
    Born23State811.source v (n+1) 0=
      (∑ k ∈ Finset.range (n+1), colorScalar v n k*(weighted v n k 0+weighted v n k 1))+
        createdCoefficientZero v n*Born23State811.source v n 3 := by
  rw [source_zero,Finset.sum_range_succ,created_zero]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  exact weighted_color_zero v n k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))

theorem finite_color_one (v : K) [Ore.QGeneric v] (n : ℕ) :
    Born23State811.source v (n+1) 1=
      (∑ k ∈ Finset.range (n+1), colorScalar v n k*positiveTopRatio v n k*weighted v n k 1)+
        createdCoefficientOne v n*Born23State811.source v n 3 := by
  rw [source_one,Finset.sum_range_succ,created_one]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  exact weighted_color_one v n k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))

theorem finite_color_two (v : K) [Ore.QGeneric v] (n : ℕ) :
    Born23State811.source v (n+1) 2=
      (∑ k ∈ Finset.range (n+1),
        colorScalar v n k*positiveTopRatio v n k*weighted v n k 1/((v^k)^2-v^(-2:ℤ)))+
      (createdCoefficientOne v n*Born23State811.source v n 3)/((v^(n+1))^2-v^(-2:ℤ)) := by
  rw [source_two,Finset.sum_range_succ,created_one]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  rw [weighted_color_one v n k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))]

#print axioms edge_color_gauge
#print axioms outside_color
#print axioms selected_color_zero
#print axioms selected_color_one
#print axioms weighted_color_zero
#print axioms weighted_color_one
#print axioms source_one
#print axioms source_two
#print axioms created_zero
#print axioms created_one
#print axioms finite_color_zero
#print axioms finite_color_one
#print axioms finite_color_two
end
end JonesRec.Holonomic.Born23Incident811
