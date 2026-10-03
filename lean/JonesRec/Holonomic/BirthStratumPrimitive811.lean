import JonesRec.Holonomic.RankFourPrimitiveBinding811

/-! Actual first-axis primitive with an arbitrary outside birth-stratum weight.
Born incident labels are removed from their top summands, rather than replaced
by an invalid old-box source/top ratio. The singular upper defect is retained. -/
namespace JonesRec.Holonomic.BirthStratumPrimitive811
open QSeries QSeries.RacahNewton RankFourPrimitive811
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 2000000

def incident (v : K) (n k l : ℕ) : K :=
  TwistedChannel.term true v k (n+1)*TwoIndexChannel.term false v k l (n+1)
def value (v W : K) (n k l : ℕ) : K := W*NewtonSource811.edgeWeight v n k*incident v n k l
def current (v W : K) (n k l : ℕ) : K := fluxCoefficient v (v^n) ((v^k)^2)*value v W n k l

theorem incident_shift (v : K) [Ore.QGeneric v] (n k l : ℕ) :
    incident v n (k+1) l = (topMultiplier v (v^n) ((v^k)^2))^2*incident v n k l := by
  unfold incident
  rw [← topMultiplier_at,TwistedChannel.term_k_succ,TwoIndexChannel.term_k_succ]
  simp only [Nat.cast_add,Nat.cast_one]
  rw [show (n:ℤ)+1+k+1=n+k+2 by ring]
  ring

def defect (v W : K) (n k l : ℕ) : K :=
  (ChannelFluxFace811.indexDenominator v n k*NewtonSource811.edgeWeight v n (k+1)+
    NewtonSource811.edgeWeight v n k)*W*dividedFlux v (v^n) ((v^k)^2)*incident v n (k+1) l

theorem point (v W : K) [Ore.QGeneric v] (n k l : ℕ) :
    current v W n (k+1) l-current v W n k l =
      shape v (v^n) ((v^k)^2)*value v W n k l+defect v W n k l := by
  have h := regular_lattice v n k
  have hf := shifted_factor v (v^n) ((v^k)^2) h
  have hs := cleared_scalar v (v^n) ((v^k)^2) h
  have hp : (v^(k+1))^2=v^2*(v^k)^2 := by rw [pow_succ v k]; ring
  unfold current value defect
  rw [hp,hf,← denominator_at,← hs,incident_shift]
  ring

private theorem defect_interior (v W : K) [Ore.QGeneric v] (n k l : ℕ) (hk : k < n) :
    defect v W n k l = 0 := by
  have hq (m : ℤ) (hm : 0 < m) : qn v m ≠ 0 := by
    have h := quantum_generic v m.toNat m.toNat (by omega) le_rfl
    simpa only [Int.toNat_of_nonneg (by omega : 0 ≤ m)] using h
  have hd : ChannelFluxFace811.indexDenominator v n k ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ (hq _ (by omega))) (hq _ (by omega))) (hq _ (by omega))
  unfold defect
  rw [ChannelNetwork811.edge_index_interior v n k hk]
  change (ChannelFluxFace811.indexDenominator v n k *
    (-NewtonSource811.edgeWeight v n k/ChannelFluxFace811.indexDenominator v n k)+
    NewtonSource811.edgeWeight v n k)*W*dividedFlux v (v^n) ((v^k)^2)*incident v n (k+1) l=0
  field_simp [hd]
  ring

def upperDefect (v W : K) (n l : ℕ) : K :=
  NewtonSource811.edgeWeight v n n*W*dividedFlux v (v^n) ((v^n)^2)*incident v n (n+1) l

theorem finite_actual (v W : K) [Ore.QGeneric v] (n l : ℕ) :
    (∑ k ∈ Finset.range (n+1), shape v (v^n) ((v^k)^2)*value v W n k l)+
      current v W n 0 l+upperDefect v W n l=0 := by
  have hs : (∑ k ∈ Finset.range (n+1), shape v (v^n) ((v^k)^2)*value v W n k l)=
      ∑ k ∈ Finset.range (n+1), ((current v W n (k+1) l-current v W n k l)-defect v W n k l) := by
    apply Finset.sum_congr rfl
    intro k _
    linear_combination -(point v W n k l)
  have hd : (∑ k ∈ Finset.range (n+1), defect v W n k l)=upperDefect v W n l := by
    rw [Finset.sum_range_succ]
    have hz : (∑ k ∈ Finset.range n, defect v W n k l)=0 := by
      apply Finset.sum_eq_zero
      intro k hk
      exact defect_interior v W n k l (Finset.mem_range.mp hk)
    rw [hz,zero_add]
    simp [defect,upperDefect,ChannelFluxFace811.indexDenominator_face]
  have hu : current v W n (n+1) l=0 := by
    unfold current fluxCoefficient
    rw [pow_succ v n]
    have he : (v^n*v)^2-v^2*(v^n)^2=0 := by ring
    rw [he,mul_zero,zero_mul]
  rw [hs,Finset.sum_sub_distrib,Finset.sum_range_sub (fun k => current v W n k l),hd,hu]
  ring

/-- Weight outside k1 for the actual born{k2} source; the positive middle
channel is its top with the born label removed, while the negative leaf retains
both actual state coordinates. -/
def born2Outside (v : K) (n k3 : ℕ) (c : Fin 2) : K :=
  TwistedSource811.scale v n*bornWeight v n*NewtonSource811.edgeWeight v n k3*
    TwistedChannel.term true v k3 (n+1)*
    ChannelState811.vec (TwistedChannel.state false v n k3) c

def born23Outside (v : K) (n : ℕ) : K :=
  TwistedSource811.scale v n*(bornWeight v n)^2*
    TwistedChannel.term true v 0 (n+1)*TwistedChannel.term false v 0 (n+1)

/-- The forced negative middle source is its actual top, not a ratio times a
vanishing old-color source. -/
theorem forced_incident (v : K) [Ore.QGeneric v] (n k : ℕ) :
    incident v n k 0 = TwistedChannel.term true v k (n+1)*NegativeFace811.leafTerm v k (n+1) := by
  unfold incident
  rw [NegativeFace811.term_face]

theorem born2_actual (v : K) [Ore.QGeneric v] (n k3 : ℕ) (c : Fin 2) :
    (∑ k ∈ Finset.range (n+1), shape v (v^n) ((v^k)^2)*value v (born2Outside v n k3 c) n k 0)+
      current v (born2Outside v n k3 c) n 0 0+upperDefect v (born2Outside v n k3 c) n 0=0 :=
  finite_actual v (born2Outside v n k3 c) n 0

theorem born23_actual (v : K) [Ore.QGeneric v] (n : ℕ) :
    (∑ k ∈ Finset.range (n+1), shape v (v^n) ((v^k)^2)*value v (born23Outside v n) n k 0)+
      current v (born23Outside v n) n 0 0+upperDefect v (born23Outside v n) n 0=0 :=
  finite_actual v (born23Outside v n) n 0

def child (v W : K) (n l : ℕ) : K :=
  W*bornWeight v n*TwistedChannel.term true v 0 (n+1)*NegativeFace811.leafTerm v l (n+1)

private theorem top_leaf (v : K) [Ore.QGeneric v] (j : ℕ) :
    TwistedChannel.term true v j j=qfac v (2*j)*TwistedChannel.term true v 0 j := by
  have hf := ChannelBoundary811.factorial_reciprocal v j
  unfold TwistedChannel.term
  simp only [Nat.add_zero,Nat.cast_zero,sub_zero,sub_self,
    rf_of_nonneg v (by omega : (0:ℤ) ≤ 0),Int.toNat_zero,qfac_zero,inv_one,mul_one]
  rw [show j+j=2*j by omega]
  linear_combination -(TwistedChannel.weight true v j*qfac v (2*j)*qn v (2*(j:ℤ)+1))*hf

private theorem top_node (v : K) [Ore.QGeneric v] (j l : ℕ) :
    TwoIndexChannel.term false v j l j=qfac v (2*j)*NegativeFace811.leafTerm v l j := by
  unfold TwoIndexChannel.term TwoIndexChannel.weight NegativeFace811.leafTerm
  simp only [Bool.false_eq_true,↓reduceIte,one_mul,sub_self,
    rf_of_nonneg v (by omega : (0:ℤ) ≤ 0),Int.toNat_zero,qfac_zero,inv_one,mul_one]
  rw [show j+j=2*j by omega]
  ring

private theorem edge_born (v : K) [Ore.QGeneric v] (n : ℕ) :
    NewtonSource811.edgeWeight v n n*qfac v (2*n+2)^2=
      -qn v ((n:ℤ)+1)^2*qn v (2*(n:ℤ)+2)*bornWeight v n := by
  have hf (m : ℕ) : qfac v m ≠ 0 := qfac_ne_zero (quantum_generic v m) m le_rfl
  unfold NewtonSource811.edgeWeight bornWeight
  rw [Nat.sub_self,qfac_zero,mul_one,pow_succ (-1:K) n,show n+n+1=2*n+1 by omega]
  have he : qfac v (2*n+2)=qfac v (2*n+1)*qn v (2*(n:ℤ)+2) := by
    convert qfac_succ v (2*n+1) using 1 <;> push_cast <;> ring
  rw [he,qfac_succ v n]
  have hq := quantum_generic v (n+1) (n+1) (by omega) le_rfl
  simp only [Nat.cast_add,Nat.cast_one] at hq ⊢
  field_simp [hf n,hf (2*n+1),hq]

theorem child_binding (v W : K) [Ore.QGeneric v] (n l : ℕ) :
    upperDefect v W n l=RankFourPrimitiveBinding811.literalBirth v (v^n)*child v W n l := by
  rw [← RankFourPrimitiveBinding811.birth_match]
  unfold upperDefect incident
  rw [top_leaf,top_node,show 2*(n+1)=2*n+2 by omega]
  unfold birthCoefficient child
  linear_combination W*dividedFlux v (v^n) ((v^n)^2)*
    TwistedChannel.term true v 0 (n+1)*NegativeFace811.leafTerm v l (n+1)*(edge_born v n)

def forcedLower (v W : K) (n : ℕ) : K :=
  W*NewtonSource811.edgeWeight v n 0*RankFourPrimitiveBinding811.T v n*NegativeFace811.leafTerm v 0 (n+1)
def forcedLowerCoefficient (v N : K) : K :=
  fluxCoefficient v N 1*v*((v^6*N^4-1)/(v-v⁻¹))

theorem forced_lower_binding (v W : K) [Ore.QGeneric v] (n : ℕ) :
    current v W n 0 0=forcedLowerCoefficient v (v^n)*forcedLower v W n := by
  unfold current value incident
  rw [NegativeFace811.term_face,LowerFaceState811.positive_top,
    RankFourPrimitiveBinding811.zeta_eq v Ore.QGeneric.ne_zero]
  unfold forcedLowerCoefficient forcedLower
  simp only [pow_zero,one_pow]
  ring

/-- The solver's forced lower coefficient, with no old negative source ratio. -/
theorem forced_lower_formula (v N : K) (hv : v ≠ 0) (hN : N ≠ 0) :
    forcedLowerCoefficient v N=fluxCoefficient v N 1*v^4*N^2*Q v (v^3*N^2) := by
  unfold forcedLowerCoefficient Q
  field_simp [hv,hN]

theorem forced_source_constraint (v W : K) [Ore.QGeneric v] (n : ℕ) :
    (∑ k ∈ Finset.range (n+1), shape v (v^n) ((v^k)^2)*value v W n k 0)+
      forcedLowerCoefficient v (v^n)*forcedLower v W n+
      RankFourPrimitiveBinding811.literalBirth v (v^n)*child v W n 0=0 := by
  have h := finite_actual v W n 0
  rw [forced_lower_binding,child_binding] at h
  exact h

/-- Outside weight for born{k3}; its negative middle label is still old. -/
def born3Outside (v : K) (n k2 : ℕ) : K :=
  TwistedSource811.scale v n*bornWeight v n*NewtonSource811.edgeWeight v n k2*
    TwistedChannel.term true v k2 (n+1)*TwistedChannel.term false v 0 (n+1)

theorem born3_actual (v : K) [Ore.QGeneric v] (n k2 : ℕ) :
    (∑ k ∈ Finset.range (n+1), shape v (v^n) ((v^k)^2)*value v (born3Outside v n k2) n k k2)+
      current v (born3Outside v n k2) n 0 k2+
      RankFourPrimitiveBinding811.literalBirth v (v^n)*child v (born3Outside v n k2) n k2=0 := by
  have h := finite_actual v (born3Outside v n k2) n k2
  rw [child_binding] at h
  exact h

def oldLower (v W : K) (n l : ℕ) : K :=
  W*NewtonSource811.edgeWeight v n 0*RankFourPrimitiveBinding811.T v n*
    LowerFaceState811.negativeClosed v n l

theorem old_lower_binding (v W : K) [Ore.QGeneric v] (n l : ℕ) (hl : l ≤ n) :
    current v W n 0 l=RankFourPrimitiveBinding811.literalLower v (v^n) ((v^l)^2)*oldLower v W n l := by
  rw [← RankFourPrimitiveBinding811.lower_match v (v^n) (v^l) (regular_lattice v n l)
    (RankFourPrimitiveBinding811.lower_pole_ne v n l hl)]
  unfold current value incident
  rw [TwoIndexChannel.term_symm,NegativeFace811.term_face,
    LowerFaceState811.negative_top_ratio_qn v n l hl,← LowerFaceState811.negativeRatio_at,
    LowerFaceState811.positive_top,RankFourPrimitiveBinding811.zeta_eq v Ore.QGeneric.ne_zero]
  unfold lowerCoefficient oldLower
  simp only [pow_zero,one_pow]
  ring

theorem born2_source_constraint (v : K) [Ore.QGeneric v] (n k3 : ℕ) (c : Fin 2) :
    (∑ k ∈ Finset.range (n+1), shape v (v^n) ((v^k)^2)*value v (born2Outside v n k3 c) n k 0)+
      forcedLowerCoefficient v (v^n)*forcedLower v (born2Outside v n k3 c) n+
      RankFourPrimitiveBinding811.literalBirth v (v^n)*child v (born2Outside v n k3 c) n 0=0 :=
  forced_source_constraint v (born2Outside v n k3 c) n

theorem born23_source_constraint (v : K) [Ore.QGeneric v] (n : ℕ) :
    (∑ k ∈ Finset.range (n+1), shape v (v^n) ((v^k)^2)*value v (born23Outside v n) n k 0)+
      forcedLowerCoefficient v (v^n)*forcedLower v (born23Outside v n) n+
      RankFourPrimitiveBinding811.literalBirth v (v^n)*child v (born23Outside v n) n 0=0 :=
  forced_source_constraint v (born23Outside v n) n

theorem born3_source_constraint (v : K) [Ore.QGeneric v] (n k2 : ℕ) (h2 : k2 ≤ n) :
    (∑ k ∈ Finset.range (n+1), shape v (v^n) ((v^k)^2)*value v (born3Outside v n k2) n k k2)+
      RankFourPrimitiveBinding811.literalLower v (v^n) ((v^k2)^2)*oldLower v (born3Outside v n k2) n k2+
      RankFourPrimitiveBinding811.literalBirth v (v^n)*child v (born3Outside v n k2) n k2=0 := by
  have h := born3_actual v n k2
  rw [old_lower_binding v _ n k2 h2] at h
  exact h

#print axioms finite_actual
#print axioms child_binding
#print axioms forced_lower_formula
#print axioms born2_source_constraint
#print axioms born3_source_constraint
#print axioms born23_source_constraint
end
end JonesRec.Holonomic.BirthStratumPrimitive811
