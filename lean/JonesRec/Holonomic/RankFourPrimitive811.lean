import JonesRec.Holonomic.LowerFaceTransport811
import JonesRec.Holonomic.ChannelFluxFace811
import JonesRec.Holonomic.ChannelPoleRegularity

/-! The endpoint-safe rank-four source primitive. Its single upper zero
retains a genuine face correction. All rational functions below are the
small literal coefficients of actual_integrated_affine56_constraint_primitive.
No independence of physical source coordinates is used. -/
namespace JonesRec.Holonomic.RankFourPrimitive811
open QSeries QSeries.RacahNewton
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 2000000

def common (v N : K) := (v^2*N^2-1)*(v^4*N^2-1)^2
def C (v N : K) := v^8*N^2/common v N
def gConst (v N : K) := (-v^10*N^4+2*v^6*N^2-v^4)/common v N
def gSelf (v N : K) := (v^8*N^4-3*v^4*N^2+2*v^2)/((v^2*N^2-1)*(v^4*N^2-1))
def shape (v N X : K) := gConst v N+gSelf v N/(X-v^(-2 : ℤ))+1/(X-v^(-2 : ℤ))^2
def fluxCoefficient (v N X : K) := C v N*(X-v^2*N^2)
def dividedFlux (v N X : K) :=
  -C v N*v^2*N^2*X^2*(v^2-1)^4/((v^2*X-1)^2*(v^4*N^2*X-1))
def topMultiplier (v N X : K) :=
  (v^2*N^2-X)*(v^4*N^2*X-1)/(N^2*X*v*(v^2-1)^2)
def denominator (v N X : K) :=
  -(v^2*X-1)^2*(X-N^2)*(v^4*N^2*X-1)/(N^2*X^2*(v^2-1)^4)

/-- Original expanded denominator, retained independently of its factorization. -/
def literalDen (v N : K) :=
  -v^10*N^6+v^8*N^4+2*v^6*N^4-2*v^4*N^2-v^2*N^2+1

theorem literal_denominator (v N : K) : literalDen v N = -common v N := by
  unfold literalDen common
  ring

theorem literal_C (v N : K) : (-v^8*N^2)/literalDen v N = C v N := by
  rw [literal_denominator]
  simp [C]

theorem literal_gSelf (v N : K) :
    (-v^8*N^4+3*v^4*N^2-2*v^2)/(-v^6*N^4+v^4*N^2+v^2*N^2-1) = gSelf v N := by
  have hd : -v^6*N^4+v^4*N^2+v^2*N^2-1 = -((v^2*N^2-1)*(v^4*N^2-1)) := by ring
  rw [hd]
  unfold gSelf
  rw [div_neg]
  congr 1
  ring

structure Regular (v N X : K) : Prop where
  v_ne : v ≠ 0
  N_ne : N ≠ 0
  X_ne : X ≠ 0
  quantum : v^2-1 ≠ 0
  color1 : v^2*N^2-1 ≠ 0
  color2 : v^4*N^2-1 ≠ 0
  self : v^2*X-1 ≠ 0
  mixed : v^4*N^2*X-1 ≠ 0

theorem original_guards (v N X : K) (h : Regular v N X) :
    literalDen v N ≠ 0 ∧ (-v^6*N^4+v^4*N^2+v^2*N^2-1) ≠ 0 ∧
      X-v^(-2 : ℤ) ≠ 0 := by
  have hc : common v N ≠ 0 := mul_ne_zero h.color1 (pow_ne_zero _ h.color2)
  refine ⟨by rw [literal_denominator]; exact neg_ne_zero.mpr hc,?_,?_⟩
  · convert neg_ne_zero.mpr (mul_ne_zero h.color1 h.color2) using 1 <;> ring
  · have he : X-v^(-2 : ℤ) = (v^2*X-1)/v^2 := by
      simp only [zpow_neg,zpow_natCast]
      field_simp [h.v_ne]
    rw [he]
    exact div_ne_zero h.self (pow_ne_zero _ h.v_ne)

/-- Regular division of the shifted flux by the actual scalar denominator.
There is deliberately no premise X ≠ N². -/
theorem shifted_factor (v N X : K) (h : Regular v N X) :
    fluxCoefficient v N (v^2*X) = denominator v N X*dividedFlux v N X := by
  unfold fluxCoefficient denominator dividedFlux
  field_simp [h.v_ne,h.N_ne,h.X_ne,h.quantum,h.self,h.mixed]
  ring_nf
  have hp : -1 + X*N^2*v^4 ≠ 0 := by
    convert h.mixed using 1 <;> ring
  field_simp [hp]
  ring

/-- Cleared local identity, including the upper face X=N². -/
theorem cleared_scalar (v N X : K) (h : Regular v N X) :
    -dividedFlux v N X*(topMultiplier v N X)^2-fluxCoefficient v N X = shape v N X := by
  have hs := (original_guards v N X h).2.2
  unfold dividedFlux topMultiplier fluxCoefficient shape C gConst gSelf common
  simp only [zpow_neg,zpow_natCast] at hs ⊢
  field_simp [h.v_ne,h.N_ne,h.X_ne,h.quantum,h.color1,h.color2,h.self,h.mixed,hs]
  ring

theorem regular_lattice (v : K) [Ore.QGeneric v] (n k : ℕ) :
    Regular v (v^n) ((v^k)^2) := by
  have hv : v ≠ 0 := Ore.QGeneric.ne_zero
  refine ⟨hv,pow_ne_zero _ hv,pow_ne_zero _ (pow_ne_zero _ hv),
    power_minus_ne v 2 (by omega),?_,?_,?_,?_⟩
  all_goals
    simp only [← pow_mul,← pow_add]
    apply power_minus_ne
    omega

private theorem denominator_Q (v N V : K) (hv : v ≠ 0) (hN : N ≠ 0)
    (hV : V ≠ 0) (hd : v^2-1 ≠ 0) :
    Q v (v*V)^2*Q v (N/V)*Q v (v^2*N*V) = denominator v N (V^2) := by
  unfold Q denominator
  field_simp [hv,hN,hV,hd]
  ring

theorem denominator_at (v : K) [Ore.QGeneric v] (n k : ℕ) :
    ChannelFluxFace811.indexDenominator v n k = denominator v (v^n) ((v^k)^2) := by
  have hv : v ≠ 0 := Ore.QGeneric.ne_zero
  have h1 := TwistedChannel.qn_sum_nat v hv k 0 1
  have h2 := TwistedChannel.qn_difference_nat v hv n k 0
  have h3 := TwistedChannel.qn_sum_nat v hv n k 2
  simp only [Nat.cast_zero,add_zero,zpow_one,zpow_zero,zpow_ofNat,pow_zero,pow_one,mul_one,one_mul] at h1 h2 h3
  unfold ChannelFluxFace811.indexDenominator
  rw [h1,h2,h3]
  exact denominator_Q v (v^n) (v^k) hv (pow_ne_zero _ hv) (pow_ne_zero _ hv)
    (power_minus_ne v 2 (by omega))

theorem topMultiplier_at (v : K) [Ore.QGeneric v] (n k : ℕ) :
    qn v ((n : ℤ)+k+2)*qn v ((n : ℤ)+1-k) = topMultiplier v (v^n) ((v^k)^2) := by
  have h := congrFun (congrFun (ChannelLocalRational811.leafK_at true v n k) 1) 1
  simpa [ChannelState811.leafK,ChannelState811.upper,
    ChannelLocalRational811.leafKExpanded,topMultiplier,show (n : ℤ)+1+k+1=n+k+2 by ring] using h


abbrev TailCoordinate := Fin 2 × Fin 2

def coordinate (t : TailCoordinate) : WeightedChannelState811.Coordinate := ![1,1,t.1,t.2]
def unweightedJoint (v : K) (n k k2 k3 : ℕ) (t : TailCoordinate) : K :=
  ChannelState811.tensor v n k k2 k3 (coordinate t)
def joint (v : K) (n k k2 k3 : ℕ) (t : TailCoordinate) : K :=
  WeightedChannelState811.state v n k k2 k3 (coordinate t)
def flux (v : K) (n k k2 k3 : ℕ) (t : TailCoordinate) : K :=
  fluxCoefficient v (v^n) ((v^k)^2)*joint v n k k2 k3 t

theorem unweighted_formula (v : K) (n k k2 k3 : ℕ) (t : TailCoordinate) :
    unweightedJoint v n k k2 k3 t =
      TwistedChannel.term true v k (n+1)*TwoIndexChannel.term false v k k2 (n+1)*
        LowerFaceState811.tail v n k2 k3 t := by
  simp [unweightedJoint,ChannelState811.tensor,ChannelTensorState.tensorState,
    ChannelState811.vertices,coordinate,ChannelState811.vec,Fin.prod_univ_succ,
    TwistedChannel.state,TwoIndexChannel.state,LowerFaceState811.tail,mul_assoc]

theorem unweighted_shift (v : K) [Ore.QGeneric v] (n k k2 k3 : ℕ) (t : TailCoordinate) :
    unweightedJoint v n (k+1) k2 k3 t =
      (topMultiplier v (v^n) ((v^k)^2))^2*unweightedJoint v n k k2 k3 t := by
  rw [unweighted_formula,unweighted_formula,← topMultiplier_at,
    TwistedChannel.term_k_succ,TwoIndexChannel.term_k_succ]
  simp only [Nat.cast_add,Nat.cast_one]
  rw [show (n : ℤ)+1+k+1=n+k+2 by ring]
  ring

/-- Actual global flux law. Only the scalar weight fails to transport at the
upper lattice point; the defect displays it without evaluating a pole. -/
theorem actual_point (v : K) [Ore.QGeneric v] (n k k2 k3 : ℕ) (t : TailCoordinate) :
    flux v n (k+1) k2 k3 t-flux v n k k2 k3 t =
      shape v (v^n) ((v^k)^2)*joint v n k k2 k3 t +
      (ChannelFluxFace811.indexDenominator v n k*WeightedChannelState811.scalar v n (k+1) k2 k3+
        WeightedChannelState811.scalar v n k k2 k3)*
        dividedFlux v (v^n) ((v^k)^2)*unweightedJoint v n (k+1) k2 k3 t := by
  have h := regular_lattice v n k
  have hf := shifted_factor v (v^n) ((v^k)^2) h
  have hs := cleared_scalar v (v^n) ((v^k)^2) h
  have hp : (v^(k+1))^2 = v^2*(v^k)^2 := by rw [pow_succ]; ring
  unfold flux
  rw [hp,hf,← denominator_at,← hs,unweighted_shift]
  change _ = _
  have ht := unweighted_shift v n k k2 k3 t
  unfold unweightedJoint at ht
  unfold joint WeightedChannelState811.state unweightedJoint
  rw [ht]
  ring

private theorem denominator_ne (v : K) [Ore.QGeneric v] (n k : ℕ) (hk : k < n) :
    ChannelFluxFace811.indexDenominator v n k ≠ 0 := by
  have hq (m : ℤ) (hm : 0 < m) : qn v m ≠ 0 := by
    have h := quantum_generic v m.toNat m.toNat (by omega) le_rfl
    simpa only [Int.toNat_of_nonneg (by omega : 0 ≤ m)] using h
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (hq _ (by omega))) (hq _ (by omega)))
    (hq _ (by omega))

private theorem weight_defect_zero (v : K) [Ore.QGeneric v] (n k k2 k3 : ℕ) (hk : k < n) :
    ChannelFluxFace811.indexDenominator v n k*WeightedChannelState811.scalar v n (k+1) k2 k3+
      WeightedChannelState811.scalar v n k k2 k3 = 0 := by
  rw [WeightedChannelState811.scalar_k1 v n k k2 k3 hk]
  change ChannelFluxFace811.indexDenominator v n k *
    (-1/ChannelFluxFace811.indexDenominator v n k*WeightedChannelState811.scalar v n k k2 k3)+_ = 0
  field_simp [denominator_ne v n k hk]
  ring

def faceCorrection (v : K) (n k2 k3 : ℕ) (t : TailCoordinate) : K :=
  WeightedChannelState811.scalar v n n k2 k3*dividedFlux v (v^n) ((v^n)^2)*
    unweightedJoint v n (n+1) k2 k3 t

/-- All-index finite first-axis identity. The actual lower flux and the
single-zero upper-face correction remain in the conclusion. -/
theorem finite_source_constraint (v : K) [Ore.QGeneric v] (n k2 k3 : ℕ) (t : TailCoordinate) :
    (∑ k ∈ Finset.range (n+1), shape v (v^n) ((v^k)^2)*joint v n k k2 k3 t) +
      flux v n 0 k2 k3 t + faceCorrection v n k2 k3 t = 0 := by
  let defect (k : ℕ) :=
    (ChannelFluxFace811.indexDenominator v n k*WeightedChannelState811.scalar v n (k+1) k2 k3+
      WeightedChannelState811.scalar v n k k2 k3)*
      dividedFlux v (v^n) ((v^k)^2)*unweightedJoint v n (k+1) k2 k3 t
  have hd : (∑ k ∈ Finset.range (n+1), defect k) = faceCorrection v n k2 k3 t := by
    rw [Finset.sum_range_succ]
    have hz : (∑ k ∈ Finset.range n, defect k) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      simp only [defect,weight_defect_zero v n k k2 k3 (Finset.mem_range.mp hk),zero_mul]
    rw [hz,zero_add]
    simp [defect,faceCorrection,ChannelFluxFace811.indexDenominator_face]
  have hs : (∑ k ∈ Finset.range (n+1), shape v (v^n) ((v^k)^2)*joint v n k k2 k3 t) =
      (∑ k ∈ Finset.range (n+1), ((flux v n (k+1) k2 k3 t-flux v n k k2 k3 t)-defect k)) := by
    apply Finset.sum_congr rfl
    intro k _
    have hp := actual_point v n k k2 k3 t
    change _ = _-defect k
    dsimp [defect]
    linear_combination -hp
  rw [hs,Finset.sum_sub_distrib,Finset.sum_range_sub (fun k => flux v n k k2 k3 t),hd]
  have hu : flux v n (n+1) k2 k3 t = 0 := by
    unfold flux fluxCoefficient
    rw [pow_succ v n]
    have he : (v^n*v)^2-v^2*(v^n)^2=0 := by ring
    rw [he,mul_zero,zero_mul]
  rw [hu]
  ring


/-- The solver's T basis is ζ/v, with the same actual weight and tail states. -/
def lowerT (v : K) (n k2 k3 : ℕ) (t : TailCoordinate) : K :=
  v⁻¹*LowerFaceState811.reduced v n k2 k3 (0,t)
def lowerCoefficient (v N V : K) : K :=
  fluxCoefficient v N 1*v*((v^6*N^4-1)/(v-v⁻¹))*LowerFaceState811.negativeRatio v N V

theorem lower_binding (v : K) [Ore.QGeneric v] (n k2 k3 : ℕ) (h2 : k2 ≤ n) (t : TailCoordinate) :
    flux v n 0 k2 k3 t = lowerCoefficient v (v^n) (v^k2)*lowerT v n k2 k3 t := by
  have hv : v ≠ 0 := Ore.QGeneric.ne_zero
  unfold flux joint WeightedChannelState811.state
  change fluxCoefficient v (v^n) ((v^0)^2)*
    (WeightedChannelState811.scalar v n 0 k2 k3*unweightedJoint v n 0 k2 k3 t) = _
  rw [unweighted_formula,LowerFaceState811.positive_top,
    TwoIndexChannel.term_symm,NegativeFace811.term_face,
    LowerFaceState811.negative_top_ratio_qn v n k2 h2,← LowerFaceState811.negativeRatio_at]
  unfold lowerCoefficient lowerT LowerFaceState811.reduced LowerFaceState811.positiveBasis
  simp only [pow_zero,one_pow,Matrix.cons_val_zero]
  field_simp [hv]

def bornWeight (v : K) (n : ℕ) : K :=
  (-1)^(n+1)*qfac v (2*n+2)/(qfac v (n+1))^2
/-- Actual birth{1} baseline: the born edge is replaced by U and its two
incident channels by their top summands with that incident label removed. -/
def birth1 (v : K) (n k2 k3 : ℕ) (t : TailCoordinate) : K :=
  TwistedSource811.scale v n*bornWeight v n*
    NewtonSource811.edgeWeight v n k2*NewtonSource811.edgeWeight v n k3*
    TwistedChannel.term true v 0 (n+1)*NegativeFace811.leafTerm v k2 (n+1)*
    LowerFaceState811.tail v n k2 k3 t

def birthCoefficient (v : K) (n : ℕ) : K :=
  -dividedFlux v (v^n) ((v^n)^2)*qn v ((n : ℤ)+1)^2*qn v (2*(n : ℤ)+2)

private theorem born_leaf (v : K) [Ore.QGeneric v] (j : ℕ) :
    TwistedChannel.term true v j j = qfac v (2*j)*TwistedChannel.term true v 0 j := by
  have hf := ChannelBoundary811.factorial_reciprocal v j
  unfold TwistedChannel.term
  simp only [Nat.add_zero,Nat.cast_zero,sub_zero,sub_self,
    rf_of_nonneg v (by omega : (0 : ℤ) ≤ 0),Int.toNat_zero,qfac_zero,inv_one,mul_one]
  rw [show j+j=2*j by omega]
  linear_combination -(TwistedChannel.weight true v j*qfac v (2*j)*qn v (2*(j : ℤ)+1))*hf

private theorem born_node (v : K) [Ore.QGeneric v] (j k : ℕ) :
    TwoIndexChannel.term false v j k j = qfac v (2*j)*NegativeFace811.leafTerm v k j := by
  unfold TwoIndexChannel.term TwoIndexChannel.weight NegativeFace811.leafTerm
  simp only [Bool.false_eq_true,↓reduceIte,one_mul,sub_self,rf_of_nonneg v (by omega : (0 : ℤ) ≤ 0),
    Int.toNat_zero,qfac_zero,inv_one,mul_one]
  rw [show j+j=2*j by omega]
  ring

private theorem edge_born_weight (v : K) [Ore.QGeneric v] (n : ℕ) :
    NewtonSource811.edgeWeight v n n*qfac v (2*n+2)^2 =
      -qn v ((n : ℤ)+1)^2*qn v (2*(n : ℤ)+2)*bornWeight v n := by
  have hf (m : ℕ) : qfac v m ≠ 0 := qfac_ne_zero (quantum_generic v m) m le_rfl
  unfold NewtonSource811.edgeWeight bornWeight
  rw [Nat.sub_self,qfac_zero,mul_one,pow_succ (-1 : K) n,
    show n+n+1=2*n+1 by omega]
  have he : qfac v (2*n+2) = qfac v (2*n+1)*qn v (2*(n:ℤ)+2) := by
    convert qfac_succ v (2*n+1) using 1 <;> push_cast <;> ring
  rw [he,qfac_succ v n]
  have hq := quantum_generic v (n+1) (n+1) (by omega) le_rfl
  simp only [Nat.cast_add,Nat.cast_one] at hq ⊢
  field_simp [hf n,hf (2*n+1),hq]

theorem birth_binding (v : K) [Ore.QGeneric v] (n k2 k3 : ℕ) (t : TailCoordinate) :
    faceCorrection v n k2 k3 t = birthCoefficient v n*birth1 v n k2 k3 t := by
  unfold faceCorrection
  rw [unweighted_formula,born_leaf,born_node]
  rw [show 2*(n+1)=2*n+2 by omega]
  unfold WeightedChannelState811.scalar birthCoefficient birth1
  have he := edge_born_weight v n
  linear_combination TwistedSource811.scale v n*NewtonSource811.edgeWeight v n k2*
    NewtonSource811.edgeWeight v n k3*dividedFlux v (v^n) ((v^n)^2)*
    TwistedChannel.term true v 0 (n+1)*NegativeFace811.leafTerm v k2 (n+1)*
    LowerFaceState811.tail v n k2 k3 t*he

/-- The actual finite source relation, with both lower and birth modules.
Every natural color is covered, including the original singular upper edge. -/
theorem actual_source_constraint (v : K) [Ore.QGeneric v] (n k2 k3 : ℕ)
    (h2 : k2 ≤ n) (t : TailCoordinate) :
    (∑ k ∈ Finset.range (n+1), shape v (v^n) ((v^k)^2)*joint v n k k2 k3 t) +
      lowerCoefficient v (v^n) (v^k2)*lowerT v n k2 k3 t +
      birthCoefficient v n*birth1 v n k2 k3 t = 0 := by
  rw [← lower_binding v n k2 k3 h2 t,← birth_binding]
  exact finite_source_constraint v n k2 k3 t

#print axioms cleared_scalar
#print axioms actual_point
#print axioms finite_source_constraint
#print axioms lower_binding
#print axioms birth_binding
#print axioms actual_source_constraint
end
end JonesRec.Holonomic.RankFourPrimitive811
