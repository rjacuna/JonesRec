import JonesRec.Holonomic.ThirdEndpointTail811

/-! The three literal endpoint fractions from the immutable source bridge
actual_integrated_third_endpoint_bridge.json, SHA256
b8898f36c85e1f819f34dc15ed7297d18fc94acc6a912923607ac048470233b1.
All original denominators remain explicit and are nonzero on the actual
natural lattice, including both remaining-index endpoints. -/
namespace JonesRec.Holonomic.ThirdEndpointRational811
open QSeries QSeries.RacahNewton ThirdEndpointTail811
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 2000000

def middleNumerator (v N X : K) : K := v^4*N^2-v^2*N^2-v^2*X+X
def middleDenominator (v N X : K) : K := v^10*N^8*X-v^8*N^6-v^4*N^4*X+v^2*N^2
def leafNumerator (v N : K) : K := -v^10*N^8+v^8*N^8
def leafDenominator (v N : K) : K := v^6*N^4-1
def outsideNumerator (v N : K) : K := -v^3*N^2+v
def outsideDenominator (v N : K) : K := v^4*N^2-v^2*N^2+v^2-1

def middle (v N X : K) : K := middleNumerator v N X/middleDenominator v N X
def leaf (v N : K) : K := leafNumerator v N/leafDenominator v N
def outside (v N : K) : K := outsideNumerator v N/outsideDenominator v N
def tail (v N X : K) : Fin 4 → K :=
  fun t => outside v N*(![middle v N X*leaf v N,middle v N X,leaf v N,1] : Fin 4 → K) t

structure Regular (v N X : K) : Prop where
  v_ne : v ≠ 0
  N_ne : N ≠ 0
  quantum : v^2-1 ≠ 0
  color : v^2*N^2-1 ≠ 0
  color3 : v^6*N^4-1 ≠ 0
  mixed : v^2*N^2*X-1 ≠ 0
  color_plus : v^2*N^2+1 ≠ 0

theorem original_factorization (v N X : K) :
    middleDenominator v N X=v^2*N^2*(v^6*N^4-1)*(v^2*N^2*X-1) ∧
      outsideDenominator v N=(v^2-1)*(v^2*N^2+1) := by
  constructor
  · unfold middleDenominator
    ring
  · unfold outsideDenominator
    ring

theorem original_denominators_ne (v N X : K) (h : Regular v N X) :
    middleDenominator v N X ≠ 0 ∧ leafDenominator v N ≠ 0 ∧ outsideDenominator v N ≠ 0 := by
  rw [(original_factorization v N X).1,(original_factorization v N X).2]
  exact ⟨mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ h.v_ne)
    (pow_ne_zero _ h.N_ne)) h.color3) h.mixed,h.color3,mul_ne_zero h.quantum h.color_plus⟩

theorem regular_at (v : K) [Ore.QGeneric v] (n k : ℕ) :
    Regular v (v^n) ((v^k)^2) := by
  have hv : v ≠ 0 := Ore.QGeneric.ne_zero
  have hplus : v^2*(v^n)^2+1 ≠ 0 := by
    intro he
    have hz : v^4*(v^n)^4-1 ≠ 0 := by
      simpa only [pow_add,pow_mul] using power_minus_ne v (4+n*4) (by omega)
    apply hz
    linear_combination (v^2*(v^n)^2-1)*he
  refine ⟨hv,pow_ne_zero _ hv,
    power_minus_ne v 2 (by omega),?_,?_,?_,hplus⟩
  all_goals
    simp only [← pow_mul,← pow_add]
    apply power_minus_ne
    omega

private theorem quantum_den_ne (v : K) (hv : v ≠ 0) (hS : v^2-1 ≠ 0) : v-v⁻¹ ≠ 0 := by
  have he : v*(v-v⁻¹)=v^2-1 := by field_simp [hv]
  intro hz
  apply hS
  rw [← he,hz,mul_zero]

private theorem quantum_triple (v N : K) (hv : v ≠ 0) (hN : N ≠ 0) (hS : v^2-1 ≠ 0) :
    Q v (v^3*N^2)=(v^6*N^4-1)/(v^2*N^2*(v^2-1)) := by
  unfold Q
  field_simp [hv,hN,hS,quantum_den_ne v hv hS]

private theorem quantum_sum (v N V : K) (hv : v ≠ 0) (hN : N ≠ 0) (hV : V ≠ 0) (hS : v^2-1 ≠ 0) :
    Q v (v*N*V)=(v^2*N^2*V^2-1)/(N*V*(v^2-1)) := by
  unfold Q
  field_simp [hv,hN,hV,hS,quantum_den_ne v hv hS]

private theorem quantum_difference (v N V : K) (hv : v ≠ 0) (hN : N ≠ 0) (hV : V ≠ 0) (hS : v^2-1 ≠ 0) :
    Q v (v*N/V)=(v^2*N^2-V^2)/(N*V*(v^2-1)) := by
  unfold Q
  field_simp [hv,hN,hV,hS,quantum_den_ne v hv hS]

private theorem quantum_double (v N : K) (hv : v ≠ 0) (hN : N ≠ 0) (hS : v^2-1 ≠ 0) :
    Q v (v^2*N^2)=(v^2*N^2-1)*(v^2*N^2+1)/(v*N^2*(v^2-1)) := by
  unfold Q
  field_simp [hv,hN,hS,quantum_den_ne v hv hS]
  ring

private theorem middle_algebra (v N V : K) (h : Regular v N (V^2)) (hV : V ≠ 0) :
    v^(-4:ℤ)*N^(-4:ℤ)*Q v (v*N/V)/
      (Q v (v^3*N^2)*Q v (v*N*V))=middle v N (V^2) := by
  rw [quantum_difference v N V h.v_ne h.N_ne hV h.quantum,
    quantum_triple v N h.v_ne h.N_ne h.quantum,quantum_sum v N V h.v_ne h.N_ne hV h.quantum]
  unfold middle
  rw [(original_factorization v N (V^2)).1]
  unfold middleNumerator
  simp only [zpow_neg,zpow_ofNat]
  field_simp [h.v_ne,h.N_ne,hV,h.quantum,h.color3,h.mixed]
  ring

private theorem leaf_algebra (v N : K) (h : Regular v N 1) :
    -v^6*N^6/Q v (v^3*N^2)=leaf v N := by
  rw [quantum_triple v N h.v_ne h.N_ne h.quantum]
  unfold leaf leafNumerator leafDenominator
  field_simp [h.v_ne,h.N_ne,h.quantum,h.color3]
  ring

private theorem outside_algebra (v N : K) (h : Regular v N 1) :
    -(Q v (v*N))^2/Q v (v^2*N^2)=outside v N := by
  have hs : Q v (v*N)=(v^2*N^2-1)/(N*(v^2-1)) := by
    simpa using quantum_sum v N 1 h.v_ne h.N_ne one_ne_zero h.quantum
  rw [hs,quantum_double v N h.v_ne h.N_ne h.quantum]
  unfold outside
  rw [(original_factorization v N 1).2]
  unfold outsideNumerator
  field_simp [h.v_ne,h.N_ne,h.quantum,h.color,h.color_plus]
  ring

theorem middle_at (v : K) [Ore.QGeneric v] (n k : ℕ) :
    middleRatio v n k=middle v (v^n) ((v^k)^2) := by
  have hv : v ≠ 0 := Ore.QGeneric.ne_zero
  have hsum := TwistedChannel.qn_sum_nat v hv n k 1
  have hdiff := TwistedChannel.qn_difference_nat v hv n k 1
  have hdouble := TwistedChannel.qn_sum_nat v hv n n 3
  simp only [zpow_ofNat,pow_one] at hsum hdiff hdouble
  unfold middleRatio
  rw [show (n:ℤ)+1-k=(n:ℤ)-k+1 by ring,hdiff,
    show 2*(n:ℤ)+3=(n:ℤ)+n+3 by ring,hdouble,hsum,
    show -((4:ℤ)*n+4)=(-4)*(n:ℤ)+(-4) by ring,TwistedChannel.power_affine v hv]
  have he : v^3*v^n*v^n=v^3*(v^n)^2 := by ring
  rw [he]
  simpa only [mul_assoc] using middle_algebra v (v^n) (v^k) (regular_at v n k) (pow_ne_zero _ hv)

theorem leaf_at (v : K) [Ore.QGeneric v] (n : ℕ) :
    leafRatio v n=leaf v (v^n) := by
  have hv : v ≠ 0 := Ore.QGeneric.ne_zero
  have hdouble := TwistedChannel.qn_sum_nat v hv n n 3
  simp only [zpow_ofNat] at hdouble
  unfold leafRatio
  rw [show 2*(n:ℤ)+3=(n:ℤ)+n+3 by ring,hdouble,TwistedChannel.power_affine v hv]
  have he : v^3*v^n*v^n=v^3*(v^n)^2 := by ring
  rw [he]
  simpa only [zpow_ofNat,neg_mul] using leaf_algebra v (v^n) (by simpa using regular_at v n 0)

theorem outside_at (v : K) [Ore.QGeneric v] (n : ℕ) :
    outsideRatio v n=outside v (v^n) := by
  have hv : v ≠ 0 := Ore.QGeneric.ne_zero
  have hsingle := TwistedChannel.qn_sum_nat v hv n 0 1
  have hdouble := TwistedChannel.qn_sum_nat v hv n n 2
  simp only [zpow_ofNat,pow_one,Nat.cast_zero,add_zero,pow_zero,mul_one] at hsingle hdouble
  unfold outsideRatio
  rw [hsingle,show 2*(n:ℤ)+2=(n:ℤ)+n+2 by ring,hdouble]
  have he : v^2*v^n*v^n=v^2*(v^n)^2 := by ring
  rw [he]
  exact outside_algebra v (v^n) (by simpa using regular_at v n 0)

theorem tail_at (v : K) [Ore.QGeneric v] (n k : ℕ) (t : Fin 4) :
    weightedTail v n k t=tail v (v^n) ((v^k)^2) t := by
  simp only [weightedTail,tailRatios,tail,middle_at,leaf_at,outside_at]

/-- The four original nonzero fractions in the serialized44-by11 map. -/
def tailNumerator (v N X : K) : Fin 4 → K := ![
  v^13*N^10-v^11*N^10-v^11*N^8*X-v^11*N^8+v^9*N^8*X+v^9*N^8+v^9*N^6*X-v^7*N^6*X,
  -v^4*N^4+v^2*N^2*X+v^2*N^2-X,
  v^11*N^10-v^9*N^8,
  -v^3*N^2+v]
def tailDenominator (v N X : K) : Fin 4 → K := ![
  v^16*N^12*X+v^14*N^10*X-v^14*N^10-v^12*N^8-2*v^10*N^8*X-2*v^8*N^6*X+
    2*v^8*N^6+2*v^6*N^4+v^4*N^4*X+v^2*N^2*X-v^2*N^2-1,
  v^11*N^10*X+v^9*N^8*X-v^9*N^8-v^7*N^6-v^5*N^6*X-v^3*N^4*X+v^3*N^4+v*N^2,
  v^8*N^6+v^6*N^4-v^2*N^2-1,
  v^4*N^2-v^2*N^2+v^2-1]
def tailFraction (v N X : K) (t : Fin 4) : K := tailNumerator v N X t/tailDenominator v N X t

theorem tail_factors (v N X : K) :
    tailNumerator v N X=![
      v^7*N^6*(v^2-1)*(v^2*N^2-1)*(v^2*N^2-X),
      -(v^2*N^2-1)*(v^2*N^2-X),v^9*N^8*(v^2*N^2-1),-v*(v^2*N^2-1)] ∧
    tailDenominator v N X=![
      (v^2*N^2+1)*(v^6*N^4-1)^2*(v^2*N^2*X-1),
      v*N^2*(v^2*N^2+1)*(v^6*N^4-1)*(v^2*N^2*X-1),
      (v^2*N^2+1)*(v^6*N^4-1),(v^2-1)*(v^2*N^2+1)] := by
  constructor <;> ext t <;> fin_cases t <;> simp [tailNumerator,tailDenominator] <;> ring

theorem tail_denominators_ne (v N X : K) (h : Regular v N X) (t : Fin 4) :
    tailDenominator v N X t ≠ 0 := by
  rw [(tail_factors v N X).2]
  fin_cases t <;> simp only [Fin.reduceFinMk,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_succ,Matrix.head_cons]
  · exact mul_ne_zero (mul_ne_zero h.color_plus (pow_ne_zero _ h.color3)) h.mixed
  · exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h.v_ne
      (pow_ne_zero _ h.N_ne)) h.color_plus) h.color3) h.mixed
  · exact mul_ne_zero h.color_plus h.color3
  · exact mul_ne_zero h.quantum h.color_plus

theorem tail_fraction_binding (v N X : K) (h : Regular v N X) (t : Fin 4) :
    tailFraction v N X t=tail v N X t := by
  have hm : middleNumerator v N X=(v^2-1)*(v^2*N^2-X) := by unfold middleNumerator; ring
  have hl : leafNumerator v N= -v^8*N^8*(v^2-1) := by unfold leafNumerator; ring
  have ho : outsideNumerator v N= -v*(v^2*N^2-1) := by unfold outsideNumerator; ring
  unfold tailFraction tail middle leaf outside
  rw [(tail_factors v N X).1,(tail_factors v N X).2,
    (original_factorization v N X).1,(original_factorization v N X).2,hm,hl,ho]
  unfold leafDenominator
  fin_cases t <;> simp <;>
    field_simp [h.v_ne,h.N_ne,h.quantum,h.color3,h.mixed,h.color_plus] <;> ring

theorem original_tail_at (v : K) [Ore.QGeneric v] (n k : ℕ) (t : Fin 4) :
    weightedTail v n k t=tailFraction v (v^n) ((v^k)^2) t := by
  rw [tail_fraction_binding v (v^n) ((v^k)^2) (regular_at v n k),tail_at]

#print axioms original_factorization
#print axioms original_denominators_ne
#print axioms regular_at
#print axioms middle_at
#print axioms leaf_at
#print axioms outside_at
#print axioms tail_at
#print axioms tail_factors
#print axioms tail_denominators_ne
#print axioms tail_fraction_binding
#print axioms original_tail_at
end
end JonesRec.Holonomic.ThirdEndpointRational811
