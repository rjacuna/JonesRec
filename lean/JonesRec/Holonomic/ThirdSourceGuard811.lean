import JonesRec.Holonomic.DominantExponentCone
import JonesRec.Holonomic.ChannelHalfPole811

/-! Natural-lattice nonvanishing of the derived characteristic-zero source
chart factors. The transport excludes its genuine upper endpoint; the
projection is regular there. Original preproduct guards remain separate. -/
namespace JonesRec.Holonomic.ThirdSourceGuard811
open DominantExponentCone
variable {K : Type*} [Field K] [Algebra ℚ K]

structure ProjectionRegular (v N X : K) : Prop where
  v_ne : v ≠ 0
  N_ne : N ≠ 0
  frame : 2*X-1 ≠ 0
  colorPlus : v*N+1 ≠ 0
  colorMinus : v*N-1 ≠ 0
  color2Plus : v^2*N+1 ≠ 0
  color2Minus : v^2*N-1 ≠ 0
  oddPlus : v^3*N^2+1 ≠ 0
  oddMinus : v^3*N^2-1 ≠ 0

structure TransportRegular (v N X : K) : Prop extends ProjectionRegular v N X where
  endpoint : X-N^2 ≠ 0
  self : v^2*X-1 ≠ 0
  mixed : v^4*N^2*X-1 ≠ 0
  extra : v^4*N^2-v^2+1 ≠ 0
  extra2 : v^4*N^4-v^2*N^2-N^2+1 ≠ 0

theorem monomial_add_ne (v : K) (hv : Transcendental ℚ v)
    (a b c : ℕ) (ha : 0 < a) (d : ℤ) (n k : ℕ) :
    v^a*(v^n)^b*(v^k)^c+(d : K) ≠ 0 := by
  have hh := value_ne_zero v hv (((a,b),c),1) [(((0,0),0),d)]
    (by simp [check,ha]) n k
  simpa [value] using hh

theorem projection_regular_at (v : K) (hv : Transcendental ℚ v) (n k : ℕ) :
    ProjectionRegular v (v^n) (v^(2*k)) := by
  have h := value_ne_zero v hv (((1,0),0),1) [] (by decide) n k
  have hv0 : v ≠ 0 := by simpa [value] using h
  refine ⟨hv0,pow_ne_zero _ hv0,ChannelHalfPole811.factor_ne_zero v hv k,?_,?_,?_,?_,?_,?_⟩
  · simpa using monomial_add_ne v hv 1 1 0 (by decide) 1 n k
  · simpa [sub_eq_add_neg] using monomial_add_ne v hv 1 1 0 (by decide) (-1) n k
  · simpa using monomial_add_ne v hv 2 1 0 (by decide) 1 n k
  · simpa [sub_eq_add_neg] using monomial_add_ne v hv 2 1 0 (by decide) (-1) n k
  · simpa using monomial_add_ne v hv 3 2 0 (by decide) 1 n k
  · simpa [sub_eq_add_neg] using monomial_add_ne v hv 3 2 0 (by decide) (-1) n k

theorem transport_regular_at (v : K) (hv : Transcendental ℚ v) (n k : ℕ) (hk : k < n) :
    TransportRegular v (v^n) (v^(2*k)) := by
  have hp := projection_regular_at v hv n k
  refine ⟨hp,?_,?_,?_,?_,?_⟩
  · let t := n-k-1
    have hn : n*2=k*2+2+t*2 := by dsimp [t]; omega
    have h := monomial_add_ne v hv 2 2 0 (by decide) (-1) t k
    have he : v^(2*k)-(v^n)^2 = -(v^k)^2*(v^2*(v^t)^2-1) := by
      rw [show 2*k=k*2 by omega,← pow_mul,hn,pow_add,pow_add]
      simp only [pow_mul]
      ring
    rw [he]
    exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ (pow_ne_zero _ hp.v_ne)))
      (by simpa [sub_eq_add_neg] using h)
  · simpa [pow_mul,Nat.mul_comm,sub_eq_add_neg] using
      monomial_add_ne v hv 2 0 2 (by decide) (-1) n k
  · simpa [pow_mul,Nat.mul_comm,sub_eq_add_neg] using
      monomial_add_ne v hv 4 2 2 (by decide) (-1) n k
  · have h := value_ne_zero v hv (((4,2),0),1)
      [(((2,0),0),-1),(((0,0),0),1)] (by decide) n k
    simpa [value,sub_eq_add_neg,add_assoc] using h
  · have h := value_ne_zero v hv (((4,4),0),1)
      [(((2,2),0),-1),(((0,2),0),-1),(((0,0),0),1)] (by decide) n k
    convert h using 1 <;> simp [value] <;> ring

/-- Literal factor inventory of the derived projection chart. -/
def projectionFactors (v N X : K) : List K :=
  [2*X-1,N,v,v*N+1,v*N-1,v^2*N+1,v^2*N-1,v^3*N^2+1,v^3*N^2-1]

/-- Derived transport factors; the original preproduct inventory is separate. -/
def transportFactors (v N X : K) : List K :=
  projectionFactors v N X ++
    [X-N^2,v^2*X-1,v^4*N^2*X-1,v^4*N^2-v^2+1,v^4*N^4-v^2*N^2-N^2+1]

omit [Algebra ℚ K] in
theorem projection_factors_nonzero (v N X : K) (h : ProjectionRegular v N X) :
    (projectionFactors v N X).Forall (fun f => f ≠ 0) := by
  simp [projectionFactors,h.v_ne,h.N_ne,h.frame,h.colorPlus,h.colorMinus,
    h.color2Plus,h.color2Minus,h.oddPlus,h.oddMinus]

omit [Algebra ℚ K] in
theorem transport_factors_nonzero (v N X : K) (h : TransportRegular v N X) :
    (transportFactors v N X).Forall (fun f => f ≠ 0) := by
  simp [transportFactors,projection_factors_nonzero v N X h.toProjectionRegular,
    h.endpoint,h.self,h.mixed,h.extra,h.extra2]

/- The excluded transport factor really vanishes at the upper endpoint. -/
omit [Algebra ℚ K] in
theorem endpoint_factor_zero (v : K) (n : ℕ) :
    v^(2*n)-(v^n)^2=0 := by
  rw [show 2*n=n*2 by omega,pow_mul,sub_self]

/-- Transcendence is discharged for the actual braid-source parameter. -/
theorem formal_parameter_transcendental :
    Transcendental ℚ ChannelFiniteBox811.formalParameter := by
  have hx : Transcendental ℚ (RatFunc.X : RatFunc ℚ) := by
    convert (RatFunc.transcendental_X (K := ℚ)) using 1
    exact Subsingleton.elim _ _
  exact hx.pow (by decide : 0 < (2 : ℕ))

theorem formal_projection_regular (n k : ℕ) :
    ProjectionRegular ChannelFiniteBox811.formalParameter
      (ChannelFiniteBox811.formalParameter^n) (ChannelFiniteBox811.formalParameter^(2*k)) :=
  projection_regular_at _ formal_parameter_transcendental n k

theorem formal_transport_regular (n k : ℕ) (hk : k < n) :
    TransportRegular ChannelFiniteBox811.formalParameter
      (ChannelFiniteBox811.formalParameter^n) (ChannelFiniteBox811.formalParameter^(2*k)) :=
  transport_regular_at _ formal_parameter_transcendental n k hk

#print axioms projection_regular_at
#print axioms transport_regular_at
#print axioms projection_factors_nonzero
#print axioms transport_factors_nonzero
#print axioms formal_parameter_transcendental
#print axioms formal_projection_regular
#print axioms formal_transport_regular
#print axioms endpoint_factor_zero
end JonesRec.Holonomic.ThirdSourceGuard811
