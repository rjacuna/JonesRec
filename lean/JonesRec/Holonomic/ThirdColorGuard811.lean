import JonesRec.Holonomic.ThirdSourceGuard811

/-! The full coupled color matrix has additional derived factors. Color
transport is regular at k3=n: its forward factor is X3-v⁴N², not X3-N².
Original preproduct guard bindings remain separate. -/
namespace JonesRec.Holonomic.ThirdColorGuard811
open DominantExponentCone ThirdSourceGuard811
variable {K : Type*} [Field K] [Algebra ℚ K]

structure Regular (v N X : K) : Prop extends ProjectionRegular v N X where
  X_ne : X ≠ 0
  quantumPlus : v+1 ≠ 0
  quantumMinus : v-1 ≠ 0
  color3Plus : v^3*N+1 ≠ 0
  color3Minus : v^3*N-1 ≠ 0
  evenPlus : v^4*N^2+1 ≠ 0
  odd5Plus : v^5*N^2+1 ≠ 0
  odd5Minus : v^5*N^2-1 ≠ 0
  forward : X-v^4*N^2 ≠ 0
  mixed : v^4*N^2*X-1 ≠ 0
  extra : v^4*N^2-v^2+1 ≠ 0
  extra2 : v^4*N^4-v^2*N^2-N^2+1 ≠ 0

theorem regular_at (v : K) (hv : Transcendental ℚ v) (n k : ℕ) (hk : k ≤ n) :
    Regular v (v^n) (v^(2*k)) := by
  have hp := projection_regular_at v hv n k
  refine ⟨hp,pow_ne_zero _ hp.v_ne,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa using monomial_add_ne v hv 1 0 0 (by decide) 1 n k
  · simpa [sub_eq_add_neg] using monomial_add_ne v hv 1 0 0 (by decide) (-1) n k
  · simpa using monomial_add_ne v hv 3 1 0 (by decide) 1 n k
  · simpa [sub_eq_add_neg] using monomial_add_ne v hv 3 1 0 (by decide) (-1) n k
  · simpa using monomial_add_ne v hv 4 2 0 (by decide) 1 n k
  · simpa using monomial_add_ne v hv 5 2 0 (by decide) 1 n k
  · simpa [sub_eq_add_neg] using monomial_add_ne v hv 5 2 0 (by decide) (-1) n k
  · let t := n-k
    have hn : n*2=k*2+t*2 := by dsimp [t]; omega
    have h := monomial_add_ne v hv 4 2 0 (by decide) (-1) t k
    have he : v^(2*k)-v^4*(v^n)^2 = -(v^k)^2*(v^4*(v^t)^2-1) := by
      rw [show 2*k=k*2 by omega,← pow_mul,hn,pow_add]
      simp only [pow_mul]
      ring
    rw [he]
    exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ (pow_ne_zero _ hp.v_ne)))
      (by simpa [sub_eq_add_neg] using h)
  · simpa [pow_mul,Nat.mul_comm,sub_eq_add_neg] using
      monomial_add_ne v hv 4 2 2 (by decide) (-1) n k
  · have h := value_ne_zero v hv (((4,2),0),1)
      [(((2,0),0),-1),(((0,0),0),1)] (by decide) n k
    simpa [value,sub_eq_add_neg,add_assoc] using h
  · have h := value_ne_zero v hv (((4,4),0),1)
      [(((2,2),0),-1),(((0,2),0),-1),(((0,0),0),1)] (by decide) n k
    convert h using 1 <;> simp [value] <;> ring

/-- Literal derived factor inventory of the complete color matrix. -/
def factors (v N X : K) : List K :=
  [X-v^4*N^2,2*X-1,N,X,v,v+1,v-1,v*N+1,v*N-1,v^2*N+1,v^2*N-1,
   v^3*N+1,v^3*N-1,v^3*N^2+1,v^3*N^2-1,v^4*N^2+1,
   v^4*N^2-v^2+1,v^4*N^2*X-1,v^4*N^4-v^2*N^2-N^2+1,v^5*N^2+1,v^5*N^2-1]

omit [Algebra ℚ K] in
theorem factors_nonzero (v N X : K) (h : Regular v N X) :
    (factors v N X).Forall (fun f => f ≠ 0) := by
  simp [factors,h.forward,h.frame,h.N_ne,h.X_ne,h.v_ne,h.quantumPlus,h.quantumMinus,
    h.colorPlus,h.colorMinus,h.color2Plus,h.color2Minus,h.color3Plus,h.color3Minus,
    h.oddPlus,h.oddMinus,h.evenPlus,h.extra,h.mixed,h.extra2,h.odd5Plus,h.odd5Minus]

theorem formal_regular (n k : ℕ) (hk : k ≤ n) :
    Regular ChannelFiniteBox811.formalParameter
      (ChannelFiniteBox811.formalParameter^n) (ChannelFiniteBox811.formalParameter^(2*k)) :=
  regular_at _ formal_parameter_transcendental n k hk

#print axioms regular_at
#print axioms factors_nonzero
#print axioms formal_regular
end JonesRec.Holonomic.ThirdColorGuard811
