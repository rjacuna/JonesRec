import JonesRec.Holonomic.ThirdSourceGuard811

/-! Original denominator atom palette for the remaining selected e0 local
coefficient classes. Natural evaluation precedes rational-DAG reduction. -/
namespace JonesRec.Holonomic.PhysicalSecondLocalAtoms811
noncomputable section
variable {K : Type*} [Field K]

def atom0 (v N Y Z : K) : K := N
def atom1 (v N Y Z : K) : K := v
def atom2 (v N Y Z : K) : K := v^2*N-1
def atom3 (v N Y Z : K) : K := v^2*N+1
def atom4 (v N Y Z : K) : K := v^4*N^2*Z-1
def atom5 (v N Y Z : K) : K := v^4*N^2*Y-1
def atom6 (v N Y Z : K) : K := v^2*Y-1
def atom7 (v N Y Z : K) : K := Y
def atom8 (v N Y Z : K) : K := N^2-Y
def atom9 (v N Y Z : K) : K := 2*Z-1
def atom10 (v N Y Z : K) : K := Z
def atom11 (v N Y Z : K) : K := v^3*N^2-1
def atom12 (v N Y Z : K) : K := v^3*N^2+1
def atom13 (v N Y Z : K) : K := v*N-1
def atom14 (v N Y Z : K) : K := v*N+1

structure Regular (v N Y Z : K) : Prop where
  a0 : atom0 v N Y Z ≠ 0
  a1 : atom1 v N Y Z ≠ 0
  a2 : atom2 v N Y Z ≠ 0
  a3 : atom3 v N Y Z ≠ 0
  a4 : atom4 v N Y Z ≠ 0
  a5 : atom5 v N Y Z ≠ 0
  a6 : atom6 v N Y Z ≠ 0
  a7 : atom7 v N Y Z ≠ 0
  a8 : atom8 v N Y Z ≠ 0
  a9 : atom9 v N Y Z ≠ 0
  a10 : atom10 v N Y Z ≠ 0
  a11 : atom11 v N Y Z ≠ 0
  a12 : atom12 v N Y Z ≠ 0
  a13 : atom13 v N Y Z ≠ 0
  a14 : atom14 v N Y Z ≠ 0

theorem regular_at [Algebra ℚ K] (v : K) [Ore.QGeneric v]
    (hv : Transcendental ℚ v) (n k2 k3 : ℕ) (hk : k2<n) :
    Regular v (v^n) ((v^k2)^2) ((v^k3)^2) := by
  have hp := ThirdSourceGuard811.projection_regular_at v hv n k3
  have ht := ThirdSourceGuard811.transport_regular_at v hv n k2 hk
  constructor
  · exact hp.N_ne
  · exact hp.v_ne
  · exact hp.color2Minus
  · exact hp.color2Plus
  · simpa [atom4,pow_mul,Nat.mul_comm,sub_eq_add_neg] using
      ThirdSourceGuard811.monomial_add_ne v hv 4 2 2 (by decide) (-1) n k3
  · simpa [atom5,pow_mul,Nat.mul_comm] using ht.mixed
  · simpa [atom6,pow_mul,Nat.mul_comm] using ht.self
  · exact pow_ne_zero _ (pow_ne_zero _ hp.v_ne)
  · simpa [atom8,neg_sub,pow_mul,Nat.mul_comm] using neg_ne_zero.mpr ht.endpoint
  · simpa [atom9,pow_mul,Nat.mul_comm] using hp.frame
  · exact pow_ne_zero _ (pow_ne_zero _ hp.v_ne)
  · exact hp.oddMinus
  · exact hp.oddPlus
  · exact hp.colorMinus
  · exact hp.colorPlus

#print axioms regular_at
end
end JonesRec.Holonomic.PhysicalSecondLocalAtoms811
