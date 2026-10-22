import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Tactic.Ring

/-! Character descent used in symbolic_fusion_runtime/descent.py.
The recurrence computes z^n+z^-n in x=-(z+z^-1). Zero-exponent
Weyl orbits are singletons and contribute 1 rather than 2.
-/
namespace JonesRec.SkeinUV.CharacterDescent
open Polynomial
noncomputable section
variable {K : Type*} [CommRing K]

/-- Adjacent signed rescaled Chebyshev polynomials from Mathlib. -/
def tracePair (n : ℕ) : K[X] × K[X] :=
  ((Chebyshev.C K (n : ℤ)).comp (-X),
   (Chebyshev.C K ((n : ℤ)+1)).comp (-X))

@[simp] theorem tracePair_zero : tracePair (K := K) 0 = (C 2, -X) := by
  simp [tracePair, Polynomial.C_ofNat]

@[simp] theorem tracePair_succ (n : ℕ) :
    tracePair (K := K) (n+1) = ((tracePair n).2, -X*(tracePair n).2-(tracePair n).1) := by
  simp only [tracePair, Nat.cast_add, Nat.cast_one]
  rw [show (n : ℤ)+1+1 = (n : ℤ)+2 by ring, Chebyshev.C_add_two]
  simp [sub_comp, mul_comp]

def orbitPolynomial (n : ℕ) : K[X] := if n=0 then 1 else (tracePair n).1

theorem reciprocal_step (z w : K) (h : z*w=1) (n : ℕ) :
    (z+w)*(z^(n+1)+w^(n+1))-(z^n+w^n) = z^(n+2)+w^(n+2) := by
  calc
    _ = z^(n+2)+w^(n+2)+(z*w-1)*(z^n+w^n) := by simp only [pow_succ]; ring
    _ = _ := by rw [h]; ring

theorem tracePair_eval (z w : K) (h : z*w=1) (n : ℕ) :
    (tracePair n).1.eval (-(z+w)) = z^n+w^n ∧
    (tracePair n).2.eval (-(z+w)) = z^(n+1)+w^(n+1) := by
  induction n with
  | zero => constructor <;> simp <;> ring
  | succ n ih =>
    constructor
    · simpa only [tracePair_succ] using ih.2
    · simp only [tracePair_succ, eval_sub, eval_mul, eval_neg, eval_X]
      rw [ih.1, ih.2]
      simpa only [neg_neg, Nat.add_assoc] using reciprocal_step z w h n

/-- The special n=0 convention exactly avoids double-counting a fixed orbit. -/
theorem orbitPolynomial_eval (z w : K) (h : z*w=1) (n : ℕ) :
    (orbitPolynomial n).eval (-(z+w)) = if n=0 then 1 else z^n+w^n := by
  by_cases hn : n=0
  · simp [orbitPolynomial, hn]
  · simp only [orbitPolynomial, if_neg hn]
    exact (tracePair_eval z w h n).1

/-- Two independent inversions give the product used by the descent loop. -/
theorem orbit_product_eval (z zi w wi : K) (hz : z*zi=1) (hw : w*wi=1)
    (i j : ℕ) :
    (orbitPolynomial i).eval (-(z+zi)) * (orbitPolynomial j).eval (-(w+wi)) =
      (if i=0 then 1 else z^i+zi^i) * (if j=0 then 1 else w^j+wi^j) := by
  rw [orbitPolynomial_eval z zi hz, orbitPolynomial_eval w wi hw]

/-- The accepted exponent lattice is rewritten in character variables before
Weyl grouping. This is the exact e-2i-2j shift in descent.descend. -/
theorem lattice_transport {G : Type*} [CommGroup G] (A u v : G) (e i j : ℤ) :
    A^e * u^(2*i) * v^(4*j) =
      A^(e-2*i-2*j) * (A^(2:ℤ)*u^(2:ℤ))^i * (A^(2:ℤ)*v^(4:ℤ))^j := by
  simp only [mul_zpow, ← zpow_mul]
  have hA : A^(e-2*i-2*j) * A^(2*i) * A^(2*j) = A^e := by
    rw [← zpow_add, ← zpow_add]
    congr 1
    ring
  calc
    _ = A^e * (u^(2*i) * v^(4*j)) := by ac_rfl
    _ = (A^(e-2*i-2*j) * A^(2*i) * A^(2*j)) * (u^(2*i) * v^(4*j)) := by rw [hA]
    _ = _ := by simp only [mul_assoc, mul_left_comm, mul_comm]

/-- A finite list of Weyl orbits descends term by term; no interpolation or
numerical sample is used. The input grouping must account for every monomial. -/
theorem finite_orbit_descent {I : Type*} (terms : List I)
    (coeff : I → K) (ix iy : I → ℕ) (z zi w wi : K)
    (hz : z*zi=1) (hw : w*wi=1) :
    (terms.map (fun k => coeff k * (orbitPolynomial (ix k)).eval (-(z+zi)) *
      (orbitPolynomial (iy k)).eval (-(w+wi)))).sum =
    (terms.map (fun k => coeff k * (if ix k=0 then 1 else z^(ix k)+zi^(ix k)) *
      (if iy k=0 then 1 else w^(iy k)+wi^(iy k)))).sum := by
  congr 1
  apply List.map_congr_left
  intro k _
  rw [orbitPolynomial_eval z zi hz, orbitPolynomial_eval w wi hw]

end
end JonesRec.SkeinUV.CharacterDescent
#print axioms JonesRec.SkeinUV.CharacterDescent.tracePair_eval
#print axioms JonesRec.SkeinUV.CharacterDescent.orbitPolynomial_eval
#print axioms JonesRec.SkeinUV.CharacterDescent.orbit_product_eval

#print axioms JonesRec.SkeinUV.CharacterDescent.lattice_transport
#print axioms JonesRec.SkeinUV.CharacterDescent.finite_orbit_descent
