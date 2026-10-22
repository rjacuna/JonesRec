import JonesRec.SkeinUV.RationalReplay

/-! Computable wire representation for sparse Laurent polynomials. Reflection
uses rational coefficient sums on finite lists; its soundness is proved against
Mathlib's additive monoid algebra. No native-code evaluation axiom is used. -/
namespace JonesRec.SkeinUV.RationalReplay
namespace Wire
abbrev Polynomial := List (Key × ℚ)

def coefficient (p : Polynomial) (k : Key) : ℚ :=
  match p with
  | [] => 0
  | (j,c)::rest => (if k=j then c else 0)+coefficient rest k

noncomputable def polynomial : Polynomial → Poly
  | [] => 0
  | row::rest => AddMonoidAlgebra.single row.1 row.2+polynomial rest

def keys (p : Polynomial) : List Key := p.map Prod.fst

def equal (p q : Polynomial) : Bool :=
  (keys p ++ keys q).eraseDups.all (fun k => decide (coefficient p k=coefficient q k))

def mul : Polynomial → Polynomial → Polynomial
  | [], _ => []
  | x::xs, q => (q.map fun y => (x.1+y.1,x.2*y.2)) ++ mul xs q

theorem coefficient_polynomial (p : Polynomial) (k : Key) :
    (polynomial p).coeff k=coefficient p k := by
  induction p with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨j,c⟩
    simp [polynomial,coefficient,ih,AddMonoidAlgebra.coeff_single,Finsupp.single_apply,eq_comm]

theorem coefficient_zero_of_not_mem (p : Polynomial) (k : Key) (h : k ∉ keys p) :
    coefficient p k=0 := by
  induction p with
  | nil => rfl
  | cons x xs ih =>
    simp only [keys,List.map_cons,List.mem_cons,not_or] at h
    simp [coefficient,h.1,ih h.2]

theorem equal_iff (p q : Polynomial) : equal p q=true ↔ polynomial p=polynomial q := by
  constructor
  · intro h
    apply AddMonoidAlgebra.ext
    ext k
    rw [coefficient_polynomial,coefficient_polynomial]
    by_cases hk : k ∈ keys p ++ keys q
    · exact of_decide_eq_true ((List.all_eq_true.mp h) k (by simpa only [List.mem_eraseDups] using hk))
    · simp only [List.mem_append,not_or] at hk
      rw [coefficient_zero_of_not_mem p k hk.1,coefficient_zero_of_not_mem q k hk.2]
  · intro h
    apply List.all_eq_true.mpr
    intro k hk
    apply decide_eq_true
    have he := congrArg (fun v : Poly => v.coeff k) h
    simpa only [coefficient_polynomial] using he

theorem polynomial_append (p q : Polynomial) : polynomial (p++q)=polynomial p+polynomial q := by
  induction p with
  | nil => simp [polynomial]
  | cons x xs ih => simp [polynomial,ih,add_assoc]

theorem polynomial_map_mul (x : Key×ℚ) (q : Polynomial) :
    polynomial (q.map fun y => (x.1+y.1,x.2*y.2)) =
      AddMonoidAlgebra.single x.1 x.2*polynomial q := by
  induction q with
  | nil => simp [polynomial]
  | cons y ys ih =>
    simp [polynomial,ih,mul_add,AddMonoidAlgebra.single_mul_single]

theorem polynomial_mul (p q : Polynomial) : polynomial (mul p q)=polynomial p*polynomial q := by
  induction p with
  | nil => simp [mul,polynomial]
  | cons x xs ih => simp [mul,polynomial_append,polynomial_map_mul,ih,polynomial,add_mul]

structure Fraction where
  numerator : Polynomial
  denominator : Polynomial
  deriving DecidableEq

noncomputable def Fraction.decode (p : Fraction) : RationalReplay.Fraction := ⟨polynomial p.numerator,polynomial p.denominator⟩
def Fraction.equivalent (p q : Fraction) : Bool := equal (mul p.numerator q.denominator) (mul q.numerator p.denominator)

theorem Fraction.equivalent_iff (p q : Fraction) : p.equivalent q=true ↔ p.decode.equivalent q.decode := by
  simp only [Fraction.equivalent,equal_iff,polynomial_mul,Fraction.decode,RationalReplay.Fraction.equivalent]

end Wire
end JonesRec.SkeinUV.RationalReplay
#print axioms JonesRec.SkeinUV.RationalReplay.Wire.equal_iff
#print axioms JonesRec.SkeinUV.RationalReplay.Wire.Fraction.equivalent_iff
