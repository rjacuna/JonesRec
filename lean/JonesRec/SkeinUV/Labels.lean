import JonesRec.QuantumInteger

/-! Affine labels used by symbolic_fusion_runtime/generic.py.
Only additive semantics are covered here. The lexicographic generic chamber,
admissibility and specialization of channel bounds are separate obligations. -/
namespace JonesRec.SkeinUV

structure Label where
  a : ℤ
  b : ℤ
  c : ℤ
  deriving DecidableEq

namespace Label

def add (l m : Label) : Label := ⟨l.a + m.a, l.b + m.b, l.c + m.c⟩
def neg (l : Label) : Label := ⟨-l.a, -l.b, -l.c⟩
def constant (n : ℤ) : Label := ⟨0, 0, n⟩
def evaluate (l : Label) (a b : ℤ) : ℤ := l.a * a + l.b * b + l.c

@[simp] theorem evaluate_add (l m : Label) (a b : ℤ) :
    (l.add m).evaluate a b = l.evaluate a b + m.evaluate a b := by
  simp only [evaluate, add]; ring

@[simp] theorem evaluate_neg (l : Label) (a b : ℤ) :
    l.neg.evaluate a b = -l.evaluate a b := by
  simp only [evaluate, neg]; ring

@[simp] theorem evaluate_constant (n a b : ℤ) :
    (constant n).evaluate a b = n := by simp [evaluate, constant]

variable {G : Type*} [CommGroup G]

/-- Sage's power(l) = u^l.a * v^l.b * A^l.c. -/
def power (A u v : G) (l : Label) : G := u ^ l.a * v ^ l.b * A ^ l.c

theorem power_add (A u v : G) (l m : Label) :
    power A u v (l.add m) = power A u v l * power A u v m := by
  simp only [power, add, zpow_add]; ac_rfl

theorem power_neg (A u v : G) (l : Label) :
    power A u v l.neg = (power A u v l)⁻¹ := by
  simp [power, neg, mul_inv_rev]; ac_rfl

/-- Specializing u=A^a and v=A^b gives the integer-colored monomial. -/
theorem power_specialize (A : G) (l : Label) (a b : ℤ) :
    power A (A ^ a) (A ^ b) l = A ^ l.evaluate a b := by
  simp only [power, evaluate, ← zpow_mul, ← zpow_add]
  congr 1 <;> ring

end Label
end JonesRec.SkeinUV

#print axioms JonesRec.SkeinUV.Label.power_specialize
#print axioms JonesRec.SkeinUV.Label.power_add
