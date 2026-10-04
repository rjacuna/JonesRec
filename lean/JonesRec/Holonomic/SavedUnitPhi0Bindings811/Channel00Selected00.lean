import Mathlib.Tactic
set_option autoImplicit false
namespace JonesRec.Holonomic.SavedUnitPhi0Bindings811.Channel00Selected00
variable {K : Type*} [Field K]
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
def original_numerator (v N Z : K) : K := ((1 : K)*v^10*N^6*Z^2 + (-1 : K)*v^8*N^4*Z^3 + (-1 : K)*v^6*N^4*Z^1 + (1 : K)*v^4*N^2*Z^2 + (-1 : K)*v^2*N^2*Z^1 + (1 : K)*Z^2)
def original_denominator (v N Z : K) : K := ((1 : K)*v^10*N^6*Z^2 + (-1 : K)*v^10*N^4*Z^3 + (-2 : K)*v^8*N^6*Z^1 + (2 : K)*v^8*N^4*Z^2 + (1 : K)*v^6*N^6 + (-1 : K)*v^6*N^4*Z^1)
def original (v N Z : K) : K := original_numerator v N Z / original_denominator v N Z
def basis_numerator (v N Z : K) : K := ((1 : K)*v^4*N^2*Z^2 + (-1 : K)*v^2*Z^3)
def basis_denominator (v N Z : K) : K := ((1 : K)*v^4*N^2*Z^2 + (-1 : K)*v^4*Z^3 + (-2 : K)*v^2*N^2*Z^1 + (2 : K)*v^2*Z^2 + (1 : K)*N^2 + (-1 : K)*Z^1)
def basis (v N Z : K) : K := basis_numerator v N Z / basis_denominator v N Z
def unit_numerator (v N Z : K) : K := (0 : K)
def unit_denominator (v N Z : K) : K := ((1 : K))
def unit (v N Z : K) : K := unit_numerator v N Z / unit_denominator v N Z
def residue_numerator (v N Z : K) : K := ((-1 : K)*v^6*N^4*Z^1 + (1 : K)*v^4*N^2*Z^2 + (-1 : K)*v^2*N^2*Z^1 + (1 : K)*Z^2)
def residue_denominator (v N Z : K) : K := ((1 : K)*v^10*N^6*Z^2 + (-1 : K)*v^10*N^4*Z^3 + (-2 : K)*v^8*N^6*Z^1 + (2 : K)*v^8*N^4*Z^2 + (1 : K)*v^6*N^6 + (-1 : K)*v^6*N^4*Z^1)
def residue (v N Z : K) : K := residue_numerator v N Z / residue_denominator v N Z
theorem coefficient_binding (v N Z : K)
    (horiginal : original_denominator v N Z ≠ 0)
    (hbasis : basis_denominator v N Z ≠ 0)
    (hresidue : residue_denominator v N Z ≠ 0)
    : original v N Z = basis v N Z + unit v N Z + residue v N Z := by
  unfold original basis unit residue
  field_simp [horiginal, hbasis, hresidue]
  simp only [original_numerator, original_denominator, basis_numerator, basis_denominator, unit_numerator, unit_denominator, residue_numerator, residue_denominator]
  ring
#print axioms coefficient_binding
end JonesRec.Holonomic.SavedUnitPhi0Bindings811.Channel00Selected00
