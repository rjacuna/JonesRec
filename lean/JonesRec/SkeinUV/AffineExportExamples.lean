import JonesRec.SkeinUV.AffineExportTable

namespace JonesRec.SkeinUV.AffineExportExamples
open RationalReplay RationalReplay.Wire

-- Duplicate exponent rows are summed rather than assumed canonical.
def two : Certificate := .constant 2 ⟨[(0,1),(0,1)],[(0,1)]⟩
example : two.check=true := by decide +kernel

-- Cross multiplication cannot accept a bogus numerator or a zero denominator.
example : (Certificate.constant 2 ⟨[(0,3)],[(0,1)]⟩).check=false := by decide +kernel
example : (Certificate.constant 2 ⟨[(0,2)],[]⟩).check=false := by decide +kernel
example : (Certificate.constant 2 ⟨[(0,2)],[(0,1),(0,-1)]⟩).check=false := by decide +kernel

-- The inverse of an identically zero value is rejected at its own node.
example : (Certificate.inv (.constant 0 ⟨[],[(0,1)]⟩) ⟨[],[(0,1)]⟩).check=false := by
  decide +kernel

-- Negative exponents are genuine Laurent monomials.
def inverseMonomial : Certificate := .monomial (-2,1,-1) ⟨[((-2,1,-1),1)],[(0,1)]⟩
example : inverseMonomial.check=true := by decide +kernel
example : inverseMonomial.checkAgainst (.monomial (-2,1,-1))=true := by decide +kernel
example : inverseMonomial.checkAgainst (.monomial (-2,1,1))=false := by decide +kernel

end JonesRec.SkeinUV.AffineExportExamples
