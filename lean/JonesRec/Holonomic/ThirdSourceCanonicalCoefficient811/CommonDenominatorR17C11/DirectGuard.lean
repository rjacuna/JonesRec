import JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR17C3.DirectGuard
namespace JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR17C11.DirectGuard
noncomputable section
variable {K : Type*} [Field K]
abbrev denominator (v N Z Y : K) : K := CommonDenominatorR17C3.DirectGuard.denominator v N Z Y
theorem nonzero_at (v : K) [Ore.QGeneric v] (n k2 k3 : ℕ) (hk : k3<n) :
    denominator v (v^n) ((v^k3)^2) ((v^k2)^2) ≠ 0 :=
  CommonDenominatorR17C3.DirectGuard.nonzero_at v n k2 k3 hk
#print axioms nonzero_at
end
end JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR17C11.DirectGuard
