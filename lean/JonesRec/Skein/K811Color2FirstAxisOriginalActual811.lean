import JonesRec.Skein.K811Color2FirstAxisC1OriginalGuards811
import JonesRec.Skein.K811Color2FirstAxisC1DenominatorGuards811
import JonesRec.Skein.K811Color2FirstAxisC1CommonGuards811
import JonesRec.Skein.K811Color2FirstAxisC2OriginalGuards811
import JonesRec.Skein.K811Color2FirstAxisC2DenominatorGuards811
import JonesRec.Skein.K811Color2FirstAxisC2CommonGuards811
import JonesRec.Skein.K811Color2FirstAxisC3OriginalGuards811
import JonesRec.Skein.K811Color2FirstAxisC3DenominatorGuards811
import JonesRec.Skein.K811Color2FirstAxisC3CommonGuards811
import JonesRec.Skein.K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.Assembly
namespace JonesRec.Skein.K811Color2FirstAxisOriginalActual811
open Recon.PolynomialCircuit
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K]
/-- Original unspecialized moving-pole coefficient1 balance at actual indices,
with every normalized denominator and common denominator proved nonzero. -/
theorem actual_original_balance1 (v : K) [Ore.QGeneric v] (n k1 k2 : ℕ)
    (h1 : k1<n) (h2 : k2≤n) :
    (∑ i : Fin 19, eval ![v,v^n,(v^k1)^2,(v^k2)^2] (K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C1.originalNumeratorCircuits i) /
      eval ![v,v^n,(v^k1)^2,(v^k2)^2] (K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C1.originalDenominatorCircuits i))=0 :=
  K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C1.original_rational_algebra _
    (fun i => K811Color2FirstAxisC1DenominatorGuards811.actual_nonzero v n k1 k2 h1 h2 i)
    (K811Color2FirstAxisC1CommonGuards811.actual_nonzero v n k1 k2 h1 h2 0)
/-- Original unspecialized moving-pole coefficient2 balance at actual indices,
with every normalized denominator and common denominator proved nonzero. -/
theorem actual_original_balance2 (v : K) [Ore.QGeneric v] (n k1 k2 : ℕ)
    (h1 : k1<n) (h2 : k2≤n) :
    (∑ i : Fin 19, eval ![v,v^n,(v^k1)^2,(v^k2)^2] (K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C2.originalNumeratorCircuits i) /
      eval ![v,v^n,(v^k1)^2,(v^k2)^2] (K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C2.originalDenominatorCircuits i))=0 :=
  K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C2.original_rational_algebra _
    (fun i => K811Color2FirstAxisC2DenominatorGuards811.actual_nonzero v n k1 k2 h1 h2 i)
    (K811Color2FirstAxisC2CommonGuards811.actual_nonzero v n k1 k2 h1 h2 0)
/-- Original unspecialized moving-pole coefficient3 balance at actual indices,
with every normalized denominator and common denominator proved nonzero. -/
theorem actual_original_balance3 (v : K) [Ore.QGeneric v] (n k1 k2 : ℕ)
    (h1 : k1<n) (h2 : k2≤n) :
    (∑ i : Fin 19, eval ![v,v^n,(v^k1)^2,(v^k2)^2] (K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.originalNumeratorCircuits i) /
      eval ![v,v^n,(v^k1)^2,(v^k2)^2] (K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.originalDenominatorCircuits i))=0 :=
  K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.original_rational_algebra _
    (fun i => K811Color2FirstAxisC3DenominatorGuards811.actual_nonzero v n k1 k2 h1 h2 i)
    (K811Color2FirstAxisC3CommonGuards811.actual_nonzero v n k1 k2 h1 h2 0)
#print axioms actual_original_balance1
#print axioms actual_original_balance2
#print axioms actual_original_balance3
end
end JonesRec.Skein.K811Color2FirstAxisOriginalActual811
