import JonesRec.Skein.K811Color2FirstAxisMovingPoleProducts811.TermC1R00
import JonesRec.Skein.K811Color2FirstAxisMovingPoleProducts811.TermC1R01
import JonesRec.Skein.K811Color2FirstAxisMovingPoleProducts811.TermC1R02
import JonesRec.Skein.K811Color2FirstAxisMovingPoleProducts811.TermC1R03
import JonesRec.Skein.K811Color2FirstAxisMovingPoleProducts811.TermC1R04
import JonesRec.Skein.K811Color2FirstAxisMovingPoleProducts811.TermC1R05
import JonesRec.Skein.K811Color2FirstAxisMovingPoleProducts811.TermC1R06
import JonesRec.Skein.K811Color2FirstAxisMovingPoleProducts811.TermC1R07
import JonesRec.Skein.K811Color2FirstAxisMovingPoleProducts811.TermC1R08
import JonesRec.Skein.K811Color2FirstAxisMovingPoleProducts811.TermC1R09
import JonesRec.Skein.K811Color2FirstAxisMovingPoleProducts811.TermC1R10
import JonesRec.Skein.K811Color2FirstAxisMovingPoleProducts811.TermC1R11
import JonesRec.Skein.K811Color2FirstAxisMovingPoleProducts811.TermC1R12
import JonesRec.Skein.K811Color2FirstAxisMovingPoleProducts811.TermC1R13
import JonesRec.Skein.K811Color2FirstAxisMovingPoleProducts811.TermC1R14
import JonesRec.Skein.K811Color2FirstAxisMovingPoleProducts811.TermC1R15
import JonesRec.Skein.K811Color2FirstAxisMovingPoleProducts811.TermC1R16
import JonesRec.Skein.K811Color2FirstAxisMovingPoleProducts811.TermC1R17
import JonesRec.Skein.K811Color2FirstAxisMovingPoleProducts811.TermC1R18
import JonesRec.Skein.K811Color2FirstAxisMovingPoleProducts811.TermC2R00
import JonesRec.Skein.K811Color2FirstAxisMovingPoleProducts811.TermC2R01
import JonesRec.Skein.K811Color2FirstAxisMovingPoleProducts811.TermC2R02
import JonesRec.Skein.K811Color2FirstAxisMovingPoleProducts811.TermC2R03
import JonesRec.Skein.K811Color2FirstAxisMovingPoleProducts811.TermC2R04
import JonesRec.Skein.K811Color2FirstAxisMovingPoleProducts811.TermC2R05
import JonesRec.Skein.K811Color2FirstAxisMovingPoleProducts811.TermC2R06
import JonesRec.Skein.K811Color2FirstAxisMovingPoleProducts811.TermC2R07
import JonesRec.Skein.K811Color2FirstAxisMovingPoleProducts811.TermC2R08
import JonesRec.Skein.K811Color2FirstAxisMovingPoleProducts811.TermC2R09
import JonesRec.Skein.K811Color2FirstAxisMovingPoleProducts811.TermC2R10
import JonesRec.Skein.K811Color2FirstAxisMovingPoleProducts811.TermC2R11
import JonesRec.Skein.K811Color2FirstAxisMovingPoleProducts811.TermC2R12
import JonesRec.Skein.K811Color2FirstAxisMovingPoleProducts811.TermC2R13
import JonesRec.Skein.K811Color2FirstAxisMovingPoleProducts811.TermC2R14
import JonesRec.Skein.K811Color2FirstAxisMovingPoleProducts811.TermC2R15
import JonesRec.Skein.K811Color2FirstAxisMovingPoleProducts811.TermC2R16
import JonesRec.Skein.K811Color2FirstAxisMovingPoleProducts811.TermC2R17
import JonesRec.Skein.K811Color2FirstAxisMovingPoleProducts811.TermC2R18
import JonesRec.Skein.K811Color2FirstAxisMovingPoleProducts811.TermC3R00
import JonesRec.Skein.K811Color2FirstAxisMovingPoleProducts811.TermC3R01
import JonesRec.Skein.K811Color2FirstAxisMovingPoleProducts811.TermC3R02
import JonesRec.Skein.K811Color2FirstAxisMovingPoleProducts811.TermC3R03
import JonesRec.Skein.K811Color2FirstAxisMovingPoleProducts811.TermC3R04
import JonesRec.Skein.K811Color2FirstAxisMovingPoleProducts811.TermC3R05
import JonesRec.Skein.K811Color2FirstAxisMovingPoleProducts811.TermC3R06
import JonesRec.Skein.K811Color2FirstAxisMovingPoleProducts811.TermC3R07
import JonesRec.Skein.K811Color2FirstAxisMovingPoleProducts811.TermC3R08
import JonesRec.Skein.K811Color2FirstAxisMovingPoleProducts811.TermC3R09
import JonesRec.Skein.K811Color2FirstAxisMovingPoleProducts811.TermC3R10
import JonesRec.Skein.K811Color2FirstAxisMovingPoleProducts811.TermC3R11
import JonesRec.Skein.K811Color2FirstAxisMovingPoleProducts811.TermC3R12
import JonesRec.Skein.K811Color2FirstAxisMovingPoleProducts811.TermC3R13
import JonesRec.Skein.K811Color2FirstAxisMovingPoleProducts811.TermC3R14
import JonesRec.Skein.K811Color2FirstAxisMovingPoleProducts811.TermC3R15
import JonesRec.Skein.K811Color2FirstAxisMovingPoleProducts811.TermC3R16
import JonesRec.Skein.K811Color2FirstAxisMovingPoleProducts811.TermC3R17
import JonesRec.Skein.K811Color2FirstAxisMovingPoleProducts811.TermC3R18
namespace JonesRec.Skein.K811Color2FirstAxisMovingPoleProducts811
open Recon.PolynomialCircuit K811Color2FirstAxisFactorDomain811
open K811Color2FirstAxisSavedIncident811 K811Color2FirstAxisSavedBasis811
open K811Color2FirstAxisOriginalVector811
open Holonomic.Boundary13State811 (tailBits)
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 2000000
set_option maxRecDepth 100000
theorem original_terms1_alias (v N X Y : K)
    (hF : ∀ r, factorValue v N X Y r ≠ 0) (r : Fin 19) :
    eval ![v,N,X,Y] (K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C1.originalNumeratorCircuits r) /
      eval ![v,N,X,Y] (K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C1.originalDenominatorCircuits r) = termMeaning v N X Y 1 r := by
  fin_cases r
  · exact original_term1_0_alias v N X Y hF
  · exact original_term1_1_alias v N X Y hF
  · exact original_term1_2_alias v N X Y hF
  · exact original_term1_3_alias v N X Y hF
  · exact original_term1_4_alias v N X Y hF
  · exact original_term1_5_alias v N X Y hF
  · exact original_term1_6_alias v N X Y hF
  · exact original_term1_7_alias v N X Y hF
  · exact original_term1_8_alias v N X Y hF
  · exact original_term1_9_alias v N X Y hF
  · exact original_term1_10_alias v N X Y hF
  · exact original_term1_11_alias v N X Y hF
  · exact original_term1_12_alias v N X Y hF
  · exact original_term1_13_alias v N X Y hF
  · exact original_term1_14_alias v N X Y hF
  · exact original_term1_15_alias v N X Y hF
  · exact original_term1_16_alias v N X Y hF
  · exact original_term1_17_alias v N X Y hF
  · exact original_term1_18_alias v N X Y hF
theorem original_terms2_alias (v N X Y : K)
    (hF : ∀ r, factorValue v N X Y r ≠ 0) (r : Fin 19) :
    eval ![v,N,X,Y] (K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C2.originalNumeratorCircuits r) /
      eval ![v,N,X,Y] (K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C2.originalDenominatorCircuits r) = termMeaning v N X Y 2 r := by
  fin_cases r
  · exact original_term2_0_alias v N X Y hF
  · exact original_term2_1_alias v N X Y hF
  · exact original_term2_2_alias v N X Y hF
  · exact original_term2_3_alias v N X Y hF
  · exact original_term2_4_alias v N X Y hF
  · exact original_term2_5_alias v N X Y hF
  · exact original_term2_6_alias v N X Y hF
  · exact original_term2_7_alias v N X Y hF
  · exact original_term2_8_alias v N X Y hF
  · exact original_term2_9_alias v N X Y hF
  · exact original_term2_10_alias v N X Y hF
  · exact original_term2_11_alias v N X Y hF
  · exact original_term2_12_alias v N X Y hF
  · exact original_term2_13_alias v N X Y hF
  · exact original_term2_14_alias v N X Y hF
  · exact original_term2_15_alias v N X Y hF
  · exact original_term2_16_alias v N X Y hF
  · exact original_term2_17_alias v N X Y hF
  · exact original_term2_18_alias v N X Y hF
theorem original_terms3_alias (v N X Y : K)
    (hF : ∀ r, factorValue v N X Y r ≠ 0) (r : Fin 19) :
    eval ![v,N,X,Y] (K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.originalNumeratorCircuits r) /
      eval ![v,N,X,Y] (K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.originalDenominatorCircuits r) = termMeaning v N X Y 3 r := by
  fin_cases r
  · exact original_term3_0_alias v N X Y hF
  · exact original_term3_1_alias v N X Y hF
  · exact original_term3_2_alias v N X Y hF
  · exact original_term3_3_alias v N X Y hF
  · exact original_term3_4_alias v N X Y hF
  · exact original_term3_5_alias v N X Y hF
  · exact original_term3_6_alias v N X Y hF
  · exact original_term3_7_alias v N X Y hF
  · exact original_term3_8_alias v N X Y hF
  · exact original_term3_9_alias v N X Y hF
  · exact original_term3_10_alias v N X Y hF
  · exact original_term3_11_alias v N X Y hF
  · exact original_term3_12_alias v N X Y hF
  · exact original_term3_13_alias v N X Y hF
  · exact original_term3_14_alias v N X Y hF
  · exact original_term3_15_alias v N X Y hF
  · exact original_term3_16_alias v N X Y hF
  · exact original_term3_17_alias v N X Y hF
  · exact original_term3_18_alias v N X Y hF
#print axioms JonesRec.Skein.K811Color2FirstAxisMovingPoleProducts811.original_terms1_alias
#print axioms JonesRec.Skein.K811Color2FirstAxisMovingPoleProducts811.original_terms2_alias
#print axioms JonesRec.Skein.K811Color2FirstAxisMovingPoleProducts811.original_terms3_alias
end
end JonesRec.Skein.K811Color2FirstAxisMovingPoleProducts811
