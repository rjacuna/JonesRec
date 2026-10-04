import JonesRec.Skein.K811PhysicalTerminalFirst00
import JonesRec.Skein.K811PhysicalTerminalFirst01
import JonesRec.Skein.K811PhysicalTerminalFirst02
import JonesRec.Skein.K811PhysicalTerminalFirst03
import JonesRec.Skein.K811PhysicalTerminalFirst04
import JonesRec.Skein.K811PhysicalTerminalFirst05
import JonesRec.Skein.K811PhysicalTerminalFirst06
import JonesRec.Skein.K811PhysicalTerminalFirst07
import JonesRec.Skein.K811PhysicalTerminalFirst08
import JonesRec.Skein.K811PhysicalTerminalFirst09
import JonesRec.Skein.K811PhysicalTerminalFirst10
import JonesRec.Skein.K811PhysicalTerminalFirst11
import JonesRec.Skein.K811PhysicalTerminalQuotient00
import JonesRec.Skein.K811PhysicalTerminalQuotient01
import JonesRec.Skein.K811PhysicalTerminalQuotient02
import JonesRec.Skein.K811PhysicalTerminalQuotient03
import JonesRec.Skein.K811PhysicalTerminalQuotient04
import JonesRec.Skein.K811PhysicalTerminalQuotient05
import JonesRec.Skein.K811PhysicalTerminalQuotient06
import JonesRec.Skein.K811PhysicalTerminalQuotient07
import JonesRec.Skein.K811PhysicalTerminalQuotient08
import JonesRec.Skein.K811PhysicalTerminalQuotient09
import JonesRec.Skein.K811PhysicalTerminalQuotient10
import JonesRec.Skein.K811PhysicalTerminalQuotient11
import JonesRec.Skein.K811PhysicalTerminalOldFlux00
import JonesRec.Skein.K811PhysicalTerminalOldFlux01
import JonesRec.Skein.K811PhysicalTerminalOldFlux02
import JonesRec.Skein.K811PhysicalTerminalOldFlux03
import JonesRec.Skein.K811PhysicalTerminalOldFlux04
import JonesRec.Skein.K811PhysicalTerminalOldFlux05
import JonesRec.Skein.K811PhysicalTerminalOldFlux06
import JonesRec.Skein.K811PhysicalTerminalOldFlux07
import JonesRec.Skein.K811PhysicalTerminalOldFlux08
import JonesRec.Skein.K811PhysicalTerminalOldFlux09
import JonesRec.Skein.K811PhysicalTerminalOldFlux10
import JonesRec.Skein.K811PhysicalTerminalOldFlux11
import JonesRec.Skein.K811PhysicalTerminalCanonicalFractions
import JonesRec.Skein.K811PhysicalTerminalActualContractions
namespace JonesRec.Skein.K811PhysicalTerminalActual12
open K811PhysicalTerminalActualContractions K811PhysicalColorUpperSharedFractions
noncomputable section
variable {K : Type*} [Field K] [Algebra ℚ K]
set_option maxHeartbeats 0
theorem role_balance (v N Z : K) (h : UpperRegular v N Z) : firstRole12 v N (N^2) Z = quotientRole12 v N (N^2) Z + Holonomic.PhysicalSecondPrimitiveTopCoefficients811.canonicalTop12 v N Z - old_fluxRole12 v N (N^2) Z := by
  funext j
  fin_cases j
  · change K811PhysicalTerminalSparse00.firstSparse v N (N^2) Z = K811PhysicalTerminalSparse00.quotientSparse v N (N^2) Z + Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.targetValue0 v N Z - K811PhysicalTerminalSparse00.old_fluxSparse v N (N^2) Z
    have hb := K811PhysicalTerminalBalances.balance0 v N Z h
    have hf := K811PhysicalTerminalFirst00.signed_source_role v N Z h
    have hq := K811PhysicalTerminalQuotient00.signed_source_role v N Z h
    have ho := K811PhysicalTerminalOldFlux00.signed_source_role v N Z h
    have hu := K811PhysicalTerminalCanonicalFractions.coefficient0 v N Z
    linear_combination -hb -hf -hq -ho -hu
  · change K811PhysicalTerminalSparse01.firstSparse v N (N^2) Z = K811PhysicalTerminalSparse01.quotientSparse v N (N^2) Z + Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.targetValue1 v N Z - K811PhysicalTerminalSparse01.old_fluxSparse v N (N^2) Z
    have hb := K811PhysicalTerminalBalances.balance1 v N Z h
    have hf := K811PhysicalTerminalFirst01.signed_source_role v N Z h
    have hq := K811PhysicalTerminalQuotient01.signed_source_role v N Z h
    have ho := K811PhysicalTerminalOldFlux01.signed_source_role v N Z h
    have hu := K811PhysicalTerminalCanonicalFractions.coefficient1 v N Z
    linear_combination -hb -hf -hq -ho -hu
  · change K811PhysicalTerminalSparse02.firstSparse v N (N^2) Z = K811PhysicalTerminalSparse02.quotientSparse v N (N^2) Z + Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.targetValue2 v N Z - K811PhysicalTerminalSparse02.old_fluxSparse v N (N^2) Z
    have hb := K811PhysicalTerminalBalances.balance2 v N Z h
    have hf := K811PhysicalTerminalFirst02.signed_source_role v N Z h
    have hq := K811PhysicalTerminalQuotient02.signed_source_role v N Z h
    have ho := K811PhysicalTerminalOldFlux02.signed_source_role v N Z h
    have hu := K811PhysicalTerminalCanonicalFractions.coefficient2 v N Z
    linear_combination -hb -hf -hq -ho -hu
  · change K811PhysicalTerminalSparse03.firstSparse v N (N^2) Z = K811PhysicalTerminalSparse03.quotientSparse v N (N^2) Z + Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.targetValue3 v N Z - K811PhysicalTerminalSparse03.old_fluxSparse v N (N^2) Z
    have hb := K811PhysicalTerminalBalances.balance3 v N Z h
    have hf := K811PhysicalTerminalFirst03.signed_source_role v N Z h
    have hq := K811PhysicalTerminalQuotient03.signed_source_role v N Z h
    have ho := K811PhysicalTerminalOldFlux03.signed_source_role v N Z h
    have hu := K811PhysicalTerminalCanonicalFractions.coefficient3 v N Z
    linear_combination -hb -hf -hq -ho -hu
  · change K811PhysicalTerminalSparse04.firstSparse v N (N^2) Z = K811PhysicalTerminalSparse04.quotientSparse v N (N^2) Z + Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.targetValue4 v N Z - K811PhysicalTerminalSparse04.old_fluxSparse v N (N^2) Z
    have hb := K811PhysicalTerminalBalances.balance4 v N Z h
    have hf := K811PhysicalTerminalFirst04.signed_source_role v N Z h
    have hq := K811PhysicalTerminalQuotient04.signed_source_role v N Z h
    have ho := K811PhysicalTerminalOldFlux04.signed_source_role v N Z h
    have hu := K811PhysicalTerminalCanonicalFractions.coefficient4 v N Z
    linear_combination -hb -hf -hq -ho -hu
  · change K811PhysicalTerminalSparse05.firstSparse v N (N^2) Z = K811PhysicalTerminalSparse05.quotientSparse v N (N^2) Z + Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.targetValue5 v N Z - K811PhysicalTerminalSparse05.old_fluxSparse v N (N^2) Z
    have hb := K811PhysicalTerminalBalances.balance5 v N Z h
    have hf := K811PhysicalTerminalFirst05.signed_source_role v N Z h
    have hq := K811PhysicalTerminalQuotient05.signed_source_role v N Z h
    have ho := K811PhysicalTerminalOldFlux05.signed_source_role v N Z h
    have hu := K811PhysicalTerminalCanonicalFractions.coefficient5 v N Z
    linear_combination -hb -hf -hq -ho -hu
  · change K811PhysicalTerminalSparse06.firstSparse v N (N^2) Z = K811PhysicalTerminalSparse06.quotientSparse v N (N^2) Z + Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.targetValue6 v N Z - K811PhysicalTerminalSparse06.old_fluxSparse v N (N^2) Z
    have hb := K811PhysicalTerminalBalances.balance6 v N Z h
    have hf := K811PhysicalTerminalFirst06.signed_source_role v N Z h
    have hq := K811PhysicalTerminalQuotient06.signed_source_role v N Z h
    have ho := K811PhysicalTerminalOldFlux06.signed_source_role v N Z h
    have hu := K811PhysicalTerminalCanonicalFractions.coefficient6 v N Z
    linear_combination -hb -hf -hq -ho -hu
  · change K811PhysicalTerminalSparse07.firstSparse v N (N^2) Z = K811PhysicalTerminalSparse07.quotientSparse v N (N^2) Z + Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.targetValue7 v N Z - K811PhysicalTerminalSparse07.old_fluxSparse v N (N^2) Z
    have hb := K811PhysicalTerminalBalances.balance7 v N Z h
    have hf := K811PhysicalTerminalFirst07.signed_source_role v N Z h
    have hq := K811PhysicalTerminalQuotient07.signed_source_role v N Z h
    have ho := K811PhysicalTerminalOldFlux07.signed_source_role v N Z h
    have hu := K811PhysicalTerminalCanonicalFractions.coefficient7 v N Z
    linear_combination -hb -hf -hq -ho -hu
  · change K811PhysicalTerminalSparse08.firstSparse v N (N^2) Z = K811PhysicalTerminalSparse08.quotientSparse v N (N^2) Z + Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.targetValue8 v N Z - K811PhysicalTerminalSparse08.old_fluxSparse v N (N^2) Z
    have hb := K811PhysicalTerminalBalances.balance8 v N Z h
    have hf := K811PhysicalTerminalFirst08.signed_source_role v N Z h
    have hq := K811PhysicalTerminalQuotient08.signed_source_role v N Z h
    have ho := K811PhysicalTerminalOldFlux08.signed_source_role v N Z h
    have hu := K811PhysicalTerminalCanonicalFractions.coefficient8 v N Z
    linear_combination -hb -hf -hq -ho -hu
  · change K811PhysicalTerminalSparse09.firstSparse v N (N^2) Z = K811PhysicalTerminalSparse09.quotientSparse v N (N^2) Z + Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.targetValue9 v N Z - K811PhysicalTerminalSparse09.old_fluxSparse v N (N^2) Z
    have hb := K811PhysicalTerminalBalances.balance9 v N Z h
    have hf := K811PhysicalTerminalFirst09.signed_source_role v N Z h
    have hq := K811PhysicalTerminalQuotient09.signed_source_role v N Z h
    have ho := K811PhysicalTerminalOldFlux09.signed_source_role v N Z h
    have hu := K811PhysicalTerminalCanonicalFractions.coefficient9 v N Z
    linear_combination -hb -hf -hq -ho -hu
  · change K811PhysicalTerminalSparse10.firstSparse v N (N^2) Z = K811PhysicalTerminalSparse10.quotientSparse v N (N^2) Z + Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.targetValue10 v N Z - K811PhysicalTerminalSparse10.old_fluxSparse v N (N^2) Z
    have hb := K811PhysicalTerminalBalances.balance10 v N Z h
    have hf := K811PhysicalTerminalFirst10.signed_source_role v N Z h
    have hq := K811PhysicalTerminalQuotient10.signed_source_role v N Z h
    have ho := K811PhysicalTerminalOldFlux10.signed_source_role v N Z h
    have hu := K811PhysicalTerminalCanonicalFractions.coefficient10 v N Z
    linear_combination -hb -hf -hq -ho -hu
  · change K811PhysicalTerminalSparse11.firstSparse v N (N^2) Z = K811PhysicalTerminalSparse11.quotientSparse v N (N^2) Z + Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.targetValue11 v N Z - K811PhysicalTerminalSparse11.old_fluxSparse v N (N^2) Z
    have hb := K811PhysicalTerminalBalances.balance11 v N Z h
    have hf := K811PhysicalTerminalFirst11.signed_source_role v N Z h
    have hq := K811PhysicalTerminalQuotient11.signed_source_role v N Z h
    have ho := K811PhysicalTerminalOldFlux11.signed_source_role v N Z h
    have hu := K811PhysicalTerminalCanonicalFractions.coefficient11 v N Z
    linear_combination -hb -hf -hq -ho -hu
#print axioms role_balance
theorem actual_terminal12 (v : K) [Ore.QGeneric v] (hv : Transcendental ℚ v) (n k3 : ℕ) (h3 : k3≤n) : Holonomic.PhysicalSecondScalarAssembly811.TerminalCoefficient v n k3 (K811PhysicalColorRowLiterals.literalQuotient130 v (v^n) ((v^k3)^2)) (fun k => Holonomic.PhysicalSecondPrimitiveData811.originalPrimitiveRow v (v^n) ((v^k)^2) ((v^k3)^2)) (Holonomic.PhysicalSecondPrimitiveTopCoefficients811.canonicalTop12 v (v^n) ((v^k3)^2)) := by
  have hu : UpperRegular v (v^n) ((v^k3)^2) := by
    simpa only [← pow_mul,Nat.mul_comm] using K811PhysicalColorUpperDomain.upper_regular_at v hv n k3 h3
  unfold Holonomic.PhysicalSecondScalarAssembly811.TerminalCoefficient
  rw [actual_first_role,actual_quotient_role,actual_old_flux_role]
  exact role_balance v (v^n) ((v^k3)^2) hu
#print axioms actual_terminal12
end
end JonesRec.Skein.K811PhysicalTerminalActual12
