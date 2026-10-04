import JonesRec.Skein.K811PhysicalInteriorColumn00
import JonesRec.Skein.K811PhysicalInteriorColumn01
import JonesRec.Skein.K811PhysicalInteriorColumn02
import JonesRec.Skein.K811PhysicalInteriorColumn03
import JonesRec.Skein.K811PhysicalInteriorColumn04
import JonesRec.Skein.K811PhysicalInteriorColumn05
import JonesRec.Skein.K811PhysicalInteriorColumn06
import JonesRec.Skein.K811PhysicalInteriorColumn07
import JonesRec.Skein.K811PhysicalInteriorColumn08
import JonesRec.Skein.K811PhysicalInteriorColumn09
import JonesRec.Skein.K811PhysicalInteriorColumn10
import JonesRec.Skein.K811PhysicalInteriorColumn11
import JonesRec.Skein.K811PhysicalInteriorColumn12
import JonesRec.Skein.K811PhysicalInteriorColumn13
import JonesRec.Skein.K811PhysicalInteriorColumn14
import JonesRec.Skein.K811PhysicalInteriorColumn15
import JonesRec.Skein.K811PhysicalInteriorColumn16
import JonesRec.Skein.K811PhysicalInteriorColumn17
import JonesRec.Skein.K811PhysicalInteriorColumn18
import JonesRec.Skein.K811PhysicalInteriorColumn19
import JonesRec.Skein.K811PhysicalInteriorColumn20
import JonesRec.Skein.K811PhysicalInteriorColumn21
import JonesRec.Skein.K811PhysicalInteriorColumn22
import JonesRec.Skein.K811PhysicalInteriorColumn23
import JonesRec.Skein.K811PhysicalInteriorColumn24
import JonesRec.Skein.K811PhysicalInteriorColumn25
import JonesRec.Skein.K811PhysicalInteriorColumn26
import JonesRec.Skein.K811PhysicalInteriorColumn27
import JonesRec.Skein.K811PhysicalInteriorColumn28
import JonesRec.Skein.K811PhysicalInteriorColumn29
import JonesRec.Skein.K811PhysicalInteriorColumn30
import JonesRec.Skein.K811PhysicalInteriorColumn31
import JonesRec.Skein.K811PhysicalInteriorColumn32
import JonesRec.Skein.K811PhysicalInteriorColumn33
import JonesRec.Skein.K811PhysicalInteriorColumn34
import JonesRec.Skein.K811PhysicalInteriorColumn35
import JonesRec.Skein.K811PhysicalInteriorColumn36
import JonesRec.Skein.K811PhysicalInteriorColumn37
import JonesRec.Skein.K811PhysicalInteriorColumn38
import JonesRec.Skein.K811PhysicalInteriorColumn39
import JonesRec.Skein.K811PhysicalInteriorColumn40
import JonesRec.Skein.K811PhysicalInteriorColumn41
import JonesRec.Skein.K811PhysicalInteriorColumn42
import JonesRec.Skein.K811PhysicalInteriorColumn43
import JonesRec.Skein.K811PhysicalInteriorVectorAssembly
import JonesRec.Holonomic.PhysicalSecondScalarAssembly811
namespace JonesRec.Skein.K811PhysicalInteriorActual44
open K811PhysicalInteriorModel K811PhysicalOriginalFluxTransport
open Holonomic.PhysicalSecondScalarAssembly811 Holonomic.PhysicalSecondPrimitiveData811
set_option maxHeartbeats 0
noncomputable section
variable {K : Type*} [Field K]
theorem moment_vector (v N Y Z : K) :
    momentRow v N Y (K811PhysicalColorRowLiterals.literalQuotient130 v N Z) =
      momentSparse44 v N Y Z := by
  funext j
  fin_cases j
  · exact K811PhysicalInteriorColumn00.moment_column v N Y Z
  · exact K811PhysicalInteriorColumn01.moment_column v N Y Z
  · exact K811PhysicalInteriorColumn02.moment_column v N Y Z
  · exact K811PhysicalInteriorColumn03.moment_column v N Y Z
  · exact K811PhysicalInteriorColumn04.moment_column v N Y Z
  · exact K811PhysicalInteriorColumn05.moment_column v N Y Z
  · exact K811PhysicalInteriorColumn06.moment_column v N Y Z
  · exact K811PhysicalInteriorColumn07.moment_column v N Y Z
  · exact K811PhysicalInteriorColumn08.moment_column v N Y Z
  · exact K811PhysicalInteriorColumn09.moment_column v N Y Z
  · exact K811PhysicalInteriorColumn10.moment_column v N Y Z
  · exact K811PhysicalInteriorColumn11.moment_column v N Y Z
  · exact K811PhysicalInteriorColumn12.moment_column v N Y Z
  · exact K811PhysicalInteriorColumn13.moment_column v N Y Z
  · exact K811PhysicalInteriorColumn14.moment_column v N Y Z
  · exact K811PhysicalInteriorColumn15.moment_column v N Y Z
  · exact K811PhysicalInteriorColumn16.moment_column v N Y Z
  · exact K811PhysicalInteriorColumn17.moment_column v N Y Z
  · exact K811PhysicalInteriorColumn18.moment_column v N Y Z
  · exact K811PhysicalInteriorColumn19.moment_column v N Y Z
  · exact K811PhysicalInteriorColumn20.moment_column v N Y Z
  · exact K811PhysicalInteriorColumn21.moment_column v N Y Z
  · exact K811PhysicalInteriorColumn22.moment_column v N Y Z
  · exact K811PhysicalInteriorColumn23.moment_column v N Y Z
  · exact K811PhysicalInteriorColumn24.moment_column v N Y Z
  · exact K811PhysicalInteriorColumn25.moment_column v N Y Z
  · exact K811PhysicalInteriorColumn26.moment_column v N Y Z
  · exact K811PhysicalInteriorColumn27.moment_column v N Y Z
  · exact K811PhysicalInteriorColumn28.moment_column v N Y Z
  · exact K811PhysicalInteriorColumn29.moment_column v N Y Z
  · exact K811PhysicalInteriorColumn30.moment_column v N Y Z
  · exact K811PhysicalInteriorColumn31.moment_column v N Y Z
  · exact K811PhysicalInteriorColumn32.moment_column v N Y Z
  · exact K811PhysicalInteriorColumn33.moment_column v N Y Z
  · exact K811PhysicalInteriorColumn34.moment_column v N Y Z
  · exact K811PhysicalInteriorColumn35.moment_column v N Y Z
  · exact K811PhysicalInteriorColumn36.moment_column v N Y Z
  · exact K811PhysicalInteriorColumn37.moment_column v N Y Z
  · exact K811PhysicalInteriorColumn38.moment_column v N Y Z
  · exact K811PhysicalInteriorColumn39.moment_column v N Y Z
  · exact K811PhysicalInteriorColumn40.moment_column v N Y Z
  · exact K811PhysicalInteriorColumn41.moment_column v N Y Z
  · exact K811PhysicalInteriorColumn42.moment_column v N Y Z
  · exact K811PhysicalInteriorColumn43.moment_column v N Y Z
#print axioms moment_vector
theorem flux_vector (v N T Y Z : K) :
    Matrix.vecMul (originalFlux32 v N T Z)
      (Holonomic.PhysicalSecondSelectedM811.Assembly.selectedMatrix v N Y Z) =
      fluxSparse44 v N T Y Z := by
  funext j
  fin_cases j
  · exact K811PhysicalInteriorColumn00.flux_column v N T Y Z
  · exact K811PhysicalInteriorColumn01.flux_column v N T Y Z
  · exact K811PhysicalInteriorColumn02.flux_column v N T Y Z
  · exact K811PhysicalInteriorColumn03.flux_column v N T Y Z
  · exact K811PhysicalInteriorColumn04.flux_column v N T Y Z
  · exact K811PhysicalInteriorColumn05.flux_column v N T Y Z
  · exact K811PhysicalInteriorColumn06.flux_column v N T Y Z
  · exact K811PhysicalInteriorColumn07.flux_column v N T Y Z
  · exact K811PhysicalInteriorColumn08.flux_column v N T Y Z
  · exact K811PhysicalInteriorColumn09.flux_column v N T Y Z
  · exact K811PhysicalInteriorColumn10.flux_column v N T Y Z
  · exact K811PhysicalInteriorColumn11.flux_column v N T Y Z
  · exact K811PhysicalInteriorColumn12.flux_column v N T Y Z
  · exact K811PhysicalInteriorColumn13.flux_column v N T Y Z
  · exact K811PhysicalInteriorColumn14.flux_column v N T Y Z
  · exact K811PhysicalInteriorColumn15.flux_column v N T Y Z
  · exact K811PhysicalInteriorColumn16.flux_column v N T Y Z
  · exact K811PhysicalInteriorColumn17.flux_column v N T Y Z
  · exact K811PhysicalInteriorColumn18.flux_column v N T Y Z
  · exact K811PhysicalInteriorColumn19.flux_column v N T Y Z
  · exact K811PhysicalInteriorColumn20.flux_column v N T Y Z
  · exact K811PhysicalInteriorColumn21.flux_column v N T Y Z
  · exact K811PhysicalInteriorColumn22.flux_column v N T Y Z
  · exact K811PhysicalInteriorColumn23.flux_column v N T Y Z
  · exact K811PhysicalInteriorColumn24.flux_column v N T Y Z
  · exact K811PhysicalInteriorColumn25.flux_column v N T Y Z
  · exact K811PhysicalInteriorColumn26.flux_column v N T Y Z
  · exact K811PhysicalInteriorColumn27.flux_column v N T Y Z
  · exact K811PhysicalInteriorColumn28.flux_column v N T Y Z
  · exact K811PhysicalInteriorColumn29.flux_column v N T Y Z
  · exact K811PhysicalInteriorColumn30.flux_column v N T Y Z
  · exact K811PhysicalInteriorColumn31.flux_column v N T Y Z
  · exact K811PhysicalInteriorColumn32.flux_column v N T Y Z
  · exact K811PhysicalInteriorColumn33.flux_column v N T Y Z
  · exact K811PhysicalInteriorColumn34.flux_column v N T Y Z
  · exact K811PhysicalInteriorColumn35.flux_column v N T Y Z
  · exact K811PhysicalInteriorColumn36.flux_column v N T Y Z
  · exact K811PhysicalInteriorColumn37.flux_column v N T Y Z
  · exact K811PhysicalInteriorColumn38.flux_column v N T Y Z
  · exact K811PhysicalInteriorColumn39.flux_column v N T Y Z
  · exact K811PhysicalInteriorColumn40.flux_column v N T Y Z
  · exact K811PhysicalInteriorColumn41.flux_column v N T Y Z
  · exact K811PhysicalInteriorColumn42.flux_column v N T Y Z
  · exact K811PhysicalInteriorColumn43.flux_column v N T Y Z
#print axioms flux_vector
variable [Algebra ℚ K]
theorem actual_interior44 (v : K) [Ore.QGeneric v]
    (hv : Transcendental ℚ v) (n k3 : ℕ) :
    InteriorCoefficient v n k3
      (K811PhysicalColorRowLiterals.literalQuotient130 v (v^n) ((v^k3)^2))
      (fun k => originalPrimitiveRow v (v^n) ((v^k)^2) ((v^k3)^2)) := by
  intro k hk
  rw [K811PhysicalFirstRow44.actual_first44, moment_vector]
  have hm := funext (actual_flux_matrix v n k k3 hk ((v^(k+1))^2))
  rw [hm, flux_vector]
  have hs : ((v^(k+1))^2) = v^2*((v^k)^2) := by
    rw [pow_succ]
    ring
  rw [hs]
  funext j
  have h := K811PhysicalInteriorVectorAssembly.actual_residual_zero v hv n k k3 hk j
  dsimp only [residual44] at h
  change K811PhysicalFirstRow44.literalFirst44 v (v^n) ((v^k)^2) ((v^k3)^2) j =
    momentSparse44 v (v^n) ((v^k)^2) ((v^k3)^2) j +
      fluxSparse44 v (v^n) (v^2*((v^k)^2)) ((v^k)^2) ((v^k3)^2) j -
        originalPrimitiveRow v (v^n) ((v^k)^2) ((v^k3)^2) j
  linear_combination -h
#print axioms actual_interior44
end
end JonesRec.Skein.K811PhysicalInteriorActual44
