import JonesRec.Ore.Check.K811.CoverageOrder2.CoverCan
import JonesRec.Ore.Check.K811.CoverageOrder2.CoverEdge
import JonesRec.Ore.Check.K811.CoverageOrder2.CoverLin
import JonesRec.Ore.Check.K811.CoverageOrder2.CoverDeg
import JonesRec.Ore.Check.K811.CoverageOrder2.CoverUnimod
import JonesRec.Ore.Check.K811.CoverageOrder2.CoverN0
import JonesRec.Ore.Check.K811.CoverageOrder2.CoverNi
import JonesRec.Ore.Check.K811.CoverageOrder2.CoverHedge0
import JonesRec.Ore.Check.K811.CoverageOrder2.CoverCov0
import JonesRec.Ore.Check.K811.CoverageOrder2.CoverHedgei
import JonesRec.Ore.Check.K811.CoverageOrder2.CoverCovi
import JonesRec.Ore.Check.K811.CoverageOrder2.CoverDual0
import JonesRec.Ore.Check.K811.CoverageOrder2.CoverDuali
import JonesRec.Ore.Check.K811.CoverageOrder2.CoverNorm
import JonesRec.Ore.Check.K811.CoverageOrder2.CoverNodup
import JonesRec.Ore.Check.K811.CoverageOrder2.CoverOsum
import JonesRec.Ore.Check.K811.CoverageOrder2.CoverC0
import JonesRec.Ore.Check.K811.CoverageOrder2.CoverFac0
import JonesRec.Ore.Check.K811.CoverageOrder2.CoverCn
import JonesRec.Ore.Check.K811.CoverageOrder2.CoverFacn
namespace JonesRec.Ore.Sys.K811Q2Order2
theorem source_coverage : SysCoverageChecks c h sourceRows := {
  can := cover_can
  edge := cover_edge
  lin := cover_lin
  deg := cover_deg
  unimod := cover_unimod
  n0 := cover_n0
  nI := cover_nI
  hedge0 := cover_hedge0
  cov0 := cover_cov0
  hedgeI := cover_hedgeI
  covI := cover_covI
  dual0 := cover_dual0
  dualI := cover_dualI
  norm := cover_norm
  nodup := cover_nodup
  osum := cover_osum
  c0 := cover_c0
  fac0 := cover_fac0
  cn := cover_cn
  facn := cover_facn
}
end JonesRec.Ore.Sys.K811Q2Order2
#print axioms JonesRec.Ore.Sys.K811Q2Order2.source_coverage
