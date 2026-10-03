import JonesRec.Ore.Check.K811.CoverageOrder1.CoverCan
import JonesRec.Ore.Check.K811.CoverageOrder1.CoverEdge
import JonesRec.Ore.Check.K811.CoverageOrder1.CoverLin
import JonesRec.Ore.Check.K811.CoverageOrder1.CoverDeg
import JonesRec.Ore.Check.K811.CoverageOrder1.CoverUnimod
import JonesRec.Ore.Check.K811.CoverageOrder1.CoverN0
import JonesRec.Ore.Check.K811.CoverageOrder1.CoverNi
import JonesRec.Ore.Check.K811.CoverageOrder1.CoverHedge0
import JonesRec.Ore.Check.K811.CoverageOrder1.CoverCov0
import JonesRec.Ore.Check.K811.CoverageOrder1.CoverHedgei
import JonesRec.Ore.Check.K811.CoverageOrder1.CoverCovi
import JonesRec.Ore.Check.K811.CoverageOrder1.CoverDual0
import JonesRec.Ore.Check.K811.CoverageOrder1.CoverDuali
import JonesRec.Ore.Check.K811.CoverageOrder1.CoverNorm
import JonesRec.Ore.Check.K811.CoverageOrder1.CoverNodup
import JonesRec.Ore.Check.K811.CoverageOrder1.CoverOsum
import JonesRec.Ore.Check.K811.CoverageOrder1.CoverC0
import JonesRec.Ore.Check.K811.CoverageOrder1.CoverFac0
import JonesRec.Ore.Check.K811.CoverageOrder1.CoverCn
import JonesRec.Ore.Check.K811.CoverageOrder1.CoverFacn
namespace JonesRec.Ore.Sys.K811Q2Order1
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
end JonesRec.Ore.Sys.K811Q2Order1
#print axioms JonesRec.Ore.Sys.K811Q2Order1.source_coverage
