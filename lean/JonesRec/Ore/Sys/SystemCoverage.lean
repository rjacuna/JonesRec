import JonesRec.Ore.Sys.System
/-! Complete source coverage is separate from the per-class arithmetic backend.
This uses actual endpoint, edge, tropical and orbit bindings and accepts
kernel-proved whole-class exclusions, including L9 packed witnesses. -/
namespace JonesRec.Ore.Sys
open Polynomial JonesRec.Ore JonesRec.Ore.DCurv JonesRec.Ore.ListPoly
structure SysCoverageChecks (c : SysCert) (h : SysHints c) (r : ℕ → List ℤ) : Prop where
  /-- canonical polynomials monic with nonzero constant term -/
  can : c.CanOK
  /-- edge factors at both ends monic with nonzero constant term -/
  edge : c.EdgeOK
  /-- edge factors linear (then prime: S4's `hf`; every edge factor of the corpus is linear) -/
  lin : ∀ e ∈ c.roots0 ++ c.rootsoo, e.factor.length = 2
  /-- the class degrees (`DegDec`) -/
  deg : c.DegDec
  /-- every orbit unimodular (growth `0`; `Sys/OrbitCert.lean` covers exactly this case) -/
  unimod : ∀ O ∈ c.orbits, O.unimodular = true
  /-- the multiplicities fill the order at `0` -/
  n0 : (c.roots0.map fun e => e.mult * e.deg).sum = c.n
  /-- the multiplicities fill the order at `∞` -/
  nI : (c.rootsoo.map fun e => e.mult * e.deg).sum = c.n
  /-- the edge polynomials at `0` -/
  hedge0 : ∀ eh ∈ h.edge0, EdgeCheck0 c.g (opList r c.n) c.roots0 eh
  cov0 : ∀ e ∈ c.roots0, ∃ eh ∈ h.edge0, eh.gamma = e.gamma
  /-- the edge polynomials at `∞` -/
  hedgeI : ∀ eh ∈ h.edgeI, EdgeCheckInf c.g (opList r c.n) c.rootsoo eh
  covI : ∀ e ∈ c.rootsoo, ∃ eh ∈ h.edgeI, eh.gamma = e.gamma
  /-- one dual per choice at `0` (bound `μ`) -/
  dual0 : ∀ t ∈ choices c.roots0 c.k, ∃ dv ∈ h.duals0, dv.1 = t ∧
    DualChk (hull0 (slopes c.roots0 t)) c.n (c.k - 1) (c.mu t) dv.2.1 dv.2.2
  /-- one dual per choice at `∞` (bound `δ`) -/
  dualI : ∀ t ∈ choices c.rootsoo c.k, ∃ dv ∈ h.dualsI, dv.1 = t ∧
    DualChk (hullInf (slopes c.rootsoo t)) c.n (c.k - 1) (c.delta t) dv.2.1 dv.2.2
  /-- normalised canonical polynomials -/
  norm : ∀ O ∈ c.orbits, 1 ≤ |O.can.getD 0 0| ∧ |O.can.getD 0 0| < |(c.g : ℚ)| ^ (O.can.length - 1)
  /-- distinct canonical polynomials -/
  nodup : (c.orbits.map (·.can)).Nodup
  /-- `∑ ord p₀ = ∑ ord pₙ` on every window -/
  osum : ∀ O ∈ c.orbits, ∑ t ∈ Finset.range (O.b - O.a + 1).toNat, O.ordp0 (O.a + t) =
    ∑ t ∈ Finset.range (O.b - O.a + 1).toNat, O.ordpn (O.a + t)
  c0 : h.c0 ≠ 0
  /-- `r₀ = c₀ x^{e₀} ∏ π^{ord p₀}` -/
  fac0 : PEq ((r 0).map (Int.cast : ℤ → ℚ)) (facL c.g c.orbits OrbitRec.ordp0 h.c0 h.e0)
  cn : h.cn ≠ 0
  /-- `rₙ = cₙ x^{eₙ} ∏ π^{ord pₙ}` -/
  facn : PEq ((r c.n).map (Int.cast : ℤ → ℚ)) (facL c.g c.orbits OrbitRec.ordpn h.cn h.en)

theorem no_rightFactor_of_system_with_class_exclusions (c : SysCert) (h : SysHints c) (hg : 2 ≤ |(c.g : ℚ)|) (hk : c.k ≤ c.n)
    (hk1 : 1 ≤ c.k) (P : Dg (c.g : ℚ)) (r : ℕ → List ℤ)
    (hPc : ∀ i ≤ c.n, P.coeff i = ιZx c.g (polyOfList (r i))) (hP : ExactOrd P c.n) (htc : P.coeff 0 ≠ 0)
    (hchk : SysCoverageChecks c h r) (hfact : SysFacts c r)
    (hexclude : ∀ t0 ∈ choices c.roots0 c.k,
      0 ≤ c.dcl (List.replicate c.orbits.length 0) t0 →
      ¬ HasPolySol P c.n c.k (c.ratio (List.replicate c.orbits.length 0) t0)
        (DOf c.g c.orbits (List.replicate c.orbits.length 0))
        (c.dcl (List.replicate c.orbits.length 0) t0)) :
    ∀ Y G : Dg (c.g : ℚ), ExactOrd G c.k → P ≠ Y * G := by
  have hg0 : (c.g : ℚ) ≠ 0 := fun h0 => by rw [h0, abs_zero] at hg; norm_num at hg
  have hPL := eq_opL hPc hP
  have hE0 : ∀ e ∈ c.roots0, e.factor.getD (e.factor.length - 1) 0 = 1 :=
    fun e he => (hchk.edge e (List.mem_append_left _ he)).2
  have hEI : ∀ e ∈ c.rootsoo, e.factor.getD (e.factor.length - 1) 0 = 1 :=
    fun e he => (hchk.edge e (List.mem_append_right _ he)).2
  have H0 := hedge0_of_checks hg0 _ _ hE0 h.edge0 hchk.hedge0 hchk.cov0
  have HI := hedgeInf_of_checks hg0 _ _ hEI h.edgeI hchk.hedgeI hchk.covI
  refine no_rightFactor_of_sysCert_bridge c hg hg0 P r hPc hP htc hk hk1 hchk.can hchk.edge hchk.deg hchk.unimod
    (fun e he => prime_polyQ_of_lin (hchk.lin e (List.mem_append_left _ he)) (hE0 e he))
    (ehCC h.edge0) (ehA h.edge0) (fun e he => (H0 e he).1) (fun e he => by rw [hPL]; exact (H0 e he).2)
    hchk.n0 (fun t ht => ?_)
    (fun e he => prime_polyQ_of_lin (hchk.lin e (List.mem_append_right _ he)) (hEI e he))
    (ehCC h.edgeI) (ehA h.edgeI) (fun e he => (HI e he).1) (fun e he => by rw [hPL]; exact (HI e he).2)
    hchk.nI (fun t ht => ?_)
    (orbitCertL_of_checks hg0 r c.orbits hchk.can hchk.norm hchk.nodup hchk.osum h.c0 h.e0 hchk.c0 hchk.fac0
      h.cn h.en hchk.cn hchk.facn hfact.irr hfact.divs) hexclude
  · obtain ⟨dv, -, -, h1, h2⟩ := hchk.dual0 t ht
    exact ⟨_, _, h1, h2⟩
  · obtain ⟨dv, -, -, h1, h2⟩ := hchk.dualI t ht
    exact ⟨_, _, h1, h2⟩

end JonesRec.Ore.Sys
#print axioms JonesRec.Ore.Sys.no_rightFactor_of_system_with_class_exclusions
