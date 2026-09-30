import JonesRec.Ore.Sys.Dec
import JonesRec.Ore.Sys.OrbitCert
import JonesRec.Ore.Sys.EdgeDg
import JonesRec.Ore.Sys.EdgeList
import JonesRec.Ore.Sys.Bridge
import JonesRec.Ore.Sys.Glue

/-!
# The system route: the bridges from the pilots' data to S8's certificate (CRIT M1–M8)

S8's certificate theorem (`Sys/Dec.lean`'s `no_rightFactor_of_sysCert_dec`) takes three S-piece hypotheses stated
with its own list data (`EdgeAt0`, `EdgeAtInf`, `FinOrbitNF`) and one per-class witness hypothesis.  This file
discharges them from the landed pieces: S4 + S5 (`Sys/Edge…`), S6 + S7′ (`Sys/Trop.lean`, `Sys/ValQ.lean`), W2's
orbit certificate (`Sys/OrbitCert.lean`) and S9 + S10 (`Sys/Glue.lean`).

* **The composition** (`CRIT2/Fit3.lean`, landed verbatim): `fit_edgeAt0`, `fit_edgeAtInf`, `EdgeAt0.map`,
  `EdgeAtInf.map`, `edgeAt0_of_bridge`, `edgeAtInf_of_bridge`, `hwit_of_witness`, `no_rightFactor_of_system_skel`,
  and W2R's `hS7_of_orbitCert`.
* **The orbit bridge** (M1, M2): `canOf`, `aOf`, `wOf`, `o0Of`, `onOf` read W2's orbit data off S8's `OrbitRec`s;
  `OrbitCertL`; `replicate_mem_growthVectors`, `growthVectors_of_unimodular`, `OmOf_replicate` (`Om = 1` at growth
  `0`), `pointPoly_eq_ptPoly`, `DOrb_poles_zero`, **`DOf_replicate_eq_Dcrude`** (S8's pole divisor is W2's `Dcrude`),
  **`hS7_of_orbitCertL`**.
* **The edge bridge** (M3, M4): `eGam`, `eFac`, `eMul` (S4's data over `Fin es.length`); (B1)
  **`ofFn_mem_choices_iff`**, (B2) `gammaOf_ofFn`, `count_slopes_ofFn`, `rootProdOf_ofFn`,
  `count_slopes_eq_chLen`; `τ` of the sorted slopes, **`tauList_eq_tauOf`**, **`tauList_eq_tauInf`**; (B3)
  **`phiOf_false_ofFn`**, **`phiOf_true_ofFn`**; (M4) `tRow_hullN_eq`, `tRow_hullNInf_eq` (duals checked against S6's
  `hull0`/`hullInf` serve S4's `hullN`/`hullNInf`); **`hB0_of_duals`**, **`hBI_of_duals`**, `prod_filter_eFac`.
* **The class ratio** at growth `0`: **`cpp_one_eq_div`** (`cpp` at `Om = 1` as `num / den`), `SysCert.classConst`,
  **`ratio_replicate_eq_div`** (`c'' = (φ0 g^{-μ} x^{γ0⁺}) / x^{γ0⁻}`, the `num / den` form of the witness).
* **`no_rightFactor_of_sysCert_bridge`**: S8's certificate theorem with all bridges applied — its hypotheses are the
  decidable checks, the S11 edge data in list form, one dual per choice, W2's orbit certificate, and the per-class
  witness statements.  `Sys/System.lean` discharges them from kernel-checkable data.
-/

namespace JonesRec.Ore.Sys

open Polynomial JonesRec.Ore JonesRec.Ore.DCurv WithZero

theorem fit_edgeAt0 {g : ℚ} (hg : g ≠ 0) {P Y G : Dg g} {n m : ℕ} (hP : ExactOrd P n)
    (hG : ExactOrd G (m + 1)) (hfac : P = Y * G) {ι : Type*} [DecidableEq ι] (E : Finset ι) (γ : ι → ℤ)
    (f : ι → Polynomial ℚ) (e : ι → ℕ) (hf : ∀ i ∈ E, Prime (f i) ∧ (f i).Monic ∧ (f i).coeff 0 ≠ 0)
    (c : ℤ → ℚ) (a : ℤ → ℕ) (hc : ∀ s ∈ E.image γ, c s ≠ 0)
    (hedge : ∀ s ∈ E.image γ,
      (exp0 g hg).edge s P = C (c s) * X ^ (a s) * ∏ i ∈ E.filter (γ · = s), f i ^ e i)
    (hn : ∑ i ∈ E, e i * (f i).natDegree = n) (mu : (ι → ℕ) → ℤ)
    (hdual : ∀ t : ι → ℕ, (∀ i ∈ E, t i ≤ e i) → ∑ i ∈ E, t i * (f i).natDegree = m + 1 →
      ∃ (u : Fin n → ℤ) (w : Fin (m + 1) → ℤ),
        DualOK (tRow (hullN (E.image γ) (chLen E γ f t)) m) n u w ∧ -mu t ≤ ∑ i, u i + ∑ l, w l) :
    EdgeAt0 (n := n) (k := m + 1)
      {t : ι → ℕ | (∀ i ∈ E, t i ≤ e i) ∧ ∑ i ∈ E, t i * (f i).natDegree = m + 1}
      (fun t => ∑ i ∈ E, γ i * ((t i * (f i).natDegree : ℕ) : ℤ))
      (fun t => (∏ i ∈ E, ((-1) ^ (f i).natDegree * (f i).coeff 0) ^ t i) *
        g ^ Expansion.tauOf (E.image γ) (chLen E γ f t))
      mu (comp G (m + 1)).det (pl G (m + 1) n) := by
  obtain ⟨t, ht, htot, hord, hlead, hN⟩ := edgeData0 hg hP hG hfac E γ f e hf c a hc hedge hn
  obtain ⟨u, w, hd, hμ⟩ := hdual t ht htot
  refine ⟨t, ⟨ht, htot⟩, hord, hlead, fun I hI => ?_⟩
  have h6 := ord0_pl hg hG (hullN (E.image γ) (chLen E γ f t)) (fun l => hN l (by omega)) u w hd (mu t) hμ I
  exact (valX_le_exp_iff hI (mu t)).1 h6

open Classical in
theorem fit_edgeAtInf {g : ℚ} (hg : g ≠ 0) {P Y G : Dg g} {n m : ℕ} (hP : ExactOrd P n)
    (hG : ExactOrd G (m + 1)) (hfac : P = Y * G) {ι : Type*} [DecidableEq ι] (E : Finset ι) (γ : ι → ℤ)
    (f : ι → Polynomial ℚ) (e : ι → ℕ) (hf : ∀ i ∈ E, Prime (f i) ∧ (f i).Monic ∧ (f i).coeff 0 ≠ 0)
    (c : ℤ → ℚ) (a : ℤ → ℕ) (hc : ∀ s ∈ E.image γ, c s ≠ 0)
    (hedge : ∀ s ∈ E.image γ,
      (expInf g hg).edge (-s) P = C (c s) * X ^ (a s) * ∏ i ∈ E.filter (γ · = s), f i ^ e i)
    (hn : ∑ i ∈ E, e i * (f i).natDegree = n) (delta : (ι → ℕ) → ℤ)
    (hdual : ∀ t : ι → ℕ, (∀ i ∈ E, t i ≤ e i) → ∑ i ∈ E, t i * (f i).natDegree = m + 1 →
      ∃ (u : Fin n → ℤ) (w : Fin (m + 1) → ℤ),
        DualOK (tRow (hullNInf (E.image γ) (chLen E γ f t)) m) n u w ∧ -delta t ≤ ∑ i, u i + ∑ l, w l) :
    EdgeAtInf (n := n) (k := m + 1)
      {t : ι → ℕ | (∀ i ∈ E, t i ≤ e i) ∧ ∑ i ∈ E, t i * (f i).natDegree = m + 1}
      (fun t => ∑ i ∈ E, γ i * ((t i * (f i).natDegree : ℕ) : ℤ))
      (fun t => (∏ i ∈ E, ((-1) ^ (f i).natDegree * (f i).coeff 0) ^ t i) *
        g ^ tauInf (E.image γ) (chLen E γ f t))
      delta (comp G (m + 1)).det (pl G (m + 1) n) := by
  obtain ⟨t, ht, htot, hdeg, hlead, hN⟩ := edgeDataInf hg hP hG hfac E γ f e hf c a hc hedge hn
  obtain ⟨u, w, hd, hδ⟩ := hdual t ht htot
  refine ⟨t, ⟨ht, htot⟩, hdeg, hlead, fun I hI => ?_⟩
  have h6 := deg_pl hg hG (hullNInf (E.image γ) (chLen E γ f t)) (fun l => hN l (by omega)) u w hd (delta t) hδ I
  exact (valInf_le_exp_iff hI (delta t)).1 h6

section Transport

variable {K : Type*} [Field K] {q : K} {α α' : Type*} {n k : ℕ}

/-- Transport of `EdgeAt0` along a map of choice sets that preserves `γ0`, `φ0` and does not decrease `μ`. -/
theorem EdgeAt0.map {C0 : Set α} {gamma0 : α → ℤ} {phi0 : α → K} {mu : α → ℤ}
    {C0' : Set α'} {gamma0' : α' → ℤ} {phi0' : α' → K} {mu' : α' → ℤ} (φ : α → α')
    (hφ : ∀ t ∈ C0, φ t ∈ C0' ∧ gamma0' (φ t) = gamma0 t ∧ phi0' (φ t) = phi0 t ∧ mu t ≤ mu' (φ t))
    {c : QRat K q} {v : Incr k n → QRat K q} (h : EdgeAt0 C0 gamma0 phi0 mu c v) :
    EdgeAt0 C0' gamma0' phi0' mu' c v := by
  obtain ⟨t, ht, h1, h2, h3⟩ := h
  obtain ⟨hm, e1, e2, e3⟩ := hφ t ht
  exact ⟨φ t, hm, h1.trans e1.symm, h2.trans e2.symm, fun I hI => le_trans (by omega) (h3 I hI)⟩

theorem EdgeAtInf.map {CI : Set α} {gammaI : α → ℤ} {phiI : α → K} {delta : α → ℤ}
    {CI' : Set α'} {gammaI' : α' → ℤ} {phiI' : α' → K} {delta' : α' → ℤ} (φ : α → α')
    (hφ : ∀ t ∈ CI, φ t ∈ CI' ∧ gammaI' (φ t) = gammaI t ∧ phiI' (φ t) = phiI t ∧ delta t ≤ delta' (φ t))
    {c : QRat K q} {v : Incr k n → QRat K q} (h : EdgeAtInf CI gammaI phiI delta c v) :
    EdgeAtInf CI' gammaI' phiI' delta' c v := by
  obtain ⟨t, ht, h1, h2, h3⟩ := h
  obtain ⟨hm, e1, e2, e3⟩ := hφ t ht
  exact ⟨φ t, hm, h1.trans e1.symm, h2.trans e2.symm, fun I hI => le_trans (h3 I hI) e3⟩

end Transport

/-- **`EdgeAt0` for any choice set bridged from S4's** (any `k = m + 1`): S4 + S6 give it for S4's Finset choices;
`hB0` maps them into `C0` preserving `γ0`, `φ0`, with a dual certificate against S4's hull bounded by `mu`. -/
theorem edgeAt0_of_bridge {g : ℚ} (hg : g ≠ 0) {P Y G : Dg g} {n k m : ℕ} (hkm : k = m + 1)
    (hP : ExactOrd P n) (hG : ExactOrd G k) (hfac : P = Y * G) {ι : Type*} [DecidableEq ι] (E : Finset ι)
    (γ : ι → ℤ) (f : ι → Polynomial ℚ) (e : ι → ℕ) (hf : ∀ i ∈ E, Prime (f i) ∧ (f i).Monic ∧ (f i).coeff 0 ≠ 0)
    (cc : ℤ → ℚ) (a : ℤ → ℕ) (hc : ∀ s ∈ E.image γ, cc s ≠ 0)
    (hedge : ∀ s ∈ E.image γ,
      (exp0 g hg).edge s P = C (cc s) * X ^ (a s) * ∏ i ∈ E.filter (γ · = s), f i ^ e i)
    (hn : ∑ i ∈ E, e i * (f i).natDegree = n) {α : Type*} (C0 : Set α) (gamma0 : α → ℤ) (phi0 : α → ℚ)
    (mu : α → ℤ) (φ : (ι → ℕ) → α)
    (hB0 : ∀ t : ι → ℕ, (∀ i ∈ E, t i ≤ e i) → ∑ i ∈ E, t i * (f i).natDegree = m + 1 →
      φ t ∈ C0 ∧ gamma0 (φ t) = ∑ i ∈ E, γ i * ((t i * (f i).natDegree : ℕ) : ℤ) ∧
      phi0 (φ t) = (∏ i ∈ E, ((-1) ^ (f i).natDegree * (f i).coeff 0) ^ t i) *
        g ^ Expansion.tauOf (E.image γ) (chLen E γ f t) ∧
      ∃ (u : Fin n → ℤ) (w : Fin (m + 1) → ℤ),
        DualOK (tRow (hullN (E.image γ) (chLen E γ f t)) m) n u w ∧ -mu (φ t) ≤ ∑ i, u i + ∑ l, w l) :
    EdgeAt0 C0 gamma0 phi0 mu (comp G k).det (pl G k n) := by
  subst hkm
  have h := fit_edgeAt0 hg hP hG hfac E γ f e hf cc a hc hedge hn (fun t => mu (φ t))
    (fun t ht htot => (hB0 t ht htot).2.2.2)
  exact EdgeAt0.map φ (fun t ht => by
    obtain ⟨h1, h2, h3, -⟩ := hB0 t ht.1 ht.2
    exact ⟨h1, h2, h3, le_rfl⟩) h

open Classical in
/-- The twin at `∞`. -/
theorem edgeAtInf_of_bridge {g : ℚ} (hg : g ≠ 0) {P Y G : Dg g} {n k m : ℕ} (hkm : k = m + 1)
    (hP : ExactOrd P n) (hG : ExactOrd G k) (hfac : P = Y * G) {ι : Type*} [DecidableEq ι] (E : Finset ι)
    (γ : ι → ℤ) (f : ι → Polynomial ℚ) (e : ι → ℕ) (hf : ∀ i ∈ E, Prime (f i) ∧ (f i).Monic ∧ (f i).coeff 0 ≠ 0)
    (cc : ℤ → ℚ) (a : ℤ → ℕ) (hc : ∀ s ∈ E.image γ, cc s ≠ 0)
    (hedge : ∀ s ∈ E.image γ,
      (expInf g hg).edge (-s) P = C (cc s) * X ^ (a s) * ∏ i ∈ E.filter (γ · = s), f i ^ e i)
    (hn : ∑ i ∈ E, e i * (f i).natDegree = n) {α : Type*} (CI : Set α) (gammaI : α → ℤ) (phiI : α → ℚ)
    (delta : α → ℤ) (φ : (ι → ℕ) → α)
    (hBI : ∀ t : ι → ℕ, (∀ i ∈ E, t i ≤ e i) → ∑ i ∈ E, t i * (f i).natDegree = m + 1 →
      φ t ∈ CI ∧ gammaI (φ t) = ∑ i ∈ E, γ i * ((t i * (f i).natDegree : ℕ) : ℤ) ∧
      phiI (φ t) = (∏ i ∈ E, ((-1) ^ (f i).natDegree * (f i).coeff 0) ^ t i) *
        g ^ tauInf (E.image γ) (chLen E γ f t) ∧
      ∃ (u : Fin n → ℤ) (w : Fin (m + 1) → ℤ),
        DualOK (tRow (hullNInf (E.image γ) (chLen E γ f t)) m) n u w ∧ -delta (φ t) ≤ ∑ i, u i + ∑ l, w l) :
    EdgeAtInf CI gammaI phiI delta (comp G k).det (pl G k n) := by
  subst hkm
  have h := fit_edgeAtInf hg hP hG hfac E γ f e hf cc a hc hedge hn (fun t => delta (φ t))
    (fun t ht htot => (hBI t ht htot).2.2.2)
  exact EdgeAtInf.map φ (fun t ht => by
    obtain ⟨h1, h2, h3, -⟩ := hBI t ht.1 ht.2
    exact ⟨h1, h2, h3, le_rfl⟩) h

/-- **`hwit` of S8's certificate theorem from S9 + S10** for one class: the two S11 data identities
(`c.ratio gv t0 = ιQ numQ / ιQ denQ`, and the integral rescalings of `numQ`, `denQ` and S8's own `D`), and MINCERT's
witness hypotheses on the reductions. -/
theorem hwit_of_witness (c : SysCert) (P : Dg (c.g : ℚ)) (hg0 : (c.g : ℚ) ≠ 0) (gv : List ℤ) (t0 : List ℕ)
    (d : ℕ) (hd : c.dcl gv t0 = d) (p : ℕ) [Fact p.Prime]
    (rZ : ℕ → ℤ[X]) (hPc : ∀ i ≤ c.n, P.coeff i = ιQ (c.g : ℚ) ((rZ i).map (Int.castRingHom ℚ)))
    (hn : P.coeff c.n ≠ 0) (numQ denQ : ℚ[X]) (hden : denQ ≠ 0)
    (hratio : c.ratio gv t0 = ιQ (c.g : ℚ) numQ / ιQ (c.g : ℚ) denQ)
    (numZ denZ DZ : ℤ[X]) (a b : ℚ) (hnumZ : numZ.map (Int.castRingHom ℚ) = C a * numQ)
    (hdenZ : denZ.map (Int.castRingHom ℚ) = C a * denQ)
    (hDZ : DZ.map (Int.castRingHom ℚ) = C b * DOf c.g c.orbits gv)
    (x₀ : ZMod p) (hx₀ : x₀ ≠ 0)
    (hg : ∀ i j, i ≤ d → j ≤ d → (c.g : ZMod p) ^ i = (c.g : ZMod p) ^ j → i = j)
    (hr : ∀ j ≤ d, ((rZ c.n).map (Int.castRingHom (ZMod p))).eval (x₀ * (c.g : ZMod p) ^ j) ≠ 0)
    (hnum : ∀ j ≤ d, (numZ.map (Int.castRingHom (ZMod p))).eval (x₀ * (c.g : ZMod p) ^ j) ≠ 0)
    (hD : ∀ j ≤ d, (DZ.map (Int.castRingHom (ZMod p))).eval (x₀ * (c.g : ZMod p) ^ j) ≠ 0)
    (hM : (witnessM (fun i => (rZ i).map (Int.castRingHom (ZMod p))) c.n c.k
      (numZ.map (Int.castRingHom (ZMod p))) (denZ.map (Int.castRingHom (ZMod p)))
      (DZ.map (Int.castRingHom (ZMod p))) (c.g : ZMod p) x₀ d).det ≠ 0) :
    ¬ HasPolySol P c.n c.k (c.ratio gv t0) (DOf c.g c.orbits gv) (c.dcl gv t0) := by
  rw [hratio, hd]
  exact not_polySol_of_witness p c.g hg0 P rZ hPc hn numQ denQ (DOf c.g c.orbits gv) hden numZ denZ DZ a b
    hnumZ hdenZ hDZ x₀ hx₀ hg hr hnum hD hM

/-- **The assembled certificate theorem (skeleton).**  S8's `no_rightFactor_of_sysCert_dec` with `hS0`, `hSI` from
S4 + S6 (`edgeAt0_of_bridge`, `edgeAtInf_of_bridge`); `hS7` (W2), the per-end S11 edge data and bridges, and the per-class
`hwit` (discharged by `hwit_of_witness` + S11's data identities) remain the only hypotheses. -/
theorem no_rightFactor_of_system_skel (c : SysCert) (hg : 2 ≤ |(c.g : ℚ)|) (P : Dg (c.g : ℚ))
    (hP : ExactOrd P c.n) (htc : P.coeff 0 ≠ 0) (hk : c.k ≤ c.n) {m : ℕ} (hkm : c.k = m + 1)
    (hcan : c.CanOK) (hE : c.EdgeOK) (hdeg : c.DegDec)
    (hS7 : ∀ Y G : Dg (c.g : ℚ), ExactOrd G c.k → P = Y * G →
      FinOrbitNF c.GV (OmOf c.g c.orbits) (DOf c.g c.orbits) (comp G c.k).det (pl G c.k c.n))
    -- the S11 edge data at `0`
    {ι : Type*} [DecidableEq ι] (E : Finset ι) (γ : ι → ℤ) (f : ι → Polynomial ℚ) (e : ι → ℕ)
    (hf : ∀ i ∈ E, Prime (f i) ∧ (f i).Monic ∧ (f i).coeff 0 ≠ 0) (cc : ℤ → ℚ) (a : ℤ → ℕ)
    (hc : ∀ s ∈ E.image γ, cc s ≠ 0)
    (hedge : ∀ s ∈ E.image γ, (exp0 (c.g : ℚ) (by
        intro h0; rw [h0, abs_zero] at hg; norm_num at hg)).edge s P =
      C (cc s) * X ^ (a s) * ∏ i ∈ E.filter (γ · = s), f i ^ e i)
    (hn : ∑ i ∈ E, e i * (f i).natDegree = c.n) (φ : (ι → ℕ) → List ℕ)
    (hB0 : ∀ t : ι → ℕ, (∀ i ∈ E, t i ≤ e i) → ∑ i ∈ E, t i * (f i).natDegree = m + 1 →
      φ t ∈ choices c.roots0 c.k ∧ gammaOf c.roots0 (φ t) = ∑ i ∈ E, γ i * ((t i * (f i).natDegree : ℕ) : ℤ) ∧
      phiOf c.g false c.roots0 (φ t) = (∏ i ∈ E, ((-1) ^ (f i).natDegree * (f i).coeff 0) ^ t i) *
        (c.g : ℚ) ^ Expansion.tauOf (E.image γ) (chLen E γ f t) ∧
      ∃ (u : Fin c.n → ℤ) (w : Fin (m + 1) → ℤ),
        DualOK (tRow (hullN (E.image γ) (chLen E γ f t)) m) c.n u w ∧ -c.mu (φ t) ≤ ∑ i, u i + ∑ l, w l)
    -- the S11 edge data at `∞`
    {κ : Type*} [DecidableEq κ] (E' : Finset κ) (γ' : κ → ℤ) (f' : κ → Polynomial ℚ) (e' : κ → ℕ)
    (hf' : ∀ i ∈ E', Prime (f' i) ∧ (f' i).Monic ∧ (f' i).coeff 0 ≠ 0) (cc' : ℤ → ℚ) (a' : ℤ → ℕ)
    (hc' : ∀ s ∈ E'.image γ', cc' s ≠ 0)
    (hedge' : ∀ s ∈ E'.image γ', (expInf (c.g : ℚ) (by
        intro h0; rw [h0, abs_zero] at hg; norm_num at hg)).edge (-s) P =
      C (cc' s) * X ^ (a' s) * ∏ i ∈ E'.filter (γ' · = s), f' i ^ e' i)
    (hn' : ∑ i ∈ E', e' i * (f' i).natDegree = c.n) (φ' : (κ → ℕ) → List ℕ)
    (hBI : ∀ t : κ → ℕ, (∀ i ∈ E', t i ≤ e' i) → ∑ i ∈ E', t i * (f' i).natDegree = m + 1 →
      φ' t ∈ choices c.rootsoo c.k ∧
      gammaOf c.rootsoo (φ' t) = ∑ i ∈ E', γ' i * ((t i * (f' i).natDegree : ℕ) : ℤ) ∧
      phiOf c.g true c.rootsoo (φ' t) = (∏ i ∈ E', ((-1) ^ (f' i).natDegree * (f' i).coeff 0) ^ t i) *
        (c.g : ℚ) ^ tauInf (E'.image γ') (chLen E' γ' f' t) ∧
      ∃ (u : Fin c.n → ℤ) (w : Fin (m + 1) → ℤ),
        DualOK (tRow (hullNInf (E'.image γ') (chLen E' γ' f' t)) m) c.n u w ∧
          -c.delta (φ' t) ≤ ∑ i, u i + ∑ l, w l)
    (hwit : ∀ gv ∈ growthVectors c.orbits, ∀ t0 ∈ choices c.roots0 c.k, 0 ≤ c.dcl gv t0 →
      ¬ HasPolySol P c.n c.k (c.ratio gv t0) (DOf c.g c.orbits gv) (c.dcl gv t0)) :
    ∀ Y G : Dg (c.g : ℚ), ExactOrd G c.k → P ≠ Y * G := by
  have hg0 : (c.g : ℚ) ≠ 0 := fun h0 => by rw [h0, abs_zero] at hg; norm_num at hg
  refine no_rightFactor_of_sysCert_dec c hg P hP htc hk hcan hE hdeg hS7 (fun Y G hG hfac => ?_)
    (fun Y G hG hfac => ?_) hwit
  · exact edgeAt0_of_bridge hg0 hkm hP hG hfac E γ f e hf cc a hc hedge hn c.C0 (gammaOf c.roots0)
      (phiOf c.g false c.roots0) c.mu φ hB0
  · exact edgeAtInf_of_bridge hg0 hkm hP hG hfac E' γ' f' e' hf' cc' a' hc' hedge' hn' c.CI (gammaOf c.rootsoo)
      (phiOf c.g true c.rootsoo) c.delta φ' hBI


/-- **`hS7` of the certificate theorem from W2's headline** (`finOrbit_of_orbitCert`), stated with S8's own `SysCert`
objects, given a growth vector `gv₀` with `Om = 1` and `D = Dcrude` (the list bridges below supply both). -/
theorem hS7_of_orbitCert (c : SysCert) (hg : 2 ≤ |(c.g : ℚ)|) (P : Dg (c.g : ℚ)) (hP : ExactOrd P c.n)
    (hn1 : 1 ≤ c.n) (hk : c.k ≤ c.n) {rb : ℕ → ℚ[X]} (hPc : ∀ i ≤ c.n, P.coeff i = ιQ (c.g : ℚ) (rb i))
    {ι : Type*} [Fintype ι] {can : ι → ℚ[X]} {a : ι → ℤ} {w : ι → ℕ} {o0 on : ι → ℕ → ℕ}
    (hc : OrbitCertQ (c.g : ℚ) c.n rb can a w o0 on) (gv₀ : List ℤ) (hgv : gv₀ ∈ growthVectors c.orbits)
    (hOm : OmOf c.g c.orbits gv₀ = 1) (hD : DOf c.g c.orbits gv₀ = Dcrude (c.g : ℚ) can a w o0 on) :
    ∀ Y G : Dg (c.g : ℚ), ExactOrd G c.k → P = Y * G →
      FinOrbitNF c.GV (OmOf c.g c.orbits) (DOf c.g c.orbits) (comp G c.k).det (pl G c.k c.n) := by
  have hg0 : (c.g : ℚ) ≠ 0 := fun h0 => by rw [h0, abs_zero] at hg; norm_num at hg
  have hg1 : 1 < |(c.g : ℚ)| := by linarith
  have hgpm : (c.g : ℚ) ≠ 1 ∧ (c.g : ℚ) ≠ -1 := by
    constructor <;> intro h <;> rw [h] at hg <;> norm_num at hg
  intro Y G hG hfac
  obtain ⟨F, hF, ⟨z, e, hz⟩, hpole⟩ :=
    finOrbit_of_orbitCert ⟨hg0, hgpm.1, hgpm.2⟩ hg1 hP hn1 hPc hc hG hk hfac
  exact ⟨gv₀, hgv, F, hF, ⟨z, e, by rw [hOm, mul_one]; exact hz⟩, fun I => by rw [hD]; exact hpole I⟩

/-! ## Small list/`Finset` lemmas -/

section ListFin

lemma prod_map_range {M : Type*} [CommMonoid M] (G : ℕ → M) :
    ∀ N : ℕ, ((List.range N).map G).prod = ∏ i ∈ Finset.range N, G i
  | 0 => by simp
  | N + 1 => by
    rw [List.range_succ, List.map_append, List.prod_append, prod_map_range G N, Finset.prod_range_succ]
    simp

lemma sum_map_range {M : Type*} [AddCommMonoid M] (G : ℕ → M) :
    ∀ N : ℕ, ((List.range N).map G).sum = ∑ i ∈ Finset.range N, G i
  | 0 => by simp
  | N + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, sum_map_range G N, Finset.sum_range_succ]
    simp

/-- A product over a list, as a product over `Fin l.length`. -/
lemma prod_map_eq_prod_fin {α M : Type*} [CommMonoid M] (l : List α) (F : α → M) :
    (l.map F).prod = ∏ i : Fin l.length, F (l.get i) := by
  rw [← Fin.prod_ofFn]; simp

end ListFin

/-! ## The orbit bridge: S8's `OrbitRec` lists as W2's `OrbitCertQ`, at growth `0` -/

section OrbitBridge

/-- The orbit data of W2's `OrbitCertQ`, read off S8's list of `OrbitRec`s (index `Fin os.length`): the canonical
polynomial, the window `[a, a + w)` with `w = b - a + 1`, and the orders of `r₀`, `rₙ` at its points. -/
noncomputable def canOf (os : List OrbitRec) (o : Fin os.length) : ℚ[X] := polyQ (os.get o).can
/-- The left end of the window of orbit `o`. -/
def aOf (os : List OrbitRec) (o : Fin os.length) : ℤ := (os.get o).a
/-- The length `b - a + 1` of the window of orbit `o`. -/
def wOf (os : List OrbitRec) (o : Fin os.length) : ℕ := ((os.get o).b - (os.get o).a + 1).toNat
/-- The order of `r₀` at the point `a + t` of orbit `o`. -/
def o0Of (os : List OrbitRec) (o : Fin os.length) (t : ℕ) : ℕ := (os.get o).ordp0 ((os.get o).a + t)
/-- The order of `rₙ` at the point `a + t` of orbit `o`. -/
def onOf (os : List OrbitRec) (o : Fin os.length) (t : ℕ) : ℕ := (os.get o).ordpn ((os.get o).a + t)

/-- **The orbit certificate of a `SysCert`, in W2's form**: `OrbitCertQ` for the operator with integer coefficient
lists `r` and the orbit data `canOf`, `aOf`, `wOf`, `o0Of`, `onOf` of `os`. -/
abbrev OrbitCertL (g : ℤ) (n : ℕ) (r : ℕ → List ℤ) (os : List OrbitRec) : Prop :=
  OrbitCertQ (g : ℚ) n (fun i => (polyOfList (r i)).map (Int.castRingHom ℚ)) (canOf os) (aOf os) (wOf os)
    (o0Of os) (onOf os)

/-- The zero growth vector lies in every regenerated list of growth vectors (`0` is in every growth range). -/
theorem replicate_mem_growthVectors : ∀ os : List OrbitRec, List.replicate os.length 0 ∈ growthVectors os
  | [] => by simp [growthVectors]
  | O :: os => by
    rw [growthVectors, List.mem_flatMap]
    refine ⟨0, ?_, List.mem_map.2 ⟨_, replicate_mem_growthVectors os, rfl⟩⟩
    rw [OrbitRec.growthRange]
    split_ifs
    · exact List.mem_singleton_self _
    · exact List.mem_map.2 ⟨O.sumpn, List.mem_range.2 (by omega), by simp⟩

/-- With every orbit flagged unimodular, the zero vector is the only growth vector. -/
theorem growthVectors_of_unimodular : ∀ os : List OrbitRec, (∀ O ∈ os, O.unimodular = true) →
    growthVectors os = [List.replicate os.length 0]
  | [], _ => rfl
  | O :: os, h => by
    rw [growthVectors, OrbitRec.growthRange, if_pos (h O List.mem_cons_self),
      growthVectors_of_unimodular os fun O' hO' => h O' (List.mem_cons_of_mem _ hO')]
    rfl

/-- `Om = 1` at growth `0`. -/
theorem OmOf_replicate (g : ℤ) : ∀ os : List OrbitRec, OmOf g os (List.replicate os.length 0) = 1
  | [] => rfl
  | O :: os => by
    rw [List.length_cons, List.replicate_succ, OmOf, OmOf_replicate g os, zpow_zero, one_mul]

lemma DOrb_eq_prod (g : ℤ) (can : List ℚ) :
    ∀ l : List (ℤ × ℕ), DOrb g can l = (l.map fun jp => pointPoly g can jp.1 ^ jp.2).prod
  | [] => rfl
  | jp :: l => by rw [DOrb, DOrb_eq_prod g can l, List.map_cons, List.prod_cons]

/-- S8's `pointPoly` is W2's `ptPoly` of the canonical polynomial (for a monic coefficient list). -/
theorem pointPoly_eq_ptPoly (g : ℤ) {can : List ℚ} (hlc : can.getD (can.length - 1) 0 = 1) (j : ℤ) :
    pointPoly g can j = ptPoly (g : ℚ) (polyQ can) j := by
  rw [pointPoly, ptPoly, natDegree_polyQ (by rw [hlc]; exact one_ne_zero)]

lemma DOf_replicate_eq_prod (g : ℤ) : ∀ os : List OrbitRec,
    DOf g os (List.replicate os.length 0) = (os.map fun O => DOrb g O.can (O.poles 0)).prod
  | [] => rfl
  | O :: os => by
    rw [List.length_cons, List.replicate_succ, DOf, DOf_replicate_eq_prod g os, List.map_cons, List.prod_cons]

/-- One orbit: S8's `DOrb` at growth `0` is the orbit's factor of W2's `Dcrude` (re-indexed from the interior points
`a + 1 + i` to the offsets `t = i + 1`; the factor at `t = 0` has exponent `0`). -/
theorem DOrb_poles_zero (g : ℤ) (O : OrbitRec) (hlc : O.can.getD (O.can.length - 1) 0 = 1) :
    DOrb g O.can (O.poles 0) = ∏ t ∈ Finset.range (O.b - O.a + 1).toNat,
      ptPoly (g : ℚ) (polyQ O.can) (O.a + t) ^
        poleB (O.b - O.a + 1).toNat (fun t => O.ordp0 (O.a + t)) (fun t => O.ordpn (O.a + t)) t := by
  rw [DOrb_eq_prod, OrbitRec.poles, List.map_map]
  simp only [List.pure_def, List.bind_eq_flatMap, ← List.map_eq_flatMap, List.map_map]
  by_cases hab : O.b < O.a
  · rw [show (O.b - O.a).toNat = 0 by omega, show (O.b - O.a + 1).toNat = 0 by omega]
    simp
  obtain ⟨N, hN⟩ : ∃ N : ℕ, (O.b - O.a).toNat = N := ⟨_, rfl⟩
  rw [hN, show (O.b - O.a + 1).toNat = N + 1 by omega, Finset.prod_range_succ', prod_map_range]
  have h0 : poleB (N + 1) (fun t => O.ordp0 (O.a + t)) (fun t => O.ordpn (O.a + t)) 0 = 0 := by
    simp [poleB]
  rw [h0, pow_zero, mul_one]
  refine Finset.prod_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.1 hi
  simp only [Function.comp_apply]
  rw [pointPoly_eq_ptPoly g hlc, show O.a + 1 + (i : ℤ) = O.a + ((i + 1 : ℕ) : ℤ) by push_cast; ring]
  congr 1
  -- the pole bound: S8's `poleP` at growth `0` is W2's `poleB`
  have hL : O.dL (O.a + ((i + 1 : ℕ) : ℤ)) = -((∑ l ∈ Finset.range (i + 1), O.ordpn (O.a + l) : ℕ) : ℤ) := by
    rw [OrbitRec.dL, show (O.a + ((i + 1 : ℕ) : ℤ) - O.a).toNat = i + 1 by omega]
    simp only [List.pure_def, List.bind_eq_flatMap, ← List.map_eq_flatMap, List.map_map]
    rw [sum_map_range, Nat.cast_sum]
    rfl
  have hR : O.dR (O.a + ((i + 1 : ℕ) : ℤ)) =
      -((∑ l ∈ Finset.range (N + 1 - (i + 1)), O.ordp0 (O.a + ((i + 1 + l : ℕ) : ℤ)) : ℕ) : ℤ) := by
    rw [OrbitRec.dR, show (O.b + 1 - (O.a + ((i + 1 : ℕ) : ℤ))).toNat = N + 1 - (i + 1) by omega]
    simp only [List.pure_def, List.bind_eq_flatMap, ← List.map_eq_flatMap, List.map_map]
    rw [sum_map_range, Nat.cast_sum]
    refine congrArg Neg.neg (Finset.sum_congr rfl fun l _ => ?_)
    simp only [Function.comp_apply]
    rw [show O.a + ((i + 1 : ℕ) : ℤ) + (l : ℤ) = O.a + ((i + 1 + l : ℕ) : ℤ) by push_cast; ring]
  rw [OrbitRec.poleP, hL, hR, poleB]
  simp only [sub_zero]
  omega

/-- **Growth `0`: S8's pole divisor is W2's `Dcrude`** (for monic canonical lists). -/
theorem DOf_replicate_eq_Dcrude (g : ℤ) (os : List OrbitRec)
    (hlc : ∀ O ∈ os, O.can.getD (O.can.length - 1) 0 = 1) :
    DOf g os (List.replicate os.length 0) = Dcrude (g : ℚ) (canOf os) (aOf os) (wOf os) (o0Of os) (onOf os) := by
  rw [DOf_replicate_eq_prod, prod_map_eq_prod_fin, Dcrude]
  refine Finset.prod_congr rfl fun o _ => ?_
  rw [DOrb_poles_zero g _ (hlc _ (List.get_mem _ _))]
  rfl

/-- **`hS7` from the orbit certificate in list form**: for a `SysCert` with monic canonical lists, W2's
`finOrbit_of_orbitCert` gives `FinOrbitNF` at the zero growth vector. -/
theorem hS7_of_orbitCertL (c : SysCert) (hg : 2 ≤ |(c.g : ℚ)|) (P : Dg (c.g : ℚ)) (hP : ExactOrd P c.n)
    (hn1 : 1 ≤ c.n) (hk : c.k ≤ c.n) (r : ℕ → List ℤ)
    (hPc : ∀ i ≤ c.n, P.coeff i = ιZx c.g (polyOfList (r i))) (hcan : c.CanOK)
    (hc : OrbitCertL c.g c.n r c.orbits) :
    ∀ Y G : Dg (c.g : ℚ), ExactOrd G c.k → P = Y * G →
      FinOrbitNF c.GV (OmOf c.g c.orbits) (DOf c.g c.orbits) (comp G c.k).det (pl G c.k c.n) :=
  hS7_of_orbitCert c hg P hP hn1 hk (rb := fun i => (polyOfList (r i)).map (Int.castRingHom ℚ))
    (fun i hi => hPc i hi) hc _ (replicate_mem_growthVectors _) (OmOf_replicate _ _)
    (DOf_replicate_eq_Dcrude _ _ fun O hO => (hcan O hO).2)

end OrbitBridge

/-! ## The edge bridge (CRIT M3, M4): S8's list choices as S4's `Finset` choices

An edge list `es` becomes S4's data over `ι = Fin es.length`, `E = univ`: slope `eGam es i`, factor `eFac es i`
(the polynomial of the monic coefficient list), multiplicity `eMul es i`; a choice `t : ι → ℕ` is S8's list
`List.ofFn t`. -/

section EdgeBridge

/-- The slope of entry `i`. -/
def eGam (es : List EdgeEntry) (i : Fin es.length) : ℤ := (es.get i).gamma
/-- The factor of entry `i`, as a polynomial. -/
noncomputable def eFac (es : List EdgeEntry) (i : Fin es.length) : ℚ[X] := polyQ (es.get i).factor
/-- The multiplicity of entry `i`. -/
def eMul (es : List EdgeEntry) (i : Fin es.length) : ℕ := (es.get i).mult

lemma natDegree_eFac {es : List EdgeEntry} (hm : ∀ e ∈ es, e.factor.getD (e.factor.length - 1) 0 = 1)
    (i : Fin es.length) : (eFac es i).natDegree = (es.get i).deg :=
  natDegree_polyQ (by rw [hm _ (List.get_mem _ _)]; exact one_ne_zero)

lemma sum_fin_cons {M : Type*} [AddCommMonoid M] (e : EdgeEntry) (es : List EdgeEntry)
    (F : Fin (e :: es).length → M) : ∑ i, F i = F 0 + ∑ i : Fin es.length, F i.succ :=
  Fin.sum_univ_succ F

lemma prod_fin_cons {M : Type*} [CommMonoid M] (e : EdgeEntry) (es : List EdgeEntry)
    (F : Fin (e :: es).length → M) : ∏ i, F i = F 0 * ∏ i : Fin es.length, F i.succ :=
  Fin.prod_univ_succ F

@[simp] lemma get_cons_succ' (e : EdgeEntry) (es : List EdgeEntry) (i : Fin es.length) :
    (e :: es).get i.succ = es.get i := rfl

@[simp] lemma get_cons_zero' (e : EdgeEntry) (es : List EdgeEntry) : (e :: es).get 0 = e := rfl

lemma sum_map_neg' : ∀ L : List ℤ, (L.map fun s => -s).sum = -L.sum
  | [] => rfl
  | x :: L => by rw [List.map_cons, List.sum_cons, List.sum_cons, sum_map_neg' L]; ring

/-- **(B1)** S8's list choices are S4's bounded choices of total degree `k`. -/
theorem ofFn_mem_choices_iff : ∀ (es : List EdgeEntry) (t : Fin es.length → ℕ) (k : ℕ),
    List.ofFn t ∈ choices es k ↔ (∀ i, t i ≤ (es.get i).mult) ∧ ∑ i, t i * (es.get i).deg = k
  | [], t, k => by
    rw [List.ofFn_zero, choices]
    constructor
    · intro h
      split_ifs at h with hk
      · exact ⟨fun i => i.elim0, by simp [hk]⟩
      · simp at h
    · rintro ⟨-, hs⟩
      rw [if_pos (by simpa using hs.symm)]
      exact List.mem_singleton_self _
  | e :: es, t, k => by
    rw [List.ofFn_succ, choices, List.mem_flatMap]
    have ih := ofFn_mem_choices_iff es (fun i => t i.succ)
    constructor
    · rintro ⟨a, ha, hmem⟩
      split_ifs at hmem with hle
      · obtain ⟨rest, hrest, heq⟩ := List.mem_map.1 hmem
        obtain ⟨rfl, rfl⟩ := List.cons.inj heq
        obtain ⟨h1, h2⟩ := (ih _).1 hrest
        refine ⟨fun i => ?_, ?_⟩
        · refine Fin.cases ?_ (fun i => ?_) i
          · have := List.mem_range.1 ha; simp only [List.get_cons_zero]; omega
          · simpa using h1 i
        · rw [sum_fin_cons]
          simp only [get_cons_zero', get_cons_succ'] at h2 ⊢
          omega
      · simp at hmem
    · rintro ⟨h1, h2⟩
      rw [sum_fin_cons] at h2
      simp only [get_cons_zero', get_cons_succ'] at h2
      refine ⟨t 0, List.mem_range.2 (by have := h1 0; simp only [get_cons_zero'] at this; omega), ?_⟩
      rw [if_pos (by omega)]
      exact List.mem_map.2 ⟨_, (ih _).2 ⟨fun i => by simpa using h1 i.succ, by omega⟩, rfl⟩

/-- **(B2)** `γ(S)` of a list choice. -/
theorem gammaOf_ofFn : ∀ (es : List EdgeEntry) (t : Fin es.length → ℕ),
    gammaOf es (List.ofFn t) = ∑ i, (es.get i).gamma * ((t i * (es.get i).deg : ℕ) : ℤ)
  | [], t => by simp [gammaOf, slopes]
  | e :: es, t => by
    have ih := gammaOf_ofFn es (fun i => t i.succ)
    rw [gammaOf] at ih ⊢
    rw [List.ofFn_succ, slopes, List.sum_append, ih, sum_fin_cons, List.sum_replicate, nsmul_eq_mul]
    simp only [get_cons_zero', get_cons_succ']
    push_cast; ring

/-- The slope multiset of a list choice, by counts. -/
theorem count_slopes_ofFn (s : ℤ) : ∀ (es : List EdgeEntry) (t : Fin es.length → ℕ),
    (slopes es (List.ofFn t)).count s = ∑ i, if (es.get i).gamma = s then t i * (es.get i).deg else 0
  | [], t => by simp [slopes]
  | e :: es, t => by
    rw [List.ofFn_succ, slopes, List.count_append, count_slopes_ofFn s es (fun i => t i.succ), sum_fin_cons,
      List.count_replicate]
    simp only [get_cons_zero', get_cons_succ']
    congr 1
    by_cases h : e.gamma = s
    · simp [h]
    · simp [h]

/-- `∏ ((-1)^{deg f} f(0))^{t_f}` of a list choice. -/
theorem rootProdOf_ofFn : ∀ (es : List EdgeEntry) (t : Fin es.length → ℕ),
    rootProdOf es (List.ofFn t) = ∏ i, (es.get i).rootProd ^ t i
  | [], t => by simp [rootProdOf]
  | e :: es, t => by
    rw [List.ofFn_succ, rootProdOf, rootProdOf_ofFn es (fun i => t i.succ), prod_fin_cons]
    simp only [get_cons_zero', get_cons_succ']

/-- S4's edge lengths along a choice are the slope counts of S8's list choice. -/
theorem count_slopes_eq_chLen {es : List EdgeEntry} (hm : ∀ e ∈ es, e.factor.getD (e.factor.length - 1) 0 = 1)
    (t : Fin es.length → ℕ) (s : ℤ) :
    (slopes es (List.ofFn t)).count s =
      if s ∈ Finset.univ.image (eGam es) then chLen Finset.univ (eGam es) (eFac es) t s else 0 := by
  classical
  have h1 : chLen Finset.univ (eGam es) (eFac es) t s =
      ∑ i, if (es.get i).gamma = s then t i * (es.get i).deg else 0 := by
    rw [chLen, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [natDegree_eFac hm]; rfl
  rw [count_slopes_ofFn, ← h1]
  split_ifs with hs
  · rfl
  · rw [h1]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [if_neg]
    intro h
    exact hs (Finset.mem_image.2 ⟨i, Finset.mem_univ _, h⟩)

/-! ### `τ` of a sorted slope list (S8's `tauList`) is S4's `Expansion.tauOf` / `tauInf` -/

lemma choose_two_add (a b : ℕ) : (((a + b).choose 2 : ℕ) : ℤ) = a.choose 2 + a * b + b.choose 2 := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [show a + (b + 1) = (a + b) + 1 by ring, Nat.choose_succ_succ', Nat.choose_one_right, Nat.cast_add, ih,
      Nat.choose_succ_succ' b, Nat.choose_one_right]
    push_cast; ring

lemma tauList_replicate_append (γ : ℤ) (L : List ℤ) :
    ∀ c : ℕ, tauList (List.replicate c γ ++ L) = γ * (c.choose 2 : ℕ) + c * L.sum + tauList L
  | 0 => by simp
  | c + 1 => by
    rw [List.replicate_succ, List.cons_append, tauList, tauList_replicate_append γ L c, List.sum_append,
      List.sum_replicate, nsmul_eq_mul, Nat.choose_succ_succ', Nat.choose_one_right]
    push_cast; ring

lemma sum_eq_of_count (ℓ : ℤ → ℕ) (S : Finset ℤ) (L : List ℤ)
    (hc : ∀ γ, L.count γ = if γ ∈ S then ℓ γ else 0) : L.sum = ∑ γ ∈ S, γ * ℓ γ := by
  classical
  rw [Finset.sum_list_count]
  have hsub : L.toFinset ⊆ S := fun x hx => by
    have h1 := hc x
    have h2 := List.count_pos_iff.2 (List.mem_toFinset.1 hx)
    split_ifs at h1 with h
    · exact h
    · omega
  rw [Finset.sum_subset hsub fun x _ hx => by
    rw [List.count_eq_zero_of_not_mem (fun h => hx (List.mem_toFinset.2 h)), zero_smul]]
  refine Finset.sum_congr rfl fun γ hγ => ?_
  rw [hc, if_pos hγ, nsmul_eq_mul, mul_comm]

/-- **`τ` at `0`**: for a list sorted decreasingly with `γ` occurring `ℓ γ` times for `γ ∈ S` (and nothing else),
`tauList L = Expansion.tauOf S ℓ` (S5's `τ₀`). -/
theorem tauList_eq_tauOf (ℓ : ℤ → ℕ) (S : Finset ℤ) : ∀ L : List ℤ, L.Pairwise (· ≥ ·) →
    (∀ γ, L.count γ = if γ ∈ S then ℓ γ else 0) → tauList L = Expansion.tauOf S ℓ := by
  induction S using Finset.induction_on_max with
  | empty =>
    intro L _ hc
    have hL : L = [] := List.eq_nil_iff_forall_not_mem.2 fun x hx => by
      have h1 := hc x
      rw [if_neg (Finset.notMem_empty x)] at h1
      exact (List.count_pos_iff.2 hx).ne' h1
    subst hL
    simp [tauList, Expansion.tauOf]
  | insert γ₀ S' hlt ih =>
    intro L hL hc
    have hγ₀ : γ₀ ∉ S' := fun h => lt_irrefl _ (hlt γ₀ h)
    have hle : ∀ x ∈ L, x ≤ γ₀ := by
      intro x hx
      have h1 := hc x
      have hpos := List.count_pos_iff.2 hx
      split_ifs at h1 with hxS
      · rcases Finset.mem_insert.1 hxS with rfl | h
        · exact le_rfl
        · exact (hlt x h).le
      · omega
    have hcnt : L.count γ₀ = ℓ γ₀ := by rw [hc, if_pos (Finset.mem_insert_self _ _)]
    have hsplit := pairwise_ge_eq_replicate_append (ℓ γ₀) L hL hle hcnt
    have hL' : (L.drop (ℓ γ₀)).Pairwise (· ≥ ·) := hL.sublist (List.drop_sublist _ _)
    have hc' : ∀ γ, (L.drop (ℓ γ₀)).count γ = if γ ∈ S' then ℓ γ else 0 := by
      intro γ
      have h1 := congrArg (List.count γ) hsplit
      rw [List.count_append, List.count_replicate, hc] at h1
      by_cases hγ : γ = γ₀
      · subst hγ
        rw [if_neg hγ₀]
        simp only [Finset.mem_insert_self, if_true, beq_self_eq_true] at h1
        omega
      · have hb : (γ₀ == γ) = false := beq_false_of_ne (Ne.symm hγ)
        simp only [Finset.mem_insert, hγ, false_or, hb, Bool.false_eq_true, if_false, zero_add] at h1
        exact h1.symm
    rw [hsplit, tauList_replicate_append, ih _ hL' hc', sum_eq_of_count ℓ S' _ hc']
    -- S4's side
    have hlo0 : ∑ γ' ∈ (insert γ₀ S').filter (γ₀ < ·), ℓ γ' = 0 := Finset.sum_eq_zero fun x hx => by
      rw [Finset.mem_filter] at hx
      rcases Finset.mem_insert.1 hx.1 with rfl | h
      · exact absurd hx.2 (lt_irrefl _)
      · exact absurd hx.2 (not_lt.2 (hlt x h).le)
    have hlo : ∀ γ ∈ S', ∑ γ' ∈ (insert γ₀ S').filter (γ < ·), ℓ γ' =
        ℓ γ₀ + ∑ γ' ∈ S'.filter (γ < ·), ℓ γ' := fun γ hγ => by
      rw [Finset.filter_insert, if_pos (hlt γ hγ), Finset.sum_insert (by simp [hγ₀])]
    have key : ∀ γ ∈ S', γ * ((((∑ γ' ∈ (insert γ₀ S').filter (γ < ·), ℓ γ') + ℓ γ).choose 2 : ℕ) -
        ((∑ γ' ∈ (insert γ₀ S').filter (γ < ·), ℓ γ').choose 2 : ℕ) : ℤ) =
        (ℓ γ₀ : ℤ) * (γ * ℓ γ) + γ * ((((∑ γ' ∈ S'.filter (γ < ·), ℓ γ') + ℓ γ).choose 2 : ℕ) -
          ((∑ γ' ∈ S'.filter (γ < ·), ℓ γ').choose 2 : ℕ) : ℤ) := by
      intro γ hγ
      rw [hlo γ hγ]
      set X := ∑ γ' ∈ S'.filter (γ < ·), ℓ γ' with hX
      rw [show ℓ γ₀ + X + ℓ γ = ℓ γ₀ + (X + ℓ γ) by ring, choose_two_add (ℓ γ₀) (X + ℓ γ),
        choose_two_add (ℓ γ₀) X]
      push_cast; ring
    have hS4 : Expansion.tauOf (insert γ₀ S') ℓ =
        γ₀ * ((ℓ γ₀).choose 2 : ℕ) + (ℓ γ₀ : ℤ) * ∑ γ ∈ S', γ * ℓ γ + Expansion.tauOf S' ℓ := by
      unfold Expansion.tauOf
      rw [Finset.sum_insert hγ₀, hlo0, Finset.sum_congr rfl key, Finset.sum_add_distrib, ← Finset.mul_sum]
      simp only [zero_add, Nat.choose_zero_succ, Nat.cast_zero, sub_zero]
      ring
    rw [hS4]

lemma tauList_map_neg : ∀ L : List ℤ, tauList (L.map fun s => -s) = -tauList L
  | [] => rfl
  | x :: L => by
    rw [List.map_cons, tauList, tauList, tauList_map_neg L, sum_map_neg']
    ring

/-- **`τ` at `∞`**: `tauList` of the slopes sorted increasingly is S4's `tauInf`. -/
theorem tauList_eq_tauInf (ℓ : ℤ → ℕ) (S : Finset ℤ) (L : List ℤ)
    (hc : ∀ γ, L.count γ = if γ ∈ S then ℓ γ else 0) :
    tauList (L.insertionSort (· ≤ ·)) = tauInf S ℓ := by
  have hsort : (L.insertionSort (· ≤ ·)).map (fun s => -s) |>.Pairwise (· ≥ ·) := by
    rw [List.pairwise_map]
    exact (List.pairwise_insertionSort (· ≤ ·) L).imp fun h => neg_le_neg h
  have hcount : ∀ γ, ((L.insertionSort (· ≤ ·)).map (fun s => -s)).count γ =
      if γ ∈ S.image (fun s => -s) then (fun s => ℓ (-s)) γ else 0 := by
    intro γ
    rw [show γ = -(-γ) by ring, List.count_map_of_injective _ _ neg_injective,
      (List.perm_insertionSort _ L).count_eq, hc]
    simp only [neg_neg, Finset.mem_image]
    congr 1
    exact propext ⟨fun h => ⟨-γ, h, neg_neg γ⟩, fun ⟨x, hx, hx'⟩ => by rw [← hx']; simpa using hx⟩
  have h := tauList_eq_tauOf _ _ _ hsort hcount
  rw [tauOf_neg, tauList_map_neg] at h
  exact neg_inj.1 h

/-- **(B3) at `0`**: the exact leading constant of a list choice is S4's (`Expansion.tauOf`). -/
theorem phiOf_false_ofFn (g : ℤ) {es : List EdgeEntry}
    (hm : ∀ e ∈ es, e.factor.getD (e.factor.length - 1) 0 = 1) (t : Fin es.length → ℕ) :
    phiOf g false es (List.ofFn t) = (∏ i ∈ Finset.univ, ((-1) ^ (eFac es i).natDegree * (eFac es i).coeff 0) ^ t i) *
      (g : ℚ) ^ Expansion.tauOf (Finset.univ.image (eGam es)) (chLen Finset.univ (eGam es) (eFac es) t) := by
  rw [phiOf, rootProdOf_ofFn, sortSlopes, if_neg Bool.false_ne_true]
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [natDegree_eFac hm, eFac, coeff_polyQ]; rfl
  · congr 1
    exact tauList_eq_tauOf _ _ _ (List.pairwise_insertionSort _ _) fun γ => by
      rw [(List.perm_insertionSort _ _).count_eq, count_slopes_eq_chLen hm]

/-- **(B3) at `∞`** (`tauInf`). -/
theorem phiOf_true_ofFn (g : ℤ) {es : List EdgeEntry}
    (hm : ∀ e ∈ es, e.factor.getD (e.factor.length - 1) 0 = 1) (t : Fin es.length → ℕ) :
    phiOf g true es (List.ofFn t) = (∏ i ∈ Finset.univ, ((-1) ^ (eFac es i).natDegree * (eFac es i).coeff 0) ^ t i) *
      (g : ℚ) ^ tauInf (Finset.univ.image (eGam es)) (chLen Finset.univ (eGam es) (eFac es) t) := by
  rw [phiOf, rootProdOf_ofFn, sortSlopes, if_pos rfl]
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [natDegree_eFac hm, eFac, coeff_polyQ]; rfl
  · congr 1
    exact tauList_eq_tauInf _ _ _ fun γ => count_slopes_eq_chLen hm t γ

/-- **(M4)** A dual certificate against S6's kernel-computable `hull0` of S8's slope list is one against S4's
`hullN` of the choice. -/
theorem tRow_hullN_eq {es : List EdgeEntry} (hm : ∀ e ∈ es, e.factor.getD (e.factor.length - 1) 0 = 1)
    (t : Fin es.length → ℕ) (m : ℕ) :
    tRow (hullN (Finset.univ.image (eGam es)) (chLen Finset.univ (eGam es) (eFac es) t)) m =
      tRow (hull0 (slopes es (List.ofFn t))) m := by
  congr 1
  funext l
  exact hullN_eq_hull0 _ _ _ (fun γ => count_slopes_eq_chLen hm t γ) l

/-- (M4) at `∞`. -/
theorem tRow_hullNInf_eq {es : List EdgeEntry} (hm : ∀ e ∈ es, e.factor.getD (e.factor.length - 1) 0 = 1)
    (t : Fin es.length → ℕ) (m : ℕ) :
    tRow (hullNInf (Finset.univ.image (eGam es)) (chLen Finset.univ (eGam es) (eFac es) t)) m =
      tRow (hullInf (slopes es (List.ofFn t))) m := by
  congr 1
  funext l
  exact hullNInf_eq_hullInf _ _ _ (fun γ => count_slopes_eq_chLen hm t γ) l

/-- **The bridge `hB0`** of `edgeAt0_of_bridge` for S8's choice set at `0` (`φ = List.ofFn`), from one dual
certificate per list choice (checked against `hull0`). -/
theorem hB0_of_duals (c : SysCert) (hm : ∀ e ∈ c.roots0, e.factor.getD (e.factor.length - 1) 0 = 1) {m : ℕ}
    (hkm : c.k = m + 1)
    (hdual : ∀ t ∈ choices c.roots0 c.k, ∃ (u : Fin c.n → ℤ) (w : Fin (m + 1) → ℤ),
      DualOK (tRow (hull0 (slopes c.roots0 t)) m) c.n u w ∧ -c.mu t ≤ ∑ i, u i + ∑ l, w l) :
    ∀ t : Fin c.roots0.length → ℕ, (∀ i ∈ Finset.univ, t i ≤ eMul c.roots0 i) →
      ∑ i ∈ Finset.univ, t i * (eFac c.roots0 i).natDegree = m + 1 →
      List.ofFn t ∈ choices c.roots0 c.k ∧
      gammaOf c.roots0 (List.ofFn t) =
        ∑ i ∈ Finset.univ, eGam c.roots0 i * ((t i * (eFac c.roots0 i).natDegree : ℕ) : ℤ) ∧
      phiOf c.g false c.roots0 (List.ofFn t) =
        (∏ i ∈ Finset.univ, ((-1) ^ (eFac c.roots0 i).natDegree * (eFac c.roots0 i).coeff 0) ^ t i) *
          (c.g : ℚ) ^ Expansion.tauOf (Finset.univ.image (eGam c.roots0))
            (chLen Finset.univ (eGam c.roots0) (eFac c.roots0) t) ∧
      ∃ (u : Fin c.n → ℤ) (w : Fin (m + 1) → ℤ),
        DualOK (tRow (hullN (Finset.univ.image (eGam c.roots0))
          (chLen Finset.univ (eGam c.roots0) (eFac c.roots0) t)) m) c.n u w ∧
          -c.mu (List.ofFn t) ≤ ∑ i, u i + ∑ l, w l := by
  intro t ht htot
  have hmem : List.ofFn t ∈ choices c.roots0 c.k := (ofFn_mem_choices_iff _ _ _).2
    ⟨fun i => ht i (Finset.mem_univ _), by
      rw [hkm, ← htot]; exact Finset.sum_congr rfl fun i _ => by rw [natDegree_eFac hm]⟩
  refine ⟨hmem, ?_, phiOf_false_ofFn c.g hm t, ?_⟩
  · rw [gammaOf_ofFn]
    exact Finset.sum_congr rfl fun i _ => by rw [natDegree_eFac hm]; rfl
  · obtain ⟨u, w, hd, hμ⟩ := hdual _ hmem
    exact ⟨u, w, by rw [tRow_hullN_eq hm]; exact hd, hμ⟩

/-- **The bridge `hBI`** at `∞` (duals against `hullInf`, bound `δ`). -/
theorem hBI_of_duals (c : SysCert) (hm : ∀ e ∈ c.rootsoo, e.factor.getD (e.factor.length - 1) 0 = 1) {m : ℕ}
    (hkm : c.k = m + 1)
    (hdual : ∀ t ∈ choices c.rootsoo c.k, ∃ (u : Fin c.n → ℤ) (w : Fin (m + 1) → ℤ),
      DualOK (tRow (hullInf (slopes c.rootsoo t)) m) c.n u w ∧ -c.delta t ≤ ∑ i, u i + ∑ l, w l) :
    ∀ t : Fin c.rootsoo.length → ℕ, (∀ i ∈ Finset.univ, t i ≤ eMul c.rootsoo i) →
      ∑ i ∈ Finset.univ, t i * (eFac c.rootsoo i).natDegree = m + 1 →
      List.ofFn t ∈ choices c.rootsoo c.k ∧
      gammaOf c.rootsoo (List.ofFn t) =
        ∑ i ∈ Finset.univ, eGam c.rootsoo i * ((t i * (eFac c.rootsoo i).natDegree : ℕ) : ℤ) ∧
      phiOf c.g true c.rootsoo (List.ofFn t) =
        (∏ i ∈ Finset.univ, ((-1) ^ (eFac c.rootsoo i).natDegree * (eFac c.rootsoo i).coeff 0) ^ t i) *
          (c.g : ℚ) ^ tauInf (Finset.univ.image (eGam c.rootsoo))
            (chLen Finset.univ (eGam c.rootsoo) (eFac c.rootsoo) t) ∧
      ∃ (u : Fin c.n → ℤ) (w : Fin (m + 1) → ℤ),
        DualOK (tRow (hullNInf (Finset.univ.image (eGam c.rootsoo))
          (chLen Finset.univ (eGam c.rootsoo) (eFac c.rootsoo) t)) m) c.n u w ∧
          -c.delta (List.ofFn t) ≤ ∑ i, u i + ∑ l, w l := by
  intro t ht htot
  have hmem : List.ofFn t ∈ choices c.rootsoo c.k := (ofFn_mem_choices_iff _ _ _).2
    ⟨fun i => ht i (Finset.mem_univ _), by
      rw [hkm, ← htot]; exact Finset.sum_congr rfl fun i _ => by rw [natDegree_eFac hm]⟩
  refine ⟨hmem, ?_, phiOf_true_ofFn c.g hm t, ?_⟩
  · rw [gammaOf_ofFn]
    exact Finset.sum_congr rfl fun i _ => by rw [natDegree_eFac hm]; rfl
  · obtain ⟨u, w, hd, hδ⟩ := hdual _ hmem
    exact ⟨u, w, by rw [tRow_hullNInf_eq hm]; exact hd, hδ⟩

/-- The product over the entries of slope `s`, as a list product (the form of the certificate's `roots0`). -/
theorem prod_filter_eFac (es : List EdgeEntry) (s : ℤ) :
    ∏ i ∈ Finset.univ.filter (eGam es · = s), eFac es i ^ eMul es i =
      ((es.filter fun e => e.gamma = s).map fun e => polyQ e.factor ^ e.mult).prod := by
  classical
  rw [Finset.prod_filter]
  rw [show (∏ i, if eGam es i = s then eFac es i ^ eMul es i else 1) = ∏ i : Fin es.length,
      (fun e : EdgeEntry => if e.gamma = s then polyQ e.factor ^ e.mult else 1) (es.get i) from rfl,
    ← prod_map_eq_prod_fin (F := fun e : EdgeEntry => if e.gamma = s then polyQ e.factor ^ e.mult else 1),
    List.prod_map_ite]
  simp

end EdgeBridge

/-! ## The class ratio at growth `0`, as `num / den` (the rank witness's form) -/

section Ratio

/-- **`cpp` at `Om = 1` as `num / den`**: `φ0 g^{-μ} x^{γ0} = (φ0 g^{-μ} x^{γ0⁺}) / x^{γ0⁻}` (`LANDING.md`'s
`cpp_eq_div`). -/
theorem cpp_one_eq_div (g : ℤ) (φ0 : ℚ) (μ γ0 : ℤ) :
    cpp (g : ℚ) φ0 μ γ0 1 = ιQ (g : ℚ) (C (φ0 * (g : ℚ) ^ (-μ)) * X ^ γ0.toNat) / ιQ (g : ℚ) (X ^ (-γ0).toNat) := by
  rw [cpp, mul_one, algebraMap_eq_ιQ]
  have hx : (xQ : QRat ℚ (g : ℚ)) ≠ 0 := xQ_ne_zero
  conv_lhs => rw [← Int.toNat_sub_toNat_neg γ0, zpow_sub₀ hx, zpow_natCast, zpow_natCast]
  rw [map_mul (ιQ (g : ℚ)), map_pow (ιQ (g : ℚ)), map_pow (ιQ (g : ℚ)), mul_div_assoc]

/-- The constant `φ0 g^{-μ}` of the class ratio of the class `t0`. -/
def SysCert.classConst (c : SysCert) (t0 : List ℕ) : ℚ := phiOf c.g false c.roots0 t0 * (c.g : ℚ) ^ (-c.mu t0)

/-- **The class ratio at growth `0`**: `c'' = φ0 g^{-μ} x^{γ0} = (φ0 g^{-μ} x^{γ0⁺}) / x^{γ0⁻}`. -/
theorem ratio_replicate_eq_div (c : SysCert) (t0 : List ℕ) :
    c.ratio (List.replicate c.orbits.length 0) t0 =
      ιQ (c.g : ℚ) (C (c.classConst t0) * X ^ (gammaOf c.roots0 t0).toNat) /
        ιQ (c.g : ℚ) (X ^ (-gammaOf c.roots0 t0).toNat) := by
  rw [SysCert.ratio, OmOf_replicate, cpp_one_eq_div]
  rfl

end Ratio

/-! ## The certificate theorem with the bridges applied (the semantic form of the system route) -/

section Assembly

lemma sum_map_eq_sum_fin {α M : Type*} [AddCommMonoid M] (l : List α) (F : α → M) :
    (l.map F).sum = ∑ i : Fin l.length, F (l.get i) := by
  rw [← Fin.sum_ofFn]; simp

/-- S4's hypothesis `hf` for an edge list whose factors are prime, monic, with nonzero constant term. -/
lemma hf_of_edge {es : List EdgeEntry} (hp : ∀ e ∈ es, Prime (polyQ e.factor))
    (hE : ∀ e ∈ es, e.factor.getD 0 0 ≠ 0 ∧ e.factor.getD (e.factor.length - 1) 0 = 1) :
    ∀ i ∈ (Finset.univ : Finset (Fin es.length)),
      Prime (eFac es i) ∧ (eFac es i).Monic ∧ (eFac es i).coeff 0 ≠ 0 := by
  intro i _
  have hmem := List.get_mem es i
  obtain ⟨h0, h1⟩ := hE _ hmem
  refine ⟨hp _ hmem, ?_, by rw [eFac, coeff_polyQ]; exact h0⟩
  rw [Monic, leadingCoeff, eFac, natDegree_polyQ (by rw [h1]; exact one_ne_zero), coeff_polyQ, h1]

lemma hc_of_edge {es : List EdgeEntry} {cc : ℤ → ℚ} (hc : ∀ e ∈ es, cc e.gamma ≠ 0) :
    ∀ s ∈ (Finset.univ : Finset (Fin es.length)).image (eGam es), cc s ≠ 0 := by
  intro s hs
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hs
  exact hc _ (List.get_mem es i)

lemma hn_of_edge {es : List EdgeEntry} (hm : ∀ e ∈ es, e.factor.getD (e.factor.length - 1) 0 = 1) {n : ℕ}
    (hn : (es.map fun e => e.mult * e.deg).sum = n) :
    ∑ i ∈ (Finset.univ : Finset (Fin es.length)), eMul es i * (eFac es i).natDegree = n := by
  rw [← hn, sum_map_eq_sum_fin]
  exact Finset.sum_congr rfl fun i _ => by rw [natDegree_eFac hm]; rfl

/-- **The certificate theorem of the system route, semantic form.**  A `SysCert` for `(P, g, k)`, `|g| ≥ 2`,
`1 ≤ k ≤ n`, with every orbit unimodular: if
* the decidable checks `CanOK`, `EdgeOK`, `DegDec` hold,
* at each end, the edge factors are prime, and at every certificate slope the edge polynomial of `P` is
  `c · Xᵃ · ∏ (factors of that slope)^mult` (`hedge0`, `hedgeI`; certificate slope `γ` is slope `-γ` of `dgInf`),
  the multiplicities fill the order (`hn0`, `hnI`), and every choice has a dual certificate for its tropical bound
  against S6's `hull0` / `hullInf` (`hdual0`, `hdualI`),
* the orbit data form W2's orbit certificate (`horb`),
* no class `t0` with `d ≥ 0` has a nonzero polynomial solution of `(★)` of degree `≤ d` (`hwit`),

then `P` has no right factor of exact order `k` over `ℚ(x)`.  `Sys/System.lean` discharges these hypotheses from
kernel-checkable certificate data. -/
theorem no_rightFactor_of_sysCert_bridge (c : SysCert) (hg : 2 ≤ |(c.g : ℚ)|) (hg0 : (c.g : ℚ) ≠ 0)
    (P : Dg (c.g : ℚ)) (r : ℕ → List ℤ) (hPc : ∀ i ≤ c.n, P.coeff i = ιZx c.g (polyOfList (r i)))
    (hP : ExactOrd P c.n) (htc : P.coeff 0 ≠ 0) (hk : c.k ≤ c.n) (hk1 : 1 ≤ c.k)
    (hcan : c.CanOK) (hE : c.EdgeOK) (hdeg : c.DegDec) (hunimod : ∀ O ∈ c.orbits, O.unimodular = true)
    -- the S11 edge data at `0`
    (hp0 : ∀ e ∈ c.roots0, Prime (polyQ e.factor)) (cc0 : ℤ → ℚ) (a0 : ℤ → ℕ)
    (hc0 : ∀ e ∈ c.roots0, cc0 e.gamma ≠ 0)
    (hedge0 : ∀ e ∈ c.roots0, (dg0 c.g hg0).edge e.gamma P = C (cc0 e.gamma) * X ^ (a0 e.gamma) *
      ((c.roots0.filter fun e' => e'.gamma = e.gamma).map fun e' => polyQ e'.factor ^ e'.mult).prod)
    (hn0 : (c.roots0.map fun e => e.mult * e.deg).sum = c.n)
    (hdual0 : ∀ t ∈ choices c.roots0 c.k, ∃ (u : Fin c.n → ℤ) (w : Fin (c.k - 1 + 1) → ℤ),
      DualOK (tRow (hull0 (slopes c.roots0 t)) (c.k - 1)) c.n u w ∧ -c.mu t ≤ ∑ i, u i + ∑ l, w l)
    -- the S11 edge data at `∞`
    (hpI : ∀ e ∈ c.rootsoo, Prime (polyQ e.factor)) (ccI : ℤ → ℚ) (aI : ℤ → ℕ)
    (hcI : ∀ e ∈ c.rootsoo, ccI e.gamma ≠ 0)
    (hedgeI : ∀ e ∈ c.rootsoo, (dgInf c.g hg0).edge (-e.gamma) P = C (ccI e.gamma) * X ^ (aI e.gamma) *
      ((c.rootsoo.filter fun e' => e'.gamma = e.gamma).map fun e' => polyQ e'.factor ^ e'.mult).prod)
    (hnI : (c.rootsoo.map fun e => e.mult * e.deg).sum = c.n)
    (hdualI : ∀ t ∈ choices c.rootsoo c.k, ∃ (u : Fin c.n → ℤ) (w : Fin (c.k - 1 + 1) → ℤ),
      DualOK (tRow (hullInf (slopes c.rootsoo t)) (c.k - 1)) c.n u w ∧ -c.delta t ≤ ∑ i, u i + ∑ l, w l)
    -- the finite orbits (W2)
    (horb : OrbitCertL c.g c.n r c.orbits)
    -- the rank witnesses (growth `0`)
    (hwit : ∀ t0 ∈ choices c.roots0 c.k, 0 ≤ c.dcl (List.replicate c.orbits.length 0) t0 →
      ¬ HasPolySol P c.n c.k (c.ratio (List.replicate c.orbits.length 0) t0)
        (DOf c.g c.orbits (List.replicate c.orbits.length 0)) (c.dcl (List.replicate c.orbits.length 0) t0)) :
    ∀ Y G : Dg (c.g : ℚ), ExactOrd G c.k → P ≠ Y * G := by
  classical
  have hkm : c.k = (c.k - 1) + 1 := by omega
  have hE0 : ∀ e ∈ c.roots0, e.factor.getD 0 0 ≠ 0 ∧ e.factor.getD (e.factor.length - 1) 0 = 1 :=
    fun e he => hE e (List.mem_append_left _ he)
  have hEI : ∀ e ∈ c.rootsoo, e.factor.getD 0 0 ≠ 0 ∧ e.factor.getD (e.factor.length - 1) 0 = 1 :=
    fun e he => hE e (List.mem_append_right _ he)
  have hm0 : ∀ e ∈ c.roots0, e.factor.getD (e.factor.length - 1) 0 = 1 := fun e he => (hE0 e he).2
  have hmI : ∀ e ∈ c.rootsoo, e.factor.getD (e.factor.length - 1) 0 = 1 := fun e he => (hEI e he).2
  refine no_rightFactor_of_system_skel c hg P hP htc hk hkm hcan hE hdeg
    (hS7_of_orbitCertL c hg P hP (by omega) hk r hPc hcan horb)
    Finset.univ (eGam c.roots0) (eFac c.roots0) (eMul c.roots0) (hf_of_edge hp0 hE0) cc0 a0 (hc_of_edge hc0)
    (fun s hs => ?_) (hn_of_edge hm0 hn0) List.ofFn (hB0_of_duals c hm0 hkm hdual0)
    Finset.univ (eGam c.rootsoo) (eFac c.rootsoo) (eMul c.rootsoo) (hf_of_edge hpI hEI) ccI aI (hc_of_edge hcI)
    (fun s hs => ?_) (hn_of_edge hmI hnI) List.ofFn (hBI_of_duals c hmI hkm hdualI) ?_
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hs
    rw [prod_filter_eFac]
    exact hedge0 _ (List.get_mem _ i)
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hs
    rw [prod_filter_eFac]
    exact hedgeI _ (List.get_mem _ i)
  · intro gv hgv t0 ht0 hd
    rw [growthVectors_of_unimodular _ hunimod, List.mem_singleton] at hgv
    subst hgv
    exact hwit t0 ht0 hd

end Assembly
end JonesRec.Ore.Sys
