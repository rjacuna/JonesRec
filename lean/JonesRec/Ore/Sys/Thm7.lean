import JonesRec.Ore.Sys.Local
import JonesRec.Ore.Pluecker

/-!
# The system route: Theorem 7 (completeness of the class list), abstract form (S8, part 2)

`P ∈ QWeyl K q` of exact order `n` with `P.coeff 0 ≠ 0`, `1 ≤ k ≤ n` (the case `k = 0` is trivial), and a right
factor `P = Y * G` with `G` of exact order `k`.  By S1 (`pl_hyper`, `pl_first`, `JonesRec/Ore/Pluecker.lean`) the ratio
`c_G = det (comp G k)` and the Plücker vector `v = pl G k n` satisfy `c_G σ(v_J) = ∑_I v_I det (comp P n)_{I,J}`,
`v_{[0,k)} = 1`.

**The system `(★)`** (`SysEq`): for `c'', D ∈ K(x)` and `w : Incr k n → K(x)`,
`c'' · D · σ(w_J) = σ(D) · ∑_I w_I · det (comp P n)_{I,J}` for every `k`-subset `J`.  With the row companion `C_row =
(comp P n)ᵀ` of `MINCERT_FORMAT.md` (`C[j, j+1] = 1`, `C[n-1, j] = -p_j/p_n`), `det (comp P n)_{I,J} =
(Λᵏ C_row)_{J,I}`, so this is exactly `c''(x) D(x) w(g x) = D(g x) Λᵏ C(x) w(x)` of the format.
`HasPolySol P n k c'' D d`: a nonzero `w ∈ K[x]^{Incr k n}` with every `natDegree ≤ d` solves `(★)`.

**Classes, abstractly.**  Index types `α` (choices `S0` at `0`), `β` (choices `S∞` at `∞`), `γ` (growth vectors),
with the certificate's sets `C0`, `CI`, `GV` and the functions
* at `0`: `gamma0, phi0, mu` (the slope sum, the exact leading constant `φ(S0)`, the tropical pole bound `μ(S0)`);
* at `∞`: `gammaI, phiI, delta` (the same, `δ(S∞)` the tropical degree bound);
* finite orbits: `Om gv = ∏_O (π_O / π_O(0))^{g_O}` (only its four local invariants are used: `OmOK`), the pole
  divisor `Dp gv ∈ K[x]` with `Dp gv (0) ≠ 0`;
* the class degree `dcl gv t0 : ℤ`.

The class ratio is `cpp phi0 mu gamma0 Om gv t0 = φ0 q^{-μ} x^{γ0} Om(gv)`.

**The hypotheses the other S-pieces discharge** (for every right factor `G` of exact order `k`, applied to
`c = det (comp G k)` and `v = pl G k n`):
* `FinOrbitNF` (S3 + S7; landed as `Sys/OrbitCert.lean`'s `finOrbit_of_orbitCert` at growth `0`): some growth vector
  `gv ∈ GV` and a gauge `F ≠ 0` with `c σ(F)/F = z x^e Om(gv)` and `D(gv) v_I / F` with no pole at a finite nonzero
  point;
* `EdgeAt0` (S4 + S5 + S6 at `0`; `Sys/CertBridge.lean`): some choice `t0 ∈ C0` with `ord0 c = gamma0 t0`,
  `lead0 c = phi0 t0`, and `ord0 v_I ≥ -mu t0`;
* `EdgeAtInf` (S4 + S5 + S6 at `∞`): some `s ∈ CI` with `degInf c = gammaI s`, `leadInf c = phiI s`,
  `degInf v_I ≤ delta s`.
And one certificate-checkable fact per class, `ClassDegOK` (the class degree dominates `deg D + μ + δ(S∞) + t` for every
`S∞` compatible by (F) and (Q)).

**Headlines** (namespace `JonesRec.Ore.Sys`).
* **`SysEq`**, **`HasPolySol`**, `sysEq_gauge` (a gauge `F` moves a solution `(c, v)` to `(c σF/F, D v / F)` of
  `(★)`), `pl_sysEq`, `det_comp_ne_zero`.
* **`FinOrbitNF`**, `OrbitGauge`, `finOrbitNF_of_orbitGauge`, **`EdgeAt0`**, **`EdgeAtInf`**, `OmOK`, `ClassDegOK`,
  **`cpp`**.
* **`exists_class_solution_gauge`** (**Theorem 7**, with the gauge `F'` of the class), `exists_class_solution`: the
  four hypotheses give a class `(gv, t0) ∈ GV × C0` and a nonzero polynomial solution of `(★)` for that class, of
  degree `≤ dcl gv t0`.
* **`no_rightFactor_of_classes`**: if no class has such a solution (S10: rank witnesses), `P` has no right factor of
  exact order `k`.

Landed from the L7 pilot S8 (`S8Thm7.lean`) without change of statement.
-/

namespace JonesRec.Ore.Sys

open SkewPolynomial Multiplicative JonesRec.Ore JonesRec.Ore.DCurv

variable {K : Type*} [Field K] {q : K}

/-! ## The system `(★)` and the gauge -/

/-- **The system `(★)`**: `c'' · D · σ(w_J) = σ(D) · ∑_I w_I · det (comp P n)_{I,J}` for every `k`-subset `J`. -/
def SysEq (P : QWeyl K q) (n k : ℕ) (cpp D : QRat K q) (w : Incr k n → QRat K q) : Prop :=
  ∀ J : Incr k n, cpp * D * σF (w J) = σF D * ∑ I : Incr k n, w I * ((comp P n).submatrix I.1 J.1).det

/-- A nonzero polynomial solution of `(★)` of degree `≤ d` (for `d < 0` there is none). -/
def HasPolySol (P : QWeyl K q) (n k : ℕ) (cpp : QRat K q) (D : Polynomial K) (d : ℤ) : Prop :=
  ∃ w : Incr k n → Polynomial K, w ≠ 0 ∧ (∀ I, ((w I).natDegree : ℤ) ≤ d) ∧
    SysEq P n k cpp (ιQ q D) (fun I => ιQ q (w I))

/-- **The gauge.**  If `c σ(v_J) = ∑_I v_I a_{I,J}` and `c'' = c σ(F) / F`, then `w = D v / F` solves `(★)`. -/
theorem sysEq_gauge {P : QWeyl K q} {n k : ℕ} {c cpp F D : QRat K q} {v : Incr k n → QRat K q} (hF : F ≠ 0)
    (hv : ∀ J : Incr k n, ∑ I : Incr k n, v I * ((comp P n).submatrix I.1 J.1).det = c * σF (v J))
    (hc : cpp = c * σF F / F) : SysEq P n k cpp D (fun I => D * v I / F) := by
  intro J
  have hσF : σF F ≠ 0 := σF_ne_zero hF
  simp only [map_div₀, map_mul]
  rw [hc]
  have hsum : ∑ I : Incr k n, D * v I / F * ((comp P n).submatrix I.1 J.1).det =
      D / F * ∑ I : Incr k n, v I * ((comp P n).submatrix I.1 J.1).det := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    ring
  rw [hsum, hv J]
  field_simp

/-- S1 in the form used here. -/
theorem pl_sysEq {P Y G : QWeyl K q} {n k : ℕ} (hP : ExactOrd P n) (hG : ExactOrd G k) (hfac : P = Y * G)
    {cpp F D : QRat K q} (hF : F ≠ 0) (hc : cpp = (comp G k).det * σF F / F) :
    SysEq P n k cpp D (fun I => D * pl G k n I / F) :=
  sysEq_gauge hF (fun J => pl_hyper hP hG hfac J) hc

/-- `c_G = det (comp G k) ≠ 0` when `P.coeff 0 ≠ 0`. -/
theorem det_comp_ne_zero {P Y G : QWeyl K q} {k : ℕ} (htc : P.coeff 0 ≠ 0) (hG : ExactOrd G k)
    (hfac : P = Y * G) : (comp G k).det ≠ 0 := by
  rcases k with _ | m
  · rw [Matrix.det_isEmpty]; exact one_ne_zero
  · have hG0 : G.coeff 0 ≠ 0 := fun h => htc (by rw [hfac, coeff_mul_zero, h, mul_zero])
    rw [det_comp]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) (div_ne_zero hG0 hG.2)

/-! ## Local helper facts -/

lemma lead0_ne_zero {c : QRat K q} (hc : c ≠ 0) : lead0 c ≠ 0 := by
  obtain ⟨p, r, hp, hr, h⟩ := exists_rep hc
  rw [lead0_eq hr h]
  exact div_ne_zero (Polynomial.trailingCoeff_nonzero_iff_nonzero.2 hp)
    (Polynomial.trailingCoeff_nonzero_iff_nonzero.2 hr)

lemma leadInf_ne_zero {c : QRat K q} (hc : c ≠ 0) : leadInf c ≠ 0 := by
  obtain ⟨p, r, hp, hr, h⟩ := exists_rep hc
  rw [leadInf_eq hr h]
  exact div_ne_zero (Polynomial.leadingCoeff_ne_zero.2 hp) (Polynomial.leadingCoeff_ne_zero.2 hr)

lemma σF_xQ (hq : q ≠ 0) : σF (xQ : QRat K q) = algebraMap K (QRat K q) q * xQ := by
  rw [xQ, σF_ιQ hq, Polynomial.X_comp, map_mul, algebraMap_eq_ιQ]

lemma σF_xQ_zpow (hq : q ≠ 0) (a : ℤ) :
    σF ((xQ : QRat K q) ^ a) = algebraMap K (QRat K q) (q ^ a) * xQ ^ a := by
  rw [map_zpow₀, σF_xQ hq, mul_zpow, map_zpow₀]

/-- No pole at a finite nonzero point is preserved by multiplication by `x^m`. -/
lemma awayPoly_mul_zpow {c : QRat K q} (h : ∃ N : ℕ, ∃ p : Polynomial K, xQ ^ N * c = ιQ q p) (m : ℤ) :
    ∃ N : ℕ, ∃ p : Polynomial K, xQ ^ N * (c * xQ ^ m) = ιQ q p := by
  obtain ⟨N, p, hp⟩ := h
  refine ⟨N + (-m).toNat, p * Polynomial.X ^ m.toNat, ?_⟩
  have hx : (xQ : QRat K q) ≠ 0 := xQ_ne_zero
  have e : ((N + (-m).toNat : ℕ) : ℤ) + m = (N : ℤ) + (m.toNat : ℤ) := by omega
  rw [map_mul, map_pow, ← hp, ← zpow_natCast, mul_comm c, ← mul_assoc, ← zpow_add₀ hx, e, zpow_add₀ hx,
    zpow_natCast, zpow_natCast]
  ring

/-! ## The hypotheses of Theorem 7 -/

variable {α β γ : Type*}

/-- **(S3 + S7) The finite-orbit normal form** of a hypergeometric solution `(c, v)`: a growth vector `gv ∈ GV` and a
gauge `F ≠ 0` with `c σ(F) / F = z x^e Om(gv)` (a constant times a power of `x` times the orbit factor), such that
`D(gv) v_I / F` has no pole at a finite nonzero point (`x^N D v_I / F` is a polynomial). -/
def FinOrbitNF {n k : ℕ} (GV : Set γ) (Om : γ → QRat K q) (Dp : γ → Polynomial K) (c : QRat K q)
    (v : Incr k n → QRat K q) : Prop :=
  ∃ gv ∈ GV, ∃ F : QRat K q, F ≠ 0 ∧
    (∃ z : K, ∃ e : ℤ, c * σF F / F = algebraMap K (QRat K q) z * xQ ^ e * Om gv) ∧
    ∀ I, ∃ N : ℕ, ∃ p : Polynomial K, xQ ^ N * (ιQ q (Dp gv) * v I / F) = ιQ q p

/-- **(S7) The orbit gauge** of a solution `(c', u)` already in primitive polynomial form (S3): a growth vector and a
gauge `f` supported on the finite orbits with `c' σ(f)/f = z x^e Om(gv)` and `D(gv) u_I / f` with no pole at a finite
nonzero point.  (Same shape as `FinOrbitNF`; the S7 theorem proves it for `(c', u)` with `u` a primitive polynomial
vector and `c' = z x^e P₁/P₂`, `P₁ ∣ r₀`, `P₂ ∣ r_n`.) -/
abbrev OrbitGauge {n k : ℕ} (GV : Set γ) (Om : γ → QRat K q) (Dp : γ → Polynomial K) (c' : QRat K q)
    (u : Incr k n → QRat K q) : Prop :=
  FinOrbitNF GV Om Dp c' u

/-- **(S3 + S7) composed**: a scaling `h ≠ 0` (S3: `u = h v` primitive, `c' = c h / σ(h)` with `num ∣ r₀`,
`den ∣ r_n`) followed by the orbit gauge of `(c', u)` (S7) is the finite-orbit normal form of `(c, v)`, with gauge
`F = f / h`. -/
theorem finOrbitNF_of_orbitGauge {n k : ℕ} {GV : Set γ} {Om : γ → QRat K q} {Dp : γ → Polynomial K}
    {c h : QRat K q} {v : Incr k n → QRat K q} (hh : h ≠ 0)
    (hg : OrbitGauge GV Om Dp (c * h / σF h) (fun I => h * v I)) : FinOrbitNF GV Om Dp c v := by
  obtain ⟨gv, hgv, f, hf, ⟨z, e, hfeq⟩, hpole⟩ := hg
  have hσh : σF h ≠ 0 := σF_ne_zero hh
  have hσf : σF f ≠ 0 := σF_ne_zero hf
  refine ⟨gv, hgv, f / h, div_ne_zero hf hh, ⟨z, e, ?_⟩, fun I => ?_⟩
  · rw [← hfeq, map_div₀]
    field_simp
  · obtain ⟨N, p, hN⟩ := hpole I
    refine ⟨N, p, ?_⟩
    rw [← hN]
    field_simp

/-- **(S4 + S5 + S6 at `0`)** a choice `t0 ∈ C0` with the exact order and leading coefficient of `c` at `0`, and the
tropical pole bound `ord0 v_I ≥ -μ(t0)`. -/
def EdgeAt0 {n k : ℕ} (C0 : Set α) (gamma0 : α → ℤ) (phi0 : α → K) (mu : α → ℤ) (c : QRat K q)
    (v : Incr k n → QRat K q) : Prop :=
  ∃ t0 ∈ C0, ord0 c = gamma0 t0 ∧ lead0 c = phi0 t0 ∧ ∀ I, v I ≠ 0 → -mu t0 ≤ ord0 (v I)

/-- **(S4 + S5 + S6 at `∞`)** a choice `s ∈ CI` with the exact degree and leading coefficient of `c` at `∞`, and the
tropical degree bound `degInf v_I ≤ δ(s)`. -/
def EdgeAtInf {n k : ℕ} (CI : Set β) (gammaI : β → ℤ) (phiI : β → K) (delta : β → ℤ) (c : QRat K q)
    (v : Incr k n → QRat K q) : Prop :=
  ∃ s ∈ CI, degInf c = gammaI s ∧ leadInf c = phiI s ∧ ∀ I, v I ≠ 0 → degInf (v I) ≤ delta s

/-- The local invariants of the orbit factor `Om = ∏_O (π_O/π_O(0))^{g_O}`: order `0` and value `1` at `0`, degree
`shift = ∑ g_O deg π_O` and leading coefficient `rho = ∏ ρ_O^{g_O}` at `∞`. -/
def OmOK (Om : QRat K q) (shift : ℤ) (rho : K) : Prop :=
  Om ≠ 0 ∧ ord0 Om = 0 ∧ lead0 Om = 1 ∧ degInf Om = shift ∧ leadInf Om = rho

/-- **The class degree** (certificate-checkable): `d(gv, t0) ≥ deg D + μ + δ(S∞) + t` for every `S∞ ∈ CI` compatible
with `(gv, t0)` by the Fuchs relation (F) and the q-power relation (Q) with exponent `t`. -/
def ClassDegOK (CI : Set β) (gammaI : β → ℤ) (phiI : β → K) (delta : β → ℤ) (q : K) (gamma0 : ℤ) (phi0 : K)
    (mu : ℤ) (degD : ℕ) (shift : ℤ) (rho : K) (d : ℤ) : Prop :=
  ∀ s ∈ CI, ∀ t : ℤ, gammaI s = gamma0 + shift → phiI s = phi0 * rho * q ^ t → (degD : ℤ) + mu + delta s + t ≤ d

/-- The class ratio `c'' = φ0 q^{-μ} x^{γ0} Om`. -/
noncomputable def cpp (q : K) (phi0 : K) (mu gamma0 : ℤ) (Om : QRat K q) : QRat K q :=
  algebraMap K (QRat K q) (phi0 * q ^ (-mu)) * xQ ^ gamma0 * Om

/-! ## Theorem 7 -/

/-- **Theorem 7 (completeness), with the gauge.**  A right factor `G` of exact order `k` of `P` whose ratio and Plücker
vector satisfy the finite-orbit normal form, the edge data at `0` and at `∞`, lies in a class `(gv, t0)` of the
certificate, and that class's `(★)` has a nonzero polynomial solution of degree `≤ dcl gv t0`, namely
`w = D · pl_G / F'` for a gauge `F'` with `c'' = c_G σ(F') / F'` (the explicit form is what a "resolved" class,
`MINCERT_FORMAT.md` §5.4, needs downstream). -/
theorem exists_class_solution_gauge (hq : q ≠ 0) {P Y G : QWeyl K q} {n k : ℕ} (hP : ExactOrd P n)
    (htc : P.coeff 0 ≠ 0) (hk : k ≤ n) (hG : ExactOrd G k) (hfac : P = Y * G)
    {C0 : Set α} {gamma0 : α → ℤ} {phi0 : α → K} {mu : α → ℤ}
    {CI : Set β} {gammaI : β → ℤ} {phiI : β → K} {delta : β → ℤ}
    {GV : Set γ} {Om : γ → QRat K q} {shift : γ → ℤ} {rho : γ → K} {Dp : γ → Polynomial K} {dcl : γ → α → ℤ}
    (hOm : ∀ gv ∈ GV, OmOK (Om gv) (shift gv) (rho gv))
    (hD : ∀ gv ∈ GV, (Dp gv).coeff 0 ≠ 0)
    (hdcl : ∀ gv ∈ GV, ∀ t0 ∈ C0, ClassDegOK CI gammaI phiI delta q (gamma0 t0) (phi0 t0) (mu t0)
      (Dp gv).natDegree (shift gv) (rho gv) (dcl gv t0))
    (hS7 : FinOrbitNF GV Om Dp (comp G k).det (pl G k n))
    (hS0 : EdgeAt0 C0 gamma0 phi0 mu (comp G k).det (pl G k n))
    (hSI : EdgeAtInf CI gammaI phiI delta (comp G k).det (pl G k n)) :
    ∃ gv ∈ GV, ∃ t0 ∈ C0, ∃ F' : QRat K q, F' ≠ 0 ∧
      cpp q (phi0 t0) (mu t0) (gamma0 t0) (Om gv) = (comp G k).det * σF F' / F' ∧
      ∃ w : Incr k n → Polynomial K, w ≠ 0 ∧ (∀ I, ((w I).natDegree : ℤ) ≤ dcl gv t0) ∧
        SysEq P n k (cpp q (phi0 t0) (mu t0) (gamma0 t0) (Om gv)) (ιQ q (Dp gv)) (fun I => ιQ q (w I)) ∧
        ∀ I, ιQ q (w I) = ιQ q (Dp gv) * pl G k n I / F' := by
  classical
  set c := (comp G k).det with hc_def
  set v := pl G k n with hv_def
  have hc : c ≠ 0 := det_comp_ne_zero htc hG hfac
  obtain ⟨gv, hgv, F, hF, ⟨z, e, hFeq⟩, hpole⟩ := hS7
  obtain ⟨t0, ht0, hord0, hlead0, hmu⟩ := hS0
  obtain ⟨s, hs, hdegI, hleadI, hdelta⟩ := hSI
  obtain ⟨hOm0, hOmo, hOml, hOmd, hOmL⟩ := hOm gv hgv
  have hD0 := hD gv hgv
  have hDne : Dp gv ≠ 0 := fun h => hD0 (by rw [h, Polynomial.coeff_zero])
  have hDQ : ιQ q (Dp gv) ≠ 0 := ιQ_ne_zero hDne
  have hx : (xQ : QRat K q) ≠ 0 := xQ_ne_zero
  have hσF : σF F ≠ 0 := σF_ne_zero hF
  have hLHS : c * σF F / F ≠ 0 := div_ne_zero (mul_ne_zero hc hσF) hF
  have hz : z ≠ 0 := by
    rintro rfl; rw [map_zero, zero_mul, zero_mul] at hFeq; exact hLHS hFeq
  have hzQ : algebraMap K (QRat K q) z ≠ 0 := by simpa using hz
  have hxe : (xQ : QRat K q) ^ e ≠ 0 := zpow_ne_zero _ hx
  -- orders and leading coefficients at `0` of the gauge relation
  have hordF := congrArg ord0 hFeq
  rw [ord0_div (mul_ne_zero hc hσF) hF, ord0_mul hc hσF, ord0_σF hq hF, ord0_mul (mul_ne_zero hzQ hxe) hOm0,
    ord0_mul hzQ hxe, ord0_const hz, ord0_xQ_zpow, hOmo, hord0] at hordF
  have hleadF := congrArg lead0 hFeq
  rw [lead0_div (mul_ne_zero hc hσF) hF, lead0_mul hc hσF, lead0_σF hq hF, lead0_mul (mul_ne_zero hzQ hxe) hOm0,
    lead0_mul hzQ hxe, lead0_const, lead0_xQ_zpow, hOml, hlead0] at hleadF
  have hlF : lead0 F ≠ 0 := lead0_ne_zero hF
  have hzval : z = phi0 t0 * q ^ ord0 F := by
    rw [mul_one, mul_one] at hleadF
    rw [← hleadF]; field_simp
  have he : e = gamma0 t0 := by omega
  -- the gauge `F' = F x^a`, `a = -μ - ord0 F`
  set a : ℤ := -mu t0 - ord0 F with ha
  set F' : QRat K q := F * xQ ^ a with hF'
  have hxa : (xQ : QRat K q) ^ a ≠ 0 := zpow_ne_zero _ hx
  have hF'0 : F' ≠ 0 := mul_ne_zero hF hxa
  have hcpp : cpp q (phi0 t0) (mu t0) (gamma0 t0) (Om gv) = c * σF F' / F' := by
    have h1 : c * σF F' / F' = (c * σF F / F) * algebraMap K (QRat K q) (q ^ a) := by
      rw [hF', map_mul, σF_xQ_zpow hq]
      field_simp
    have h2 : q ^ ord0 F * q ^ a = q ^ (-mu t0) := by
      rw [← zpow_add₀ hq, ha]; ring_nf
    rw [h1, hFeq, cpp, hzval, he]
    rw [show phi0 t0 * q ^ (-mu t0) = phi0 t0 * q ^ ord0 F * q ^ a by rw [mul_assoc, h2], map_mul]
    ring
  have hcpp0 : cpp q (phi0 t0) (mu t0) (gamma0 t0) (Om gv) ≠ 0 := by
    rw [hcpp]; exact div_ne_zero (mul_ne_zero hc (σF_ne_zero hF'0)) hF'0
  -- data at `∞` of the class ratio
  have hphiIne : phiI s ≠ 0 := by rw [← hleadI]; exact leadInf_ne_zero hc
  have hφ0 : phi0 t0 ≠ 0 := by rw [← hlead0]; exact lead0_ne_zero hc
  have hφq : phi0 t0 * q ^ (-mu t0) ≠ 0 := mul_ne_zero hφ0 (zpow_ne_zero _ hq)
  have hq' : algebraMap K (QRat K q) (phi0 t0 * q ^ (-mu t0)) ≠ 0 := (_root_.map_ne_zero _).2 hφq
  have hxg : (xQ : QRat K q) ^ gamma0 t0 ≠ 0 := zpow_ne_zero _ hx
  have hdegC := congrArg degInf hcpp
  rw [cpp, degInf_mul (mul_ne_zero hq' hxg) hOm0, degInf_mul hq' hxg, degInf_const hφq,
    degInf_xQ_zpow, hOmd, degInf_div (mul_ne_zero hc (σF_ne_zero hF'0)) hF'0,
    degInf_mul hc (σF_ne_zero hF'0), degInf_σF hq hF'0, hdegI] at hdegC
  have hleadC := congrArg leadInf hcpp
  rw [cpp, leadInf_mul (mul_ne_zero hq' hxg) hOm0, leadInf_mul hq' hxg, leadInf_const, leadInf_xQ_zpow, hOmL,
    leadInf_div (mul_ne_zero hc (σF_ne_zero hF'0)) hF'0, leadInf_mul hc (σF_ne_zero hF'0), leadInf_σF hq hF'0,
    hleadI] at hleadC
  set t : ℤ := -mu t0 - degInf F' with ht
  have hFuchs : gammaI s = gamma0 t0 + shift gv := by omega
  have hQ : phiI s = phi0 t0 * rho gv * q ^ t := by
    have hlF' : leadInf F' ≠ 0 := leadInf_ne_zero hF'0
    have e1 : q ^ t * q ^ degInf F' = q ^ (-mu t0) := by rw [← zpow_add₀ hq, ht]; ring_nf
    have e2 : phiI s * q ^ degInf F' = phi0 t0 * q ^ (-mu t0) * rho gv := by
      rw [mul_one] at hleadC
      have := hleadC
      field_simp at this
      exact this.symm
    have hqd : q ^ degInf F' ≠ 0 := zpow_ne_zero _ hq
    apply mul_right_cancel₀ hqd
    rw [e2, mul_assoc (phi0 t0 * rho gv), e1]; ring
  have hbound := hdcl gv hgv t0 ht0 s hs t hFuchs hQ
  -- the polynomial solution `w_I = D v_I / F'`
  have hw : ∀ I, ∃ p : Polynomial K, ιQ q p = ιQ q (Dp gv) * v I / F' ∧
      (v I ≠ 0 → ((p.natDegree : ℤ) ≤ dcl gv t0)) := by
    intro I
    by_cases hvI : v I = 0
    · exact ⟨0, by rw [hvI, map_zero, mul_zero, zero_div], fun h => (h hvI).elim⟩
    have hwI : ιQ q (Dp gv) * v I / F' ≠ 0 := div_ne_zero (mul_ne_zero hDQ hvI) hF'0
    have hpoleI : ∃ N : ℕ, ∃ p : Polynomial K, xQ ^ N * (ιQ q (Dp gv) * v I / F') = ιQ q p := by
      have := awayPoly_mul_zpow (hpole I) (-a)
      rwa [show ιQ q (Dp gv) * v I / F * xQ ^ (-a) = ιQ q (Dp gv) * v I / F' by
        rw [hF', zpow_neg]; field_simp] at this
    have hordD : ord0 (ιQ q (Dp gv)) = 0 := by
      rw [ord0_ιQ hDne, Polynomial.natTrailingDegree_eq_zero.2 (Or.inr hD0)]; rfl
    have hord : 0 ≤ ord0 (ιQ q (Dp gv) * v I / F') := by
      rw [ord0_div (mul_ne_zero hDQ hvI) hF'0, ord0_mul hDQ hvI, hordD, hF', ord0_mul hF hxa, ord0_xQ_zpow]
      have := hmu I hvI
      omega
    obtain ⟨N, p0, hN⟩ := hpoleI
    obtain ⟨p, hp, hpdeg⟩ := eq_ιQ_of_ord0_nonneg hwI hN hord
    refine ⟨p, hp.symm, fun _ => ?_⟩
    rw [hpdeg, degInf_div (mul_ne_zero hDQ hvI) hF'0, degInf_mul hDQ hvI, degInf_ιQ hDne]
    have := hdelta I hvI
    omega
  choose wP hwP hwPdeg using hw
  -- the first coordinate is nonzero
  set J0 : Incr k n := ⟨Fin.castLE hk, Fin.strictMono_castLE hk⟩
  have hv0 : v J0 = 1 := pl_first hG hk
  have hw0 : wP J0 ≠ 0 := by
    intro h
    have := hwP J0
    rw [h, map_zero, hv0, mul_one] at this
    exact div_ne_zero hDQ hF'0 this.symm
  have hd0 : 0 ≤ dcl gv t0 := le_trans (Int.natCast_nonneg _) (hwPdeg J0 (by rw [hv0]; exact one_ne_zero))
  refine ⟨gv, hgv, t0, ht0, F', hF'0, hcpp, wP, fun h => hw0 (congrFun h J0), fun I => ?_, ?_, hwP⟩
  · by_cases hvI : v I = 0
    · have : wP I = 0 := by
        have := hwP I
        rw [hvI, mul_zero, zero_div] at this
        exact ιQ_injective q (by rw [this, map_zero])
      rw [this, Polynomial.natDegree_zero]; exact_mod_cast hd0
    · exact hwPdeg I hvI
  · have hfun : (fun I => ιQ q (wP I)) = fun I => ιQ q (Dp gv) * pl G k n I / F' := funext hwP
    rw [hfun]
    exact pl_sysEq hP hG hfac hF'0 hcpp

/-- **Theorem 7 (completeness), abstract form**: the class `(gv, t0)` of `G` and a nonzero polynomial solution of its
`(★)` of degree `≤ dcl gv t0`. -/
theorem exists_class_solution (hq : q ≠ 0) {P Y G : QWeyl K q} {n k : ℕ} (hP : ExactOrd P n)
    (htc : P.coeff 0 ≠ 0) (hk : k ≤ n) (hG : ExactOrd G k) (hfac : P = Y * G)
    {C0 : Set α} {gamma0 : α → ℤ} {phi0 : α → K} {mu : α → ℤ}
    {CI : Set β} {gammaI : β → ℤ} {phiI : β → K} {delta : β → ℤ}
    {GV : Set γ} {Om : γ → QRat K q} {shift : γ → ℤ} {rho : γ → K} {Dp : γ → Polynomial K} {dcl : γ → α → ℤ}
    (hOm : ∀ gv ∈ GV, OmOK (Om gv) (shift gv) (rho gv))
    (hD : ∀ gv ∈ GV, (Dp gv).coeff 0 ≠ 0)
    (hdcl : ∀ gv ∈ GV, ∀ t0 ∈ C0, ClassDegOK CI gammaI phiI delta q (gamma0 t0) (phi0 t0) (mu t0)
      (Dp gv).natDegree (shift gv) (rho gv) (dcl gv t0))
    (hS7 : FinOrbitNF GV Om Dp (comp G k).det (pl G k n))
    (hS0 : EdgeAt0 C0 gamma0 phi0 mu (comp G k).det (pl G k n))
    (hSI : EdgeAtInf CI gammaI phiI delta (comp G k).det (pl G k n)) :
    ∃ gv ∈ GV, ∃ t0 ∈ C0, HasPolySol P n k (cpp q (phi0 t0) (mu t0) (gamma0 t0) (Om gv)) (Dp gv) (dcl gv t0) := by
  obtain ⟨gv, hgv, t0, ht0, -, -, -, w, hw, hdeg, hsys, -⟩ :=
    exists_class_solution_gauge hq hP htc hk hG hfac hOm hD hdcl hS7 hS0 hSI
  exact ⟨gv, hgv, t0, ht0, w, hw, hdeg, hsys⟩

/-- **The exclusion.**  If every class `(gv, t0) ∈ GV × C0` has no nonzero polynomial solution of degree
`≤ dcl gv t0` (S10: a rank witness per class, over `𝔽_p` via S9), and every right factor of exact order `k`
satisfies the hypotheses of Theorem 7 (S3–S7), then `P` has no right factor of exact order `k`. -/
theorem no_rightFactor_of_classes (hq : q ≠ 0) {P : QWeyl K q} {n k : ℕ} (hP : ExactOrd P n)
    (htc : P.coeff 0 ≠ 0) (hk : k ≤ n)
    {C0 : Set α} {gamma0 : α → ℤ} {phi0 : α → K} {mu : α → ℤ}
    {CI : Set β} {gammaI : β → ℤ} {phiI : β → K} {delta : β → ℤ}
    {GV : Set γ} {Om : γ → QRat K q} {shift : γ → ℤ} {rho : γ → K} {Dp : γ → Polynomial K} {dcl : γ → α → ℤ}
    (hOm : ∀ gv ∈ GV, OmOK (Om gv) (shift gv) (rho gv))
    (hD : ∀ gv ∈ GV, (Dp gv).coeff 0 ≠ 0)
    (hdcl : ∀ gv ∈ GV, ∀ t0 ∈ C0, ClassDegOK CI gammaI phiI delta q (gamma0 t0) (phi0 t0) (mu t0)
      (Dp gv).natDegree (shift gv) (rho gv) (dcl gv t0))
    (hS7 : ∀ Y G : QWeyl K q, ExactOrd G k → P = Y * G → FinOrbitNF GV Om Dp (comp G k).det (pl G k n))
    (hS0 : ∀ Y G : QWeyl K q, ExactOrd G k → P = Y * G → EdgeAt0 C0 gamma0 phi0 mu (comp G k).det (pl G k n))
    (hSI : ∀ Y G : QWeyl K q, ExactOrd G k → P = Y * G →
      EdgeAtInf CI gammaI phiI delta (comp G k).det (pl G k n))
    (hwit : ∀ gv ∈ GV, ∀ t0 ∈ C0,
      ¬ HasPolySol P n k (cpp q (phi0 t0) (mu t0) (gamma0 t0) (Om gv)) (Dp gv) (dcl gv t0)) :
    ∀ Y G : QWeyl K q, ExactOrd G k → P ≠ Y * G := by
  intro Y G hG hfac
  obtain ⟨gv, hgv, t0, ht0, hsol⟩ := exists_class_solution hq hP htc hk hG hfac hOm hD hdcl
    (hS7 Y G hG hfac) (hS0 Y G hG hfac) (hSI Y G hG hfac)
  exact hwit gv hgv t0 ht0 hsol

end JonesRec.Ore.Sys
