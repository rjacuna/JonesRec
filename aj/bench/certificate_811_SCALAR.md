# Actual 8_11 scalar certificate checkpoint

The target remains `out/qholo/8_11_ahat.json`, order13,457100terms,
SHA256 `519d965781e0b759779bf7441195fb1c772c1f720234c913b773ef84d55c3b41`.
The source is the actual four-strand plat `[2,2,-1,2,2,-1,-1,2]`.
No surrogate recurrence or annihilation premise is used by these searches.

## Completed mathematical computations

- The exact first scalar axis reduces all14 color columns over QQ(v,N,X2).
- The second axis retains a shared coefficient DAG:5016nodes,332rational
  leaves,28 exact QQ(v,N) initial-source polynomial identities. Twelve
  comparisons with expanded reductions are specialized modular diagnostics.
  Its rewrite provenance is the exact generic two-row pole identity.
- The third axis uses an eight-coordinate ambient remainder chart. This is
  an upper bound, not a proof of rank8 or a minimality assertion.
- The generic zero-orbit flux `C*(1/X3-1/(v²*N²))` has64 exact coordinate
  identities; its zero-pole constraint has rank6/admissible dimension2.
  The portable identities are separately kernel checked by root's d06a3f7.
- Small exact matrix profiles record why each moving-pole inverse contributes
  `X3/(v²*beta*X3-1)`. The source gauge cancels the distinct positive-N poles;
  the carried X3 cancels the 1/X3 residue factors. The full DAG induction
  and actual support regularity remain explicit formalization obligations.
- All14 third-axis defect columns are normalized exactly over QQ(v,N).
  Their normalized denominators have at most five monomials and mass16.
  Square-variable normalization uses checked even exponents; output returns
  to the original QQ(v,N). Per-column checkpoints preserve completed work.
- All32 fixed scalar target coefficient conditions are **exactly zero over
  characteristic zero**. The verifier clears one common denominator and
  checks the integer numerator sum through an injective Kronecker map into
  ZZ[T]. This is neither finite parameter sampling nor modular acceptance.
  The original a_r and removed color gauge gamma_r are retained explicitly.
  Adding1 to a0 in memory is rejected by exact condition0.

## Target circuit budgets and portable data

The variable convention is W=v²,H=N². All32 numerators have degree at most
[1546,227] and conservative integer L1 budget at most165bits. Kronecker
stride1547 exceeds the W-degree. The common denominator has746monomials
and degree[1311,211]. The exact all32 replay took23.57s before final artifact
serialization. There are541 shared numerator-factor leaves. Portable
rational provenance additionally includes the original denominators,
yielding990 leaves,2935025monomials,25.7MB compressed JSON.

`axis3_target_integer_circuits_portable.json.gz` uses schema
`JonesRec.scalar_target.integer_circuit.v1`. Each condition is the sum of
14 products of five leaf references. A leaf's `sparse_horner_H` groups are
`[H exponent, descending [W exponent, signed integer coefficient] terms]`.
`rational_clearing_provenance` retains operator/gauge/source numerator and
denominator IDs, local denominator IDs and the common denominator.

## Reproduction from the saved first-axis input

```sh
sage -python aj/bench/certificate_811_axis2_circuit.py --colors 14
sage -python aj/bench/certificate_811_axis3_connection.py
sage -python aj/bench/certificate_811_axis3_zero.py
sage -python aj/bench/certificate_811_axis3_profile.py
sage -python aj/bench/certificate_811_axis3_circuit.py --colors 14
sage -python aj/bench/certificate_811_axis3_normalize.py --colors 14 --square-parameters
sage -python aj/bench/certificate_811_axis3_target.py --conditions 32
sage -python aj/bench/certificate_811_axis3_target_portable.py
```

Artifacts/logs live in `out/holonomic_source/parallel_811/`. Existing expanded
prefixes are preserved; obsolete paused expansions were terminated rather
than restarted. Initial normalization retained large intermediate fractions
and peaked around14GB; the current normalizer releases DAG values after their
last use and retains only output roots, preserving checkpoint semantics.

## Explicitly unfinished

The scalar milestone alone does not certify that the stored operator
annihilates the full16-state network or the Jones sequence. Subsequent work
below also closes the producer's component1 coefficient conditions. Neither
fixed-target circuit has yet passed the kernel checker. The remaining
14 triangular coefficient equations, source-to-circuit induction, all actual
parameter denominator guards, lower and created upper faces, shifted-color
support, and final finite-sum assembly remain necessary. Scalar closure alone
must not be reported as AnnAll. Failed finite ansätze do not prove
nonexistence; homogeneous scalar freedoms must be retained when lifting.

## First triangular lift after this checkpoint

Coordinate1 changes only the last source vertex, from Z to its top state.
The first two scalar quotient directions remain valid. Its exact diagonal
and cross ratios against coordinate0 are

```
D11 = v² (X3-v²*N²) (X3-1/(v⁴*N²))
D01 = -v⁸*N⁴*X3*(X3-v²*N²)/(v⁶*N⁴-1)
```

The prior degree6 three-variable ansatz, retaining all898 scalar homogeneous
directions, is inconsistent (rank2718/augmented2719); this is only an ansatz
failure. A source-derived quotient computation succeeds instead. It removes
12 negative-N and12 positive-N poles. Positive flux poles lie strictly above
n+1; their final shifted pole at v²N² cancels against the diagonal connection
zero. The residual connection tends to v^-2*I at infinity, so a linear flux
term is necessary. Omitting that term falsely makes the residual ansatz fail.

At GF1000003,v2,N3, with X3 still formal, the corrected336×272 system is
consistent with rank272 and an exact coupled rational identity. Its flux
simplifies to C_L*(X3-v²N²)+C_Z*(1/X3-1/(v²N²)); all upper values vanish.
The corresponding QQ(v,N) universal map has128 exact coordinate identities,
10 admissible parameters (8 linear plus2 zero-orbit), rank10, and an exact
10×10 residual inverse. `component1_residual_portable.json` preserves128
cleared polynomial identities, maximum degree[20,12,0,0,3], coefficient
height12, L1mass282. These128 universal identities were kernel checked in
root's8146897 (standard axioms; numerator mutation rejected). This does not
complete the fixed-target characteristic-zero component1 proof or AnnAll.

## Component1 coefficient circuit and regular self-jet inverse

The generic10-parameter residual inverse introduced an unnecessary13-term
pivot denominator. The replacement16×16 inverse solves the complete self1
and self2 coefficient jets, producing [C_L,C_Z]. Both inverse products are
exactly identity over QQ(v,N). Its eight denominator factors have at most
two terms and a unique dominant exponent under N=v^n for every natural n.
Actual denominator guard applications remain explicit kernel obligations.

`component1_coefficient_circuit_colors14.sobj` uses this self-jet inverse,
with230645 nodes and5140 rational leaves. It retains all14 original operator
coefficients, source gauge, negative/positive pole fluxes, and32 defect
conditions (base, zero-orbit, infinity, paddedzero). Three modular parameter
checks are diagnostics. An independent formal-X3 GF1000003(v2,N3) replay
matches the separately solved coupled quotient fiber exactly. All14
QQ(v,N) coefficient columns are now exactly normalized, with per-column
checkpoints. All32 fixed-target component1 defects are exactly zero by the
independent cleared numerator Kronecker replay (22.31s). The old generic-minor
circuit and completed prefix are retained as separate artifacts.
Adding1 to a0 in memory is rejected at exact condition0, leaving the original
all32-zero artifacts intact.

`component1_target_integer_circuits.sobj/json` retains440 shared target leaves,
degree budget[1549,229], L1bound166bits and injective stride1550. CommonD has
918 terms and degree[1314,213]. Portable JSON retains801 signed polynomial
leaves including original denominator provenance,2445777monomials,21.8MB
gzip, using the same integer-circuit/Horner schema as scalar0. This remains
an untrusted coefficient producer result: source/chart induction, kernel
checks, full16 and finite-sum boundary closure remain necessary.

```sh
sage -python aj/bench/certificate_811_component1_selfjet.py
sage -python aj/bench/certificate_811_component1_circuit.py --colors 14
sage -python aj/bench/certificate_811_component1_replay.py
sage -python aj/bench/certificate_811_axis3_normalize.py --component 1 --colors 14 --square-parameters --flint
sage -python aj/bench/certificate_811_axis3_target.py --component 1 --conditions 32
sage -python aj/bench/certificate_811_axis3_target_portable.py --component 1
```

## Exact middle-top source cut for component2

Coordinate2 replaces the positive two-index vertex by its top term j=n+1.
The actual diagonal transport separates the left and right index factors.
`component2_cut_quotient.sobj` exactly replays12 original-source first-axis
quotient identities over QQ(v,N,X1,X2,X3), retaining every correction flux
and the full triangular cross blocks for coordinates[0,2]. Its second-axis
top2×2 block is independent of X3; its third-axis top block is scalarI2 and
independent of X2. These are source algebra identities, not target closure.

`component2_second_chart.sobj` further derives the exact second-axis matrix
partial fractions and two normalized generic moving-pole flux identities.
The only connection poles are N² (simple) and v^-2 (double); the infinity
matrix is nilpotent with squarezero. Upper-normalized moving-pole fluxes
create no N²-pole residue. This retains an ambient eight-coordinate chart;
no dimension/minimality assertion or source pole induction is inferred.

```sh
sage -python aj/bench/certificate_811_component2_profile.py
sage -python aj/bench/certificate_811_component2_cut.py
sage -python aj/bench/certificate_811_component2_second.py
```

The fixed-target component2 forcing from scalar flux, its remaining axes,
the other13 state equations, actual support guards and all boundary assembly
remain unfinished. No local cut or sampled replay counts as AnnAll.
In particular upper-normalizing a flux at n+1 does not resolve the index
matrix pole at k=n: the actual index law assumes k<n. Cancellation in a
rational row product cannot justify evaluating its individual factors at
that pole. The k=n face requires a cleared actual-source identity.

`component2_color_separable.sobj` additionally checks91 exact rank-one color
branch identities. For0≤l<r≤13, the actual color readout factor splits over
X2,X3, with the original a_r and first-axis c_r retained. Multiplying c_r by
the separable branch may expose positive-N poles that were previously
cancelled by f_r; the search must retain those poles.

`component2_third_chart.sobj` exactly replays18 original third-axis row
identities plus2 coupled zero-source identities, with all second-axis flux
corrections. Its ambient18-coordinate chart comprises scalar0's8 plus a
10-coordinate top chart retaining1/X2. The second-axis top zero-orbit map
has rank0, so discarding this basis or inverting the map would be unsound.
The third-axis top transport is scalar and preserves that finite chart.
`certificate_811_axis3_zero.py --component 2` derives324 exact universal
third-axis coefficient identities: rank6 zero constraint, admissible12.
These are local source/chart identities, not fixed-Ahat component2 closure.

## Native exact fraction engineering

The private Cython `certificate_811_flint_fraction.pyx` binds the bundled
FLINT fmpz_mpoly_q add/multiply implementation. It installs no dependency and
builds only against the existing FLINT/GMP headers in the artifact directory.
This is producer code and adds no trusted axiom. Six roundtrips,72 exact
binary algebra comparisons, fresh32-coordinate DAG comparisons for each of
colors2/6, and32 comparisons with the independently saved Sage color11 all
pass. Color11 takes37.58s natively versus562.53s in Sage (about15×).

The original Sage process/prefix was preserved until the larger parity check
passed. Its uncheckpointed color12 was then retired; native `--resume --flint`
redid colors12/13 in159.10s and saved the usual QQ(v,N) output. The original
log and explicit `component1_normalized_columns_sage_colors12.sobj` remain.
The subsequent fixed-target zero replay uses the independent ZZ[T] checker.

## Coupled middle-top exact symbolic fiber and corrected chart

The fixed actual Ahat was independently parsed and specialized at
GF(1000003), v=2,N=3, with both X2 and X3 formal. Its digest is still
519d965781e0b759779bf7441195fb1c772c1f720234c913b773ef84d55c3b41.
The210 original source-branch identities and full second-axis rational
replay pass. After24 second-axis and12 third-axis moving-pole updates,
six residual coordinates remain in the ambient18 chart. These are exactly
two homogeneous second-axis divergence relations, rather than an
obstruction. Returning that correction to the second-axis flux gives an
independent exact original coupled two-index rational replay. The pure
third-axis-only zero-orbit ansatz remains false; that distinction is saved.
This is a specialized modular identity, not characteristic-zero closure.

`component2_corrected_chart.sobj` derives the two homogeneous relations over
QQ(v,N,X2,X3), an idempotent18-coordinate projection, and16 corrected
third-axis row identities retaining both old and returned second-axis
fluxes. The corrected chart has dimension16; no claim that this is the
full sixteen-coordinate source tensor certificate is made. The72 portable
polynomial identities preserve termwise original denominator guards and
clearing provenance; maximum degree box[24,16,0,4,2], height6,L1mass764,
3632 total monomials. Actual support/pole identification, source bindings,
lower/created upper faces and full AnnAll assembly remain open.

```sh
sage -python aj/bench/certificate_811_component2_fixed.py --full-replay
sage -python aj/bench/certificate_811_component2_relations.py
sage -python aj/bench/certificate_811_component2_portable.py --include-chart
```

The characteristic-zero source lift uses individual14 color columns with
original a_r*gamma_r retained outside the DAG. New positive residues are
computed from the already exactly verified scalar source partial fractions
and separable color branches. `certificate_811_component2_circuit.py`
retains normalized pole-flux pieces, exact connection decomposition,
negative-pole inverse replays, original branch checks and positive-pole
creation guards. `certificate_811_component2_normalize.py` evaluates that
DAG using native exact three-variable fractions W=v²,H=N²,X3, with optional
independent Sage parity. These producer reductions alone do not establish
fixed-Ahat zero, source-boundary closure or AnnAll.

All14 coupled source columns completed in281.44s with19801 DAGnodes,
182 new branch checks and28 reused scalar source checks. The full188MB
expanded source replay artifact is retained; a compact search DAG records
its path and keeps the moving-flux/source node provenance. Corrected16
third-axis zero-orbit derivation independently passes256 coordinate
identities over QQ(v,N), rank6 constraint. Neither stage checks the actual
weighted target over characteristiczero.

The compact14-column circuit independently matches all18 original weighted
coupled target coordinates over GF(1000003)(X3), v=2,N=3 (12.99s). This
specialized symbolic replay checks implementation; it is not the required
characteristic-zero proof. The current third-axis lift additionally audits
exact global source-gauge linearity before mapping pole residues.

## Characteristic-zero middle-top target algebra and source profile

All14 corrected-chart columns normalize exactly over QQ(v,N) in222.34s;
256 fresh Sage coefficient comparisons against native arithmetic pass.
The64 original-Ahat target numerator circuits replay to zero over ZZ[T]
with an injective monomial encoding (46.78s), not parameter samples.
There are782 target factors, degree box[1551,229] in W=v²,H=N²,
L1 bound166bits, stride1552. Common denominator has918 terms,
degree[1316,213]. The portable circuit has1376 signed integer leaves,
4299644 monomials and37178217 gzip bytes. Kernel checks are still separate.

This quotient16 chart only concerns original tensor coordinates0 and2,
with the first-axis two-function rational basis for each. It does not
cover original coordinate3, where color0→3 and flux/index0→3,1→3,2→3
remain genuine forcing terms, or any coordinate4..15. The returned
homogeneous relation removes quotient redundancy, not those tensor states.

Independent native three-variable normalization of all original coupled
source columns completed167.37s, v,N,X3 formal, with72 early Sage parity
checks. Every one of252 original rational fractions has denominator degree
equal to its count of distinct simple negative orbit poles, verified by
exact sparse Laurent substitution; residues and infinity constants are
extracted over QQ(W,H). This source profile stage takes162.90s including
saves. A direct coefficient comparison with the mapped circuit is the
next producer validation. Actual source/circuit induction in Lean, full
original row-vector identification, all finite-sum faces and AnnAll remain
open. No arbitrary annihilation/propagation premise was introduced.

The independent source profile and mapped circuit now match all1680
initial constant/residue coefficients over QQ(W,H), all14 columns
(158.88s). This closes producer-level source-pole correspondence, without
sampling or a reconstructed residual recurrence assumption. The source
profile/circuit induction remains to be checked in Lean. Original full16
and boundary flags stayfalse. Coordinate3 is the next genuine forced
original state; it can survive the k3=n+1 face (incident mask3).

Adding1 to the stored a0 coefficient in memory is rejected at exact target
condition0. The original64zero artifact remains intact; the failed
regression writes no replacement target certificate. The portable schema
is unchanged, now with an inferred condition count for32 or64 equations.

## Original-coordinate3 leaf lift: exact target algebra

The actual first-axis restriction to original tensor coordinates0/1/2/3
has30 exact source quotient rows. After reordering into leaf-bit blocks,
both remaining index transports and the actual color block split exactly;
the third-axis corrected quotient is32-dimensional, distinct from the
original16-coordinate tensor. Every0->3,1->3,2->3 forcing is retained.

The independent fixed GF(1000003)(X3) source replay (v=2,N=3) has a unique
544-column residual solution (rank544, augmented rank544), agrees exactly
with the previously computed coordinate1 flux, and has the small
CL*(X3-v²N²)+CZ*(1/X3-1/(v²N²)) residual form. This fiber is a producer
regression. The generic characteristic-zero residual map passes512
coordinate identities; its32-coordinate self-jet inverse is checked on
both sides. Ten denominator factors satisfy the producer's Nat dominant
exponent test. Actual kernel denominator guards remain separate.

The source pole inputs reuse the independently matched component2 original
source profiles (252 fractions,1680 exact QQ(W,H) coefficient comparisons).
An additional generic exact source check keeps T=v^r formal and proves
that the actual last-leaf color diagonal equals the closed-product step
used by the circuit, with no sampled color offsets. Its portable numerator
identity has degree[14,6,6,0,1], L1mass8 and original denominators retained.

All14 coordinate3 circuit columns normalize over QQ(v,N) in525.76s, with
256 independent fresh Sage comparisons against the native FLINT backend.
All64 original-Ahat target numerator circuits then equal zero exactly over
ZZ[T] in44.82s. In W=v²,H=N² the degree box is[1554,231], L1bound167bits,
Kronecker stride1555, and common denominator1090terms degree[1319,215].
There are604 target factors. Portable export has1119 signed integer leaves,
3530612 monomials and31014667 gzip bytes. Adding1 to a0 is rejected at
condition0; the original certificate is preserved.

Reproduction: run component3_cut, component3_leaf, component3_fixed,
component3_universal, component3_selfjet, component3_portable,
component3_source_profile and component3_circuit, then axis3_normalize
--component3 --colors14 --square-parameters --flint --sage-parity-colors4,
axis3_target --component3, and axis3_target_portable --component3 (use spaces
between each option and its number in the actual commands).

This closes producer algebra for original0/1/2/3 through their quotient
with explicit correction provenance. It does not close original4..15,
the source-to-circuit induction in Lean or any finite-sum faces. Coordinate3
can survive k3=n+1. Rational cancellation at ki=n still requires an actual
cleared-source face argument; upper-normalized flux alone is insufficient.
No all-index annihilation or residual-recurrence premise is asserted.

## Next first-axis cut: actual original0/4

The actual negative two-index top changes the first-axis scalar law to
X1*(X1-v²N²)/((X1-N²)*(v²X1-1)), independentX2/X3. A generic exact rational
reduction retains both signed moving pole orbits and the original0->4
forcing. Its top remainder basis is[1,X1,1/(X1-1/(v⁴N²))], adjoining the
lower two-function basis for a five-coordinate quotient. Exact original
source replays pass colors0..3 over QQ(v,N,X2,X3)(X1) in0.126s,
after correcting the color-matrix order as recorded below.

The induced k2,k3,color transports have15 independently replayed exact
original source row identities and3 exact flatness checks (0.34s). All
first-axis corrections and the original color scale remain in the saved
artifact. The top3x3 k2 block equals the scalar matrix
Y*(Y-v²N²)*(v²Y*Z-1)/(Z*(Y-N²)*(v²Y-1)²), reducing the next stage to three
scalar forced problems. Eliminating its self double pole directly would
introduce1/(Z-1), singular at actual k3=0; retaining both self-pole
coordinates and eliminating the infinity constant instead uses2Z-1,
which is regular at Z=v^(2k) under the dominant-exponent criterion.
Second-axis closure, fixed target acceptance and all boundaries for this
new cut remain open.

## Color matrix order audit and corrected negative-channel source

The new0/4 color-prefix producer in e538ba9 initially used forward row
products. Actual source states are columns: the r-shift pullback is
C(N*v^(r-1))*...*C(N). At r=2 the correct offdiagonal is1+D(N), whereas the
rejected prefix used1+D(N*v). The early0/4 prefix timings/source claims
from that version are invalidated. Its single-step quotient identities,
transport matrices and flatness checks remain valid.

Rejected prefix artifacts and logs were moved into
out/holonomic_source/parallel_811/rejected_color_order/ with REJECTED.json.
Both obsolete paused expansion processes were terminated, reclaiming their
memory. No fixed-Ahat zero certificate for original4 was accepted from
those prefixes. The producers now require independent actual ordered
matrix-product comparison and distinguish the reversed products at r2/r3.

A separate audit uses the actual full network restriction, checking that
omitted tensor states cannot contribute predecessor paths. All8 older
original0/1/2/3 readouts at r2/r3 match the accepted source formulas exactly
over QQ(v,N,X2,X3); all6 live cross entries distinguish reversed order.
Thus the earlier characteristic-zero targets for0..3 survive this audit.
The actual leaf diagonal product check is also independent of this bug.

The corrected native4-variable0/4 first-axis producer completes all14
source columns over QQ(v,N,X1,X2) in84.95s, with28 independent Sage-prefix
checks of both fluxes and all5remainders. Every completed column is saved.
Correct order cancels the spurious positive poles responsible for the
rejected producer's excessive expansion. Native output remains an
untrusted certificate producer; kernel source/circuit bindings are open.

Exact characteristic-zero source transports show the X1-linear basis
coordinate is never created from[lower2,top1,topBeta2]. The actual first
quotient therefore restricts from5 to4 coordinates. The second quotient
has40 exact universal third/color source-row identities and3 explicit
linear-flux relations; projection20->17 passes idempotence, then the
actual invariant restriction gives14 coordinates. The guard2X3-1 is
retained. These small exact equations take1.253s over characteristiczero.
The corrected GF(1000003)(X2,X3) all14 second-source/fixed-Ahat reduction
passes2.233s and leaves a nonzero third-axis remainder. This is reduction
progress, not a target annihilation certificate or finite-sum proof.

## Original0/4 six-row third-axis lift

The correctly ordered source leaves a14-function quotient, with the old
scalar8 functions and6 forced functions. A fixed GF(1000003)(X3) search
at v=2,N=3 retains all cross forcing and gives a unique258-parameter
solution of a336-row system (0.371s). This is a fiber diagnostic only.

Its small residual chart has6 zero-pole parameters plus2 half-pole
parameters. The latter satisfy the exact leftkernel constraint canceling
the shifted half pole. All48 universal characteristic-zero coordinate
identities and both inverse products replay exactly (0.878s); portable
original rational terms, common denominator and clearing polynomials are
saved. The projector guard2X3-1 remains explicit and requires the actual
transcendental-parameter guard at X3=v^(2k); QGeneric alone is insufficient.

Native original source profiles prove70 denominator factorizations and
364 exact local residue equations before the second reduction (18.624s).
The second coefficient DAG has9248 nodes/638 rational leaves and retains
60 exact vector moving-pole identities. All14 remaining source columns
normalize over QQ(v,N,X3) in103.17s, with56 independent Sage comparisons.
Their third-axis profiles establish196 exact simple-pole/degree/residue
checks in182.05s, including the half-pole. The two profile stages now use
distinct artifact names component4_source_pole_profile_colors14 and
component4_third_source_pole_profile_colors14. The original first profile
was regenerated from the intact native source after an output-name
collision; no consumer accepted the temporary colliding output.

These stages do not prove fixed-Ahat characteristic-zero closure yet.
The new circuit retains the full lower8-to-top6 coupling and exposes all
original14 residual conditions, including lower constant/half checks.
Kernel bindings for these source profiles, original tensor states4..15,
and all finite-source lower/upper/color-birth faces remain unfinished.

The full14 third-axis DAG now passes112 exact lower-zero and2352 exact
moving-pole coordinate identities over QQ(v,N,X3), with12 two-sided
inverse checks. All14 columns normalize over QQ(v,N) in267.72s;336
independent Sage coefficient comparisons pass. All84 fixed-Ahat cleared
numerator sums are exactlyzero under an injective ZZ[T] encoding in
71.82s. The771 target factors have degree box[1556,232] in W=v²,H=N²,
L1 bound171bits, stride1557; commonD has1025terms/degree[1320,215].
The portable contains1383 signed polynomial leaves including612 clearing
provenance leaves,4354772monomials,37688684gzipbytes. An a0+1 mutation
fails exact condition0 and leaves the accepted84 target artifact intact.

An independent original14 quotient replay checks all196 source entries
over GF(1000003)(X3), retains both flux blocks and detects a corrupted
flux. All448 lower coefficients match earlier characteristic-zero scalar
columns, with the zero-pole group negated and the other3 groups identical.
This permits reuse of scalarzero results only after that signed binding.
The48 portable universal laws also pass an independent plain-Python
Fraction replay:384 original-term cross checks,48 cleared zeros,172
pre-product denominator guards retained and original numerator tampering
rejected. Kernel checking of these new outputs remains a separate stage.

For Wang-style checking, naive recursive source-DAG rational clearing
produces degree[1919834326582842,198730772739884] in v,N and
L1<=2^29203243682967. This valid bound is computationally useless because
additive paths repeatedly duplicate denominator products. Factor-aware
LCM catalogues and exact source/pole rewrite bindings are necessary to
justify the much smaller canonical-column budget above. The latter is
not yet a source-bound proof merely because the coefficient replay passes.

source_quotient_full16_lifts.json/sobj now records immutable actual physical
basis rows for both positive0/2 first4 and negative0/4 first5 quotients,
actual weighted transport tables, literal original source rows and every
first-axis physical correction.91 nonzero omitted forcing coefficients
remain explicit;46 restricted-sector equalities pass. The negative14
second basis is lifted from original20 indices and all3 projector relations
retain physical k2 flux, k1 correction, higher forcing and2X3-1 guard.
Restricted quotient matrices do not equal full source laws after the
higher forcing is dropped. This data is for kernel source integration;
none of the84 zeros establishes full16 or finite-sum boundary closure.


2026-10-03: complete first-incident source and actual upper-face chart

The closed actual first-incident module has original coordinates0/4/8/12,
with four physical tail sectors.64 exact transport closure equalities
identify it in the full16 network. Earlier full48 field algebra used a
positive-leaf linear/base chart requiring X2-1!=0. It is valid only with
that guard and cannot cover the actual k2=0 lattice face. Its outputs are
preserved under guarded_full48_X2_minus1_v1 with an explicit invalidated
Nat/AnnAll-consumer manifest; they must not be used for unrestricted
source binding. New output stems include the chart version.

The replacement boundary13 chart uses incident bases:
0:[1,base],4:[1,X1,base],8:[1,base,self],
12:[1,X1,base,self,self^2], where
base=1/(X1-1/(v^4*N^2)) and self=1/(X1-v^-2).
The positive-leaf infinity step divides only by X2*v^(2d)-1 with d>0.
The joint-top flux has a double zero at x0=v^2*N^2. Every such flux is
retained as (X1-x0)^2*c, with c regular at x0; after shifting and dividing
by X1-N^2 its upper-face value vanishes. This is the required pretransport
normalization, beyond simply evaluating B12(x0)=0. Other incident states
have single zeros and rely on the actual source face masks; their full
finite-sum source/weight binding is a separate kernel obligation.

All14 original color columns replay over GF(1000003)(X1,X2) in2.153s.
All26 local quotient rows and156 full physical source rows (2496 original
coordinate equalities) replay exactly over QQ(v,N,X1,X2,X3) in5.161s.
The portable104 local identities retain1976 original rational terms,1188
pre-product denominator guards, and23728 cleared monomials; maximum
degree box[60,30,7,3,0], height45 and L1mass19552. Its207 nonzero upper
factorizations and lower-face values are explicit. Plain-Python Fraction
replay independently verifies every original/scaled/cross/zero identity
and the upper/lower ledger in79.807s, rejects original numerator and upper
factor tampering, and checks108 joint divided-upper zeros. This is exact
characteristic-zero algebra, not a Lean/source-bound proof yet.

All three actual full52 quotient matrices preserve a readout-reachable44
submodule: excluded indices12..15 and36..39 are the incident4/12 linear
basis functions. Exact outgoing zero entries and initial readout support
justify this invariant reduction; no original physical forcing is dropped.
K2 strongly connected blocks have size at most2 and K3 is triangular.
The full52 metadata remains the source provenance for subsequent44 work.

Expanded QQ color-source normalization was stopped after color7 (78.67s)
when growth became clear. It did not produce a completed all14 artifact.
Compact ordered color iteration with explicit first-axis correction flux
will replace expansion. Future prefix computations checkpoint each color.
The lower-face ledger contains180 nonzero physical values; no aggregate
lower-face cancellation or color-created shell certificate has been
proved. The second/third axes, fixed-Ahat complete flux and AnnAll remain
open. No release tag or all-index claim is justified.

The separate48 negative-channel universal portable now jointly rescales
each original rational numerator/denominator by a retained positive
integer, preserving original encodings and source guards:8 nontrivial
scales among384 terms, scales1/2/8. Independent scaling/cross/zero checks
pass and numerator tampering rejects. This repair does not identify the
restricted quotient with the full source; omitted forcing remains explicit.

### Literal operator payload export (2026-10-03)

certificate_operator_lean_payload.py is a generic producer for stored sparse
Ore coefficient JSON. It retains every original integer coefficient and
encodes q/Q exponents reversibly, with typed128-term chunks for elaboration.
An independent decoder reads the actual emitted Lean literals and reconstructs
the original rows. Negative q exponents and an empty intermediate E coefficient
are exercised by a small generated fixture; its Lean coefficient/action
normalization proofs pass, and changing one literal coefficient is detected.

For the unchanged raw8_11 Ahat, max_q=957 and max_Q=144 give W=v²,H=N²
exponents957-e,144-j and restoring factor v⁻¹⁹¹⁴N⁻²⁸⁸. All457100 rows
are retained in fourteen coefficient modules and one fixed-operator module,
11.77MB total. The generic Lean normalization is proved for any sequence;
it assumes neither annihilation nor a residual recurrence. The complete
raw payload build is queued after the104 closed-incident identities,
before the old component3 queue, retaining two heavy kernel workers.
Preparation/readback and the checked small fixture do not certify the full
payload build or all-index annihilation. No maturity release is claimed.

### Complete incident-module second/third reductions (2026-10-03)

The new second-axis producer retains the actual full physical16 source,
ordered color transports and unchanged457100 raw Ahat coefficients.
Boundary13's reachable44 module yields46 exact residual flux relations
over QQ(v,N,X3) in4.621s. Its boundary-preserving142-class projector
replays all176 ambient rows in1.615s; the actual142 third transport
replays6248 original44 coefficient identities in13.544s. First-axis
physical corrections are retained when second/third fluxes are lifted.
The all14 fixed-source fiber replay has558 nonzero lower-ledger entries;
these must enter aggregate boundary assembly rather than be discarded.

A restricted third-axis flux ansatz fails: normalized boundary142 gives
rank562 versus augmented563 (1278x568); adding constant flux gives
704 versus705 (1420x710). Relaxing second upper constraints gives
130 classes and644 versus645 (1300x650). The coherent Natregular12
full48/reachable40/unrestricted120 trial completes all8 sequential
stages in95.193s and gives595 versus596 (1200x600). These are finite
ansatz failures over one exact rational finite-field fiber, not
nonexistence claims or proofs of characteristic-zero annihilation.
Every original source and lower/upper/derivative correction ledger remains.
Pole/infinity/zero diagnostics are reproducible through the pole producer;
no formal completeness claim is made. Parent flux at X3=1 remains to audit.

The portable recipe now formats T/I dimensions dynamically. Immutable
104 identity snapshot bytes are unchanged; its old T12/I12 text is
explicitly corrected by a separate metadata erratum to T13/I13.

An independent late holdout evaluates the actual braid-defined channel
finite sums directly, without a guessed sequence recurrence. Unchanged
raw Ahat vanishes at n31,37,43 over GF(1000003), A=2,v=4, with a
nonzero operator specialization each time; source values31..56 are
retained. Runtime3.568s. These are diagnostics only, not AnnAll.
The full physical fixed-target flux, characteristic-zero lift and
aggregate six faces/color-birth shells remain unfinished. No release tag.

### Actual boundary-dependent target audit (2026-10-03)

Adding parent flux poles X3=1,4,16 to the regular12/unrestricted120
fiber gives a360-rank residue matrix, with same-parent blocks minusI
and regular transport/target at each point. Every added coefficient is
forced zero. Extended1680x960 ansatz still has rank955 versus956.
This excludes that finite omitted class, not all rational certificates
or source-specific boundary relations. Singular flux at k3=0 is never
evaluated. All six actual weighted16 mixed curvatures are identically
zero over QQ(v,N,V1,V2,V3) (3.374s); curvature yields no extra source
relations in this source chart.

The actual first-axis lower/birth ledger passes all14 shifted source
identities at n2,n3 (v4 overGF1000003,4.688s). Its quotient target
is nonzero:841237 and107149. Lower-flux targets427917 and278026
and created-shell contributions cancel those values exactly. Demanding
that the isolated quotient target vanish discards necessary finite-source
terms. Original rational flux/remainder/upper factors are preserved;
no sampled all-index claim is made.

The k1=0 source has an exact16-to8 rational embedding using the positive
primitive and the alpha-minus1 leaf closed form. Its primitive is
U_j=(-1)^j*v^(-j^2-2j+k)*qfac(j+k+1)*rf(j-k); the qinteger identity
v^(-j+k)[j+k+1]+v^(j+k+1)[j-k]=[2j+1] telescopes to
Z_minus1(n,k)=(-1)^n*v^(-n^2-2n+k)*qfac(n+k+1)*rf(n-k).
All three lower-source transport intertwiners are exact characteristic-zero
algebra;55 actual source checks pass. Kernel source binding remains open.

For each nonempty born subset S, baseline
scale(n)*U(n)^card(S)*product_unborn H(n,ki) times vertex source/top,
where U(n)=(-1)^(n+1)[2n+2]!/[n+1]!^2, yields dimensions4,4,4,2,1,2,1.
262 actual atom transports and518 bounded-tail source checks pass.
All original denominators and unborn ki<=n guards are serialized.
The qinteger weight ratio uses scale exponent -4nd-2d^2-4d; its initial
missing -4d bug was detected by independent source replay and corrected.

The unchanged raw457100-term Ahat is replayed in all seven disjoint
born subsets, aggregating every1<=ti<=r<=13 against18 baseline
coordinates on their own unborn boxes. Per-point target contraction
matches independently evaluated actual finite source; old volume plus
all seven nonzero strata gives0 at n2,n3 in3.387s. Portable source
module/stratum recipes retain exact definitions and source provenance.
These are finite-field source diagnostics; a characteristic-zero full
flux, coupled endpoint/birth cancellation and AnnAll remain unfinished.

### Genuine first-integrated affine source (2026-10-03)

The immutable boundary13 source bindings export separates26 local source
records (104 component laws): coefficient13, flux4, source4, shiftedbasis4,
original M1 and original incident k2/color matrices. Exact char0 source
assembly and fraction readback pass in3.157s; guards remain pre-product.
Snapshot schema JonesRec.firstincident.source.bindings.v1, SHA
d4cb0df9683e3408480be5ce255ac262ae81341eaa83d87d7b04e6890001c80d.
No104 original identity bytes are changed.

A genuine56-state source uses z44=sum_k1=0..n firstbasis44*weighted16,
lower8, and born{1}4, all on the same real k2/k3 box. Its source laws
retain negative lower flux and positive k1-created source in color.
70 actual affine state and30 physical bornface checks pass (14.645s).
This is not padding lower-dimensional strata with free volume coordinates.
The six other born subsets retain their own domains.

Unlike the old free16 system, this integrated56 has nonzero k2/color
curvature. Exact char0 rank4 follows from a two-sided pivot inverse and
full generator reconstruction; pivot columns40..43 eliminate the joint
self-squared four states. The52-state embedding is exactly stable under
all3 transports. Normalized generators pass30 actual endpoint checks.
The curvature argument itself requires k2<n; endpoint extension is not
inferred from those checks. A direct small primitive supplies its proof
route: b(X1)=C*(X1-v²N²), delta b=gConst+gSelf/(X1-v^-2)+1/(X1-v^-2)^2.
Exact lower and canceled upper/birth coefficient identities pass in2.426s.
Its single upperzero leaves the true ChannelFluxFace defect; original rho
is never evaluated at its pole. Kernel endpoint/source binding is open.

All3 reduced52 transports preserve exactly44 readout-reachable states,
volume40 plus born{1}4. All1056 outgoing coefficients to lower8 are
literally zero in QQ(v,N,X2,X3). Thus sampled zero8 target coordinates
are explained by structural support, not interpolation. Lower8 remains
in the source relation proof but can be removed from the ensuing module
once its literal/source/endpoint bindings are kernel-checked.

The fixed raw target52 pullback retains formal X2/X3 overGF1000003,
v2,N3. Its14 reverse color products and per-step polynomial commonD
replay in37.306s;3 independent ordered matrix comparisons pass.
Denominator/numerator degree39,39 and70400 numerator monomials.
Source-bound integer circuit budgets retain all457100 raw coefficients,
common Laurent clearing v1914N288, and the complete matrix circuit.
CommonD has degree102,56,3,3 and1212 terms; the44-only matrixB has
872525 terms and522 original guards. Exact B=D*C replay passes.
Whole target bounds8078,1048,51,39 and L1 mass305bits are structural
upper bounds, not proof of zero; a full Cartesian v,N grid is costly.

Actual integrated44 fixed-target second moving reduction removes24
poles with SCC size<=2 and exact rational replay in16.634s. It retains
the genuine born{1}4 coordinates. A176-class residual chart has46
exact relations (zero22,self0,linear24), leaving130 classes; its fixed
target/flux replay passes in2.976s. Lower flux values, upper derivatives
and new k2 strata remain explicit. The130 remainder is not itself
an Ann certificate and must be assembled with actual second faces and
creation strata. No larger isolated-tail ansatz or AnnAll is claimed.

## Actual second faces and first-integrated creation strata (2026-10-03)

`certificate_811_integrated_birth_strata.py` constructs the genuine finite
k1 sums for born subsets {k2}, {k3}, {k2,k3}, including their actual lower
traces and k1-created children. Their affine dimensions22,16,11 reduce by
exact primitive/source relations to20,15,10, then readout-invariant8,11,4.
Exact QQ rational primitive elimination and every remaining transport
intertwining identity pass. Independently evaluated actual finite sources
pass36 affine shifts and24 primitive checks, including endpoints. Runtime
6.09s. These are source modules on different remaining-index boxes; no
fictitious volume coordinates or state-independence premise is introduced.
Their source/kernel bindings remain open.

Target/moving/quotient producers now accept an isolated specialization
suffix, preserving the older v2,N3 artifacts. Actual n2,v4,N16 has the same
14-color target profile39x39,70400 terms (35.05s); moving-pole replay18.28s
and176-to130 residual chart3.20s pass with both X2,X3 still formal.

`certificate_811_integrated_second_ledger.py` independently binds that
fiber to the actual channel finite sums. At n2 overGF1000003 it obtains:
old k2/k3 target437385 = quotient200605 + terminal774903 - lower538123.
The three disjoint creation strata, with complete k1 summation, are938473
(k2 born),146603(k3 born),477545(both born); the assembled raw457100-term
operator action is0. Nine actual complete-k1 pullback comparisons and all
three per-k3 finite-range identities pass in3.85s.

The terminal is the canonical rational row b(v^2X2)*M2(X2) evaluated at
X2=N^2. The singular matrix and a fictitious flux at k2=n+1 are never
separately evaluated. All original lower/upper source rows and130 genuine
second-integrated states are retained. Nonzero quotient/face/creation
contributions must be assembled, not independently set to zero. This is
an exact specialized diagnostic and source-structure checkpoint, not a
characteristic-zero or Lean all-index certificate. AnnAll remains false.

### Actual terminal-source color constraint (2026-10-03)

The actual `k2=n` face has an exact pointwise44-to16 rational embedding.
Its diagonal color defect has characteristic-zero rank4, with an explicit
two-sided pivot inverse and full defect-generator reconstruction. The four
relations follow from the actual old and new pointwise source embeddings
and the guarded diagonal color law; only color defects are used, so their
scope includes every `k3<=n`. No third-index relation is extrapolated from
`k3<n` to its endpoint.

`certificate_811_integrated_terminal_constraint.py` reduces this source16
to12. Both original diagonal color and third-index matrices preserve the
new embedding exactly over QQ(v,N,X2,X3). The physical readout reaches only
8 of those12 states, with outgoing zero support checked literally. Ten
saved actual-source reconstructions and12 guarded shifts pass at the
independent n0..3,v4 finite-source specialization. All21 factors introduced
by the original embedding, pivot, inverse, generator and new embedding have
an exact unique-dominant-exponent witness on the cone `n=k3+t`, with k3,t
natural. These are producer algebra/guard witnesses; their kernel binding
and the coupled130 quotient/lower/terminal/creation target remain open.

Artifacts are `actual_integrated_terminal_constraint.sobj/json`. The small
elimination runs only through `aj/memory_guard.py`, using its default shared
single-job lock,6GiB full-family footprint cap, pressure/swap stops and
logged final status. The replay completed in1.82s without a resource stop;
peak family physical footprint was419382496bytes and swap growth waszero.
No all-index annihilation or target-zero claim is made.

The born23 local color multiplier also retains an explicit unitv:
`H(n+1,k1)/H(n,k1)=v*(v²N²-X1)/(v⁴N²X1-1)`. The immutable104-law incident
matrix contains the fraction withoutv, so its outside multiplier isv times
the physical `born23Outside(n+1)/born23Outside(n)` ratio. The pure-Python
`certificate_811_born23_color_factor.py` independently cross-multiplies the
original Laurent qinteger ratio and literal JSON factor recipe exactly.
`actual_integrated_born23_color_factor_provenance.json` names both factors
and keeps the original qinteger guards; no immutable104 input is modified.

### Actual third-source and bounded-shell assembly (2026-10-03)

All130 retained finite-k2 source rows now have an exact GF1000003(X3)(X2)
third-index replay in original integrated44, at the actual n2,v4,N16 fiber.
Each row retains its k2 correction flux and canonical terminal contraction.
Summing the real source couples `+terminal12` and `-lower32`, giving an
actual174-state old-k3-box system. All260 actual finite-source coordinate
checks and3 fixed raw target row comparisons pass in10.93s. The terminal
target row is supported on invariant8, although the source transport keeps
the full12. `actual_integrated_third_coupled_n2.sobj/json` records it.
The guarded computation peaked at346588336bytes with no positive swap growth.

Actual bounded born targets require more than the baseline color readout:
born{k2} reaches12 coordinates (4 outside its old invariant8), born{k3}
uses invariant11, and born{k2,k3} reaches6 (2 outside invariant4). The
`certificate_811_integrated_birth_target_lattice.py` producer retains the
old k1-box rational forcing, negative lower flux, canonical terminal value,
first-axis primitive correction and every disjoint new-k1 child shell.
All seven actual n2 rows replay; their stratum totals remain938473,146603,
477545. All actual first-terminal coefficients arezero. No extra source
coordinate is discarded merely because the baseline readout cannot reach it.

These extra coordinates have genuine cross-face source bindings. Born{k2}
target12 maps pointwise into actual terminal12 on the same k3 box. Born{k2,k3}
target6 maps pointwise into the k2=n endpoint of born{k3} source11. The
base-pole factor cancels against `(v²N²X1-1)/(v²N²-X1)`. Exact QQ rational
first-integrand reconstruction has rank7;10 actual born2/terminal checks
and4 born23/born3-terminal checks pass at n0..3. The four outside/child
ratios and original guards are explicit in
`actual_integrated_birth_terminal_bridge.sobj/json`. Their all-index
single-term qfactorial/source binding remains a kernel obligation.

The resulting actual n2 target has two real finite boxes: augmented source174
on0<=k3<=n gives375855, and born{k3} source11 on0<=k2<=n with its born23
endpoint gives624148. Their sum is0 overGF1000003. All457100 raw operator
rows, both signs, every first-born child and distinct domains remain.
`actual_integrated_third_target_ledger_n2.sobj/json` records this assembly.
This is a source-bound lattice diagnostic, not interpolation or a
characteristic-zero/all-index annihilation certificate. Symbolic bounded
target rows, final third flux/faces, original denominator kernel guards
and full AnnAll assembly remain open.

### Original born23 color-flux endpoint factors (2026-10-03)

`certificate_811_born23_flux_factors.py` reads the literal original source
binding records15/21/24 (color direction, first basis2/8/11), selects columns1/3
and substitutesX2=1 in each numerator and denominator separately. It keeps
every original guard group and the literal shifted-flux denominators. Exact
QQ polynomial cross products establish `shiftedFlux=D*dividedFlux`, with
`D=(v²X1-1)²*(N²-X1)*(v⁴N²X1-1)/(N²X1²*(v²-1)^4)`. This division is performed
over the coefficient field before specialization; no division by the zero
terminal D is used. The endpoint divided-flux denominators remain explicit.

The export includes independently checked compact named factors, the lower
flux atX1=1, its negative contraction relative to actual weighted coordinate0,
the regular cleared incident index matrix, and the canonical terminal row
obtained by contracting the original rational product beforeX1=N². All three
divided-flux coordinate1 endpoints are exactlyzero, so their actual terminal
child coefficients vanish. Records21/24 have zero canonical terminal rows;
record15 retains a nonzero coordinate0 divided flux and nonzero terminal row.
The lower fluxes remain nonzero and must enter the finite endpoint argument.

`actual_integrated_born23_flux_factors.json` preserves the complete original
fractions, specialized preproduct pairs, cross-product witnesses and all27
guard entries per selected record. Coefficient reconstruction completes
in0.21s under the default memory guard; peak full-family footprint205194296
bytes, swap growthzero. The all-index source binding and final annihilation
remain separate kernel obligations.

The selected original coefficient supports are2/8/11/12 for record15 and
8/11/12 for records21/24. Their negative lower scalar L satisfies the exact
QQ identity `L=coefficient12*forcedLowerCoefficient`; this is checked against
the original coefficient12 fraction, with its preproduct guards retained.
After the actual square-source identity, every outgoing lower coefficient
iszero. Record15's nonzero canonical terminal row contracts tozero against
the genuine single-term endpoint ratio
`selected0/selected1=(v²-1)/(v²N²*(v⁶N⁴-1))`. This contracts an actual source,
without declaring its rowzero or discarding the retained face. The producer
exports these compact square/lower corrections without expanding affine11.

### Actual born2 symbolic target at the n2 fiber (2026-10-03)

`certificate_811_integrated_born2_symbolic_target.py` constructs all13 actual
bounded raw shell offsets overGF1000003(X3)(X1), atn2,v4,N16. It retains the
first-axis negative lower flux, canonical upper product and every disjoint
new-k1 child shell, then eliminates the genuine first primitive and applies
the pointwise born2-to-terminal12 bridge. Both original first-source rational
identities and all60 coefficients from three independently saved lattice
rows replay exactly; no interpolation is used.

The resulting terminal target supports indices0/1/4/5/6/7/10/11. Its four
even supported coordinates have numerator/denominator degree13; the four
odd supported coordinates have degree25. Both canonical first-terminal
coefficients arezero. Artifacts are
`actual_integrated_born2_symbolic_target_n2.sobj/json`. The default guarded
job completes in5.27s, peak full-family footprint653641096bytes, swap growth
zero. These are exact rational fiber budgets, not characteristic-zero bounds;
the coupled final third-axis flux/faces and all-index AnnAll remain open.

### Original born23 scalar guards and actual third residual fiber (2026-10-03)

`certificate_811_born23_scalar_guard_factors.py` factors the literal original
19 denominator circuits and common polynomials for scalar records61/63/87/99
afterX2=1. It preserves each original integer numerator/denominator pair and
the separate raw preproduct guard groups. None of these specialized circuit
denominators or common polynomials has the factorN²-X1; all their terminal
factors are regular. The original scalar terms2/4 equal+c_j*Mhat_jc overQQ,
whereas the canonical transported row is-c*Mhat. This sign is checked against
the retained original fractions. The stable export is
`actual_integrated_born23_scalar_guard_factors.json`, SHA256
8765cfeb0563231ec487526247a71f6afcb742eb1ebd19db9a05c26f7b89a6d0.
The guarded job takes0.10s, peak137036808bytes, swap growthzero. Kernel factor
and endpoint bindings are separate Lean checks; this producer is exact CAS
provenance, not an all-index annihilation theorem.

The actual third target now includes the born2 target inside terminal12,
combined with quotient130 and negative lower32 on the samek3 box.
`certificate_811_integrated_third_target_chart.py` replays all522 independent
actualn2 lattice coefficients of this augmented174 row overGF1000003(X3).
The initial target uses162 coordinates, but closure under the literal transport
reaches all174; the full terminal12 cannot be dropped to its readout8. The
transport graph has maximum strongly connected component dimension8. Target
degrees are at most26 and transport degrees at most5. The fiber has a frame
pole at1/2 in addition to base/self/terminal/moving poles; generic pole orbits
are not inferred from this specialization. Guarded runtime0.44s,
peak259736656bytes, swap growthzero.

`certificate_811_integrated_third_moving.py` exactly removes12 negative and12
positive moving poles, with all174 original rational coordinate identities
and two actual interior flux identities replayed. Each flux is upper-normalized
atv²N² and retains both its lower row and the regular canonical upper product;
no singular endpoint transport is evaluated in isolation. At the actualn2
lattice, residual310389+upper38550-lower973087=375855 modulo1000003.
The residual has the five shapes constant, base simple, self simple/double,
and frame1/2 simple. Guarded runtime1.97s, peak216106040bytes, swap growthzero.

`certificate_811_integrated_third_residual.py` forms870 residual classes and
203 independent exact difference generators. Kernel dimensions are104 atzero,
0 atself,87 atlinear infinity, and12 for constant flux regular at the terminal.
All35322 generator-coordinate identities and174 target identities replay.
The remaining667 residual classes retain nonzero actual target coordinates:
they are not required to vanish independently. All original lower and regular
upper traces remain. The actual ledger is now
residual90246+upper995198-lower709589=375855 modulo1000003. The separate born3
box with its genuine born23 endpoint contributes624148, completing the same
finite sumzero. Guarded runtime3.66s, peak280937600bytes, swap growthzero.

`certificate_811_integrated_born3_symbolic_target.py` constructs all13 raw
bounded born3 shells overGF1000003(X2)(X1), retaining the positive prefix,
unforced negative middle prefix, forced middle/leaf tails, every new-k1
child and both first-axis faces. The correct negative canonical first-terminal
ratio is-v²N²*(v²N²-X2)/(qi(2n+3)*(v²N²X2-1)); its contracted coefficient iszero.
Four original first rational identities and all45 independent lattice
coefficients replay. Every coordinate of actual invariant11 is required, with
numerator/denominator degrees25. The real domain remains0<=k2<=n, and born23
appears only at the true endpointk2=n. Guarded runtime4.35s,
peak676021664bytes, swap growthzero.

The five producers and artifact hashes are checkpointed in
`fixtures/8_11_actual_third_residual_checkpoint.json`. These finite exact
rational fiber reductions do not establish characteristic-zero budgets or
AnnAll. The next source simplification must derive genuine relations of the
actual coupled source, retaining its color-created terminal term and both
finite faces; source independence and independent quotient-zero premises
remain excluded.

### Actual coupled color law, residual frame, and third endpoint (2026-10-03)

`certificate_811_integrated_second_source_chart.py` reconstructs the176-class
source-only chart at actualn2 andn3. Both have relation rank46 and source
quotient130. All7744 original coordinate identities replay at each color; atn2
the basis, projection and flux corrections equal the previously retained
actual chart literally. Actual quotient states come from finite original44
sums. No raw target placeholder is introduced. Guarded runtimes4.39/4.20s,
peaks384451760/360547480bytes, swap growthzero.

`certificate_811_integrated_third_color.py` constructs the actual coupled174
color law. Its old k2 box uses the original first-integrated color44, which
already retains the new-k1 child. The genuine newk2=n+1 term is
`B_new(newN²)*E_terminal(newN)*C_terminal(oldN)` and therefore couples to the
actual terminal12 source. It is not an independent birth source. The reduction
retains one shifted negative base pole and the positivev⁴N² pole, including
its order2 when present; all lower and canonical upper faces remain. All130
original44 rational identities,390 actual old-to-new quotient coordinates,
390 true new-k2 coordinates and132 face coordinates replay, includingk3=n.
Guarded runtime25.46s, peak418120928bytes, swap growthzero.

`certificate_811_integrated_third_source_only.py` builds the full174 third
transport at actualn3 without a target. All130 rational rows and390 actual
finite source coordinates replay. Runtime12.16s, peak352437400bytes.
`certificate_811_integrated_third_color_defect.py` compares both literal
compositions. The complete174-by174 defect iszero overGF1000003(X3), so it
supplies no extra source relation. The two actual strict source checks pass;
the terminal diagnostic is separately recorded without inferring a singular
index law. Runtime2.59s, peak394462384bytes, swap growthzero.

`certificate_811_integrated_third_resonances.py` audits zero and infinity at
both actual colors. Their characteristic polynomials have only0/q with
multiplicities70/104 atzero and0/q⁻¹ with multiplicities87/87 atinfinity.
No higher zero-flux or polynomial-flux orders2..16 occur at either fiber.
The frame-pole kernel has dimension12. These finite exact spectra do not
establish a generic degree budget. Runtime0.65s, peak244630608bytes.

`certificate_811_integrated_third_residual_extended.py` adds the12 frame
difference generators, retaining their original lower and regular upper
traces. Six add independent relations: exact rank209 leaves661 of870
residual classes. Base and self kernels arezero. All37410 generator-coordinate
identities and174 target identities replay. The actual ledger is
residual64767+upper957665-lower646577=375855 modulo1000003; the separate born3
box and its true born23 endpoint still contribute624148. No independent
residual-zero condition is imposed. Runtime3.91s, peak367871176bytes, swapzero.

`certificate_811_integrated_third_endpoint_bridge.py` binds the original
source44 atk3=n to the unchanged born3 invariant11. WithY=X2, the two
single-term tail source/top ratios are
`r2=v⁻⁴N⁻⁴*(v²N²-Y)/(qn(v³N²)*(v²N²Y-1))` and
`r3=-v⁶N⁶/qn(v³N²)`. The outside factor is
`c3=-qn(vN)²/qn(v²N²)`, from
`qfac(2n+1)²*H(n,n)/U(n)=-qn(n+1)²/qn(2n+2)`.
The tail quadruple is`c3*[r2*r3,r2,r3,1]`. Each of the ten original incident
volume rows maps its tail quadruple to one of the original born3 rows
0/1/2/4/5/6/7/8/10/11; the four genuine born1 child rows map to its original
created coordinate15. All160 original first-integrand coordinates reconstruct
overQQ and440 actual source44 coordinates replay atn0..3.

The resulting source174 at the third endpoint retains a different real box:
quotient130 is an actual finite k2 integral of rational11-coordinate born3
rows, lower32 is its truek2=0 source value, and terminal12 is its truek2=n
source value. All130 actualn2 quotient endpoint coordinates replay against
that finite box. Original source artifacts/preproduct guards are retained
by hash references and in the binary source artifact; derived bridge guards
are named separately. The endpoint bridge does not justify evaluating an
arbitrary singular third-flux matrix or discarding either face. Runtime3.44s,
peak710051256bytes, swap growthzero.

The seven producers and eight exact artifacts are checkpointed in
`fixtures/8_11_actual_coupled_color_endpoint_checkpoint.json`. The original
born23-to-born3 endpoint map and created fourth source remain unchanged.
Full characteristic-zero target reduction, all-index source/guard proofs,
the final coupled finite-sum certificate and AnnAll remain open.

### Characteristic-zero coupled source and endpoint provenance (2026-10-03)

`certificate_811_integrated_second_source_char0.py` reconstructs the actual
source-only second chart overQQ(v,N,X3), withX2 formal. The zero, self and
linear constraint ranks are22/44/20, with kernel dimensions22/0/24.
Every kernel coordinate and the two-sided pivot inverses and full image
coverage replay exactly. The complete176-class chart has relation rank46,
quotient130, and7744 literal original44 coefficient identities. The unused
self-image rank witness addsN-1 andX3-v² denominators; it is not used in the
actual projection or flux correction. In particular it supplies no guard at
the legaln=0 endpoint. The final projection has only the nine factors
2X3-1,N,v,vN±1,v²N±1,v³N²±1. Full-chart guarded runtime2.59s,
peak280085584bytes, swap growthzero.

`certificate_811_integrated_third_source_char0.py` constructs all130 rows
of the exact third source law, retaining the negative lower32 and positive
terminal12 faces. Every row is an original44 rational identity. All23788
coefficients of the resulting full174 transport specialize literally to
the retained actualn2 rational fiber. The respective maximum numerator and
denominator degree triples in[v,N,X3] are[25,18,5]/[32,20,5] for quotient130,
[31,20,4]/[36,22,5] for lower32 coupling and[39,28,3]/[42,26,4] for
terminal12 coupling. Canonical upper products contract with the actual
terminal embedding before evaluation. Guarded runtime118.84s,
peak1239369648bytes, swap growthzero.

`certificate_811_integrated_third_color_char0.py` constructs the complete
coupled174 color law over the same field. All130 original44 rational
identities and25348 literal actualn2 fiber coefficients replay. The original
first color44 carries the true new-k1 child; the actual newk2=n+1 term is
`B_new(newN²)*E_terminal(newN)*C_terminal(oldN)`. It couples to the full
terminal12 source and retains both original finite k2 faces. The maximum
numerator/denominator degree triples are[68,34,4]/[74,38,4] for quotient130,
[71,36,4]/[76,42,4] for negative lower32, and[83,46,3]/[81,46,3] for actual
upper12. The complete denominator union has21 factors, includingv⁵N²±1
which do not occur in the four-row pilot. The731.77s guarded job finished
without a stop, peak5271720856bytes, swap growthzero. Each completed row was
also retained in a prefix artifact.

`certificate_811_integrated_third_guard_cones.py` retains literal polynomial
factors and exact affine-exponent witnesses for all nine projection guards
on0<=k3<=n and all14 third-transport guards on0<=k3<n. It separates the
frame factor2X3-1 atk3=0 fromk3>=1. Each witness has one nonzero term with
a strict exponent gap and nonnegative gap slopes throughout its integer
cone. These exact arithmetic witnesses preserve every original preproduct
guard and require a separate Lean binding; they do not extend the strict
third law to its singular endpoint.

`certificate_811_integrated_third_endpoint_provenance.py` produces a compact
portable export from the unchanged b8898f36 endpoint bridge. It retains the
original first-basis40 integer fraction pairs, immutable full16 coordinate
map, incident selection0/1/2/4/5/6/7/8/10/11, the four genuine child rows
from original born3 affine coordinate15, and the literal sparse44/32/12
endpoint embeddings and their guards. It also retains the original born3
first basis, primitive and elimination matrices, and original source guards.
All160 endpoint integrand fractions replay by exact integer polynomial cross
products against the original portable source circuits. No opaque source
binding premise or discarded coordinate is introduced. The267474-byte
artifact hasSHA256a53cee1d10bcdcafff885c76139e2ea7b1b8ffaa8c63e382ec6de6dab8a8e73c.

These are characteristic-zero source coefficient identities and arithmetic
guard witnesses. The all-index kernel source bindings, the full coupled raw
target reduction and AnnAll remain open. The original raw order13 operator
and its457100 integer rows remain fixed.

### Exact factored raw target on the actual old third box (2026-10-03)

`certificate_811_integrated_third_target_circuits.py` retains the fixed raw
order13 operator as457100 integer monomials and reverse ordered products of
the exact coupled174 color matrix. The actual physical readout is exactly
one retained quotient coordinate with denominator1; its original44 source
identity replays. Each color step updates the real k2 box and carries both
finite faces and the genuine new-k1/new-k2 terms. No raw content is divided.

Every original fraction is retained together with its signed integer-pair
scale, positive-unit integer denominator factorization, and the original
signed rational denominator unit. Exact primitive factor multiplicities are
retained per unique denominator and in each common denominator envelope.
The projection has9 factors and29 unique denominators, the third index174
has14/784, and color174 has21/2873. Their exact common integer denominator
degree bounds in[v,N,X3] are[28,14,1], [76,46,5], and[156,80,5]. The common
integer units are1. Primitive factors use positive leading coefficients;
oppositely oriented original factors are retained through their signed unit.

The full old-k3-box target is an exact unexpanded integer circuit after the
common Laurent clearingv^1914N^288. Its factored common denominator has
degree bound[8268,1040,65]; every target numerator has degree bounded by
[10989,1408,65] and L1 mass at most the retained720-bit coordinate bounds.
The large common denominators and all cleared matrix/target numerators are
kept as products and sums, without expansion or a single packed scalar.

All522 original rational circuit coefficients at the three actualn2 lattice
points match the previously retained augmented174 target literally. Their
actual contractions394176/311779/669903 sum to375855 modulo1000003. The
separate true born3 k2 box plus its born23 endpoint still contributes624148;
neither part is required to vanish independently. This is an exact finite
readback diagnostic, not a characteristic-zero annihilation lift.

The changed sign-normalized factor envelope and full target replay pass in
70.20s under the default guard, peak2215021280bytes, swap growthzero. Exact
factor-product inventories also retain every original literal denominator
and matrix coordinate assignment for subsequent kernel bindings. The next
missing work is a genuine coupled third flux and born3/born23 cancellation,
with the original endpoint guards and creation sources retained. AnnAll
remains open.

### Actual third endpoint kernel bridge (2026-10-03)

`ThirdEndpointTail811`, `ThirdEndpointSource811`,
`ThirdEndpointRational811` and `ThirdEndpointBinding811` prove the original
44-source endpoint at `k3=n` from actual finite channel sums. The two
forced tail tops retain `qfac(2n+1)`, and the weighted factorial identity
gives `c3*[r2*r3,r2,r3,1]`. The ten original incident groups and the genuine
born1 child map to born3 affine coordinates
`[0,1,2,4,5,6,7,8,10,11,15]`.

The four literal nonzero fractions in the original 44-by11 endpoint matrix
are kernel-bound to that actual source. All endpoint denominator guards
are discharged for every natural `n,k2`, including both remaining-index
faces. The unused internal `X2 != 0` field was removed from the rational
regularity package. The actual source equality requires only `Field`,
`QGeneric` and `k2 <= n`; it has no source-binding or annihilation premise.

The finite theorem preserves the real `k2=0..n` box under any retained row
matrix. The original lower32 selectors and terminal12 selectors are proved
at their true `k2=0` and `k2=n` values, including the genuine affine15 child.
The scoped build and 37 fresh imported headline audits pass with standard
axioms only. Sparse readback confirms all 14 original endpoint polynomials,
all 44 serialized source rows and all 44 lower/terminal fraction comparisons
against the immutable b8898f36 bridge and a53cee1d provenance exports.
The small fixture is `fixtures/8_11_third_endpoint_kernel_checkpoint.json`.

Applying this bridge to the actual coupled source174 still requires the
literal quotient130 moment selectors and their coefficient provenance.
Those rows are selected from four sparse source44 moment families, so their
born3 endpoint can retain the unexpanded product `B130*E44x11`. The coupled
third flux, born3/born23 cancellation and AnnAll remain open; neither the
old-box target nor the new born3 box is required to vanish independently.

### Actual coupled174 endpoint source (2026-10-03)

`ThirdSourceMoments811` retains the exact keep130 ambient selectors and all
four original moment numerator/denominator pairs. The nested coefficient
fractions bind to their literal flat fractions, including the original
quadratic fourth denominator. Their guards hold for every natural `n,k2`
under `QGeneric`; this moment binding needs no transcendence hypothesis.
All eight literal polynomials, all 130 sparse original B rows and all
lower32/terminal12 selectors read back against the exact 929803f3 recipe.

`ThirdCoupledSource811` defines the actual source174 as the real finite
selected130 moments followed by its true lower32 and terminal12 source
values. The lower minus sign remains in the transport coefficient. The
endpoint theorem binds that entire source to the separate born3 `k2=0..n`
box and its two actual faces, retaining the sparse product `B130*E44x11`.
The genuine affine15 child is included. Arbitrary row and matrix contractions
preserve the complete endpoint equality.

The two-module scoped build and 19 fresh imported headline audits pass
with standard axioms only. The final actual174 endpoint theorem requires
only `Field`, `QGeneric` and natural `n`; it introduces no opaque source,
recurrence, annihilation or independent residual-zero premise. The fixture
is `fixtures/8_11_third_coupled_source_kernel_checkpoint.json`.
The original strict third-index and coupled color coefficient laws still
need their kernel binding to this actual174 source. The genuine coupled
flux and born3/born23 cancellation remain open, as does AnnAll.

### Sparse endpoint provenance and actual finite color pilot (2026-10-03)

`certificate_811_integrated_third_endpoint_selected_recipe.py` preserves
the immutable130 selected ambient rows, their original single physical
source44 columns, and the four literal shape fractions. All130 sparse
B rows, four shape products,484 lower/terminal matrix entries and1430
stored actualn2 endpoint product entries replay. The96974-byte portable
recipe has SHA256929803f36cc39ab1e859bb5d35ad228a959a5f0bd307007b0f4303f5365d2e77.
It supplies the exact unexpanded finite endpoint products used by the
actual coupled174 kernel source checkpoint.

`certificate_811_integrated_third_endpoint_orbit.py` retains the exact
simple endpoint-pole indicial equations on the actualn2/n3 rational fibers.
Both strict preimage matrices have full rank174; both joint kernels are
zero. Explicit minor inverses and complete image coverage replay. No
singular endpoint flux is admitted. This excludes only that omitted class
on those two fibers, not all generic fluxes or actual finite-sum relations.

`certificate_811_integrated_third_tail_provenance.py` checks the literal
source44 strict third matrix against eleven identical weighted tails.
All1936 repeated entries,16 original node/leaf product entries and1936
retained characteristic-zero source entries replay. The nine canceled
fraction pairs retain exact factor units/multiplicities, original component
guards and all volume40/born1child4 source selectors. The228064-byte export
has SHA25657ea1590de5ae9cb20db39c9bb96ff3b5db729f4ce438787219921229b10f1aa.
It does not extend the singular strict index law to k3=n.

`certificate_811_integrated_final_color_pilot.py` derives seven actual
finite third-moment color transitions atn2→n3, preserving the original
third flux, negative lower174, canonical upper174 and the true new born3
k2 box with both of its remaining faces. All1218 original rational
coefficients and seven finite sums replay. The original five moment shapes
need a double frame pole under color. The old and next color residues both
have exact rank12 and full image coverage; the entire2088-entry product
of the next residue basis with the old residue is zero. Two tested new
double-frame rows stay in the same12-dimensional residue space, so these
seven rows use870+12=882 old moments. The full882-row closure is not yet
checked. Single-pass specialization reduces guarded runtime from86.36s
to11.33s, with swap growthzero and the original guards retained.

The pilot does not supply a residual recurrence or an annihilation premise.
New born3 forcing still needs its actual old-color source and genuine
born23 endpoint assembly. Complete characteristic-zero finite color
closure, an exact stable submodule containing the fixed raw target,
kernel specialization/initial-source certificates and AnnAll remain open.
The fixed order13 operator and all457100 original integer rows are unchanged.

### Original strict third44 source transport (2026-10-03)

`ThirdSourceTailTransport811` proves the actual third-index law for the ten
finite first-index volume quadruples and the four genuine first-born child
coordinates. It carries the literal incident shapes through the real
`k1=0..n` sums. The child is the original weighted source, so its transport
is derived from the actual node, leaf and edge laws.

`ThirdSourceIndex811` binds that weighted tail to squared-index factors.
`ThirdSourceOriginalConnection811` retains all nine original nonzero tail
fraction pairs in both square and rooted variables, all 25 original
component denominators, and the exact source44 reduced52 selectors
`0..39,48..51`. It kernel-binds the original `I11 tensor tail4` matrix to the
actual source and preserves arbitrary row contraction. Literal readback
matches all 44 retained polynomials, all nine sparse positions and every
original denominator entry against the unchanged 57ea1590 provenance.

The scoped cluster build and 26 fresh imported headline audits pass with
standard axioms only. The actual strict source identity requires only
`Field`, `QGeneric` and `k3<n`, for every natural `k2`. All original component
guards are discharged at those actual indices. The strict interior factor
`N^2-X3` is retained; this proof makes no claim about the singular index
connection at `k3=n`. It needs no opaque source identity, annihilation,
recurrence or independent residual-zero premise. The fixture is
`fixtures/8_11_third_original_strict_source_kernel_checkpoint.json`.

The next coupled174 index binding still needs the original selected-moment
coefficient laws and genuine finite second-index flux. Its born3 endpoint
and true lower32/terminal12 sources are already retained separately.
Coupled color transport, born3/born23 cancellation and AnnAll remain open.

### Actual second-index direct source rows (2026-10-03)

`SecondSourceChild811` proves the genuine born1 child4 second-index law
from its actual negative top summand, positive node and incident edge. The
negative top shift is valid for every natural index, including its true
zero extension. Only the edge ratio uses `k2<n`; its factored scalar keeps
the interior denominator `N^2-X2`.

`SecondSourceDirectVolume811` proves the other 32 direct rows of the actual
finite first-index source. These are the eight original incidents
`[1,2,4,6,7,8,10,11]`, whose first-axis flux is literally zero. The direct
local node/shape identities are carried through the real `k1=0..n` sum.
`SecondSourceDirectBinding811` retains all 14 original numerator/denominator
polynomials for their seven distinct coefficient fractions and binds them
to those actual laws. No source or coefficient identity is an input premise
to the final actual theorem.

All 22 fresh imported headlines pass with standard axioms only. The actual
source laws require only `Field`, `QGeneric` and `k2<n`, for arbitrary natural
`k3`. The final binding build peaks at 1581915528 physical bytes and the
fresh audit at 899274368 bytes; swap growth is zero. Independent literal
readback and exact QQ cross products match all 1584 entries of the original
second44 matrix in these 36 rows, including 108 nonzero entries, against
the unchanged 9bc9300c selected primitive export. The fixture is
`fixtures/8_11_second_source_direct_kernel_checkpoint.json`.

The remaining eight volume rows, original incidents 0 and 5, still require
the genuine finite first-index primitive and rank-four source elimination.
Their literal first-incident flux masks `[0,1]` and `[2]` omit the top-top
component, so the actual first-index endpoint defect must be discharged by
support while preserving each original single future endpoint zero. The
complete source44 second-index law and coupled174 third-index primitive
assembly remain open, as do color/born source cancellation and AnnAll.

### Original selected primitives and bounded color shards (2026-10-03)

`certificate_811_integrated_third_selected_primitive_recipe.py` exports a
four-row characteristic-zero pilot of the original selected130 primitive.
All176 source44 coefficient identities and the actual negative lower32 and
positive terminal12 contractions replay. It retains sparse B row provenance,
original M2_44, rank4 elimination, the invariant44 mask, exact original
fraction pairs and denominator units/multiplicities. Its 1.75MB artifact has
SHA2569bc9300c20193cd8c3ba1b8a6ed77e3bdc7bb74167c56d0c6bfba20a9433805e.
The identity is B_i(qX3)*M3_44=T_i*B+Fl_i(qX2)*M2_44-Fl_i.
The terminal product is contracted before evaluating X2=N².

`certificate_811_integrated_first_k2_recipe.py` isolates original scalar
incidents0/5. All128 physical first-axis flux products replay against their
actual outside tail. Original lifted52 rows0..3/20..23 map to actual volume44
rows0..3/16..19. Other retained first-axis flux rows are literally zero.
The97413-byte recipe has SHA2568e2d19463e56c84cb7a4aa00b662050a220f70dfa496216bf86107667f58f8e1.

`certificate_811_integrated_first_k2_flux_factors.py` proves the three
supported bs=D*c fraction identities, with scalar supports[0,1]/[2]. It
retains original b/bs and all strict preproduct guards, the canceled c
fractions and their regular values at X1=N², and numerator/denominator
factor recipes for all nonzero coefficient13 entries. Component3 is
literally zero before evaluating the actual top-top endpoint defect; no
division through k1=n is used. The68038-byte artifact has
SHA256a34a216b9449668df89ad7ed6236008cb0f983a9b76b1ead97a2231a140391b7.
The actual source44-k2 finite kernel binding is still separate work.

The seven-row finite color pilot needed two additional genuine moment
families in the larger batch: simple-zero moments and a rank12 future-pole
primitive space. The latter retains the double-positive derivative term;
its next-to-old primitive product is exactly zero on the actualn2/n3
fibers. These give a1068-row candidate. The bounded zero/future pilots
replay every actual finite color row, including true old born3 box forcing,
its lower face and strict diagonal born23 terminal assembly.

A stopped unbounded replay logged656 passed rows, but its legacy non-atomic
prefix writer was interrupted after truncation. That serialized prefix is
empty and supplies zero resumable rows. Its log marker is diagnostic only;
`actual_integrated_final_color_moment_interrupted_full_run_diagnostic.json`
preserves the correction. The smaller completed pilot artifacts are intact.

The color producer now writes immutable at-most16-row shards, reads back
each complete literal payload, and atomically commits a SHA-anchored
manifest. Each shared-lane guard child computes at most64 new rows and
exits at its boundary. Two16-row children explicitly validated save/load,
orderly release and resume; the following64-row child completed17.35s.
The checkpoint contains96 valid rows in six nonempty verified shards.
The fixture is `fixtures/8_11_selected_primitives_atomic_color_checkpoint.json`.

This is a finite Fp diagnostic for n2→n3. The complete1068-row batch,
born3 remaining-index forcing closure, characteristic-zero color system,
stable submodule containing the fixed raw target, initial specialization
kernel certificates and AnnAll remain open. All457100 raw rows are fixed.

### Original first-K2 flux through the true first endpoint

`FirstK2Flux811` and `FirstK2FluxBinding811` bind the two retained
nonzero first-axis primitive rows (original incident0/5) to their actual
finite weighted channel flux. The literal b/bs/c numerator/denominator
pairs are retained from export
`actual_integrated_first_k2_two_incident_flux_factors.json`, SHA256
`a34a216b9449668df89ad7ed6236008cb0f983a9b76b1ead97a2231a140391b7`.
An independent decoder matches all twelve original polynomials, plus the
six raw b term5 polynomials from the immutable scalar snapshot.

The divided flux is regular at k1=n. Its incident support is [0,1] for
row0 and [2] for row5, so the actual top-top endpoint defect is zero by
support before any endpoint division. The concrete finite canonical flux
sum equals minus its true lower value; the future flux is literally zero.
No first-interior nonzero premise, source independence, or annihilation
premise enters that actual all-natural finite law. Original raw preproduct
guards remain strict-only; canceled fraction guard proofs do not claim
those raw guards are nonzero at k1=n.

The scoped guarded build and fresh import audit pass all 33 headlines with
only propext, Classical.choice and Quot.sound. Peak guarded build
footprint was 1,729,502,672 bytes with no additional swap. The remaining
eight original volume rows still need coefficient, lower-cancellation and
rank-four actual-source assembly before full source44 k2 transport closes.
The checkpoint fixture is
`fixtures/8_11_first_k2_flux_kernel_checkpoint.json`; AnnAll remains open.

### Complete actual third-color fiber and exact born3 color55

The newly recomputed atomic batch now contains all1068 third moment rows,
67 nonempty immutable shards and185832 original coefficient coordinate
replays. Every shard has a literal save/load readback and pinned SHA; each
shared-lane child computed at most64 rows. The full snapshot is
`actual_integrated_final_color_moment_full_zero_future_n2_shards/snapshot_1068.json`.
The earlier656 logged rows still supplied zero resumable rows; these1068
are the completed new atomic batch, including its independently checked
true born3 boxes, both faces and strict diagonal color folds.

`certificate_811_integrated_first_k2_lower_recipe.py` retains the literal
rank4 generator's five source slots: two actual volume terms at starts28/36,
eliminated incident12, lowerT and true child4. All352 original remaining
M2 entries (rows0..3/16..19),224 generator coordinates and four lower
scalar identities replay overQQ. Original incident0 has a12=0 and
b0(1)+Rneg*b1(1)=0; incident5 has
−b2(1)*positiveTop=a12*literalLower. Here
Rneg=−(v^6*N^4−1)/(v^4*N^2*(v^2*N^2−X2)) and
positiveTop=v^2*(v^6*N^4−1)/(v^2−1), against actualsolverBasisT.
Rank4 substitution retains both volume corrections and
−a12*literalBirth times the real outside K2 tail into actualchild4.
The183176-byte recipe has SHA256
171a3f059a7f9171aea8e3654fcec69477f858adcd9b0578a478f6ae91170339.
Original preproduct guards and first-endpoint support are preserved.

`certificate_811_integrated_born3_second_source_recipe.py` checks the
484 original endpoint coefficient identities
M2_44(v,N,Y,N^2)*E44(v,N,Y)=E44(v,N,v^2*Y)*Kborn3_11(v,N,Y).
The endpoint tail rows are the literal nonzero scalar c3 times I11, so the
actual strict source44 law and actual endpoint source can derive the real
born3 K2 law by injectivity. This is a coefficient computation; the
kernel source law remains separately required. Artifact SHA256
0245915ef425b6e13762a2ee9f0e4b8bc2bea3495f01d03ea052f450eb514f19.

`certificate_811_integrated_born3_final_color_pilot.py` closes all55
born3 moment coefficient rows exactly overQQ(v,N)(Y), retaining weights
1,Y,1/(Y-p),1/(Y-s),1/(Y-s)^2, where p=1/(v^4*N^2),s=1/v^2.
The original double-positive principal image and its derivative primitive
image are exactly zero: no extra born3 future moment is needed.
All primitives, lower rows and combined true diagonal terminal rows are
retained. The4.07MB symbolic artifact has SHA256
7b89a2882e1c9bbbc32ae952cec8865542988921260085b9ecef59f8eef35bb3.
`certificate_811_integrated_born3_color_recipe.py` replays605 coordinates
and exports literal fractions plus1695 distinct denominator products,
with rational units and factor multiplicities. The7.08MB portable JSON
has SHA25603564a1730675c26aec216eb710458bb78ec880d5e2cab0044305f34ff2651e3.
These are exact symbolic coefficient certificates, not kernel-instantiated
source transport or generic denominator proofs.

The same55 chart reduces every1068 actual coupled born3 forcing row in
bounded atomic readback-verified children. Together,
`certificate_811_integrated_augmented_color.py` assembles the genuine1319
state:1068 third moments,174 actual k3=0 source coordinates,55 born3
remaining-index moments,11 born3 lower coordinates and11 real diagonal
terminal coordinates. Its196497 nonzero matrix coefficients replay all
1319 actual n2→n3 coordinates overFp1000003 atv4. The physical coordinate0
changes727874→414887. Every lower, upper, birth and child term remains.
The4.11MB module artifact has SHA256
31f8d670ea48243a8a8a8715a00ed9d8fd6b2208f84de9d1e55953a9400a3201;
its guard peak was479380776 bytes, with zero swap growth. Born3 symbolic
and portable jobs peaked440272096/361841864 bytes respectively.

The source-defined initial vector is concrete: atn0 every moment is its
literal index1 weight times the corresponding genuine singleton source;
both born3 endpoint states equal the actual11 singleton. Root's actual
source initial kernel theorem is separate from the generic frame/future
row-rank and rational starting-specialization obligations.

The complete1319 transition is an exact finite-field diagnostic. The55
born3 coefficient subsystem is independently exact in characteristiczero.
The complete augmented characteristic-zero system, kernel source/moment
instantiation, stable rows containing the fixed raw target, initial
specialization certificates and all-index annihilation remain open.
No box is asserted to vanish independently and all457100 raw rows stay
fixed. Small fixture:
`fixtures/8_11_complete_actual_augmented_color_checkpoint.json`.


## Actual first-K2 lower cancellation and rank-four source reduction

Four Lean modules now bind the original coefficient13 rows0/5 to actual
finite sources and actual first-lower flux. The independent decoder matches
all30 coefficient numerator/denominator polynomials against immutable
first-K2 recipe `8e2d19463e56c84cb7a4aa00b662050a220f70dfa496216bf86107667f58f8e1`.
`FirstK2TensorFlux811.actual_flux_factor` contracts the literal physical flux
against the actual four-vertex tensor state. `FirstK2Lower811.actual_lower_zero`
proves row0 lower flux zero for k2<=n. Its `actual_lower_square` proves row5
negative lower flux equals original a12 times literalLower and the genuine
solverReduced-T tail contraction for k2<n. The scalar lower recipe is
`171a3f059a7f9171aea8e3654fcec69477f858adcd9b0578a478f6ae91170339`.

`FirstK2RankFour811.actual_source_constraint` derives the complete actual
rank-four relation, retaining original volume8 and11, squared-pole volume12,
true lowerT and genuine born1 child. `actual_contracted_elimination` combines
that finite relation with the actual lower flux: the reduced row contains
`a8-a12*gConst`, `a11-a12*gSelf`, and genuine child `-a12*literalBirth`.
No source independence, first-endpoint division, residual-zero, recurrence
or annihilation premise is used. The headline domains are Field+QGeneric;
only the actual second index is strict for the contracted law.

All49 fresh imported headlines use only propext, Classical.choice and
Quot.sound. Fixture `8_11_first_k2_lower_rank4_kernel_checkpoint.json` records
source/code hashes, separate guarded build footprints and the literal
readback. The actual full source44 second transport remains open until the
six original scalar laws are interpreted in the actual incident matrix and
summed through the committed endpoint-safe first flux.


## Actual full source44 strict second transport

The six-module first-K2 interpretation and source assembly now closes
the actual44 second-index source law. `FirstK2IncidentModel811.original_local_row`
interprets all six original scalar laws and their30 literal product terms as
the real incident source, first-index connection, divided flux and coefficient13
row. `FirstK2IncidentActual811.actual_prefix_point` contracts that checked law
with the actual channel states at every natural first index, including k1=n.

`FirstK2RemainingSource811.actual_remaining_k2` sums the actual first-axis
primitive, uses its literal zero top-top defect mask at the upper endpoint,
and applies the committed true lower/rank-four cancellation. It closes
the eight remaining volume rows0..3/16..19, retaining volume8/11 and the
genuine born1 child. `SecondSourceAssembly811.actual_source_k2` then assembles
those8 rows with the32 original direct volume rows and4 actual child rows.
`actual_serialized_k2` carries the same genuine source in its original44
coordinate order. The headline assumptions are Field+QGeneric and k2<n,
with all natural n,k3; no first-index interior, source equation, residual-zero,
recurrence or annihilation premise is added.

All33 fresh imported headlines use only propext, Classical.choice and
Quot.sound. The full source scoped build peaked1160684016 bytes and the
fresh audit978180864 bytes, with zero added swap. Fixture
`fixtures/8_11_source44_second_actual_kernel_checkpoint.json` records all
six source hashes and immutable first-K2/flux/lower provenance. The actual
source44 law is now closed; the remaining original M2 coefficient comparison
and selected130 third-index primitive assembly are separate next bindings.
All-index annihilation remains open.


## Actual augmented raw-target Horner pullback

`certificate_811_integrated_born3_final_color_pilot.py --joined-raw-target`
couples the retained original third residual with the genuine born3 box
and born23 terminal row. Its355 nonzero coefficients occupy all five
actual source blocks; their n2 contractions are64767,353426,321377,994840
and265596, summing to zero inFp1000003 atv4. The unchanged raw457100-row
operator has SHA256519d965781e0b759779bf7441195fb1c772c1f720234c913b773ef84d55c3b41.
The joined artifact has SHA256
33361b83bd7a944eeadac489795c62b757e79454870816c1658e037c00008791.

`certificate_811_integrated_augmented_pullback.py` reduces a single
functional through the genuine1319 source chart, using the immutable
original source/color coefficients and literal third/born3 primitives.
It retains1068 third moments,174 actual k3=0 source coordinates,55 born3
moments,11 born3 lower and11 true diagonal terminal coordinates. A dense
1319-coordinate input independently matches the complete actual n2→n3
matrix and its actual finite-source contraction. This check's artifact
has SHA256cdc44c3c64282a0093bd01dee5c7fa7e11c90953a22cded8deb4c82bca954a15.

Thirteen separate bounded watchdog children now evaluate the fixed raw
14-offset source action by Horner pullback from color15 to2. Every
nonempty color shard is atomically saved and literal save/load verified,
and the shared lane is released between children. The final row has861
nonzero coefficients and contracts to zero on the independently defined
actual n2 source. Its SHA256 is
a1dd97d0b5314ee2c15037b2bea92a7d191978a549190018a1f87e2b4c376a77.
The two nonzero target representatives can differ by genuine finite-sum
relations; neither is asserted to vanish as an independent row.

These are exact finite-field computations. The original full atomic1068
color rows remain durable; the earlier interrupted656-row log still
supplied zero resumable rows. The full characteristic-zero augmented
system, literal kernel source/moment instantiation, stable rows containing
the fixed raw target and regular starting-specialization certificates
remain required. No source equation, residual recurrence, independence
or annihilation premise is introduced. All-index annihilation remains
open. Fixture: `fixtures/8_11_actual_augmented_raw_horner_checkpoint.json`.


## Actual born3 strict second source from endpoint injectivity

`Born3SecondSource811.actual_born3_k2` extracts the actual11 born3 source
transport from the checked true44 second-index law at k3=n. The tail3
rows3,7,...,43 are the nonzero original endpoint scalar c3 times I11.
Upper-triangular positive-tail transport makes these rows depend only
on input tail3, so the finite source identity cancels c3 directly. All
ten born3 volume coordinates and the genuine affine15 child remain.
The headline needs only Field+QGeneric and k2<n, with no source, endpoint
regularity, residual-zero, recurrence or annihilation premise.

Four fresh imported headlines use only propext, Classical.choice and
Quot.sound. The coefficient matrix is explicitly the tail3 slice of the
checked actual source44 transport; equality with the separate33 literal
original born3 coefficients remains a sparse next binding. Fixture
`fixtures/8_11_born3_second_actual_kernel_checkpoint.json` records this
scope, source hash and guarded checks. All-index annihilation stays open.


## Actual original second-lower44 to32 source image

`SecondSourceLower811.actual_lower_source` proves the genuine k2=0
source44 image from the actual negative-channel lower state. Its two
mixed-pole identities and one self-pole identity hold pointwise in the
first index before finite summation. All40 volume coordinates and the
four genuine born1 children remain; the retained32 source coordinates
are the actual original selectors.

`SecondSourceLowerBinding811.actual_original_lower` uses the literal
original44-by32 embedding. All five original fraction pairs from catalog
381..385 are preserved. Independent source decoding matches10 literal
polynomials, all1408 matrix positions (56 nonzero,1352 zero), and32 source
selectors against immutable selected-primitive recipe9bc9300c...3805e,
rejecting61 coefficient/pointer mutations. Both headline assumptions are
only Field+QGeneric with all natural n,k3; no source-image, independently
zero residual, recurrence or annihilation premise is used.

All16 fresh imported headlines use only propext, Classical.choice and
Quot.sound. Fixture `fixtures/8_11_source44_second_lower_kernel_checkpoint.json`
records source/code hashes and watchdog footprints with zero added swap.
The distinct terminal44 to12 image remains open: its pointwise44 to16
image must additionally be constrained by the actual diagonal-color
finite source relation. That coefficient generator is not assumed zero.
Selected130 actual third transport and all-index annihilation remain open.


## Actual original second-terminal44 to16 pointwise source image

`SecondSourceTerminalPoint811` proves the negative and positive middle
terminal-channel ratios from their actual forced summands. The negative
ratio is exactly -v^(-2n-2)*qn(2n+3)*qn(n+k1+1)/qn(n+1-k1);
there is no extra qn(n+1)^2 factor. All natural first indices within the
finite source support, including k1=n, are retained.

`SecondSourceTerminalSource811.actual_terminal_source` proves the actual
k2=n source44 pointwise16 image. Two mixed-pole identities and one
self-pole identity apply to every genuine first-index summand before
finite summation; the positive-middle forced-source relation reduces
all four tail coordinates to two. All40 volume coordinates and the four
actual birth1 children remain. The domain is Field+QGeneric and k3<=n,
including n=0 and the third endpoint k3=n.

`SecondSourceTerminalBinding811.actual_original_terminal_point` binds
that source identity to the literal original44-by16 embedding. All20
original fraction pairs and their denominator factor recipes are kept;
independent readback matches40 original polynomials, all704 matrix
positions (68 nonzero,636 zero), and16 actual retained selectors,
rejecting108 coefficient/pointer mutations. The arbitrary-matrix
contraction headline follows from this actual source equality without
an added source or residual-zero premise.

All34 fresh imported headlines use only propext, Classical.choice and
Quot.sound. The final guarded cluster build peaked2.576GB, the fresh
import909MB, with zero added swap. Fixture
`fixtures/8_11_source44_second_terminal_point_kernel_checkpoint.json`
records exact source/code hashes and the passed checks. The extra finite
first-index constraints needed to reduce16 to the stable12 are still
open; this pointwise image does not assume them. Selected130 actual
third transport and all-index annihilation remain open.


## Genuine source relations and four transported raw targets

The augmented five-block source chart remains1068+174+55+11+11=1319.
`certificate_811_integrated_augmented_source_relations.py` now retains417
actual finite relations at n2,v4,p1000003:215 stored third differences,
174 zero-moment differences,22 born3 differences, and6 pointwise born3
face relations. Every difference retains its original lower and upper
trace; the upper174 is contracted into the real born3 box and both born3
faces. All actual source contractions are zero. The exact relation rank
is307, leaving1012 ambient coordinates. Projecting the joined and Horner
raw target representatives leaves365 nonzero entries each and an8-entry
difference; neither representative is asserted to be an independent zero
row. The417-row projection artifact has SHA256
a691439ba12c9b71c29dfef400bcb9b9f0aa48863fc06a3185b0dc091d9ba9fe.

`certificate_811_integrated_augmented_raw_row_collection.py` computes
U_j(n)=Phi(n)...Phi(n+j-1)R(n+j), with the unchanged457100-row raw
operator SHA519d9657...c3b41. All16 separately guarded color children
are nonempty, atomic, and readback verified. At fixed n2 the four rows
R(2),Phi(2)R(3),...,Phi(2)Phi(3)Phi(4)R(5) all contract to zero on
the actual source. Their projected prefix ranks are1,2,3,4 modulo the
retained genuine relation space; all four projections have365 nonzero
entries. This checked fiber has no closed collection of dimension<=3
modulo these relations. Additional genuine relations and generic row
stability remain separate obligations. The final SOBJ SHA256 is
a0953651994538465efef40a8ea8b2047044b437c97e4ecc24ac72cc41c34413.
Final JSON publication required a native-int repair after the completed
SOBJ had already been saved; recovery read back the frozen shard and
its exact relation projection without recomputing any color child.


## Genuine terminal16 boundary and two exact first primitives

The original row3 upper product shiftedFl*M2*Epoint44-to16 is fully
regular at X2=N^2. All16 pole orders and all4 Hgen multiplier pole orders
are zero. Its exact characteristic-zero decomposition is the retained12
upper representative plus a literal multiplier of Hgen4. Export
`actual_integrated_selected_row3_terminal16_recipe_char0.json` has
SHA256eca1bb12171ec0067d30a0351a187c8a5c9ba4fcc2dea3519e289d706a93e7fe.
Thus the row3 finite identity can retain the already proved actual16
terminal source without requiring the still-open stable12 constraint.
The singular original M2 endpoint is never evaluated separately.

The initial restricted84 first-axis primitive trials found no algebraic
solution. Broadening to all four incident components and imposing actual
lower and child boundary equations found both scalar primitives in the
finite field. The compact degree4 support profiles then solved exactly
over QQ(v,N), not through numerical inference: row0 uses all4 components
and row1 uses components2/3. Both effective first-difference identities,
the negative4-to2 transport bridge, zero actual lower contractions, true
child normalizations, and shifted bs=D*c identities replay exactly.
The canceled c fractions are regular at X1=N^2. The square qn(n+1)^2
belongs to the joint-top/true-child normalization and is absent from the
negative terminal-channel ratio.

Exact primitive SOBJ SHA256:
8f035f0f4370e059e68047ef086a2b0b27ea4110026a7be80252a6840332b1a5.
Portable65-fraction export SHA256:
8abe97bb598374d932212884d4a0a73347fabbe09b93bcae34fb2043b80408a2.
Each original numerator/denominator factor recipe retains rational units
and multiplicities, including the raw strict-interior M/D guards and
separate regular canceled endpoint fractions. The actual finite-source
kernel instantiation of these two primitives, hence stable12, remains
open. No Hgen-zero, independent residual, recurrence or Ann premise is
introduced. The latest full color child peaked2.090GB, exact QQ primitive
search2.576seconds; completed sampled guard runs added no swap.

Fixture `fixtures/8_11_actual_source_relations_terminal_primitives_checkpoint.json`
pins all16 durable children,417 source rows, exact QQ primitives and
regular full16 boundary. The complete1068 atomic color rows remain
distinct from the interrupted656 logged diagnostics, which supplied
zero durable/resumable rows. Full characteristic-zero source/color
assembly, invariant fixed-target rows, source-defined initial target
zeros and singular starting indices remain required. All-index
annihilation is unproved.


## Terminal finite primitives reconcile the raw target representatives

The two exact QQ first primitives now replay on independently evaluated
actual positive and negative channel sums at n2. Two strict first shifts,
the full finite difference sum, its zero lower trace, and the original
true birth1 child normalization are checked explicitly. All11 actual
born3 terminal source coordinates equal this actual first finite source
with its child times one nonzero common source factor. Hgen-zero is not
an input. The two additional genuine rows raise417/rank307 to419/rank309.
The joined and frozen Horner raw targets now have identical projections:
360 nonzero entries each and difference0. The frozen four transported
raw targets still have prefix ranks1,2,3,4. Projection SHA256:
29cbb3d2296c25a4930d21cd6ce568dc47018b3ea2947f90c6d196282a1df550.

The endpoint-safe export retains canceled unweightedPair4=-D*M4. All16
canceled entries are regular at X1=N^2; both literal identities
((-c)*unweightedPair4-b)*Eneg4x2=actualFirstConstraint2 replay there
without evaluating the raw weighted M4 at its pole. The original Hgen4
has no X2/X3 dependence and equals Gscalar2x8 tensor I2 in all64 positions.
Portable71-fraction export SHA256:
0f86b5d1ab0195b1c60bb20293b79edd119caf2c3a31ef5dc59a37c1634c93e4.
All original numerator/denominator factors retain units/multiplicities.
The exact coefficient/source kernel integration remains separate.

Two bounded next-color relation relays test the induction route using
actual finite source identities and the frozen complete Phi2 transition.
The22 born3 differences,6 actual endpoint rows and2 genuine terminal
first rows at n3 have incoming rank30 and transported rank29. Their
pullbacks are already in the existing rank309 space. A further32 actual
third-axis zero-moment differences, including their real174 upper and
born3 box/face contractions, also add no independent rows. All actual
n3 and n2 source contractions remain zero. Joined/Horner projections
and the four-target ranks are unchanged. Relay artifact SHA256 values:
186553cdc7f5a2ea1e187a26b4decde8f698d29436e6c0320a3a0fd30631daf5,
6382531aaf94177f9304dc86e7da9efe5dac17a9c400c07252b289849eca9f34.
These are finite-field calculations, not a generic invariant certificate.

Fixture `fixtures/8_11_actual_terminal_relation_color_relay_checkpoint.json`
records exact QQ cleared coefficients,419 genuine relations, bounded
relays and zero-swap watchdog results. No independently assumed Ann or
residual recurrence is introduced. A concrete generic source/color law,
closed rows containing the unchanged raw action, initial target zeros
and singular-start certificates are still required. AnnAll is open.


## Selected third row3 actual source and genuine faces (kernel checkpoint)

The selected130 row3 is the literal source44 coordinate5. Its two original
third44 fractions bind to actual strict third-index transport for every
natural second index, including its terminal. The original transport row
is independent of X2. All48 original coefficient fractions, catalog IDs
[126,127,128,279..323], raw integer numerator/denominator circuits, sparse
source/flux/transport/lower32/upper12 pointers, shifted X2/X3 circuits, and
exact signed denominator products are retained. Kernel factor proofs
discharge all48 denominators and their X2 shift at arbitrary natural k2
and strict k3<n; the frame/chart factors use proved transcendence, with no
N^2−X2 guard.

The actual lower flux contracts through the proved original44→32 image.
The actual terminal defect contracts through the proved original44→16
image before any singular second-index transport is evaluated. Its six
regular upper16 fractions and the six original contracted-before-evaluation
fraction pairs are retained separately. These source identities use only
Field/QGeneric/strict k3, preserve the true child, and assume no opaque
source shift or independently-zero finite constraint.

Five modules passed scoped default-watchdog builds. A fresh-import audit
checked21 headlines with only propext/Classical.choice/Quot.sound and read
back the actual source/terminal signatures. An independent circuit decoder
matched120 literal polynomials,60 exact denominator products,48 catalog
IDs and262 sparse row positions, rejecting120 coefficient mutations.
The source manifests remain98d53c266e064b65d489c754e1d430cd38f7dab1e0b9271079a75eba2731bd93
and eca1bb12171ec0067d30a0351a187c8a5c9ba4fcc2dea3519e289d706a93e7fe.
Fixture: fixtures/8_11_selected_third_row3_actual_sources_kernel_checkpoint.json.

The pure selected row3 interior44 coefficient identity and the lower32/
canonical16 coefficient comparisons remain a separate kernel obligation.
The actual finite selected-row transport and stable16→12 finite constraints
are not claimed by this checkpoint. The two exact terminal first-axis
primitives will next be instantiated on actual finite sources, including
both real faces and the genuine child. All-index annihilation is unproved.


## Actual terminal first source and genuine endpoints (kernel checkpoint)

The retained terminal16 is now the actual seven finite first-axis volume
sums, in original incident order [0,1,2,4,5,6,7], plus the genuine born1
child, tensored with both actual last-channel states. The pointwise and
serialized source factorizations hold over any field, for every natural
color and third index. The positive-leaf/negative-node unweighted pair
transport holds at every natural first index under QGeneric, including
the old endpoint. The negative terminal embedding is proved on k1<=n.
No weighted first connection is evaluated at its pole.

The real first-lower pair contracts through its actual two-state lower
source. Above the finite first range only the joint-top component remains.
Its actual edge-weighted value is proved to be
−qn(n+1)^2*qn(2n+2) times the genuine first child. An arbitrary coefficient
row therefore contracts to that exact child normalization; neither the
joint-top nor the child is discarded. These endpoint identities use only
Field/QGeneric and cover every natural color, including zero.

Both source modules passed scoped default-watchdog builds; the fresh import
audit checked 11 headlines with only propext/Classical.choice/Quot.sound.
Peak scoped physical footprint was 1,207,182,000 bytes and swap growth 0.
Fixture: fixtures/8_11_terminal_first_actual_source_endpoint_kernel_checkpoint.json.

The original two scalar primitive coefficient comparisons, their complete
guards and their finite telescopes remain separate kernel obligations.
This checkpoint does not assert either terminal finite constraint or
stable16-to12 reduction, a source color closure, or all-index annihilation.


## Actual terminal first finite contractions and cleared transport

An arbitrary row on the actual first source8 now contracts to its seven
real finite volume integrands plus the genuine child. The volume row keeps
the literal original shapes and incident mask. On every k1<=n the actual
negative terminal embedding identifies that row with the two-state first
integrand. Arbitrary tensor rows on the original terminal16 consequently
factor through this same true finite source, including the child.

The actual unweighted four-state transport is bound to the expanded
positive-leaf/negative-node matrix for every natural first index. The
cleared scalar defect D*w(k1+1)+w(k1) is zero for k1<n and equals w(n) at
k1=n. For any coefficient row sequence, its actual finite contraction is
exactly −c(n)[3]*qn(n+1)^2*qn(2n+2) times the genuine child. The endpoint
weighted matrix is never evaluated. No independently zero source or
coefficient identity is assumed in these geometry theorems.

Both modules passed scoped default-watchdog builds. The fresh import
audit checked 12 headlines with standard axioms only; all runs had zero
swap growth. Fixture:
fixtures/8_11_terminal_first_finite_cleared_transport_kernel_checkpoint.json.
The original 71 primitive coefficient comparisons and their complete
all-natural guards remain separate obligations before the two finite
terminal source constraints can be concluded. AnnAll remains open.


## Eight transported raw targets and new genuine lower-face symmetry

The unchanged457100-row raw operator SHA remains
519d965781e0b759779bf7441195fb1c772c1f720234c913b773ef84d55c3b41.
The bounded eight-target collection has completed20 separate color children
from22 to2, each atomically saved and read back. Its rows are
U_j(2)=Phi(2)...Phi(1+j)R(2+j), j=0..7, with all five true source blocks
[1068,174,55,11,11]. The final row collection is
actual_integrated_raw_row_collection_n2_rows8_at_2.sobj,
SHA15a2f90ca4e07f5c948f1266a5275fa58ce8307a2de28d8c0e88f34ec5472e8d.
All eight actual source2 contractions are zero; the base2 row exactly
matches the earlier fixed-operator Horner row. Modulo the frozen419 genuine
relations of rank309, the projected prefix ranks are[1,2,3,4,5,6,7,8] and
each row has360 nonzero coordinates. Thus this checked quotient has not
produced an invariant collection of dimension at most7.

An additional16 next-color linear first-difference primitives were tested
through the full frozen Phi2. They added no relation beyond rank309;
the earlier32 zero-moment relay and30 born/face/terminal relay also had no
rank gain. Those unchanged relays were not repeated.

A genuinely new identity family comes from the actual third lower face.
At k3=0, the positive middle channel equals the positive first leaf;
the negative two-index channel and the edge-weight product are symmetric
under k1/k2. The40 antisymmetric moments use exactly the original first
incident selectors[0,1,2,4,5,6,7,8,10,11] and allowed mixed/self shapes.
Their true finite double boxes vanish by swapping the two finite indices.
The original176 ambient rows are reduced through the immutable second
chart, preserving its actual lower32, canonical full16 terminal, reduced
terminal12 comparison and genuine first-created child. The new source
origin is finite reindexing, not an independently supplied zero relation.

At v=4,prime1000003,n=2, all40 rows passed360 direct point swaps and exact
original quotient/primitive/face readbacks. They add40 independent source
relations:459 total rows,rank349. The actual n=3 family, pulled through the
complete frozen Phi2, adds12 more,rank361, and passes640 direct point swaps.
The n=4 family is independently constructed from the actual first volumes
and real birth1 source, checked against all174 original lower color
coordinates for2-to3 and3-to4, then pulled by those literal174 matrices.
All40 rows pass1000 direct swaps and add no further rank beyond361.
Further unchanged symmetry relays were stopped at this sampled plateau.

The complete projection through symmetry colors2,3,4 has539 retained
source rows,rank361,958 remaining augmented coordinates. The frozen four
and eight raw collections still have prefix ranks1..4 and1..8. Each target
now projects to316 nonzero coordinates, and joined/Horner representatives
remain exactly equal modulo the genuine relations. A support reduction or
sampled relation-orbit plateau does not establish generic target stability.

All computations use the default shared6GiB watchdog. Each raw8 child
completed in roughly21 seconds; symmetry source/color children took at
most12.29 seconds. The n4 profile peak was2,165,148,120 physical-footprint
bytes, with zero added swap. Every retained SOBJ is nonempty, atomically
saved and literal-readback verified. The earlier interrupted656 logged
main-color rows are still diagnostic only; they are distinct from the
subsequently completed1068 durable main rows.

Fixture: fixtures/8_11_raw8_lower_symmetry_checkpoint.json. It pins all20
raw8 children, original source artifacts and each new symmetry shard.
New relation ranks and target orbit checks are finite-field diagnostics.
The exact QQ terminal primitive identities remain separate existing
certificates; their original71 kernel source/geometry binding is now
checkpointed40fc341, while shifted-flux/local-delta/volume coefficients,
all-natural guards and the actual complete finite constraints remain open.
The new generic symmetry coefficient/source bindings, full actual color
transition, target invariant collection, initial values and singular-start
certificates are not concluded. All-index annihilation remains unproved.


## Exact lower symmetry coefficients and closed52 source-relation span

The complete40 lower-face antisymmetric rows now replay overQQ(v,N),
with formal second indexY and original X3=1. Their1760 original44
coefficient identities use the immutable actual176 projection and its
actual second primitive, preserving the first-created child. The lower
contracts through the actual32 embedding. The transported upper is
contracted with the true44→16 matrix before Y=N² is substituted; every
result is regular there. Its difference from the original12 readout is
exactly an explicit multiplier of the originalHgen4. No Hgen-zero premise
was used. The compact original source recipe has138 fractions and91
denominator recipes with exact rational units and multiplicities:
actual_integrated_lower_symmetry_char0_recipe.json,
SHA9ce001413134a3c449707c60e224cbb96cb4f877edce026bdc484f65f8c06e85.
The actual40×174 coefficient matrix has exactQQ rank40 and specializes
entry-for-entry to the previously retained n2 finite-source rows.

Fourteen rows have literally zero second primitive and zero faces. They
give direct equalities between selected130 finite moments at k3=0:
2=10,3=11,6=12,7=13,8=56,9=57,16=30,17=31,24=42,25=43,34=60,35=61,
36=72,37=73. Their source origin is the actual k1/k2 double-box swap,
including the swap of the two positive channel bits and rational shapes.
These direct source identities need no second-index primitive or terminal
constraint. They are rows[2,3,12,13,16,17,28,29,30,31,32,33,34,35]
of the original40-pair catalog. Kernel finite reindexing proofs remain open.

Write H0 for these40 full coupled174 rows, H1=H0(v,v*N)*C174(v,N,1),
and H2=H1(v,v*N)*C174(v,N,1). All80 first/second color row products are
now exactQQ computations using the unchanged original color coefficients.
Their n2 specializations exactly match the independently constructed true
n3/n4 finite sources and previous full color relays. Both[H0;H1] and
[H0;H1;H2] have exactQQ rank52, independently of the old309 relation space.
Thus their standalone rational row span is closed under the original
lower174 color transport; this is a source-relation span, not the raw
target invariant collection.

An explicit52×174 basis B consists of H0 rows0..39 and H1 rows
[0,1,2,3,4,5,6,7,8,9,12,13]. Its52-column pivot has a retained exact
two-sided inverse. The resulting T52 satisfies
B(v,v*N)*C174(v,N,1)=T52(v,N)*B(v,N) in9048 exactQQ coordinates;
the explicit120×52 coverage matrix reconstructs every H0/H1/H2 row in
20880 exactQQ coordinates. The checked witness is
actual_integrated_lower_symmetry_closure52_checked_char0.sobj,
SHAb732f589847281136bf44408901eea14922af0903a5fe95bf764d1feaff95af0.
All source row/column selectors, original transport fingerprints,
inverse, coverage coefficients, and1825 unique denominator factorizations
with units/multiplicities are retained. Their31 distinct factors include
N−1. Consequently this particular rational chart is singular at n=0;
separate original-source/initial handling is required before any all-index
specialization. The finite-source kernel proof, coefficient reflection,
and complete natural guard certificates remain open.

The full witness check took58.03 seconds under the shared default6GiB
guard, peak2,020,592,016 physical-footprint bytes and zero swap growth.
Pivot and inverse stages were independently saved/read back before the
transport/coverage check. All later jobs yielded the lane to the queued
Lean repairs; no memory cap was raised and no heavy job bypassed the guard.
Fixture: fixtures/8_11_exact_lower_symmetry_source_color_checkpoint.json.

The unchanged raw8 target collection remains independent in the checked
quotient after these genuine source relations; its ranks are1..8 and its
projected rows have316 nonzero coordinates. This closed52 source family
does not supply the missing target invariant collection or an Ann premise.
Generic raw target closure, actual complete source transport and all
initial/singular-index obligations still require concrete kernel proofs.
All-index annihilation remains unproved.

## Original terminal first-axis child and lower coefficients

`TerminalFirstChildBinding811.child_binding` identifies both original
scalar child coefficients with the canceled divided flux at the first
endpoint times the actual joint-top quantum normalization. The proof uses
the imported original fraction IDs11/29/68/70 and exact numerator cross
products. Its hypotheses are Field and the original Regular record at
X=N^2; no raw weighted first matrix is evaluated there.

`TerminalFirstLowerBinding811.lower_binding` proves that both original
physical flux rows at X=1 contract to zero against the actual lower4x2
source matrix. Three exact original fraction-pair identities bind the
negative channel ratio before contraction. The hypotheses are Field and
the original Regular record at X=1, with no source-zero premise.

Both new modules reuse the immutable71 imported original circuits; they
introduce no copied polynomial literals. Separate fresh imports verified
both public signatures and printed only propext, Classical.choice and
Quot.sound. All scoped checks used the default shared watchdog, peaked
at1,843,109,904 physical-footprint bytes and added no swap. The checkpoint
fixture is fixtures/8_11_terminal_first_child_lower_original_kernel_checkpoint.json.

The actual first-source contractions and all-natural denominator guards
are already checked separately. The interior shifted-flux/local-delta/
volume coefficient comparisons and the complete two finite constraints
remain open; this child/lower checkpoint does not establish AnnAll.

## Split terminal first-axis four-state difference coefficients

The immutable original71 cleared recipe
`0f86b5d1ab0195b1c60bb20293b79edd119caf2c3a31ef5dc59a37c1634c93e4`
is now replayed through eight separate four-state coordinates
`d4=(-dividedFlux4)*unweightedPair4-physicalFlux4`, followed by the four
two-state comparisons `d4*Eneg4=effectiveIntegrand2`. This is a certificate
representation change; all original operator and source coefficients remain
fixed. Both first scalar rows are retained, including the two literal zero
coordinates of row1. The weighted original pair is never evaluated at the
first endpoint.

The new recipe is
`actual_integrated_terminal_first_difference4_recipe_char0.json`, SHA
`b87870687210acb31b3e343a854c19f6b0a8e6e9964c2a0f5bc3ca507a95f124`.
Its31 reduced fractions preserve exact signed numerator/denominator factors,
rational units and multiplicities. Independent original-pair polynomial
cross multiplication and the nested QQ(v,N)(X1) source calculation agree
in all8+4 coordinates. The largest four-state clearing has690 monomials;
the largest separate two-state embedding clearing has336.

The immutable integer sidecar
`actual_integrated_terminal_first_difference4_common_char0.json`, SHA
`91d67434c797044b14bd9fd8a472af25ebf0b905a607acc943bc4775582a90e1`,
retains71 sparse integer polynomials. It supplies explicit common-denominator
quotients for all signed reduced products and final fractions:38 exact
denominator-times-quotient bindings,26 signed numerator product bindings,
and12 cleared sum identities. Every quotient is integral. Reduced product
numerators already contain the original signs and are summed with plus.
The original71 and new31 fraction catalogs are unchanged by this sidecar.

The separate Python Fraction/dictionary readback reproduced all coefficient
identities and signed factor recipes. It rejected8 difference-coefficient
and12 quotient-coefficient mutations even when their replacement factor
recipes were deliberately kept valid. Both Sage exports ran under the
default shared6GiB watchdog, peaked at202,572,856 and149,668,872 physical
footprint bytes, and added no swap. Fixture:
`fixtures/8_11_terminal_first_difference4_checkpoint.json`.

These exact QQ coefficient certificates still require kernel reflection of
the smaller leaves and actual finite-source telescope assembly. They do not
assume Hgen source zero, close stable terminal12, or prove all-index
annihilation. The raw457100-row operator remains unchanged.

## Q-binomial lower-first pointwise source relation

The closed52 symmetry family occupies only the actual k3=0 lower174 block.
Its all-color source span therefore cannot alone supply the fixed raw
target relation across the1068 moments and genuine born/face sources.
A new family uses the already kernel-proved actual lower readout transform:
first8[0]=g(n)*Z3(n,0), g(n)=(-1)^n*v^(-n^2-2n). The auxiliary source
keeps both this alpha3 finite sum and its true top; its color law is finite
range extension plus the literal top ratio, with no sequence-zero premise.

The three joint8+2 source/color rows have exactQQ(v,N) rank3. Eliminating
only their two genuine alpha3 columns yields the pure pointwise relation

`first8[5] = v^7*N^4*(v^2-1)/((v^4*N^2-1)*(v^6*N^4-1))*first8[7]`.

Coordinate5 is the actual self-pole positive-top/negative-closed first
moment, original incident group6. Coordinate7 is the genuine born{1}
child, original group10. Both the exact three-row elimination and its
rank1 original color transport replay overQQ(v,N). The recipe is
actual_lower_qbinomial_color_first8_char0.json, SHA
bb4fef8133689d87150f683ee7188c5d78a55700b9bddf0f4a755ddfc2c9856f.
Its frozen SOBJ is02beeb9a6598a9e168812a4580f4ce3fbb1143c6abb5dae0d03a74df4c151496.

The independent Python sparse Fraction reader verifies32 original lower44
color/El/outside coefficient comparisons,30 joint relay coordinates,
10 auxiliary-elimination coordinates,8 source eigenrow coordinates, and72
signed fraction factor pairs. Direct actual QQ(v=2) finite self moments
and true child contractions pass n=0..8. All72 denominator polynomials
remain nonzero at N=1. Their13 guard atoms are v,N and positive-power
v^a*N^b plus/minus1; the exponent a+b*n has a>0. Exact multiplicities and
rational units remain in every fraction recipe. The legacy conservative
initial-branch flag in the exact report is a guard obligation, not evidence
of a zero-index pole; actual all-natural kernel guard/source proofs remain
separate.

Tensoring the pointwise row with the four genuine tail coordinates and
lifting it into the six ordinary1068 banks plus actual lower174 yields28
rows in the n2,v4,prime1000003 fiber. All actual source contractions pass.
The four lower174 rows raise the standalone52 specialization to56. The
full frozen361 relation space rises to384, adding23 independent rows.
Unchanged raw8 projections shrink from316 to288 nonzero entries each;
their prefix ranks remain1..8. These rank/projection statements are finite
field diagnostics, not generic target closure.

The exact job took1.295seconds, peak466,339,064 physical-footprint bytes
under the default shared6GiB watchdog, with zero swap growth. Fixture:
fixtures/8_11_lower_qbinomial_pointwise_source_checkpoint.json.
Kernel derivation requires actual normalized lower-first8 color rows0/3
and genuine child row7, the alpha3 sum/top color law, and their outside/tail
factorization. The source relation is not taken as a zero premise. Raw
target closure, all actual transport/source assembly and AnnAll remain open.

## Direct lower-first self-moment telescope

The pinned lower-first color recipe retains only rows0/3/7, original
physical rows0/16/40 on actual k2=0. Its12 distinct four-variable original
fractions cover all132 row entries. Exact El/outside normalization checks
all24 normalized coefficients and seven nonzero occurrences. The alpha3
finite sum, true top, gauge, genuine child U/top2/top-1 product, and every
original specialized denominator factor/unit/multiplicity are retained.
The corrected compact A35 sign is positive. Recipe SHA:
355be246d1f0c648da329ea06eaa4f0d5c8aa5c00f181a91f0d97ed921a6d0b9.
The independent reader checks actual QQ(v=2) color/source laws n=0..8 and
rejects20 coefficient/selector/guard mutations. These samples do not prove
the all-index color source laws.

A smaller route now avoids needing row3 color for the self-moment source
identity. Put j=n+1>0 and
`t(j,k)=(-1)^k*qfac(j+k)*rf(k)*rf(k+1)*rf(j-k)`.
The actual primitive is
`G(j,k)=-qn(k)*qn(k+1)*t(j,k)/(qn(j)*qn(j+1))`.
For0<=k<j its local difference is t(j,k), using
`qn(j+k+1)*qn(j-k)+qn(k)*qn(k+1)=qn(j)*qn(j+1)`.
The genuine endpoints are G(j,0)=0 and G(j,j)=-t(j,j). Therefore the
finite sum has recipe `(-1)^(j-1)*qfac(2*j)/(qfac(j)^2*qn(j+1))`.
No singular weighted first endpoint is evaluated, and no qn(0) is divided.

With J=v^j,W=v^k, the interior integer polynomial certificate is
`(v^2*J^2*W^2-1)*(J^2-W^2)+J^2*(W^2-1)*(v^2*W^2-1)
=W^2*(J^2-1)*(v^2*J^2-1)`; each of its three polynomials has4 monomials.
Recipe actual_lower_first_self_qbinomial_primitive.json SHA:
f10a0290b946cfb0af7ab7a6cf7fc9c63dad2fda743977dc43cdf62bc7369b6c.
The existing kernel negative_weight theorem supplies the actual source
reduction to this finite sum. Its exact normalization reproduces unchanged
`first8[5]=v^7*N^4*(v^2-1)/((v^4*N^2-1)*(v^6*N^4-1))*first8[7]`,
where first8[7] is the genuine lower first-created child with no extra
qn(n+1)^2 factor. The independent reader replays the generic q-integer
identity,78 actual QQ local differences,12 true endpoint pairs, and actual
self/child normalization n=0..11, rejecting8 mutations.

All preparation/replay is lightweight pure Python; no Sage or Lean job
was launched. Fixture: fixtures/8_11_lower_first_self_primitive_checkpoint.json.
The all-natural kernel telescope/source binding and lower32 tail/moment
lifts remain explicit obligations. Prior finite-field rank52->56 and
361->384, projection288 and target prefix ranks1..8 are unchanged diagnostics.
This checkpoint neither assumes source zero nor closes the raw target.
The raw457100-row Ahat SHA remains519d965781e0b759779bf7441195fb1c772c1f720234c913b773ef84d55c3b41;
all-index annihilation remains unproved.

## Original terminal12 recovery coefficient readback

The actual all-natural lower self/child source theorem is now kernel-proved
by the helper's1fc9268 checkpoint, bypassing the unfinished original row3
color law. Its finite-weight/moment lifts and raw target closure remain
separate from that genuine source identity.

An independent lightweight Python Fraction replay now compares the stored
original terminal44x12 image with the kernel-proved canonical recovery.
Original actual_integrated_terminal_constraint.json SHA:
a4f40d477c5be2f0784a8ed574e89a7f4e82ef6c2d9f89a19846357b78a13432.
Its variables remain[v,N,X2,X3]; every X2 exponent in the physical image
is zero, while X3 remains the actual third square. Retained source44
selectors are[4,5,8,9,20,21,24,25,28,29,40,41].

All528 original Et44x12 entries equal the pinned original point44x16
matrix times canonical recovery16x12. All192 canonical recovery entries
also equal the stored elimination matrix. Recovery uses original71
coefficients66..70 at literal X1=1 and unit64=1; the retained first8
coordinates are[1,2,4,5,6,7]. Original Et has96 nonzero entries and432
zeros, point44x16 has68 nonzero entries, and recovery has24. Every original
stored denominator unit/factor multiplicity is retained and multiplied
back independently. Nineteen coefficient/selector mutations are rejected.

The smallest coefficient reflection is scalar11x6 followed by the already
proved positive terminal tail4x2: scalar=terminalIncidentMatrix11x8*
recoveryMatrix8x6. This table has24 nonzero positions and18 distinct
nonzero original fractions; maximum numerator/denominator sizes are11/22
monomials, with at most7 denominator factors. The sparse scalar recipe is
actual_terminal_original_canonical_recovery_scalar_recipe.json SHA
8e1b4f72fcaa2701fc55af520bcdbac3368f24f7d970abb701354c799bcd5d0f.
The complete generic readback is09b42067e65a5a38a3e74fbed2f0d429fae76016e37e2cbf593c50c7f43431cc;
an independent subset reader checks all18 exact pairs and24 scalar positions.
Fixture: fixtures/8_11_terminal_original_canonical_recovery_checkpoint.json.

Root'scc3e85e already proves canonical actual source recovery; these new
exact QQ coefficient comparisons still need original Et kernel reflection
and denominator binding. No Sage/Lean job was launched by this readback,
no source zero premise was assumed, and no raw target coefficient changed.
The fixed457100-row Ahat and all-index annihilation goal remain unchanged;
AnnAll remains open.

## Kernel actual lower-first self-moment source

Five scoped Lean modules now prove the direct finite route:
LowerFirstState811, LowerFirstAlpha811, LowerFirstEndpoint811,
LowerFirstQBinomial811 and LowerFirstSource811. This is the actual k2=0
lower source, distinct from the terminal k2=n first source. Its seven
volume sums keep the original shapes and its last coordinate is the
genuine bornWeight times positive/negative incident tops.

The reciprocal-factorial primitive proves its local difference for every
natural k when j>0, retains the zero and true upper flux, and sums exactly
over k<j. The actual source uses j=n+1, including n=0 without a qn(0)
denominator. Existing negative_weight binds the actual incident product
to the primitive; the checked self-pole factor converts rf(k)^2 into
rf(k)*rf(k+1). Both sign squares and the literal child normalization are
proved in the kernel. The result is
`firstSource8[5]=v^7*N^4*(v^2-1)/((v^4*N^2-1)*(v^6*N^4-1))*firstSource8[7]`.

LowerFirstSource811.actual_lower32_self_child and
actual_lower_family_self_child prove this identity on all four genuine
tail coordinates, including serialized actualLowerFamily32 coordinates
20..23 versus28..31. Their only hypotheses are Field and QGeneric v,
for arbitrary natural n and k3; no third-index bound or transcendence is
needed. An arbitrary four-tail contraction is checked too. The alpha3
auxiliary state has its separate defining finite sum/top color law; no
unproved original color row3 law is used in the self-moment proof.

The final scoped source build passed8904 jobs; all37 fresh imported
headline audits are standard-only. Maximum final build footprint was
1,162,437,008 bytes and fresh audit footprint937,302,976 bytes, with zero
swap growth under the unchanged default watchdog. Fixture:
fixtures/8_11_lower_first_self_kernel_checkpoint.json. This closes the
pointwise lower32 source relation; all1068-bank finite moment lifts and
raw target invariant closure remain separate. No source-zero, Ann,
recurrence or window premise is supplied. Raw Ahat and AnnAll status
remain unchanged.

## Original terminal scalar integer common sums

The original Et scalar11x6 coefficient comparison now has a small exact
integer common-denominator recipe. It preserves all original signed P/G
numerator-denominator pairs rather than clearing repeated inverse products
in one large expression. Its24 nonzero scalar positions use26 signed
products and50 integral denominator quotients. The original recovery is
minus original71 fractions66..70 at literal X1=1, with unit64 for identity
entries. Every common denominator, product denominator and quotient keeps
its exact signed factor unit and factor multiplicities. The73 integer
polynomials have at most30 monomials.

Recipe: actual_terminal_recovery_scalar_common.json SHA
5fc927170b7d67453062d6480478d77c67b69c1c0488557e2b9b660ce5045208.
The separate reader has its own integer parser and polynomial arithmetic.
It checks all26 signed original products,50 denominator-times-quotient
identities,26 cleared product numerators and24 cleared sums against the
pinned18 original target fractions. All42 omitted scalar positions have
empty original product support. Fifty quotient-coefficient mutations and
26 recovery-sign mutations are rejected. Independent readback SHA:
6f98f8e258b3b0d28580ca309b75748f42680f226b86b7aa176f9ef8bddaaf09.

The full original point table's20 raw fraction IDs map to the helper's10
scalar P IDs by[0,2,3,4,8,9,10,14,15,16] in that order; signed-equivalent
original pairs remain separate. Fixture:
fixtures/8_11_terminal_scalar_common_checkpoint.json. No Sage/Lean job
was needed for this integer replay. Kernel reflection of the original
Et table is helper-owned and still separate from this arithmetic result.
No actual source or raw target was modified; all-index Ann remains open.

## Lower-source pullback and bounded larger raw orbit

A pinned original endpoint comparison sends actual lower32 rows20..23
only to born3 lower11 coordinate6 and rows28..31 only to the true affine15
child coordinate10. Each tail uses an identical original fraction pair.
The existing self/child source relation therefore pulls back through the
actual third endpoint. Tail3 is exactly
`-v*(v^2*N^2-1)/((v^2-1)*(v^2*N^2+1))`, with its all-natural guard atoms
retained, including n=0. Recipe2de4c54b330d5e8b5bf24204be598ee210b8161b73ab6fc512bbe2de800be1fe
pins the original bridge and the unchanged self/child coefficient; the
root owns its new kernel source theorem.

The bounded next-color pilot transports the28 actual moment relations
and this born-lower row through the frozen complete Phi2, checking their
actual n2/n3 sources. Adding all30 current/pulled rows leaves rank384
unchanged. The unchanged raw8 target projections still have prefix ranks
1..8 and288 nonzero coordinates each. Atomic pilot SOBJ SHA
df1e24e01a586c3212d95aa4281abbbe8ed135e7b460863b7fc2ceb97a6f83e2;
watchdog peak411239696 bytes, zero swap. These completed no-gain rows are
not being repeated. The finite-field support union is[245,26,12,2,3]
across[1068,174,55,11,11]. Its sampled dependency graph reaches
[634,110,34,10,11] coordinates, with maximum color component78. This
sampled graph is not a generic invariant-submodule certificate.

For the26 nonzero symmetry primitives, all38 unique numerator polynomials
have an exact integral factor(Y-v^2*N^2). Their27 denominator recipes keep
every signed unit and multiplicity; the only Y-dependent denominator atom
is Y to power1. All denominators are regular at that future coefficient
point. Fourteen stored upper12 rows remain nonzero. Sidecar
4cdc0ce4f5a9f350f65a5e8ab71d3369c6447266eda7c2ca3ba6b029e551b421
retains the full16/Hgen/Et provenance. No out-of-box source is evaluated:
the actual weighted primitive still requires regularization and true
top/born matching. A coefficient zero alone does not close that endpoint.

A new rolling producer reuses the completed raw base2..9 rows and adds
only base10..17. Each default-guard child handles one color and at most8
functionals, saves a nonempty shard and immediately reloads its literal
source/flux recipe. The first validated bounded batch stopped orderly at
color25: five durable shards29..25, six active partial streams,23 color
steps remaining and zero completed new raw functionals. The initial
color30-to29 profile took19.8 seconds, peak2055309688 bytes and zero swap.
The16-row rank/stability test is not yet complete at this checkpoint.
Fixture: fixtures/8_11_lower_source_and_raw_orbit_partial_checkpoint.json.
All five actual source blocks, original boundaries and the fixed457100
raw operator remain. Generic target closure and AnnAll remain open.

## Original terminal Et kernel and actual finite-source binding

The unchanged original terminal matrix is now bound in Lean to the actual
finite terminal source. TerminalOriginalScalar811 retains all18 original
scalar fractions and the10 signed point fractions, proves the11×6 product
with the checked8×6 recovery matrix, and leaves rational cores opaque in
the finite matrix assembly. Small integer common-denominator leaves use
solver recipe5fc927170b7d67453062d6480478d77c67b69c1c0488557e2b9b660ce5045208.

TerminalOriginalTensor811 retains all52 original four-variable fraction
pairs and528 literal matrix pointers, including96 nonzero coordinates and
432 zeros. Its coefficient proofs identify this unchanged44×12 table with
the scalar recovery tensored with the actual positive terminal tail. Every
original denominator has a checked signed factor product. The endpoint-safe
coefficient scope is Regular(v,N,1) and v²N²-Z≠0; no weighted connection
is evaluated at a pole.

TerminalOriginalBinding811.actual_original_terminal proves actual source44
at second endpointk2=n equals originalEt acting on the genuine retained
terminal12 for allnatural n,k3 with k3≤n. Its only hypotheses are
Field/QGeneric/Algebraℚ, transcendence of v, and that finite support bound.
The guard is discharged at the actual arguments. The finite first-axis
constraints and their true child are already independently proved; no
source-zero, coefficient-law, recurrence or Ann premise is supplied.
actual_original_contraction gives the same binding for an arbitrary44-row.

All79 owned Lean files reproduce byte-for-byte. Independent decoding checks
233 original polynomial components,80 signed denominator products,20 guard
atoms,682 pointers and all528 positions against the original stored table;
233 coefficient mutations are rejected. Fresh import audit checks253 unique
headlines using only propext/Classical.choice/Quot.sound. All scoped jobs used
the default shared watchdog, with no memory stop or added swap; the76 matched
successful guard runs peaked at2036711864 bytes. Fixture:
fixtures/8_11_terminal_original_Et_kernel_checkpoint.json. The raw order13
target is unchanged and the final all-index annihilation proof remains open.


### Actual regularized future boundary for twelve lower symmetry primitives

LowerSymmetryFutureSource811 factors the actual second edge from all forty
finite first-volume coordinates and the genuine four first-created children,
without dividing their source values. The natural subtraction in edgeWeight
makes its literal value at k2=n+1 nonzero. Cancellation is proved only in the
actual box k2≤n; the regularized edge uses qfac(n+1−k2) and has a nonzero
future value. Its future gauge is exactly (1−v²)*v*(v^n)² and is also nonzero
under QGeneric. No singular second-index matrix is evaluated at k2=n.

LowerSymmetryFuturePrimitive811 retains the34 original signed fraction pairs
and76 original sparse pointers for rows[0,1,4,5,8,9,14,15,18,19,20,21]. Kernel
polynomial proofs bind each original numerator to (Y−v²N²) times its quotient.
Nineteen quotient numerators still vanish at the future; every surviving
coordinate is independently zero by the finite negative or middle closed
channel support. actual_regularized_future_zero therefore proves all twelve
actual future primitive boundaries zero for any Field and natural n,k3,
without a coefficient-law, source-zero or annihilation premise.

Both modules passed their guarded builds and25 fresh imported headline audits
with only propext/Classical.choice/Quot.sound. Independent Lean literal decoding
matches102 polynomials and both76-pointer tables against the three pinned
original artifacts and rejects102 coefficient mutations. Byte regeneration
passes. The three final successful guard runs peak at2029226384 bytes, with
zero added swap. Fixture: fixtures/8_11_lower_symmetry_future_kernel_checkpoint.json.
The original interior coefficient identities and lower32 contraction still
need kernel bindings before these boundaries yield new coupled symmetry rows.
The unchanged raw order13 all-index annihilation theorem remains open.

### Completed raw16 diagnostic and the first physical Horner transition

The extra eight unchanged raw targets now have28 durable guarded color shards
from30 down to2; every saved SOBJ is byte-readback verified. The old completed
base2..9 collection is reused unchanged. At GF(1000003),v=4,n=2, the original
sixteen rows have rank16. Modulo the literal kernel-proved45 source rows their
prefix ranks are still1..16, with822 nonzeros in each projection. Modulo the
larger diagnostic384 source space the ranks are1..9 followed by9 throughrow16,
with288 nonzeros each. This rank9 plateau is a sampled candidate, not a generic
invariant-family certificate; it depends on source relations beyond kernel45.
The frozen final extra8 artifact has SHA1ccf0f51345b854adeac20c81d33e8b6fc2220fa3f3ec95e2aae7d0d1bb3b03c.

The next selected recipe is physical e0, the first raw-Horner seed by linearity
in the original highest-offset coefficient. Independent direct channel sums,
real first-created children and all five actual source blocks replay both
adjacent transitions2→3 and3→4. The values414887 and658721 are nonzero; no source
vanishing is assumed. A separate pure-Python reader rederives5276 source
coordinates and both185-coordinate rational identities with its own arithmetic.
All genuine faces, born boxes and true diagonal top terms remain explicit.

Exact QQ(v,N) reconstruction then proves that both the third primitive and the
combined created-born primitive are empty generically. It retains272 main
moments with weights1,1/(Z-p),1/(Z-1/2),18 born moments with weights1,1/(Y-p),
and11 true diagonal terms, p=1/(v⁴N²). The created endpoint gauge is nonconstant
and is shifted N→vN before evaluation. Bare original bornC11 row0 (nine entries)
and D11 row0 (eleven entries) remain separate. The generic recipe retains129
fractions,119 exact signed denominator products, original firstC44 row0 with
36 entries, and its genuine second-axis primitive with32 entries. Independent
sparse polynomial replay verifies174+11 coordinate identities and the signed
products against pinned originals. Its SHA is2a4a41326cd5c818d0a5349861be2ad3ca4d738de9db27e07d4fdca7de4dd6ff.

This first e0 transition does not need an M174 source premise. Its remaining
actual all-index proof obligations are the original firstC44 comparison,
finite second-index primitive with contracted faces and true new term, and
the actual selected born color/diagonal laws. Final target closure, initial
and singular-index obligations remain open. Guarded jobs peak below2.12GB
with no added swap; raw child27 retained a legitimate−25MiB swap decrease.
Fixture: fixtures/8_11_raw16_physical_e0_selected_checkpoint.json.
The fixed457100-row raw operator SHA519d965781e0b759779bf7441195fb1c772c1f720234c913b773ef84d55c3b41
is unchanged and the all-index annihilation theorem remains unproved.


### Four actual lower symmetry primitive relations

The original rows8,9,20,21 now vanish on actualCoupled174 at its third lower
face k3=0, for every natural n and any Field with QGeneric v. The final
LowerSymmetryFourSource811.actual_coupled_relations has no coefficient-law,
source-zero, transcendence, recurrence or annihilation premise. It uses the
unchanged original quotient130/lower32 fractions and has a literal zero
terminal12 block. These are four new coupled174 relations; the already
assembled full1319 relation library stays45 until their lifted extension is
formally assembled.

The proof first shifts the genuine edge-free channel source, then restores
the regularized weight with qfac(n+1−k2). Its denominator is regular throughout
k2≤n, so the old top is included without evaluating the singular weighted
M2 there. The two active actual source coordinates satisfy the small original
primitive difference. The future endpoint vanishes from actual finite channel
support, with its nonzero edge/gauge retained. Independent double-box symmetry
then swaps both finite indices, and the genuine original lower44×32 embedding
gives the negative lower contraction. The original strict M2 coefficient
comparison is bypassed by this direct actual-source proof.

All seven modules passed bounded guarded checks, and51 fresh imported
headlines use only propext/Classical.choice/Quot.sound. Independent integer
decoding matches12 original signed numerator/denominator polynomials,24
coupled pointers,8 primitive pointers and four source geometries against the
pinned original9ce001...c06e85 ledger;12 coefficient mutations are rejected.
The eight final successful runs peak at1270931904 bytes, with no added swap.
The authorized Source umbrella import passes9893 jobs. Fixture:
fixtures/8_11_lower_symmetry_four_kernel_checkpoint.json. The raw order13
operator is unchanged and its final all-index annihilation theorem remains open.

### Compact original physical first and born color coefficients

Pure-Python integer arithmetic binds all44 original firstC44 row0 coordinates
to the independently kernel-proved actual first source row:32 volume entries,
four genuine child entries and eight literal zeros. The36 signed original
fractions use only three compact coefficients. Each uncanceled original flat
pair equals its compact pair times an exact polynomial quotient, for both
numerator and denominator. The quotients are v^12*N^8*T*MZ,
v^16*N^10*T*MZ and v^7*N^4*T*C*MZ, where T=v^4*N^2-1,
C=v^6*N^4-1 and MZ=v^4*N^2*Z-1. This preserves canceled denominator guards
and supplies six small integer product identities without rational clearing.
The cancellation sidecar SHA is0642c42d18c8a5a67e1941397ac6c8c7833eea7e4468a2c1a3b33e93970be7df.

The original bornC11 physical row has nine nonzero coordinates and two zeros.
Its three unique fractions match outside*v*c0, outside*v*c1 and
outside/qn(2n+3), with the actual first-created child retained. The compact
outside gauge is A*Tplus*J^2*L/(v^15*N^8*T^2*C*P), where A=v^2*N^2-1,
Tplus=v^4*N^2+1,J=v^10*N^4-1,L=v^2*N^2-Y,P=v^4*N^2-Y.
All six original numerator/denominator signed factor products replay exactly.
The five rational factor images of the actual outsideColorRatio replay their
product, including the extra v in the edge color factor. The born recipe SHA
isef24d5bc0f8824546ae450196a42afc72210377162a433728c473d13f379f677.

Separate readers import neither Sage nor their producer and reject ten
intentional coefficient/sign/multiplicity/gauge corruptions across the three
recipes. No heavy computation was launched. Actual finite source color laws
are kernel-proved separately in cf8efbc/d7f14cf; the original literal fraction
bindings, the second-index e0 finite primitive with all contracted faces and
true new term, and the raw target invariant-family certificate remain open.
Fixture: fixtures/8_11_physical_first_born_original_coefficient_checkpoint.json.
The fixed457100-row raw Ahat hash is unchanged; all-index annihilation is unproved.

### Selected physical e0 second-axis obligation schema

The pinned unexpanded schema records the single local44 coefficient identity
Cfirst44=Cq0*B130+F44(v^2*Y)*M2_44-F44(Y). It keeps94 original quotient
coefficients and their one-coordinate B130 selectors,32 original primitive
entries with14 unique nested signed pairs, and86 selected original M2
pointers using21 fractions. The source rows are all40 actual first volumes
plus the genuine child4. The original signed lower32 row has18 entries;
the original upper12 row has eight entries and combines two distinct faces.

The canonical primitive top must contract F(v^2*Y)*M2*Et before evaluating
Y=N^2 and then bind the actual regularized flux endpoint. The genuine new
second face is serializedSource44(v,n+1,n+1,k3)[0], including the true new
first child. The already proved Et source image is at one fixed color; it
does not prove that top identity or the new-color diagonal law. These two
source obligations remain separate in the schema and no Cu source law is
assumed. Existing strict actual k2 transport, true lower source, terminal
image and generic contracted telescope APIs are listed for reuse.

This48074-byte manifest has SHA92d62eaed88dd0d307fea5c397931b74bd70c3f6bfd5b8e44762c9ba4a3d7d8d.
It performs only pinned sparse preparation, no new expanded coefficient
check or heavy computation. The actual selected finite source identity,
raw target closure and all-index annihilation remain open. Fixture:
fixtures/8_11_physical_e0_second_primitive_source_schema_checkpoint.json.

### Actual genuinely created second face, including the first child

Four kernel source modules now bind serializedSource44(v,n+1,n+1,k3)[0]
to the actual old terminal16 source and, through independently proved
terminal recovery, to the actual old retained terminal12 source. Both middle
channels are forced to their actual single top summands. Removing their
factorials leaves a genuine new first box: the old prefix uses retained
first coordinates0,1,3,4 and the new first endpoint uses the true child7.
The selected first row is[a,b,0,a,b,0,0,1/qn(2n+3)], where
a=−(v^6*N^4−1)/(v^5*N^4*(v^2−1)) and b=(v^6*N^4−1)/(v^9*N^6).

The cleared source theorem holds for every natural k3 under Field/QGeneric.
Canceling the independently nonzero actual tail gives the terminal16 readout
for k3≤n. Its compact quantum coefficient equals
−v^(-2)*qn(2n+2)*qn(n+k3+1)/(qn(n+1)*qn(n+2)*qn(n+k3+2)),
and its proved rational profile is
−(v−v^(-1))*(1+v^2*N^2)*(v^2*N^2*X3−1)/
((v^4*N^2−1)*(v^4*N^2*X3−1)). The terminal12 theorem adds
Algebraℚ/Transcendental only through the existing actual terminal recovery.
No source/color/Cu/zero/Ann hypothesis is supplied, and the singular old
weighted M2 is never evaluated. This genuine new-color second face remains
distinct from the canonical same-color primitive top.

All31 fresh imported headlines use only propext, Classical.choice and
Quot.sound. The verified umbrella passed9901jobs. Successful guarded scoped
checks peaked1378838344bytes with zero swap growth. Fixture:
fixtures/8_11_physical_second_created_kernel_checkpoint.json. Original Cu
coefficient comparison, the canonical primitive top source identity, and
final raw order13 all-index annihilation remain open.


### Kernel actual regularized second-future geometry (2026-10-03)

PhysicalSecondPrimitiveTop811 proves the entire regularized future source44
at old color n and second index n+1 from the genuine finite source. Closed
middle channels vanish by actual support. Each surviving top middle channel
gains qn(2n+2), including the true first child; the surviving source columns
are [10,11,14,15,30,31,34,35,38,39,42,43]. The nonzero common factor is
-regularizedGauge(n,n+1)*qn(2n+2)/qn(n+1)^2, with rational profile
N^2*(v^2-1)^2*(1+v^2*N^2)/(v^2*N^2-1). The source identity holds for all
natural n,k3 under Field/QGeneric. Contracting any row through the already
proved literal old Et gives an actual retained terminal12 readout for k3<=n,
with Algebra Q/Transcendental only from that existing Et source binding.

No source/color/zero/Ann hypothesis is supplied, and the singular old M2
endpoint is never evaluated. This is actual regularized future geometry;
the original F quotient and canceled canonical top12 coefficient bindings
remain separate open obligations. The true new-color second face proved
in de65b00 remains distinct. All16 fresh imported headlines use only
propext, Classical.choice and Quot.sound; the verified umbrella passed9906
jobs. Successful guarded checks peaked1388292248bytes with zero swap
growth. Fixture: fixtures/8_11_physical_second_primitive_top_kernel_checkpoint.json.
The unchanged raw order13 all-index annihilation remains open.


### Exact selected second-axis local44 coefficients and kernel pilots00/02 (2026-10-03)

All44 original source-coordinate identities Cfirst44=Cq0*B130+F(v²Y)*M2−F
now have exact QQ(v,N,Y,Z) circuits in17 original fingerprint classes,
with a pinned complete alias manifest and independent sparse arithmetic
readbacks. Original nested F14, Cq94/B selectors and M86 entries remain
unchanged. The manifest records209880120bytes maximum measured solver
footprint, zero measured added swap, and six small unmeasured readers.

New kernel coefficient pilots00 and02 prove their exact original signed
DAG identities by per-node polynomial cancellation and a shared integer
denominator. They discharge every retained original leaf denominator and
nested divide numerator before reduction. Coordinate00 is all-natural;
coordinate02 requires k2<n. Both use Field/QGeneric alone. Literal sums
are elaborated in small exact integer chunks. Independent readback matches
135 rendered polynomials and rejects four coefficient/exponent mutations;
nine generated modules reproduce byte-for-byte. All175 fresh imported
theorem audits use only propext, Classical.choice and Quot.sound. Guarded
kernel checks peak1178028888bytes, fresh audits969196600bytes, swap0.

The separate canonical-top recipe regularizes F by Y−v²N² and contracts
F(v²Y)*M2*Et before specializing Y=N². All12 comparisons and222 signed
shared-denominator products pass independent integer readback; raw M2(n)
is never evaluated. Every original raw coefficient denominator is retained
in the34-coefficient guard sidecar. The failed common-v1 metadata artifact
37dda2b is preserved as diagnostic only: equal rational values had been
deduplicated despite different retained literal denominator pairs. Repaired
v2 e4fbb42 deduplicates exact pairs and passes independent replay. The
canonical primitive top remains distinct from the genuine new-color face.

Only kernel coordinates00/02 are claimed here. The remaining15 classes,
whole44 kernel alias binding, selected original M86→actual serialized source
matrix binding, and TerminalCoefficient12 remain separate obligations.
These exact coefficient checks do not establish an actual coupled color
law or the final unchanged raw order13 annihilation. Fixture:
fixtures/8_11_physical_second_local_00_02_kernel_checkpoint.json.


### Exact terminal12 comparison and selected M86 actual-matrix recipe (2026-10-03)

The12 original terminal coefficient identities now pass exact QQ(v,N,Y,Z):
Cfirst44(N²)*Et=Cq0*B130(N²)*Et+u12−F44(N²)*Et. Independent integer
replay verifies356 original sparse products,36 generic shared-denominator
role sums and12 final signed comparisons, rejecting sign/quotient mutations.
The canonical u12 was contracted and canceled before specialization; raw
M2(n) is never evaluated. The true new-color second face stays separate.
The tiny original eta/Qfuture/Et sidecar retains24 nonzero products with
paired odd columns, exact original Et52 IDs, signed raw denominators and
integer cancellation quotients; independent readback rejects two mutations.

A separate pure-Python literal readback checks all32 F-supported M rows
against the existing actual-source matrix APIs:86 nonzero positions in21
original fraction classes and1322 literal zeros. The original direct7
polynomials and incident table are decoded from Lean; original remaining40
polynomials/selectors and named node/child expressions are checked against
their retained source definitions. Three child/direct aliases and one
remaining pair alias give25 named expressions. Their exact signed polynomial
cross products match the original M86 catalog. The actual source laws are
already proved, but the new selected literal kernel wrapper remains open.
Natural scope is Field/QGeneric with k2<n and any natural k3.

The terminal exporter/common sums/readback peak208618552/202130464/
93471200bytes under the shared guard, with zero added swap. These are exact
coefficient and provenance artifacts, not a kernel TerminalCoefficient12
or complete e0 color proof. No rank expansion or divided raw target was
used; final unchanged Ahat annihilation remains open. Fixture:
fixtures/8_11_physical_second_terminal_selected_M_checkpoint.json.

### Kernel canonical second-primitive top on the actual terminal12 (2026-10-03)

The original signed F future quotients now bind to the independently proved
regularized future source. Six original nested F IDs [3,5,9,10,11,13] retain
their raw coefficient denominators and the exact factor Y−v²N². Their actual
top mask preserves columns [10,11,14,15,30,31,34,35,38,39,42,43], including
the genuine child channels42/43; the F11 future value is literally zero.
Sixteen distinct signed eta/Qfuture/original-Et products and twelve common
sums give the unchanged canonicalTop12, supported at [0,1,4,5,6,7,10,11].

PhysicalSecondPrimitiveTopCoefficients811.actual_canonical_top proves
dot(topQuotientRow at the true future,regularizedSource44(n,n+1,k3)) =
dot(canonicalTop12,actualTerminalFamily12(n,k3)). Its only assumptions are
Field, QGeneric, Algebra Q, Transcendental Q v and k3≤n, including n=0.
All original denominator guards are independently discharged. No source,
coefficient, zero or annihilation premise is supplied; the old singular M2(n)
is never evaluated. The genuine new-color second face remains a separate
source theorem.

Independent literal readback checks112 signed components/products and
rejects59 mutations. Forty new Lean modules retain small opaque polynomial
factors and exact cancellation witnesses; all52 fresh imported headline
audits use only propext, Classical.choice and Quot.sound. The39 successful
guarded checks peak1615322888bytes, with zero added swap. The verified
umbrella passes9962jobs. Full terminal12 coefficient balance, complete e0
color pullback and unchanged raw order13 annihilation remain open. Fixture:
fixtures/8_11_physical_second_primitive_canonical_top_kernel_checkpoint.json.

### Original selected second-index matrix source binding (2026-10-03)

PhysicalSecondSelectedM811 now binds every original M86 entry used by the
selected e0 primitive to the independently proved actual serialized source44
matrix. The literal slice contains32 supported source rows,86 nonzero entries,
1322 literal zeros and21 distinct original fractions. Twenty-five named
expression aliases preserve the original remaining, direct incident, tail-node
and genuine child APIs. Seventy-five signed integer cancellation/factor proofs
and fifty fraction interpretation proofs discharge original denominators
before deriving reduced denominator nonvanishing.

Assembly.actual_selected_matrix_at and actual_selected_source_k2 have only
Field/QGeneric assumptions with natural n,k2,k3 and strict k2<n. They reuse
SecondSourceAssembly.actual_serialized_k2; no source, zero, residual recurrence
or annihilation premise is supplied, and no singular M2(n) is evaluated.
All32 row wrappers and their aggregate passed seventeen bounded default-guard
checks, in pairs of at most two new row modules. The maximum final pair used
2259611248bytes; the fresh imported193-headline audit used809803720bytes.
Every headline has only propext, Classical.choice and Quot.sound, with zero
added swap. Earlier finite-index simplification failures are retained in
diagnostic logs and were repaired by explicit closed source/tail selectors.

Independent Python literal replay checks127 integer polynomials,21 original
pairs,25 named API pointers, all1408 sparse positions, all32 actual group/tail
selectors and the aggregate source map; three coefficient/selector/API
mutations are rejected. All37 generated Lean modules reproduce byte for byte.
The frozen source recipe remains85db4155...bb9d58 and raw Ahat remains
519d9657...b41. This closes the selected M-to-actual-source provenance gap;
remaining local coefficient classes, the full terminal12 coefficient balance,
the e0 color pullback and final all-index raw annihilation remain open.
Fixture: fixtures/8_11_physical_second_selected_M_kernel_checkpoint.json.
