# Cheaper peripheral actions for annihilation certification

The subsequent branch experiments and their fail-fast stopping decisions are recorded in [Categorical branch experiment results](RESULTS.md). The discussion below is the strategy review that motivated those experiments.

The strongest new direction is to compile SkeinA's four-plat traversal into marked ribbon operations and evaluate those operations in a skein-compatible categorical presentation. Changing the projection can help only if it reduces the cost of the entire peripheral and slide family. SnapPy's canonical retriangulation is useful for geometric comparison, but does not directly accelerate the present polygon evaluator. None of these alternatives has yet demonstrated a faster generic quantum certificate.

This review concerns the stored annihilation problem, especially the unfinished large two-bridge computations. It preserves the convention (E f(n)=f(n+1)), (Q f(n)=q^n f(n)), and (EQ=qQE). Peripheral geometric symbols (L,M) below are distinct from these sequence operators and require the existing framing, parameter and Jones-normalization conversion.

## Retain the sufficient proof and change its expensive input

There are two useful acceptance paths.

* The U path constructs a genuine geometric trace and an independent recurrence (P_C C=0). For the stored \(\hat H\), find and check (R\hat H=S P_C). This gives (R(\hat H C)=0). Exact initial residuals and an all-index regularity/nonvanishing argument establish \(\hat H C=0\). Checked Habiro transport and a separate Jones residual argument can then establish the stored A claim. V is unnecessary for this path.
* The full longitude path constructs both peripheral slopes, recovers the oriented semilinear action, and checks the stored A acting on the empty vector is exactly zero. Gluing then gives Jones annihilation under the geometric and normalization premises.

The first path trades V evaluation for residual recurrence and transport work; it has no demonstrated universal time advantage over the second. The second does not require equality of the full peripheral and Jones annihilator ideals. Both require actual generic quantum identities. Classical agreement, finitely many jets and sampled colors cannot replace them. Neither path establishes minimality by itself.

The full builder in `twobridge/certify_knot.sage` regenerates U,V from the Schubert parameters through `le_geometry.peripheral`, adds explicit ordinary core copies, contracts the resulting graph, evaluates the required independent slide closures, and corrects framing. SnapPy's PD and peripheral group words are retained in its geometry record; they are not the instructions consumed by this contraction. Consequently, replacing only that metadata cannot shorten U or V.

## Alternative projections and four-plats

Equivalent two-bridge fractions retain p, hence retain the rank \((p+1)/2\) of the current model. For 8_11 this is 14. A shorter diagram could substantially reduce the cost of constructing the action without lowering this rank.

The relevant object is a marked peripheral diagram together with its attaching curve, slide closures and core insertions. Minimizing the crossing count of the closed knot alone is an insufficient objective. Compare candidate presentations on maximum contraction width, coefficient growth, number of operations, and unreduced y degree across all required columns and slides. A presentation can simplify U while making the slide family more expensive.

Existing isolated experiments already distinguish diagram size from contraction difficulty. The recorded 8_11 compile-only shear comparison reduced Morse events from 486 to 251 and crossings from 463 to 228, while width remained 24. Those numbers concern the recorded geometry and one explicit core circle, not every column. The triangle simplifier also reduced vertices without reducing width or total small-knot time. Repeating these searches unchanged is not a new strategy. See [the measurements](../../aj/data/u_research_20261012/compact_tangle/RESULTS.md) and [their geometric scope](../../aj/data/u_research_20261012/compact_tangle/PROOF_AND_LIMITS.md).

A compact four-plat remains plausible because it organizes crossings into a small local interface. It must retain the peripheral ribbon and closures at that interface. Two ways to make it legitimate are:

1. Produce a replayable relative ribbon isotopy from the existing Lê diagrams, preserving punctures, core placements and slide cuts, with recorded twist changes.
2. Build the knot exterior independently as a marked ribbon categorical construction, identify its actual peripheral embedding, and prove the output supplies the geometric input needed by the acceptance path.

The second route need not reproduce the original polygon movie, but does need its own topological identification. If its basis differs, compare through a checked intertwiner rather than literal matrix equality. For an oriented action (D\sigma), with old coordinates equal to (P) times new coordinates, the new matrix is (P^{-1}D\sigma(P)) and the new vacuum is (P^{-1}v). Ordinary conjugation would omit the coefficient shift.

## What canonical retriangulation can contribute

SnapPy canonically subdivides the Epstein–Penner cells; non-tetrahedral cells can introduce finite vertices. Its verified option certifies the canonical geometric computation. Canonicity is not an optimization guarantee for tetrahedron count, dual-graph width, peripheral curve length, or quantum elimination. Preserve the peripheral marking when comparing triangulations. [SnapPy documentation](https://snappy.computop.org/manifold.html#snappy.Manifold.canonical_retriangulation), [decorated signatures](https://snappy.computop.org/manifold.html#snappy.Manifold.triangulation_isosig).

There are three possible uses here:

* Use the canonical object as an identification reference while searching other triangulations for lower width or shorter marked peripheral paths.
* Extract a different handle decomposition or ribbon presentation, including its attaching curves and peripheral transport, then feed that presentation to a skein evaluator.
* Build a stated-skein cutting/gluing computation directly from the triangulation, retaining its module relations and peripheral insertion.

The first is a geometric comparison tool. The other two require new compilation and algebra. A shorter fundamental-group longitude word is a useful candidate description, but does not encode its ribbon framing and crossings. A Pachner move preserves the manifold; a quantum backend additionally needs compatible local transport of the chosen algebraic presentation and boundary action.

The prior [triangulation audit](../annihilator_shortcuts_20261013/REPORT.md) found no demonstrated performance advantage in switching to quantum gluing-ideal elimination. Its Jones identification and localization obligations remain relevant. A canonical retriangulation does not remove those obligations. Torus knots require a separate control path because this hyperbolic canonical construction is not applicable to them.

The established `/usr/local/bin/sage` launcher sets `PYTHONUSERBASE` to `/Users/drakezhard/Library/SageMath-10-9`, making the installed SnapPy 3.3.2 available. Calling the app's internal `local/bin/sage` directly bypassed that setup and caused an import failure; this was an invocation error, not a missing dependency.

The corrected read-only probe obtained the following diagnostic measurements from `snappy.Manifold(name)` and `canonical_retriangulation()`:

| Knot | Tetrahedra original to canonical | Longitude word letters original to canonical |
|---|---|---|
| 4_1 | 2 to 2 | 8 to 8 |
| 5_2 | 3 to 4 | 11 to 20 |
| 6_1 | 4 to 6 | 16 to 16 |
| 8_11 | 9 to 10 | 43 to 43 |

All eight resulting presentations had two generators and no finite vertices. These results give no simplification advantage for these particular canonical outputs. Fundamental-group word lengths depend on the presentation and simplification choices; neither length nor tetrahedron count measures quantum contraction cost. These runs used `verified=False` and supply no new topological or quantum certificate. The peripheral markings and decorated signatures are recorded in [the receipt](snappy_metrics.json); [the probe](probe_snappy.py) uses the existing launcher and evaluates no skein action.

## A concrete SkeinA categorical compiler

The inspected local SkeinA files provide more than a final longitude string:

* `src/Tangle/Plat.hs` records every crossing's Artin action, strand traversal, caps, bottom relation and meridional longitude correction.
* `src/Tangle/Word.hs` freely reduces group words.
* `src/Tangle/State.hs` evaluates classical commuting Fricke coordinates and Vieta transformations.

Reuse the crossing traversal as a compiler front end. Preserve its operation history before free reduction, and attach ordered ports, strand directions, crossings, cups/caps, marked meridian disks, a peripheral ribbon, and explicit twists. Quantum reduction must occur through justified categorical identities. Merely replacing classical entries by noncommuting symbols does not define the needed action.

Korinman–Murakami provide the useful theoretical bridge: Theorem 1.2 relates quantum representation spaces and stated skein modules; Theorem 8.1 and Corollary 8.2 give a braid-closure presentation for the generic skein module. Crucially, Section 8.2 distinguishes its twisted closure operation from the earlier ordinary-product quantum representation algebra. These modules are not automatically isomorphic. Appendix A gives categorical generators and relations. [Primary paper](https://arxiv.org/html/2211.04252v1).

This supports an independent categorical backend in principle, not a ready-made four-plat algorithm. The braid-closure presentation must be adapted to actual plat cups/caps or the plat must be converted to a braid closure with its markings carried along. Its generic localization must also be reconciled with the sequence regularity required by our checker. The paper's deformation parameter must be converted explicitly to the repository's q=t^-4 convention before comparing coefficients.

Murakami–van der Veen give explicit small word-action matrices and peripheral examples. Their four-element local ribbon basis is not the rank of the knot exterior. The earlier audit's kernel-identification caveat cannot be discharged simply by citing the comparison theorem above: the construction and closure operation must first match. [Primary paper](https://arxiv.org/html/2402.06891v2), [earlier audit](../annihilator_shortcuts_20261013/REPORT.md).

Proposed implementation order:

1. Compile a marked unknot and trefoil, including both peripheral slopes, into local ribbon operations. Check loop, twist, inverse crossing and cap conventions, then compare complete generic outputs with the existing evaluator.
2. Use 4_1 to check all required U,V columns and independent slide closures. Compare full coordinates, or a proved basis intertwiner, together with framing and vacuum data. Small classical or fixed-parameter checks are insufficient acceptance tests.
3. Measure total compilation, relation reduction, polynomial arithmetic, memory and certificate-checking cost. A four-strand drawing can still create growing polynomial support or many fusion channels.
4. Proceed through the existing small-knot control range only after equality and a useful cost reduction are demonstrated. Large knots need no new contraction merely to evaluate the idea.

Reducing after each elementary crossing could control expression growth, but the intermediate tangle modules and the maps between them must be defined. A final knot's slide relation cannot be imposed on every intermediate tangle without proving that the operation respects it.

## A target certificate may avoid full matrices

A further proposed use of the same compiler is to evaluate only the stored target's action on the vacuum, and express that residual as a finite combination of checked closure or slide relations. Such an explicit relation witness is sufficient; computing the entire kernel or proving independence of a complete module basis is unnecessary for annihilation. A proved map sending every used relation to zero in the actual skein module and intertwining the peripheral action and vacuum suffices for this direction; a full presentation isomorphism is stronger than necessary.

This is potentially more economical than reconstructing every U,V column. It is not guaranteed: the target's orbit may span the full module and its polynomial expressions may grow. Share intermediate expressions and request columns only when an exact action needs them; do not assume sparsity or close a guessed low-dimensional subspace. For H, retain the independent geometric trace and the existing residual induction obligations.

## Recommended allocation of effort

Keep the existing acceptance checkers and U-only option. Pursue the marked four-plat categorical compiler first, with the twisted closure operation made explicit. Use SnapPy to compare and identify marked geometry, and consider triangulation-based skein gluing only after a concrete local module model is available. The decision to proceed to a larger knot should depend on complete small-knot generic equality and measured total cost, not on shorter words or fewer tetrahedra alone.

This review adds a research document, a read-only SnapPy probe and its diagnostic receipt. It supplies no new annihilation certificate or quantum speedup measurement and changes no evaluator, checkpoint or production database.
