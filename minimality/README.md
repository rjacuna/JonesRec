# Minimality certification

`python3 -m minimality` orchestrates a persistent Mathematica kernel and the
installed Sage Python exact-arithmetic runtime. E is the forward shift and Q
multiplies a sequence by the q-power of its index. The source lives outside
`aj/`, `skein/`, and `twobridge/` so existing computation manifests remain
unchanged.

```sh
python3 -m minimality certify 3_1 4_1 5_1 5_2 6_1
python3 -m minimality verify /absolute/path/to/exported_certificate.json
sage -python -m unittest minimality.test_minimality -v
```

The five named inputs pin their existing full-longitude annihilation
receipts and operator revisions. Matching repository receipt paths are accepted;
the sequence convention and the certified annihilation starting index must agree.
The optional `verify` command replays annihilation, exact factor/window identities, universal
Casoratian identities, and the complete qHyper searches without using cached
factor-search answers. Sequence anchors are read independently, frozen into
the certificate, and hashed into the task identity. This repeats discovery
using the same backend; it is a reproducibility check, not an independent
proof of that backend's completeness.

Mathematica is loaded once per invocation. Negative searches use `Solutions -> All` and `Quadratics -> True` with the
bundled unmodified public Petkovšek qHyper distribution. Preliminary positive
searches use `Solutions -> 1` and `Quadratics -> False`; warning-bearing
results can supply exactly checked factors but never negative completeness.
The adapter records an explicit runtime class-capture hook without changing
the vendor source, checks each returned ratio by exact Ore division, and
merges rationally equivalent hypergeometric types. This is necessary because
separate returned basis solutions do not describe all combinations within a
factor family. Direct and adjoint families are tested as whole solution
spaces, including families of dimension greater than one.

Use `--package PATH` to supply a compatible qHyper source and `--kernel PATH`
for another WolframKernel executable. The public `apoly` notebooks use the
RISC `ToqHyper` conversion to multiplicative coordinates; the new adapter
constructs the same `y[Q], y[q Q], ...` recurrence directly from structured
coefficient records. It does not treat `ToqHyper` as a factor finder.

Results and samples are content-addressed immutable facts in the separate
`out/minimality/certificates.sqlite` store. JSON exports never overwrite a
conflicting result. `--db PATH` selects an isolated store. Successful
arithmetic facts are reusable; interrupted or incomplete searches are events,
not cached negative certificates. An optional `--timeout SECONDS` or
`--max-degree D` explicitly requests a bounded diagnostic; neither exhaustion
nor timeout establishes exclusion. Defaults impose no time or degree guard.

The general engine computes universal minor vectors modulo primes,
interpolates common rational-function coefficients in q and Q, combines
integer residues with CRT, performs rational reconstruction, and checks the
final common Casoratian identity exactly. Polynomial gauge multiples are
removed before CRT; degree slack cannot silently select a different
normalization. Projections and sample agreement are discovery evidence only.

A cyclic exterior observation allows a complete rational lift and Plücker
check for a fixed scalar ratio. Noncyclic observations and unresolved
parameter families require a complete rational difference-system solver and
remain explicitly open. Dual factors are translated back by the adjoint
identity, checked by exact Ore multiplication, and tested on the original sequence. The
five starting cases only require first-order searches and their adjoints.

A `minimal` result means exact Python/Sage algebra combined with a trusted
complete qHyper or version-bound patched ore_algebra factor search. It is not a Lean certificate. The geometric input scope
of the replayed annihilation certificate is retained. qHyper warnings that
solutions may be missing, unsupported algebraic output, unevaluated results,
worker failures, and incomplete class resolution never produce a minimality
claim. Positive factors can be checked independently; negative completeness
still depends on qHyper or an additional independent exclusion certificate.

Validation on 2026-10-14: 17 Sage tests passed. Actual trefoil and 5_1
certificates passed fresh independent replay. Bounded 30-second qHyper
diagnostics on 4_1, 5_2 and 6_1 returned open; fast completion of those
searches has not been demonstrated. The independent implementation audit is
available in Git history at `2069b067:research/minimality_literature_20261014/IMPLEMENTATION_REVIEW.md`.
The validation receipt and source archives are under `out/minimality/`.

The classical root filter also rejects candidate numerator/denominator pairs
before qHyper builds their polynomial systems. Exact q-1 valuation normalization
provides their q=1 shape; that shape must be proportional to a classical linear
root. Only a provably nonzero rational derivative excludes a pair. Undecided
algebraic cases survive. This pruning has been independently reviewed.

The default `auto` backend first tries a certified q=2 specialization using
the existing ore_algebra 0.5 patch. `--q 3` and `--q 5` select its other supported
values. `--backend ore-specialized` runs only this route; `--backend qhyper`
forces generic Mathematica search. Endpoint valuations and a nonzero sequence
germ are checked. Specialized positive factors produce open results, never
generic reductions. No production search timeout is imposed by default.

The Ore patch now accelerates multiplicative univariate sigma maps and retains
the original implementation for other actions. The minimality coefficient
engine shares exact monomial shifts and polynomial product/remainder checks.
CRT primes descend below Sage's multivariate-GCD limit; incomplete routes
permit the alternative orientation, and failed Mathematica workers restart on
the next search. Both arithmetic sources are included in proof source manifests.

Latest validation: 23 tests pass, the Ore patch's 80-operator stress sample and
existing regressions pass, and live Mathematica worker recovery passes. 4_1
completed without time or degree guards and passed fresh independent replay
using the q=2 transfer proof. Earlier generic qHyper diagnostics remain historical.

The longitude inverse check now computes each semilinear column once, preserving
both inverse identities. The regression checks the pinned 4_1 forward matrix and
exactly twice the rank in column applications; the longitude regression suite
also passes. Proof manifests bind the checker and its longitude/arithmetic
dependencies.

The remaining 5_2 and 6_1 cases completed without time or degree guards using
q=2 and passed fresh independent replay in a separate database. Their minimal
E-orders are 4 and 5, respectively. The q=1 degree constraints leave only
orders {1,3} and {1,4}; complete direct searches exclude order one and checked
adjoint/cofactor arguments exclude the other order. The pair's fresh replay
took 11.70 s including startup and annihilation checks. Final exports are
`out/minimality/5_2_8d9fa187f6043c43.json` and
`out/minimality/6_1_2ee96b986beaf133.json`. Previously checked 3_1, 4_1 and 5_1
certificates are retained. A five-input batch already completed before the
request to skip checked cases arrived; its duplicate exports remain immutable
historical facts, and only the two remaining cases received fresh replay.

For later stored operators without annihilation receipts, an explicitly
conditional run is available:

```sh
python3 -m minimality certify 6_2 --assume-annihilation --backend ore-specialized
```

This pins the `out/qholo/6_2_ahat.json` input into an immutable input snapshot.
The coordinate remains Q f(n)=q^n f(n), with f(n)=J(n+1). All-index
annihilation from index zero is an assumption; the stored finite-window
validation flag is never used as an annihilation certificate. Successful
results have status `conditional-minimal`, `minimality_verified=false`, and
`conditional_minimality_verified=true`. Fresh `verify` automatically retains
the assumption and checks the pinned operator, anchors and factor arguments.
Previously checked unconditional exports are retained under their original
source manifests. The serial continuation begins with 6_2 and skips them.

The serial run records completed searches and independent replays in
`out/minimality/serial_assumed_progress.jsonl`. It also reuses the existing
`aj/mincert.py` modular curvature and degree-bound witness generator when
intermediate orders remain open. Passing modular packets are independently
checked by `aj/mincert_check.py`, compared against the pinned operator, and
copied to content-addressed immutable exports. Finite witness-discovery
budgets only yield open results; unresolved cases fall back to the unbounded
generic route.

As of v1.36.0, the supported serial command uses one complete search with exact
factor and residual checks and a pinned certificate. It skips completed
results. Full discovery replay is optional:

```sh
python3 -m minimality serial
python3 -m minimality serial --replay-discovery
```

Separate modular witness checking is mandatory in both modes. The serial run
finishes those checks before advancing to the next knot. No run is started
automatically by installing or importing the module. The previous batch was
stopped on request; its immutable scripts and completed packets are historical.
