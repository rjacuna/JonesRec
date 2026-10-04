# Independent proof-efficiency review — 2026-10-04

Reviewer: `/root/proof_efficiency_independent_review`. Scope: lightweight source, signatures, producers, notes and selected history; no computations, builds, job changes, or exhaustive audit of generated leaves. The earlier review was checked against code, not accepted as authority.

## Verdict

**“Every step tried advanced the proof” is not defensible.** There is real mathematical progress, but also premature formalization, repeated validation, and diagnostic computations whose successful outcomes did not discharge final premises. The latest strategy is substantially better focused. It still cannot promise success: the order-nine characteristic-zero closure is a candidate, not a consequence of its sampled rank.

There is no circular annihilation assumption in the inspected current induction. There is also no completed concrete all-index annihilation or minimality theorem. Many small completed proofs are useful dependencies; their number does not measure distance to completion.

## Final goals and missing premises

`lean/JonesRec/Holonomic/ProjectedCertificate811.lean:118` proves the actual stored 14-coefficient operator annihilates the actual p811 braid sequence, conditional on literal Data and seven premises: ActualPullback, CoefficientClosure, ActualRelations, RawReadout, TargetInclusion, InitialInvariants, and PrefixChecks. Definitions at lines40–87 show exactly what these mean. The induction at90–113 uses genuine source equalities, coefficient identities and initial zeros, not an assumed target recurrence.

`lean/ProofDrafts/A811Final.lean:325–369` still has eight named sorry leaves for these data/premises. Signature compilation establishes assembly consistency, not a concrete certificate. It is correctly excluded from the verified umbrella.

Minimality is separate. `lean/JonesRec/Ore/Check/K811/Order10.lean:53` (`ann_eq_span_of_remaining`) still needs PointwiseAnn, cached value equalities and Hrest. Hrest covers remaining factor orders1,2,3,11,12. `lean/JonesRec/Ore/Sys/System.lean:606` requires actual irreducibility and Phi0 divisibility facts in addition to witness checks. `no_rightFactor_of_system:632` explicitly consumes these facts. The generic localization theorem `lean/JonesRec/Ore/PointwiseMinimalLocalization.lean:99` transfers complete localized factor exclusion to pointwise minimal E-order only with separate all-index annihilation.

## What actually advances what

| Work | Consumer and classification |
|---|---|
| Actual residue1 finite/coupled relation | Genuine finite-source semantics; reusable inside selected pullbacks/source relations. It proves an affine equality with its RHS retained, not a zero row (`ThirdSourceTensorResidue1Coupled811.lean:45`). |
| Saved phi0 scalar identities and aliases | Necessary saved-matrix coefficient bindings if the final certificate uses these rows. Scalar arithmetic alone is not functional transport. Freeze new large cohorts until exact relation support is known. |
| Color-two interior/upper balances | Components of ActualPullback. Genuine old upper/lower/birth assembly is still needed; separate coefficient and domain lemmas do not imply the full color step. |
| Verified 45 source relations | ActualRelations for that explicit subset, proved independently for actual finite sources (`VerifiedSourceRelations811.lean:81`). They do not certify the full selected239-row external bank. |
| Exact W1–W22 and raw Ui | Required coefficient production for the currently selected order-nine residual closure. Necessary for this construction, not logically necessary for every possible annihilation proof. Each completed row reduces a concrete missing input; none proves Ann by itself. |
| Exact sparse source elimination | A completed algebraic dependency, legitimately reused. Recomputing it or forming a full inverse adds no missing premise. |
| Actual A0 capped prefix matrices | Direct pieces of SysFacts.divs. Stage05/Actual.lean:18 binds every entry to actual Phi0 at prefix5, not a surrogate matrix. Prefix5 is not the final prefix12 divisibility claim. |
| Actual factor-class exclusions | Genuine lower-bound progress when consumed by class coverage and SysFacts. Standalone classes without global hypotheses do not prove full minimality. |
| Monomial/raw operator normalization | Real operator/action bridge (`A811StoredBraidAction.lean:29–48`). It prevents a different operator being certified, but does not imply vanishing. |
| Identical-literal rfl aliases, hash audits, controllers | Provenance or engineering. Necessary selectively, especially for large immutable artifacts; not new mathematical identities. Repeating unchanged broad audits/builds is avoidable overhead. |
| Sampled finite-field closures/ranks | Diagnostic evidence only. Prior work justified a candidate; continuing such probes after selecting the exact gate would not close any premise. |
| Deferred concrete Jones colors | Final finite-value obligations, explicitly postponed by the user. Existing algorithm correctness is reused; computing all colors now would consume the shared lane contrary to priority. |

## Can the running closure chain actually instantiate the proof?

**In principle yes, but only after significant semantic work.** `certificate_811_target_char0_raw_rows.py:108–126` constructs Ui as literal shifted raw operator weights applied to physical W rows. W offsets through22 are needed because U9 uses the order13 operator. A dependency U9 = sum(ci Ui, i<9) + sum(lj Hj) yields a companion invariant family from U0…U8 if their functional shift identities and Hj source relations are proved. This is a genuine constructive route, not circular certification by samples.

`certificate_811_target_char0_source_finish.py:118–158` selects a 2x2 minor using one finite-field sample but solves over QQ(v,N), then checks the entire1319-coordinate identity. The sample is not used as proof of zero. The independent readback at164–202 rebuilds the identity against original raw rows/source rows. These are appropriately strong external coefficient gates, still requiring kernel certificates.

Source production is not simply “each found row is zero.” `certificate_811_integrated_augmented_source_relations.py:117–141` forms full source differences with lower174 and born box/lower/upper contributions retained. This gives a credible route to semantics. I found no dropped affine RHS in these formulas. However their finite-field actual contractions are not the generic source proof; every used original primitive, connection, endpoint and profile must be matched to the Lean sources.

The raw external Ui use q=v^-2, Q=N^-2; Lean RawReadout uses clearedCoefficient(v²,N²). The existing nonzero monomial normalization proves equivalence, but literal row data must be rescaled consistently, including shifted Ui and closure coefficients. This is an explicit remaining integration obligation, not evidence of a wrong operator in completed theorems.

## Concrete risks capable of breaking completion

1. **Candidate rank does not lift.** The QQ(v,N) U9 remainder may be nonzero; sampled rank9 does not bound generic rank. If so, existing local proofs remain true but this certificate fails.
2. **Source bank semantics.** The algebraic identity may use selected Hj not yet proved against actual source1319. A solved kernel of a rational coefficient matrix does not by itself prove the corresponding finite-sum relation.
3. **Endpoints and charts.** Residue1 requires k3<n and has a nonzero inverse-moment RHS. Extending to k3=n or replacing it by zero would be invalid. Current code retains this restriction; this is a latent integration risk, not a detected admitted error. Genuine old n faces and new moving poles require separate treatment; a zero n+1 flux cannot replace the old face.
4. **Initial data are not automatic.** Closure gives homogeneous propagation, not zero initial invariants. Finite-field initial zeros are not rational-function initial identities. With nine residual shifts, the eventual finite check range depends on the actual safe start, not the phrase “30 colors.”
5. **No numerical cutoff yet.** ClearedClosureGuard811.lean:29 is a valid theorem, but needs a concrete nonzero polynomial p. Clear final denominators and guard the final leading scalar; requiring every elimination pivot nonzero at every color is unnecessary.
6. **Eventual versus pointwise.** One early nonzero value cannot reject a germ annihilator. Current Window.lean derives non-eventual-zero from the assumed candidate PointwiseAnn and an independently checked first-order cofactor identity, with c0 nonzero; that is sound under the minimality task's allowed Ann assumption. Polynomial localization can then exclude lower pointwise annihilators. Neither direction supplies the candidate's Ann proof.

The deleted supplied-residual-recurrence detour (commit280b2c70) was valid conditional algebra but did not close presentation-based certification. The present source-pullback route avoids that specific mistake. Reintroducing an unproved PF=0 premise as “the missing computation” would regress.

## Continue, stop, and alternatives

Continue the bounded exact readout/closure chain and the actual finite A0 prefix12 route. These have named final consumers and no mathematical circularity. Keep already running jobs intact. Stop automatic continuation on watchdog86, failed immutable input/binding/readback, singular selected minor, or a nonzero exact closure remainder. Preserve failure coordinates. Do not silently increase caps, rerun unchanged failing work, or extend to ever-higher residual ranks without a new explicit strategy and resource budget.

Hold new large local-source/physical-table cohorts until exact closure identifies used Hj. Stop repeated specialization rank probes, full transport-table construction, duplicate source elimination, unneeded color verification and unchanged umbrella/hash reruns.

The best simplifications are targeted: prove only the contracted Hj combination needed by closure when cheaper than all239 relations; aggregate the raw target/pullback identities before formalizing every unused matrix entry; use the already implemented exact tensor structure and shared packed arithmetic; clear denominators once at the final closure. Direct creative telescoping of the combined target is a possible alternative if this candidate fails, but there is no evidence it is cheaper here. A new speculative telescope search should not replace the current decisive gate on the shared lane.

## Next proof milestones

1. Exact U9 dependency and independent original1319-coordinate replay, or a concrete falsifying remainder.
2. Freeze concrete Data, used relation selectors/primitive supports, raw-to-cleared scaling, and companion selected pullbacks.
3. Kernel-check coefficient closure and derive every used source relation/pullback from actual finite sums and genuine faces. Produce explicit guards and safe starting index.
4. Discharge initial invariant/prefix values at the final verification pass; apply assemble_ann_all.
5. Independently finish actual orbit divisibility/class coverage, join the normalized minimality operator to raw Ann, and apply pointwise localization.

The credible progress metric is which of these mathematical premises is now discharged. Today none of the eight draft leaves is fully instantiated. That does not erase valid local advances, but it prevents any honest claim that completion is guaranteed or that the remaining work is just computation.
