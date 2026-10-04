# Independent adversarial review of proof progress

Reviewer: `/root/proof_progress_adversarial_audit`. Date: 2026-10-04.
Baseline: HEAD `b9093ef1`, plus inspected current working files and computation receipts. This is a read-only mathematics/CS review, with no Lean or Sage jobs, changes to running jobs, or reproduction of broad provenance audits. I inspected the final interfaces and representative actual consumers before reading the previous review. Accepted kernel-check claims below mean that the source statement and recorded accepted checkpoint support that claim; I did not independently rebuild the entire library. I did not trace every historical command, every primitive lift, every generated arithmetic leaf, or all generic q-holonomicity/source-budget proofs, so this is not an exhaustive correctness audit or a total-hours accounting. File references are relative to `/Users/drakezhard/Projects/JonesRec`.

## Verdict

**No: the claim that every attempted step advanced the final proof is not supported.** There is genuine mathematical progress, especially actual finite-source identities and concrete minimality witness bindings. But the work also contains candidate exploration, repeated bookkeeping, and broad formalization ahead of the decisive symbolic certificate. These activities cannot all be described as discharged proof obligations.

The current annihilation argument is mathematically sound and noncircular **as a conditional assembly**. Its concrete certificate has not been supplied. The minimality library also has sound conditional assembly, but full 8_11 minimality and the promised complete generic decision machine are unfinished. I found an additional concrete defect in the fast checker: debugging a subset of orders can produce a full-looking “MINIMAL ... confirmed” verdict.

The justified current statement is: **useful local proof dependencies exist; the central exact closure candidate and its semantic realization remain unresolved. Completion is not yet demonstrated to be inevitable or merely routine computation.** Counting modules, coordinate checks, hashes, or commits obscures this unless each count is attached to a particular consumer and its remaining hypotheses.

## 1. What the final proof really needs

`lean/JonesRec/Holonomic/ProjectedCertificate811.lean:118–129` proves the unchanged stored operator annihilates the actual braid-defined sequence. It takes literal `Data` and seven premises:

| Premise | Meaning and current decisive gap |
| --- | --- |
| `Data` (17–29) | Actual profiles, invariant/pullback/relation rows, coefficients, target selector, and safe start. No concrete complete instance is supplied. |
| `ActualPullback` (40–42) | Selected functionals of the genuine next-color finite source equal selected old-source pullbacks. This includes genuine endpoints and births. Local scalar or matrix identities are ingredients, not this full statement. |
| `CoefficientClosure` (44–46) | An exact identity between selected rows, invariant propagation, and independent relation rows. The generic target-containing identity is still a candidate. |
| `ActualRelations` (48–49) | The exact relation rows used by that certificate annihilate the actual source at every permitted index. The independently proved 45-row bank is real progress, but it is not the externally selected whole bank. |
| `RawReadout` (53–56) | The actual unchanged raw action equals the proposed target row on the genuine source. The operator-to-source normalization is proved; all selected shifted pullback semantics are not. |
| `TargetInclusion` (80–81) | The target row occurs in the invariant family. This should be a simple binding once actual coefficient data are frozen. |
| `InitialInvariants`, `PrefixChecks` (83–88) | Exact starting zeros and the excluded finite prefix. Neither follows from row closure. The actual starting index and therefore the finite check range remain undetermined. |

`lean/ProofDrafts/A811Final.lean:325–369` has eight explicit `sorry` leaves for these data/premises. The final theorem at374–380 depends on them. They are not eight equally sized tasks: coefficient/source semantics and guards dominate; target inclusion and final assembly are comparatively small. No fully instantiated concrete final premise bundle exists in this draft.

The induction is valid: `ProjectedCertificate811.lean:90–113` propagates zero invariants using actual pullbacks, a coefficient identity, independently zero source relations, and initial zeros. No `Ahat J=0` premise is used. Nevertheless, proving a conditional signature with holes does not establish that its coefficient or semantic hypotheses can be satisfied by this candidate.

## 2. Evidence of actual progress versus production and overhead

| Inspected work | Classification, actual consumer, and limit |
| --- | --- |
| `VerifiedSourceRelations811.actual_source_relations45` (78–87) | **Actual source theorem.** Forty-five concrete rows vanish on `ActualMomentSource811.source1319`, independently of annihilation. Directly reusable in `ActualRelations` when the certificate chooses or combines these rows. |
| `ThirdSourceTensorResidue1Coupled811.actual_residue_row` (45–53) | **Actual finite-source equality.** Selected source/boundary contraction equals a nonzero affine inverse-moment expression. This advances source semantics, but it is not itself a zero relation in the final source bank. It still needs the correct remaining source/endpoint binding. |
| `K811Color2FirstAxisIncidentFlat811.actual_flat_flux_transport` (44–52) | **Actual strict-box transport theorem.** Connects the squared-index first incident matrix, including the index factor, to genuine weighted source transport. This is a real dependency of selected finite-sum pullbacks. The `leaf_at`/`node_at` `rfl` aliases alone are normalization bookkeeping, not separate discoveries. |
| `A811StoredSourceAction.braid_action_zero_iff` (32–36) | **Completed action bridge.** Correctly identifies raw annihilation with vanishing of the genuine finite source action. It prevents proving a different operator/sequence, but does not prove zero. |
| `LeadingA0ScalarMatrices/Stage05/Actual.actual_matrix` (20–35) | **Concrete minimality arithmetic progress.** All entries are bound to actual `Phi0 Source.rb 13 2 5` with `Capped ... 6` semantics. Named final consumer is `SysFacts.divs`, `Ore/Sys/System.lean:606–610`. Prefix five is not the required final window. Saturation at cap must never be treated as an exact higher valuation. |
| `SplitOrder3Class5CommonBase/Actual.class_excluded_5` (156–166) | **Concrete class exclusion.** Actual witness matrix, nonsingularity, source coefficients, and side checks exclude this class for `Rop`. It advances the relevant factor-order exclusion after global class coverage and orbit facts are supplied. It is not full `Hrest`. |
| W8 exact output | **Necessary coefficient production for the chosen construction.** Receipt records QQ(v,N), 916 nonzeros, 1,319-coordinate readback at v=4 with N symbolic, and literal serialization replay. This completes one input to raw Ui assembly. It is not a Lean functional pullback theorem or a generic all-index identity proof. |
| Source primitive lifts, elimination histories, saved coefficient identities | **Prerequisites whose relevance depends on actual used support.** Exact rational coefficient identities are useful; they do not by themselves show the corresponding actual finite-sum expression is zero. Formalizing every available direction before knowing the closure support risks unused work. |
| Finite-field nine-row candidate/seven dependencies | **Diagnostic candidate evidence.** Seven times 1,319 correct modular coordinates establish those modular identities. They do not establish characteristic-zero rank nine, source semantics, or annihilation. |
| Hash audits, producer byte replays, controller fixes, umbrella builds | **Proof delivery/engineering.** Selectively necessary to avoid accepting stale or incorrect data; repeated unchanged broad passes do not advance another mathematical premise. Keep them distinct from mathematics in progress reports. |
| Draft interfaces, optional full transport compatibility | **Architecture.** Useful once to settle the target and prevent circular hypotheses. Repeatedly compiling the same conditional assembly or constructing an unnecessary full 1,319-square table does not discharge its missing data. |

This is not a finding that every local theorem lacking a current concrete final caller is worthless. Dependencies can be useful before final assembly. It is a finding that usefulness, necessity for one chosen construction, and actual final premise discharge are different claims.

## 3. The running symbolic closure route is legitimate, but conditional on success

`certificate_811_target_char0_raw_rows.py:50–67,111–127` constructs Ui from the literal order-thirteen raw operator and physical rows. U9 therefore uses W22. `certificate_811_target_char0_source_finish.py:118–158` seeks

`U9 = sum(ci Ui, i<9) + sum(lj Hj)`.

Its finite-field sample chooses a two-column minor; the solve and full remainder check are over QQ(v,N) (128–143). This is sound as untrusted coefficient generation. The original-row replay at161–197 checks all 1,319 coordinates without reusing elimination histories. If successful, this identity can supply a companion family of nine residual shifts, **provided** the actual shift functionals and the used Hj identities are proved. An identity between rational coefficient vectors is not yet an identity between actual finite sums until those bindings are supplied.

I found no omitted affine lower/born contribution in the inspected producer. `certificate_811_integrated_augmented_pullback.py:249–280` retains created boxes, old lower/terminal terms, born reduction, and separate source blocks. `certificate_811_integrated_augmented_source_relations.py:106–122` retains lower174 and coupled born box/lower/upper contributions in its augmented relation. This is positive evidence, not an exhaustive correctness proof of all generated recipes.

**Resource viability is open.** The W7 receipt records 2,654.98 seconds; W8 records 5,852.98 seconds: about 44 versus 98 minutes for the same nonzero count. These two observations do not support an ETA or a claim that W9–W22 will have manageable cost. The recently improved tensor dispatch may help, but future cost is unmeasured. Required work for a chosen candidate can still be strategically expensive. Do not confuse “we know the next input” with “the remaining production is bounded cheaply.”

## 4. Concrete issues and risks that can invalidate completion

1. **Fast checker can overstate partial success — detected defect.** In `aj/mincert_check.py:1082–1084`, passing `--orders` bypasses the full admissible-order coverage test. `all([])` also accepts an empty intersection with admissible orders. At1107, any resulting `ok` prints “MINIMAL ... confirmed.” One checked order, or no checked order, cannot prove full minimality. Separate `requested_orders_passed` from `all_admissible_orders_excluded`; reject unknown selections; never issue the full verdict for a debug subset.

2. **Fast verdict lacks the all-index Ann proof — contract gap.** `mincert_check.py:388–391` checks finitely many raw windows, and `mincert.py:1081,1118–1120` uses these with order exclusions to label the candidate minimal. The user's minimality task permits Ann as an explicit assumption, so this is not evidence of circular Lean logic. It is an unsafe unconditional presentation of a conditional result. A sequence with the same cached prefix and a changed later value passes the same finite-data checks. Reports must say minimality is conditional on the supplied all-index annihilation premise and actual-value bindings.

3. **The generic rank-nine closure may fail.** Rank can drop at a specialization. A nonzero exact remainder or singular selected solve invalidates this certificate candidate. Previously proved local lemmas remain true, but cannot rescue this particular identity.

4. **Strict charts cannot be extended through the old top face.** Residue1 assumes `k3<n` and retains its affine RHS. First-axis transport assumes `k1<n`. `K811Color2FirstAxisOriginalVector811.lean:62–70` correctly keeps the old n and zero faces. Its n+1 zero flux is not a substitute for the old n face. The failed upper theorem is explicitly excluded in the recorded failed gate; it must not become an accepted dependency merely because other theorems in the file printed standard axioms.

5. **Raw/cleared scaling must be applied per shift.** External weights use q=v^-2,Q=N^-2; Lean uses `clearedCoefficient(v²,N²)`. The normalization bridge exists, but Ui at different shifts have different clearing monomials. One common rescaling of all Ui is generally wrong. Bind the exact per-shift factors and accordingly rescale the closure/source weights.

6. **Initial zeros and numerical safe start are real mathematical gates.** `ClearedClosureGuard811.lean:29–38` needs a concrete nonzero polynomial p and `p.natDegree < firstIndex`. It does not determine p or prove initial invariants. Clearing the final denominator can avoid demanding every elimination pivot be nonsingular at every index; original finite-source endpoint guards still need proof.

7. **Eventual exclusion and pointwise rejection must remain distinct.** A single early nonzero residual rejects that operator pointwise, but not its germ or a prefix-repaired operator. `PointwiseMinimal.lean:143–162` proves that multiplying an eventual annihilator by the prefix polynomial preserves E-order and annihilates everywhere. The localization route correctly requires complete germ factor exclusion plus separate AnnAll (`PointwiseMinimalLocalization.lean:100–115`). Throwing away uncorrected factors after an early nonzero sample is incomplete.

8. **Generic checker is not yet a complete arbitrary-input decision procedure.** `mincert.py:1064–1072` and `mincert_check.py:1060–1063` load stored knot A operators/J data. The generator deliberately reports open orders when bounded witness searches or resolutions fail. Generic theorem schemas exist, including arbitrary-dimensional rectangle exclusion (`FactorRectangleMinimality.lean:20–34`), but their completeness/source/germ-exclusion hypotheses remain explicit. A collection of one-dimensional-kernel resolutions is not a proof of termination or full family coverage for every q-holonomic input.

## 5. Stop and continue priorities

**Continue:** the already admitted guarded exact readout/closure/replay chain; the fixed actual A0 final-window proof; repairs of specifically failed necessary semantic theorems. These have named consumers and avoid a new exploratory research branch. Do not kill valid live jobs merely for this review.

**Stop or hold:** further specialized rank probes; new broad source/matrix cohorts before exact closure fixes the used relations; duplicate source elimination/full inverses; full transport-table construction; unchanged broad umbrella/hash/replay cycles; concrete color checking before the requested final pass; new algorithm/tactic frameworks unrelated to a current missing premise. Fix the cheap fast-verdict defect without launching more factor searches.

**Candidate stop conditions:** watchdog stop, failed literal binding/readback, exact nonzero remainder, or singular required selector. Preserve the decisive failure and completed artifacts. No unchanged retry, silent cap increase, or automatic escalation to higher invariant ranks. After a failure, produce a changed mathematical or representation plan before spending another large computation.

The most useful simplifications already fit the current architecture: prove only the used contracted relation combination if it is cheaper than every Hj; assemble selected functionals instead of every matrix entry; use existing packed arithmetic and finite-sum lemmas; clear denominators once at the final coefficient closure. Ordinary simultaneous induction is already sufficient—rewriting it as strong induction will not discharge the hard source or coefficient identities. Formalizing the whole creative-telescoping search algorithm as a tactic is unnecessary for trusting externally generated certificates.

A valid derived recurrence `T(BF)=U(PF)` remains useful **for reduction under the user's allowed PF=0 assumption**; `aj/reduce_window.py:49–95` and `Check/Reduction/Planted.lean:38–50` expose this premise and check the Ore identity. It is not a way to certify an originally guessed P from samples. This distinction should prevent another cycle of deleting useful reduction algebra or relabeling it as presentation-based certification.

## 6. What should count as the next milestones

1. Exact U9 dependency and original-coordinate replay, or a falsifying remainder. This is coefficient-certificate progress, not Ann.
2. Frozen concrete Data with actual profiles, used primitive supports, per-shift normalization, and a specific leading polynomial/safe start.
3. Kernel-checked closure plus actual selected pullbacks and used finite-source relations, including genuine faces. Report exactly which quantified interface premise is now discharged.
4. Final initial/prefix value bindings and application of `assemble_ann_all` or its cleared version.
5. Independently, completed final `SysFacts.divs`, full required class coverage/exclusions, and `Hrest`; then compose with Ann and pointwise localization.

The conditional minimality final consumer `Order10.lean:54–64` still requires Ann, cached values, and Hrest for orders1,2,3,11,12. Individual class exclusions and capped prefix matrices are substantial substeps; their counts are not a percentage of the complete theorem.

The commit/version discipline is appropriate: `CHANGELOG.md:3–17` specifies separate Lean/solver maturity milestones within one shared tag sequence, scoped tested commits, and explicit unfinished work. Latest milestones remain Lean1.34.0/solver1.33.0. Recent scoped commits preserve incremental evidence without falsely releasing the unfinished target. This is good reproducibility, not mathematical evidence of proximity.

## Comparison with the previous review

After my first-pass findings I read `proof_efficiency_independent_review/REVIEW.md`. I agree with its main conclusions about conditional induction, premature broad formalization, retained affine terms, and the decisive exact closure gate. I did not independently rebuild its provenance counts. My additions are the specific subset/vacuous-success verdict defect, the unconditional fast-minimality contract gap, explicit per-shift clearing caution, and the need to treat W7/W8 runtime growth as an unresolved strategic cost. The recommendation to continue the current exact chain is conditional on its stop rules; it should not be paraphrased as a guarantee that this candidate will close the proof.

**Final assessment:** genuine partial proofs, no demonstrated end-to-end completion, and some avoidable work. The next honest progress report should name a newly discharged actual theorem premise or a necessary input produced for a fixed certificate—not another large count of successful files.
