# Independent review: does the work advance the proof?

Reviewer: `/root/independent_proof_value_review`, mathematics and computer science. Date: 2026-10-04. Baseline: `cfd8b7a8`, with the current source and recorded artifacts inspected. This review does not modify implementation, running jobs, umbrella imports, notes, versions, or commits. No Lean/Sage job was run. I inspected the final theorem contracts before reading the previous review, examined all eight recent commits from `52ffe3ed` through `cfd8b7a8`, and traced the new results to consumers. I independently checked 36 direct source/artifact/log pins in the bridge, integration, changed-representation gate, and earlier first-readout endpoints; none mismatched. I did not independently rebuild the library, replay the large rational artifacts, audit every older arithmetic leaf, or reconstruct all historical command time. “Kernel checked” below means the inspected statement is supported by the matching recorded build/axiom evidence, not a new reviewer build.

## Verdict

**No, the literal claim that every attempted step advances the proof is not defensible.** The recent work contains real proofs, a necessary reporting repair, useful exact coefficient production, and resource recovery. It also contains candidate exploration and substantial delivery bookkeeping. These cannot all be counted as discharged mathematical obligations.

The more serious strategic gap is that expensive higher physical-readout coefficients are being extended while the reusable source interpretation beyond the first shift remains unresolved. The coefficients can be internally exact and agree at a specialization while a missing higher-coordinate or boundary interpretation remains wrong. This is a plausible route to a proof, not a proof whose remaining work has become routine computation.

**The conditional induction is sound and noncircular. The concrete 8_11 annihilation theorem and full minimality theorem are still unproved.** None of the recent commits removes one of the eight concrete leaves in the final draft. That does not make the local proofs worthless; it does prevent describing the project as almost closed on the basis of module, coordinate, hash, or commit counts.

## 1. The actual finish line

[ProjectedCertificate811.lean](/Users/drakezhard/Projects/JonesRec/lean/JonesRec/Holonomic/ProjectedCertificate811.lean:118) proves all-index raw annihilation from concrete coefficient data and seven substantive premises. The denominator-cleared variant additionally requires a nonzero leading scalar on the propagation range.

| Obligation | What must actually be supplied |
| --- | --- |
| Concrete `Data` | Literal frame/future profiles, invariant rows, pullback rows, relation rows, coefficients, target selector, and a numerical safe start. |
| `ActualPullback` | Equalities between genuine next-color finite-source contractions and the literal old-source rows, including true boundaries and births. |
| `ClearedCoefficientClosure` | A full characteristic-zero row identity for the chosen invariant family, with its clearing scalar. |
| Leading scalar guard | A concrete polynomial and proof that it is nonzero on every propagation index. |
| `ActualRelations` | The selected source relations, or their exact used combinations, vanish on the actual finite source independently of target annihilation. |
| `RawReadout` | The unchanged fourteen-coefficient operator action equals the actual target contraction; coefficient-vector computation alone is insufficient. |
| `TargetInclusion` | The invariant family contains the exact target, with the correct per-shift normalization. |
| `InitialInvariants` and `PrefixChecks` | Starting zeros and every excluded early index, for the actual sequence. The user has explicitly deferred the numerical kernel checks to the final pass. |

[A811Final.lean](/Users/drakezhard/Projects/JonesRec/lean/ProofDrafts/A811Final.lean:325) still has eight `sorry` leaves for the concrete bundle. The draft remains excluded from the verified umbrella. A `Data` argument is not itself an annihilation assumption, and the generic proof does not assume the conclusion: zero invariants follow by ordinary induction from independently verified transport, closure, source relations, and initial zeros. Nevertheless, `ActualPullback`, `ActualRelations`, and `RawReadout` are large obligations, not harmless interface parameters that have already been discharged.

## 2. What the recent activities really accomplished

| Activity | Classification and exact connection | Limit |
| --- | --- | --- |
| `52ffe3ed`: adversarial review | Independent diagnosis; identified the false full-looking verdict for partial factor-order checks. | The review itself proves no mathematical premise. Repeating its unchanged conclusions is not further proof progress. |
| `3c604866`: verdict repair | Necessary correctness of the fast checker’s contract. `ok` now requires complete admissible-order coverage; debug subsets are explicitly partial; all-index annihilation and actual value bindings remain explicit conditions. | No new factor exclusion or generic factor reconstruction was proved. The lightweight tests mock arithmetic and correctly do not claim to verify certificates. |
| `b8f8802e`: completed W8 | Exact QQ(v,N) coefficient input, retained recipes and literal serialization evidence. A consumer actually exists: raw target assembly uses the physical rows. | W8 is not a Lean theorem about finite sums; its v=4/N-symbolic check is a specialization consistency test, not a proof that the same identity holds generically or on the actual source. Exactness comes from the characteristic-zero algebraic construction, which still needs semantic binding. |
| `c1de8852`: vector/incident proofs | Genuine identities for the actual weighted state. All four first-pair coordinates are retained; the squared-index matrix includes the index factor and the correct leaf/node conventions. These are necessary ingredients for `ActualPullback` and `RawReadout`. | They do not bind the saved complete matrix/basis or assemble a full physical readout. |
| `c1720094`: original vector and minimality join | The repaired original-flux file proves the actual flux difference and strict finite telescope, preserving both old n and zero boundaries. The join reuses already proved raw/normalized coefficient and sequence bridges. | The n+1 zero does not settle the old n face. The join is conditional on the entire source certificate; it supplies plumbing, not new annihilation evidence. |
| `f511dd2e`: W9 failure preservation | Necessary failure accounting. The actual guard stopped the family above the 6 GiB cap, without a completed W9 artifact or resumable born checkpoint. Previous rows remain usable. | This is a resource failure, not a mathematical counterexample; preserving the log is not a new coefficient or proof result. |
| `b665364e`: consuming restoration and stage checkpoints | Meaningful engineering for a named blocked input. The exact row formulas are unchanged; converted input rows and flat products are released sooner, and color/reduction stages can be retained for resume. Small algebra/storage comparisons support equivalence. | No proof of future cap fit, no completed changed W9, no new source theorem. The improvement may be insufficient because the old stop occurred after restoration during later reduction. |
| `cfd8b7a8`: admission record | Honest identification of one changed guarded W9 attempt and unfinished A0 prefix-six checks. | A live process is not a mathematical milestone. |

The inspected new Lean files contain no `sorry`, new axiom, `native_decide`, or `ofReduceBool`. Their accepted endpoint reports list only standard Lean axioms. The raw-to-normalized join is particularly sensible reuse: [ProjectedMinimalityBridge811.lean](/Users/drakezhard/Projects/JonesRec/lean/JonesRec/Holonomic/ProjectedMinimalityBridge811.lean:28) directly composes the existing cleared assembly with [RawOperatorBridge/AllRows.lean](/Users/drakezhard/Projects/JonesRec/lean/JonesRec/Ore/Check/K811/RawOperatorBridge/AllRows.lean:43). It introduces no new coefficient-table or sequence-image assumption.

There is still no concrete caller of `actual_original_finite_flux` outside its module, nor a completed certificate instantiation calling the new minimality join. They are relevant ingredients, currently unassembled. “Proved actual flux telescope” is justified; “proved source closure/readout” is not.

**An important older result must be credited and reused.** Commits `9682ec10` and `3c7bd402` already establish the complete actual first shifted readout. [K811PhysicalFirstReadout1319.actual_physical_sum_one](/Users/drakezhard/Projects/JonesRec/lean/JonesRec/Skein/K811PhysicalFirstReadout1319.lean:43) is unconditional for every n, with genuine born/diagonal contributions and arbitrary frame/future profiles because their coefficients are zero. [K811E0WholeLiteralActual811.actual_whole1319_alias](/Users/drakezhard/Projects/JonesRec/lean/JonesRec/Skein/K811E0WholeLiteralActual811.lean:26) binds the complete saved E0 literal packet to this actual row; `actual_next_jones_saved_e0` then supplies its sequence interpretation. Both are imported by the umbrella, and their matching source/olean/log/guard pins and standard-axiom endpoint logs were inspected. The chain passes through actual color/interior/terminal identities and actual born moment assembly, with no source-zero/Ann premise.

My initial message that no W1 semantic theorem existed was too broad and is withdrawn. A search limited to the Holonomic namespace missed this Skein chain. This is itself a lesson in wasted effort: search existing actual endpoints before proposing another theorem. The explicit coefficient equality between the offset1.sobj artifact used in the later W chain and the E0 JSON literal packet is a separate provenance/binding question; I did not find a completed direct equality in the inspected files. Do not relabel that narrow question as an absent first-readout proof, and do not reprove the first-readout semantics.

## 3. Are W9 and A0 on the critical paths?

### W9: yes for this construction; no guarantee that the construction succeeds

[certificate_811_target_char0_raw_rows.py](/Users/drakezhard/Projects/JonesRec/aj/bench/certificate_811_target_char0_raw_rows.py:114) constructs U_i from W_(i+d), d=0,…,13. Thus U9 uses W22. W9 is necessary for the selected route, but W9 completion will not decide the proposed nine-row closure.

The actual planned identity is

`U9 = Σ(i<9) c_i U_i + Σ_j λ_j H_j`.

[certificate_811_target_char0_source_finish.py](/Users/drakezhard/Projects/JonesRec/aj/bench/certificate_811_target_char0_source_finish.py:118) solves it over QQ(v,N), using a sample only to select a minor, then checks the full rational remainder. Its final original-row replay checks every coordinate without relying on the elimination history. This is a legitimate untrusted certificate producer. A rank drop at the earlier specialization remains a genuine possible failure: generic source-free projection or quotient closure can fail.

I inspected the split pullback path at [certificate_811_integrated_augmented_pullback.py](/Users/drakezhard/Projects/JonesRec/aj/bench/certificate_811_integrated_augmented_pullback.py:247). Created box, old lower/terminal, born reduction, and incoming endpoint blocks are retained. I found no omitted affine contribution there. That is evidence about the inspected producer, not a proof of its source semantics.

During this review, the changed W9 guard still reported a running exact child, approximately 2.58 GB physical footprint and zero additional swap. The log had passed source/color block bindings and was in the color core action. **Do not interrupt, mutate loaded producers, or restart it. Preserve any successful result/checkpoint.** If the guard stops it, change the specific failing representation before another attempt.

### A0: a direct, independent mathematical path

The A0 cohort binds actual orbit products. Prefix six is not a cosmetic table check: [Stage06/Data.lean](/Users/drakezhard/Projects/JonesRec/lean/JonesRec/Ore/Check/K811/LeadingA0ScalarMatrices/Stage06/Data.lean:1) consumes actual source coefficients and previous capped matrix data, eventually supplying all 169 entries of the actual `Phi0` stage.

The precise terminal consumer exists in [factor_811_leading_scalar_matrix_assembly.py](/Users/drakezhard/Projects/JonesRec/aj/factor_811_leading_scalar_matrix_assembly.py:24): at prefix twelve, checked bounds and zero leading scalars yield `Source.pi^6 ∣ Phi0 … 12 i j`, then `actual_orbit_window_division`. That supplies one orbit instance of [SysFacts.divs](/Users/drakezhard/Projects/JonesRec/lean/JonesRec/Ore/Sys/System.lean:606), a genuine hypothesis of the factor-exclusion theorem.

I independently observed 94 receipt files present for the 99-module prefix-six manifest; its final `Actual` source and manifest were absent. Presence alone is not acceptance, but it confirms the cohort is near its next local endpoint. Finish its remaining balances/row and final assembly when W9 releases the lane. Continue this bounded prefix-twelve chain: it is useful independently of whether annihilation closure succeeds. Do not equate cap-six residue bounds with full divisibility before the terminal consumer, or one A0 orbit with all orbit facts/class coverage.

## 4. Downstairs risks that can invalidate completion

1. **The higher coefficient source model may not bind to the actual finite sums.** W0/slot0 and the complete actual saved E0/first shifted readout are proved, as credited above. The generic shifted-readout and Horner consumers still take the remaining actual shift identities as premises. Higher saved matrix/basis aliases, higher-coordinate terms, old/new faces, and frame/future profiles must be proved to be precisely the model used by the producer. The first physical row does not prove full C174 transport or W2 and later rows.

2. **Strict interior identities cannot cross singular old endpoints.** The newly accepted flux theorem has `k1<n`. Its genuine telescope ends at k1=n; the separately proved zero at n+1 cannot remove that term. Lean fields define division by zero, so an algebraic upper-zero statement alone is not a regularized value or evidence that a singular chart describes the true state at that endpoint. The source-state contraction and true face formulas are required.

3. **Source relations might be coefficient relations without functional truth.** Exact lifted primitive directions do not automatically supply `ActualRelations`. Only the selected H_j, or their used contracted combination, need proving, but their finite boundaries must be included. Never replace this by the target’s vanishing assertion.

4. **Raw versus cleared shifts need their exact monomial factors.** External raw weights use q=v^-2 and Q=N^-2; Lean’s finite action uses cleared coefficients. Different U_i shifts have different clearing monomials. A single common rescaling of all rows can silently prove a different closure. The existing raw/normalized bridge is q^140 only; it does not settle this per-shift source normalization.

5. **The finite cutoff and initial zeros are unknown until the concrete leading polynomial exists.** [ClearedClosureGuard811.lean](/Users/drakezhard/Projects/JonesRec/lean/JonesRec/Holonomic/ClearedClosureGuard811.lean:18) requires a nonzero p and the outer v-degree bound. It does not produce p or its degree. Even successful coefficient closure still needs initial/prefix zeros and source-chart guards. The required finite range might be expensive; no credible numerical cutoff or completion ETA follows from the inspected artifacts.

6. **Minimality still has complete-coverage obligations.** [Order10.ann_eq_span_of_remaining](/Users/drakezhard/Projects/JonesRec/lean/JonesRec/Ore/Check/K811/Order10.lean:54) retains orders 1,2,3,11,12, alongside AnnAll and actual sequence-value bindings. Its conclusion concerns germs. An early nonzero residual does not reject an eventually vanishing factor; prefix corrections by Q−q^i preserve E-order. A pointwise search must include this issue before it can claim exhaustive rejection.

7. **The user’s complete generic minimality machine is not delivered by these commits.** The fast checker still has knot-file inputs and requires `kind == A`; reconstruction and class-witness infrastructure exists, but these recent changes repair reporting and instantiate 8_11 arithmetic. They do not complete arbitrary-sequence input, generic exhaustive CRT factor search, pointwise repair coverage, and one integrated kernel-only decision procedure.

There is no evidence here that already checked Lean statements become false. A failed alias/face/closure would instead show that they do not imply the intended final statement for this candidate. That distinction matters: locally true lemmas can be stranded behind a wrong computational model.

## 5. Ranked execution recommendation

1. **Finish the already live changed W9 attempt once, under the default guard.** Completion criterion: a literal-replayed characteristic-zero row and retained recipe, with a successful guard status; or a preserved precise failure/stage checkpoint. Do not call either a source theorem or closure proof.

2. **Finish the near-complete A0 prefix-six gate, then its fixed terminal prefix-twelve chain.** Completion criterion: checked `Stage12.Actual.actual_orbit_window_division` with actual operator bindings and standard axioms, then attach it to the exact `SysFacts.divs` orbit. This is a bounded independent path. No repeated full-cohort hashing after unchanged receipts have already been accepted.

3. **Reuse the complete first-readout proof; before admitting W10+, close the next complete actual readout using already saved W2 data.** First settle only the narrow offset1.sobj↔E0 packet coefficient binding if it is not already recorded. Do not reprove W1. The next substantive milestone is, for literal retained profiles and the literal evaluated W2 row,

   `∀ n ≥ n0, Σ(k3<n+3) actualCoupled174(formalV,n+2,k3,0)`

   `= dotProduct(W2_eval(n), source1319(literalFrame,literalFuture,n))`.

   This is exactly i=2 of `raw_readout_from_shifted_sources.hrows`. Supply a concrete valid n0 or a proved domain; use no assumed source transition, recurrence, target vanishing, or Ann premise. The W2 receipt already exists (916 nonzero coefficients), so another physical-row computation is unnecessary. An export, another generic telescope, or a finite specialization check does not meet this criterion. This exposes the richer moving-pole/higher-coordinate path that the special zero-flux E0 row does not establish.

4. **Resolve the semantic gate’s precise aliases and old faces, rather than starting broad new relation cohorts.** Use the accepted vector/incident/original-flux proofs to bind the saved matrices and literal coefficients; finish the genuine k1=n/zero/new-face assembly. Completion criterion: one complete literal physical readout, then a reusable finite functional pullback theorem. If the actual coefficients/face formulas disagree, fix that model and identify which retained coefficient artifacts must be regenerated before extending the chain.

5. **Once this semantic route is established, continue the fixed W10–W22/exact closure/replay construction with stop conditions.** No automatic rank expansion after a nonzero exact remainder or singular selector. As raw rows become available, freeze their exact normalization and consumer obligations. The coefficient closure can then identify the used relation combinations, avoiding the potentially wasted formalization of all 239 selected directions separately.

6. **After exact closure, instantiate `Data` and discharge concrete closure, target inclusion, used relation combinations, guards, initial invariants, and prefix checks.** Keep Jones color kernel checks in the final pass, as requested. Completion criterion: the actual final theorem uses only standard axioms, with no `sorryAx`, supplied Ann premise, unproved transition premise, or supplied zero relation.

7. **Complete minimality coverage and the final join.** Completion criterion: all required factor orders/classes/orbit facts, pointwise or germ interpretation explicitly correct, and a kernel-only endpoint for the intended actual sequence. For the separately requested “assume Ann” machine, keep that assumption explicit and test the generic contract rather than representing the 8_11 instantiation as arbitrary-input completion.

Stop duplicated rank probes, full inverses where the retained elimination history suffices, new alternative frameworks, broad unused relation exports, repeated unchanged audits, re-proving existing first-readout results, and premature Jones color checking. Some investigation was necessary to find the route; it should no longer be presented as finished proof work. The complete W2 semantic gate is the best immediate protection against spending another long readout chain on coefficients whose higher actual-source interpretation is still unproved.

## Proof distance

There is a credible induction architecture, real actual-state local proofs, an unconditional complete first shifted readout with saved literal aliases, existing faithful operator/sequence bridges, and a direct minimality arithmetic chain. Those are substantive assets. **The central exact closure is still only a candidate, and the higher literal physical-readout/used-source-relation semantics remain unresolved.** Those are two mathematical gates, followed by guard/initial checks and full minimality coverage. I cannot justify “near complete,” a percentage, an ETA, or “only computation remains.” The next honest proof-progress report should name a newly completed higher literal shifted-readout theorem, the actual characteristic-zero closure identity, or a discharged terminal orbit divisibility fact—not another count of modules or checked coordinates.
