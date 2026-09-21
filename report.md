# JonesRec — independent review of v1.3.1 (+ a16571f), 2026-09-21

*Every finding below carries its resolution as of v1.4.1 (same day); the text of the findings is as written for v1.3.1.*

**Scope.** Read in full: `aj/qhsolve.py`, `aj/qholo.py`, `aj/jdb.py`, `aj/opstore.py`, `skein/modjones.py`,
`aj/fastinterp.py`, `aj/regress_all.py`, `aj/test_qhsolve.py`, `skein/test_identities.py`, `tests/run.py`,
`lean/JonesRec/*.lean`, `lean/README.md`, `aws/*`, `CHANGELOG.md`, and the regression logs in `out/`.

**Method.** Read-only. Nothing in the repository was modified; this file is the only thing written. What was run:
read-only queries against the two SQLite stores (block counts, the `events` timeline for 8_5), a 200 000-sample
measurement of `ratrec`, and `lake env lean` on each Lean file. The test suite and the regression were **not** run:
an 8_5 extraction is using 8–10 of the 18 cores, and the regression mutates the store it would be measured on.

**Live context.** `recC 8_5 --primes 2 --procs 16` has been running since 06:14. Prime 1 is interpolated
(993 points, band `[-148, 836]`, a degree-108 common denominator cleared); prime 2's last 372 points were at colour
~395 of 428 at 14:06. What follows is CRT, rational reconstruction and the exact certificate. Two of the findings
below were measured on this run, not inferred.

---

## 0. Bottom line

* **Correctness of the mathematics and the linear algebra: no defect found** that would produce a wrong *certified*
  operator. I re-derived the blocked-elimination invariant by hand, checked the limb bounds in `gemm_mod`, checked
  all six branch combinations of `trace_word`'s pending-diagonal bookkeeping, and traced the store's contiguous-top
  rule through worker checkpoints and the parent's repair. The exact certificates (annihilation over ℤ of every
  honest window, plus the Laurent-extension oracle for `rec_C`) are applied on every path that records `valid=1`.
* **The CHANGELOG's regression claims reproduce from the logs**: `out/regress_v131.log` → `out/regress_v133.log`
  is 6449 s → 2305 s of work, 19/19 operators, 8_4's `rec_C` up to a unit. The v1.3.0 retraction is honest and right.
* **The "AWS run persisted nothing" failure is fixed in code**: workers write every 25 colours into the append-only
  store (`qholo.py:285–307`, `modjones.py:1330–1332`), honest colours are laid down before a worker starts
  (`qholo.py:379–380`), and the parent's `persist()` repairs a gap by the contiguous-top rule (`jdb.py:118–147`).
  But the runner script itself still carries the parameters that caused the failure, plus a multi-shard data-loss
  bug, and its launcher and merge tooling are not in the repository (§H4, §H5).
* **One robustness defect can dead-end a run deterministically** (§H3): a false one-prime early stop is caught by
  the certificate, and then nothing retries with another prime.
* **Two efficiency defects cost the running 8_5 extraction roughly 5–6 hours of the ~19 it has taken** (§H1, §H2,
  §M2); each is a few lines.
* **The Lean work is real but narrower than "the algorithm to find the colours"** (§M5): it proves arithmetic
  identities and the blocked-update algebra with published recoupling theory assumed; nothing about the engine's
  algorithm or the Python is formalised.

---

## 1. Findings, ranked

### H1. The measured denominator degree is discarded, and a round that cannot succeed is run anyway — `qhsolve.py:684–692`, `:719`, `:786`

**Resolved in v1.4.1** — `extract_one` now clears the measured denominator from the start and begins at `band0 ± sc`, widened if needed so the denominator can be reconstructed; the blind widening round no longer happens.

`best_reference` measured the reference cell's witness denominators at **degree 108** and returned it as `sc`.
`sc` is then used only to decide whether to keep scanning candidates (`:685`, `:688`); `clear` stays `False`, the
band stays at the plan's `band0 = [-40, 728]` (777 points), and the round proceeds to `vandermonde_solve` on ratios
that are known not to be Laurent. It fails. Because `fails == 0` on a first failure, the `clear_denominator` branch
at `:719` is skipped, and the loop widens blindly by 25 % (`:786`) to `[-232, 920]` — 1161 points, 1343 with the
oversample. Only on the *second* failure is the denominator cleared, and the band is then **reset** to
`band0 ± 108 = [-148, 836]`, 993 points.

Cost on this run, from the store's `events` table and the log: prime 1 went 777 → 901 → **1343** points (the
1343-point top-up was 442 points, 16 346 s on 10 workers); the settled band needs 1149. The 194 surplus points are
≈ 194/442 × 16 346 s ≈ **2.0 h of engine time**, at colours 145–428 where each colour costs ∝ N⁴.

Fix: when `ref_mode == 'measured'` and `sc > 0`, set `clear = True` and `ELO, EHI = band0[0] - sc, band0[1] + sc`
before the first solve; and drop the `fails >= 1` gate at `:719` in that mode (the measurement has already
established the denominator). The reset round at 993 then becomes the *first* round.

### H2. A fixed 48-point chunk idles half the machine on every top-up — `qholo.py:309`, `:365`, `:376`

**Resolved in v1.4.1** — `J_at_points` sizes its chunk from the memory model before anything runs (`plan_chunk`, at the top colour) and caps it by the work per worker; `recC` takes `--chunk`. The memory model was re-measured at 8–48 points: linear in K after all, `0.284 + 5.32e-7·n²·K` GB.

`J_at_points` splits the work into tasks of `chunk = 48` points regardless of how many workers there are. Observed
on this run: 124 points → 3 tasks → **3 of 16 workers** (8305 s); 442 points → 10 tasks → 10 workers; 372 points
→ 8 tasks → 8 workers at 98 % CPU each, load average 9.25 on 18 cores. The engine's aggregate throughput at 16
workers is ~9.6x (CHANGELOG v1.2.0), so those three phases ran at roughly 0.3x, 0.75x and 0.65x of the machine.
Estimated cost on this run: **3–4 h**.

Fix: per group, `chunk = max(1, min(chunk, -(-len(pts) // procs)))`. Note also that this path never calls
`plan_chunk` — only `precompute` does — so the v1.2.1 claim that "the memory guard can now act before the first
batch" is true for `precompute` and not for `recC`/`ahat`, which still rely on `shrink()` after a batch completes.

Related: the memory model `0.096 + 7.19e-7·n²·K` was fit at K ≤ 8. At n = 428, K = 48 it predicts 6.3 GB per
worker; the workers here show 0.5–1.9 GB resident and the machine (24 GB) is not paging. `sixj_table_groups` caps
each table group at `SIXJ_ENTRY_BUDGET = 2e7` entries, which makes the working set sublinear in K. Refit at
K = 16..64 before trusting `plan_chunk` at large chunks, or it will under-size batches and pay the per-chunk
overhead the CHANGELOG measured at 6.5 %.

### H3. A false early termination has no recovery path — `qhsolve.py:748–759`, `qholo.py:506–514`

**Resolved in v1.4.1** — the extraction stops adding primes only when the reconstruction from k primes agrees with the one from k−1, k ≥ `--min-primes` (default 2); the vacuous `2·bd < M` test is gone and the docstring states what reconstruction success does and does not show.

The extraction stops adding primes as soon as every coefficient rationally reconstructs (`cf == 0`). This can happen
after **one** prime. Measured: at one 31-bit prime, `ratrec` returns *some* small rational for **60.8 %** of
uniformly random residues (200 000 samples; 60.5 % at two primes — the fraction is the density of small rationals
and does not depend on the modulus). So a coefficient whose true value exceeds the one-prime ceiling (|a|·b <
~2³⁰) reconstructs to a *wrong* small rational with probability ~0.6, and an operator with exactly one or two
coefficients over the ceiling passes the early stop with probability 36–60 %. The operators that stop on one prime
today (CHANGELOG: seven knots, coefficients 9–4441) are far below the ceiling, so none of them has hit this; the
first knot whose largest coefficient sits just above 32 639 will.

The exact certificate catches it — and then `cmd_recC` writes `valid: false`, records it, and returns. Nothing adds
a prime. A rerun is deterministic and does the same. `--primes` is only a maximum. This is a dead end without
editing code.

Fix, either or both: (a) implement the check the comment at `:745` *describes* — require the reconstruction to
agree between two primes before stopping (for the small knots that is seconds); (b) on certificate failure, resume
`extract_one` with the next prime — the residues for the band are in `res_cache`, so it costs one prime's
nullspaces, not the engine. Add `--min-primes`.

Two documentation errors sit on the same lines. `2 * bd < Mt` is vacuous: Wang's output always has
|a|, b ≤ ⌊√(M/2)⌋, hence 2|a|b ≤ M; over 200 000 samples the ratio 2·max|a|b / M peaked at 0.997 and never reached 1.
The docstring (`:340–348`) and CHANGELOG v1.3.1 present it as a height bound that decides when to stop; the actual
stopping rule is "every coefficient reconstructs". And the comment at `:745` says the operator must be "IDENTICAL to
the one the previous prime gave" — no such comparison exists in the code.

### H4. The cloud runner still carries the parameters that caused the $11.50 failure — `aws/user_data_8_5.sh:16`, `:62–63`

**Resolved in v1.4.1** — `aws/user_data_precompute.sh` carries no numbers of its own: knot, colours, points, primes, workers (16, the measured saturation) and the budget cap are placeholders that `aws/launch.sh` fills from `plan`'s output; the batch size is left to `plan_chunk`.

* `--procs $(nproc)`: a c7a.8xlarge has 32 vCPUs. v1.2.0 *measured* 30 workers at 3.20x per-worker slowdown with
  aggregate throughput worse than 16 workers, and named this as one of the two causes. The script reproduces it.
* `NMAX=472`: 8_5 needs 428 (`restrict()` on this run). Colour cost is ∝ N⁴ (`modjones.py:1309`; the 4.5 h
  top-up above fits N⁴, not the N³ the CHANGELOG states), so (472/428)⁴ = **1.48x** wasted per point.
* `POINTS=762`: the settled band needs 1149 per prime. A cloud run at 762 leaves 387 points per prime to compute
  locally afterwards.
* `CHUNK=8`: the same CHANGELOG entry says 8 costs 6.5 % and recommends 64; an explicit `--chunk` also bypasses
  `plan_chunk` (`qholo.py:604`).

Fix: `--procs 16`, no `--chunk` (let `plan_chunk` size it), and derive `NMAX`/`POINTS` from `plan` or pass them in
rather than baking them into the image script.

### H5. Multi-shard cloud runs overwrite each other's state; the launcher and the merge do not exist in the repo — `aws/user_data_8_5.sh:38`, `:57`, `:67`

**Resolved in v1.4.1** — per-shard state key `state_TAG.sqlite`; `aws/launch.sh` packages a WAL-checkpointed store and substitutes every placeholder; `python3 aj/qholo.py merge PATH` folds a shard's store back in (idempotent, tested); the restore drops any stray `-wal`/`-shm`.

Every shard reads and writes the **same** S3 key, `$BUCKET/state.sqlite`, every 600 s. With two shards the last
uploader wins and the other shard's blocks vanish from S3 on the next sync; a resume then recovers one shard's work.
The comment's claim that "results merge by union in any order" is true of the block design and false of the sync.

Also absent from the repository: the substitution of `__SHARD__`/`__TAG__`/`__MAXMIN__`, the packager that builds
`jonesrec_8_5_run.tar.gz`, and any command that merges a downloaded `state.sqlite` into the local store. `grep` finds
none of them; `pkg/` is the September-16 PM-Basis package, unrelated. Since `put_blocks` is idempotent the merge is
~15 lines (`ATTACH` + `INSERT OR IGNORE INTO jblocks SELECT … FROM remote.jblocks`), but today the cloud's output
has no committed path back into `out/jonesrec.sqlite`.

Fix: per-shard key `state_$TAG.sqlite`; a `qholo.py merge PATH` command; commit the launcher. Also: restoring
`state.sqlite` over `out/jonesrec.sqlite` (`:38`) is only safe if the tarball contains no `-wal`/`-shm` beside it;
with the packager uncommitted that cannot be checked.

### M1. IAM policy hygiene, and the policy on disk is not the policy that is live — `aws/agent-policy.json`, `aws/grant_agent.sh`, `aws/launch.sh`

**Resolved in v1.4.1** — `RunInstances` on the instance resource requires `aws:RequestTag/Name = jonesrec-*` and one of five listed instance types, `CreateTags` only as part of a launch; the npz/PM-Basis-era `launch.sh`, `user_data_qholo.sh`, `user_data.sh` are gone. `grant_agent.sh` still has to be run by an administrator for the live policy to change.

* `ec2:RunInstances` and `ec2:CreateTags` are allowed on `*` with no `aws:RequestTag/Name` condition (`:6`), while
  termination requires `ec2:ResourceTag/Name` like `jonesrec-*` (`:8`). An instance launched without that tag cannot
  be stopped by the same principal. Add the request-tag condition to `RunInstances`/`CreateTags`, and an
  `ec2:InstanceType` allow-list to bound the hourly rate.
* `grant_agent.sh` was never run, so the *live* policy still matches `jonesrec-8_5` exactly. `launch.sh` tags
  `jonesrec-qholo` (`:10`) — un-terminable under the live policy. (Moot while the account is blocked, but it will
  not be moot afterwards.)
* `launch.sh` (g5.2xlarge, `user_data_qholo.sh`, uploads `out/qholo/*.npz`), `user_data_qholo.sh`, `user_data.sh`
  and `pkg/` are from the npz / PM-Basis era. They run the wrong pipeline. Delete or mark them.

### M2. The 15 % point oversample is paid at full engine depth and mostly unused — `qhsolve.py:662`, `:718`

**Resolved in v1.4.1, reverted in v1.4.2** — the flat 32 starved `best_reference`, whose witness reconstructions need headroom proportional to the band; on 8_5 it called a reference with a degree-108 denominator a monomial and the extraction widened by 45% on the strength of it. The oversample is proportional again (15%, at least 32), and the measurement now reports a candidate only when every witness reconstructs and verifies. This finding was wrong about the consumer's needs.

`seq_at(p, int(npts * 1.15) + 8)` asked the engine for 156 points beyond the 993 the band needs, at 428 colours:
about **1 h** of this run. Its consumers are `best_reference` (fits on `n − 24` points) and `clear_denominator`
(needs ~2·deg D + 24). With `n = 993` alone, `fit = 969` supports denominators to degree 483; 108 was needed. The
interpolation itself uses eight held-out points and ignores the rest (`:718`, and the comment above it says why).
Replace the multiplicative oversample with a flat margin (e.g. `+32`), and let the reactive path widen if a
denominator does not fit.

### M3. `res_cache` is keyed by prime only — `qhsolve.py:648–651`, `:740`

**Resolved in v1.4.1** — the residue cache is keyed by `(prime, band, reference cell, denominator cleared)`.

A residue depends on the band, the reference cell and whether the denominator was cleared. Today every strike
(`fails += 1`) is followed by a band change, and a band change clears the cache, so a reference switch can never
reuse a residue on the old normalisation — safe by accident. Key it by `(p, ELO, EHI, ref, clear)`.

### M4. The envelope's "never fell short" claim now has a counterexample to explain — `qhsolve.py:426–430`, `aj/test_qhsolve.py:178–207`, CHANGELOG v1.1.0

**Resolved in v1.4.1** — the docstring now says the prediction assumes a monomial reference and names 8_5's degree-108 denominator as the reason its plan was short; 8_5 is in `test_calibration`'s list and will be measured once certified.

8_5 was predicted at 777 points and settled at 993. The mechanism is *not* an envelope error: the envelope predicts
the band of the Laurent ratios `u_c / u_ref` for a monomial reference; the reference here has a degree-108
denominator, and after clearing it the numerators are wider by exactly that. So the claim likely stands for the
operator's own support and fails for what is actually interpolated. Re-measure against the certified operator when
it lands; say in the docstring that the prediction assumes a monomial reference; and add 8_5 to the hard-coded knot
list in `test_calibration` — as written it asserts `ratio ≥ 1.0` and would silently encode a false claim.

### M5. Lean — what is proved, what is assumed, and what is not connected — `lean/`

**Resolved in v1.4.1** — `ofForm_lift` supplies the missing link; `meaning_scale`, `meaning_add`, `meaning_swap`, `meaning_flush` and `meaning_iff_form` make the code's `Z` bookkeeping a theorem; every theorem file prints its own axioms; the Python test compares against an independent textbook reference and checks exact annihilation.

Verified with `lake env lean` (Lean 4.32.2, Mathlib v4.32.2, `.lake/packages` symlinked to `~/Projects/Witness`):
all four files compile, and every theorem depends on at most `propext`, `Classical.choice`, `Quot.sound`
(`KL.orth_Y` / `orth_E` on only the first and last); no `sorry` anywhere. One omission: `BlockedElimination.lean`
carries **no** `#print axioms` lines of its own, unlike the other three files, so the CHANGELOG's "six theorems …
only Mathlib's three standard axioms" was never machine-checked from inside the repo — I checked it from a scratch
file importing the module; it holds for all six. Add the six lines. (Also two harmless linter warnings at `:89`,
`:96`: `[Fintype m]` is in scope and unused.)

*BlockedElimination.lean* proves: `(1 + U E) X = X + U (E X)`; closure of `{1 + U E}` under multiplication for a
fixed `E` with the accumulated `U = U₁ + U₂ + U₁ (E U₂)`; finite products; and that row scaling and row addition
are of the form for a rank-one selector `single j i 1`. Two gaps, one trivial and one substantive:

* The elementary lemmas (`:89`, `:96`) each use their own rank-one selector. Feeding them into the closure lemma
  needs "`OfForm (single j i 1) T → OfForm E T` whenever row `j` of `E` is `eᵢ`" — true in one line, but not stated;
  the header's "with the SAME selector" is the only bridge.
* Nothing connects the theorem to the code. The `Z` update rules in `rref_mod` (`Z[r] *= sc; Z[r,k] += sc−1;
  Z[rows] −= outer(m, Z[r]); Z[rows,k] −= m`) are the specialisation of `mulOfForm`'s `U₁ + U₂ + U₁(E U₂)` to one
  elementary operation. I checked that by hand (invariant: true row = stored row + `Z`·original pivot rows, through
  scale, eliminate and swap); the 1344-matrix bit-identity harness that compared against the pre-blocking
  implementation lives in a scratchpad, and the permanent test (`test_qhsolve.py:155`) compares the blocked code to
  *itself* at `panel = 1`. That is a reasonable reference (with one pivot per panel the composition is trivial) but
  it should be said in the docstring, and the nullspace residual `M · B ≡ 0` is only asserted on the batched path.

*QuantumInteger / SixJ / KauffmanLins* are honestly scoped in `lean/README.md`: the recoupling theorem, the bubble
move and the theta net are structure fields, i.e. assumed; what is proved is that orthogonality plus a change of
basis forces the weighted-transpose inverse, and the quantum-integer / twist identities for all `n`. The engine's
actual algorithm — the three-term row recurrence in `c`, its coefficients solved by Cramer from three entries and
checked on a fourth, the fallbacks, the Markov and plat closures, the size of the fusion basis — is not formalised.
If the brief was "formalise the algorithm to find the colours", this is the arithmetic beneath it, not the algorithm.

### M6. Documentation that disagrees with the code

**Resolved in v1.4.1** — N⁴ corrected in the CHANGELOG; the comment describes the check that now exists; no second reconstruction at the last prime; `jdb.summary` uses the contiguous top.

* CHANGELOG v1.0.0 §1: "the cost of a colour grows like N³". `modjones.py:1309` says N⁴ for the 3-braid route,
  and the measured top-ups fit N⁴ (basis ~n/2 × ~3n/2 labels × B³ per matmul).
* `qhsolve.py:745`: the "identical to the previous prime" check is not implemented (§H3).
* `jdb.py:201–203`: `summary()` still uses `MAX(nhi)`, where `put_points` and `points_status` were changed in
  v1.2.1 to the contiguous top. The CLI summary can over-report a point's depth.
* `reconstruct_operator` runs twice at the last prime (`:748` and `:769`): ~4 × 10⁵ EEAs each, seconds; harmless.

### L. Low

**v1.4.1:** the Vandermonde matrix is built by a running product; dead points no longer vote on the pivot profile. The `points_for` double load and `regress_all`'s defaults are left as they are.

* `points_for` (`qholo.py:120–146`) reloads the `(knot, prime)` slice and re-validates every stored point on every
  `at()` call, and `J_at_points` loads it again — twice per round. Milliseconds to a few hundred; visible in the
  regression, invisible next to the engine.
* `vandermonde_solve` builds `V` with one `pow_mod` per exponent (n × log e vector ops) where a running product
  would do; the 993-point round takes 11 s, so immaterial.
* `batched_nullspace`'s majority vote includes points already marked dead; a chunk with ≥ half degenerate points
  would flip the profile. Caught by the held-out check downstream; note it.
* `_rss_gb` counts copy-on-write pages once per worker and over-reports (documented, safe direction).
* `regress_all.py` defaults (2 jobs × 4 procs) differ from the logged runs (3 × 3); "work" seconds are per-knot wall
  time under concurrency — a fair regression, not a fair benchmark, as CHANGELOG v1.3.1 already says.
* `vendor/quantum-A-polynomial` is untracked (`?` in `git status`); decide whether it is ignored or committed.

---

## 2. What was checked, and how

| claim | how it was checked | result |
|---|---|---|
| Regression: 19/19, 6449 → 2305 s | `out/regress_v131.log`, `out/regress_v133.log` | matches CHANGELOG exactly; 8_4 `C` up to a unit |
| Blocked `rref_mod` is exact | hand derivation of the `Z` invariant through scale / eliminate / swap; read of `batched_nullspace`'s batched version | correct; swaps applied immediately as the proof requires |
| `gemm_mod` / `matmul_mod` exact | limb bounds: `Phh ≤ k·2³⁰`, `Pll ≤ k·2³²`, `Pm ≤ k·2³⁴`, exact in float64 for `k < 2¹⁹`; recombination `< 2⁶³` | correct; single-matmul route unreachable at 31-bit primes, as intended |
| `trace_word` bookkeeping | all six (pending, last) kind combinations against `tr(RM) = Σ R_ab M_ba` | correct; `test_identities.py:134–148` cross-checks it |
| Persistence fix | worker blocks `[done, N)` contiguous from `nmin`; honest `[0, NJ)` written first; parent `persist()` heals gaps by contiguous top | closes the diagnosed cause of the cloud failure |
| `ratrec` and the early stop | 200 000 random residues at one and two primes | 61 % reconstruct; `2·max|a|b < M` always (§H3) |
| Lean | `lake env lean` per file | see §M5 |
| 8_5 engine timeline | `events` table (`kind = 'engine_points'`) and block counts | 777 → 901 → 1343 (p1), 777 → 1149 (p2) |

Not run: `tests/run.py`, `aj/regress_all.py`, `skein/test_identities_exact.py` — because of the live job.

---

## 3. The live 8_5 run, as the store records it

```
09-21 04:26  p1, p2  777 points × 428 colours        precompute complete
09-21 06:46  p1      901 points                      +124: the 15 % oversample of the 777 band   (8305 s, 3 workers)
09-21 11:19  p1     1343 points                      +442: the blind 25 % widening              (16346 s, 10 workers)
             p1      band reset to [-148, 836] after clearing D (deg 108); 993 points solved (11 s)
09-21 ~14:30 p2     1149 points                      +372 for the settled band                   (8 workers)
```

The two phases at 3 and 10 workers, and the 194 surplus points, are §H1/§H2. What remains after prime 2 finishes:
its interpolation (~11 s), CRT across the two primes, rational reconstruction and the exact certificate over ℤ. If
reconstruction fails at two primes the solver adds a third (`qhsolve.py:772–782`); prime 2013265921 holds 64 points
at 472 colours, so that would be a full engine phase.

---

## 4. Suggested order

1. **H3** — small change, closes a deterministic dead end; makes the one-prime early stop safe for the first knot
   whose coefficients straddle the ceiling.
2. **H1 + M2** — engine hours on every hard knot; the measurement is already there, it is just not used.
3. **H2** — half the machine, on every top-up; and let the solver path size its chunks.
4. **H4, H5, M1** — before any instance is launched: `--procs 16`, no `--chunk`, per-shard state key, a merge
   command, the launcher committed, the request-tag condition.
5. **M4** once 8_5 certifies; **M6** and **M3** as hygiene.
