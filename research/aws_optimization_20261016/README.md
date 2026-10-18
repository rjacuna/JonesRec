# Direct r8i optimization session, 2026-10-16

Completed measurements and validation are in [RESULTS.md](RESULTS.md).
The compact raw receipt is `results.json.gz`; the stopped-instance and archive
receipt is `completion.json`.

The one-hour session uses the existing r8i.8xlarge and its persistent EBS
volume. Only the frozen knot families through 6_1 are allowed. A guest shutdown
timer and an external watchdog share the absolute deadline. Work is saved in
`/srv/jonesrec-benchmark/optimization_20261016`; completed jobs have immutable
source directories, fresh computation stores, and per-job receipts. The final
archive is preserved under `s3://jonesrec-037997917226-usw2/optimization/20261016/`.

`host_session.py` runs queued jobs sequentially and backs up compact receipts
between jobs. It stops calculation before the deadline to leave time for the
final archive, then shuts the instance down. `profile_run.py` instruments Store
scopes and worker CPU/wall time without changing arithmetic. Timers for nested
Store methods overlap and must not be added together. Per-process profiles
are cumulative; the last record per PID is used for totals.

The first instrumented parallel jobs failed because runpy temporarily replaced
`__main__`, hiding the profiler's worker function from pickle. Those attempts
are retained but excluded from timing comparisons. The corrected profiler
imports the runner as a named module. The initial serial attempts did complete,
but controlled comparisons use the corrected profiler.

Candidate snapshots:

- `baseline2`: unchanged production evaluator and corrected profiler.
- `batch1`: bounded fact transactions for source records and checkpoint pieces;
  checkpoint manifests follow their pieces, with FULL synchronization intact.
- `session1`: batching plus an explicit per-input SQLite connection scope. Every
  transaction still commits independently; connections never cross a thread or
  process boundary and are closed when the evaluation ends.
- `pool1`: session1 plus limiting pool size to the number of available jobs.

Performance is judged by fresh complete U/V construction, exact matrix
comparison, annihilation and independent replay, not by kernel timings alone.
Worker-count comparisons use the same machine and frozen inputs. The resource
objective is less waiting and lower certified wall time, not artificial CPU
occupancy. No 6_2, 8_11 or Hhat computation is included.

The `shift1` candidate additionally changes the exact coefficient automorphism
in `quantum_longitude.semilinear_apply`. Write a coefficient as N(t)/D(t), with
N,D in Q(M)[t]. For C(M) the least common multiple of all coefficient
denominators in both polynomials, the same coefficient is (CN)/(CD), now with
CN,CD in Q[M,t]. The substitution M -> t^(2*sign) M maps each monomial t^i M^j
to t^(i+2*sign*j) M^j. The common substituted C cancels. Extracting the minimum
t-exponent independently from numerator and denominator makes both ordinary
polynomials again; their difference is retained as an exact Laurent unit.
Thus the new path performs the same rational-function automorphism while
avoiding a fraction-field normalization for every summand. No approximation,
specialization, pole cancellation assumption, or change of operator convention
is introduced. Tests compare the old formula, its inverse, both signs, and
matrix application before full certificate trials.

The final `coeff1` candidate also groups the stored operator's integer terms
by (t exponent, M exponent), constructs each Laurent coefficient once, and
then proceeds with the unchanged orbit and regularity checks. Its exponent
map is exactly the previous `(-4*(e-j), 2*j)` map. Duplicate terms are added
as integers before construction; negative exponents are handled by common
monomial denominators. `check_operator_coefficients.py` checks equality,
including canonical printed coefficients, against the original termwise
formula for all five frozen operators.

Safety coverage includes immutable binding conflicts, atomic shard imports,
thread/process ownership of scoped connections, recovery after a killed
writer, every intermediate 5_2 frontier, interrupted checkpoint recovery,
legacy import, both meridian-shift signs and inverses, and exact old/new
coefficient construction. Existing source-bound caches are not relabeled or
silently migrated to the changed implementation.

The source snapshot names are experiment identifiers, not mutable checkout
names. Every change gets a separate directory. Unstarted superseded jobs are
retained separately instead of being mistaken for completed trials. Failed
instrumentation attempts are recorded and excluded. In addition to the
initial profiler entry-point issue, the replay profiler required a readable
copy of its exported input, and the module-level quantum test had to be run
as a script rather than through unittest discovery (which reported no test
cases). Neither failure was an incorrect mathematical result.

The `reuse1` candidate avoids copying preparation sources into a worker shard
when the exact source text is already available in its immutable parent.
Each reused object is read through Store's hash validation and compared with
the expected text. This does not trust the presence of a source-hash key alone.
Tests reject a poisoned source record and verify that actual worker shards
contain no redundant source bindings after using the parent registry.
