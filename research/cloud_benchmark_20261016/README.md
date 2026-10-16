# Optimized full U/V → stored-A benchmark

Completed results and the per-stage timing table are in [RESULTS.md](RESULTS.md).
The compact machine-readable audit receipt is [completed.json](completed.json).

Authorized workload: 3_1, 4_1, 5_1, 5_2, 6_1, in that order, on one
r8i.8xlarge. No 6_2, 8_11, Hhat route, colored-Jones benchmark, new diagram
search, or alternative-kernel sweep. Each knot gets one fresh production run.

The frozen input contains 8, 14, 14, 20 and 26 required assembled inputs.
5_2 uses the expanded final selections; 6_1 uses the polished selections.
The smaller knots use the best saved compiled plans found in the historical
stores, ranked by saved crossing count/frontier width/frontier area. These
are best-known saved presentations, not claims of global minima.

The runner uses the production matrix/annihilation checker and current
packed polynomial sharing with compact boundaries. Up to 16 worker processes
handle independent columns/slides. U is durably published before V starts.
Each knot starts with an empty computation store; only that run's own
checkpoints may be resumed. No historical polynomial or matrix result is
seeded into the computation store. Independent archived matrices/polynomials
are comparison data, not inputs substituted for computation.

Timings separate column/slide evaluation (including checkpoint and parallel
merge overhead), matrix construction, publication, longitude identities,
annihilation and independent replay. Parent RSS is not whole-job memory;
the host supervisor also records Docker cgroup resource samples. Partial
attempts retain event logs and may be resumed but are not reported as fresh
complete timings. Native and Linux-container trefoil preflights, plus the
selected 5_2 full workflow, passed before deployment.

The two-hour allowance starts at EC2 launch, including bootstrap. A guest
systemd shutdown timer and independent local EC2 watchdog enforce the
absolute deadline. The supervisor stops computation 90 seconds before that
limit to leave time for final preservation. Completion/error also shuts the
instance down. The separate encrypted data EBS volume is retained on stop
and termination; SQLite checkpoints, source, and exact exports remain there.
After writers exit, the supervisor checkpoints WALs and uploads an archive
and status to the existing private JonesRec S3 bucket before shutdown.
Failure to upload does not delete the persistent EBS copy.
