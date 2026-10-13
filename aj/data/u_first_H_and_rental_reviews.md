# Independent U-first H certification and rental reviews — 2026-10-13

Consolidated from the requested Mathematician/Computer Scientist and Software
Architect follow-up reviews. Both inspected current code and earlier reports.
They changed no producer code, restarted no jobs and provisioned no resources.
The parent independently checked the primary AWS pricing rows below. Both
applied the AWS compute skill.

## Mathematician/Computer Scientist

The completed reduced/framed/calibrated U action and its independently
evaluated slide relations suffice for the H route. V is unnecessary. The
existing full builder delays this milestone by collecting all U,V columns
before determining the combined slide requirements.

Compute all U(y^j) for j=0,...,r-1. Let m_U be their maximum unreduced y degree;
compute only independent slide rows of degrees r,...,m_U. Apply SlideReducer
and the U framing, independently calibrate handedness using honest J(2),
convert the trace to z=x²-2, and retain the actual initial vector
(1,delta,...,delta^(r-1)), delta=-t²-t^-2. This produces a geometric trace
artifact independent of V and stored A.

The existing `certify_stored_annihilation.certify_h` implements the sufficient
proof correctly: verify the transition and residual observation, every
semilinear orbit link and exact dependence giving R(HC)=0; prove coefficient
regularity and R-leading nonvanishing on the orbit; compute ord(R) initial
HC residuals from the original trace equation independently of H; require
their vanishing; conclude HC=0 by induction. This does not cancel R.

`automate_stored_annihilation._run` is not an H-only interface: it loads H
and A and proceeds through the full Habiro/A certification. Extract its CRT
discovery-to-witness operation, accepting a supplied trace and pinned H,
then pass the untrusted reconstructed witness to the exact H checker.

The existing extra requirement that H-leading be everywhere nonzero is an
unnecessary completeness restriction for this proof, causing possible false
rejection. Remove it only in a separately versioned tested checker. Handling
exceptional zeros of R-leading needs the documented exceptional-index proof,
not an arbitrary sampled-prefix shortcut.

A genuine H certificate can subsequently feed checked Habiro transport,
exact P=R_A A_stored and the separate Jones-residual regularity/initial checks.
Factorization alone does not conclude stored A annihilates actual Jones.

## Software Architect

Recommended stage order:

```text
pinned geometry / sources / honest J(2) / stored H
  -> U columns -> U-required slides -> framed/calibrated U artifact
  -> H-only CRT witness discovery -> independent H certificate
  -> V columns -> additional slides -> full longitude -> direct A certificate
```

Expose a standalone H-from-trace entry point. Do not silently run the H job
concurrently with V on a memory-constrained host. A failure or interruption
of H must retain U and leave V/full-longitude construction available. A
successful A certificate must not be reported as an H certificate.

Publish independent immutable interfaces:

1. Geometric columns keyed by compilation/engine/domain/slope/core power,
   excluding operators, worker count and scheduling order.
2. U trace keyed by columns, slides, framing, calibration, initial vector,
   conventions and complete source/dependency identities; excludes V and A.
3. H certificate keyed by U trace, exact validated H revision, verifier,
   witness, exact orbit checks, regularity and independent residual initials;
   excludes A and V.

Preserve the builder's ordinary-power basis convention; do not apply the
annular Chebyshev conversion a second time. Keep CRT as the discovery route
and exact characteristic-zero replay as the acceptance criterion. Calling
certify_h without a witness would fall back to generic rational dependence.

Regress 3_1,4_1,5_1,5_2,6_1: U-only/full-U equality including slides/framing;
H-before-V with V calls forbidden; altered H/initial vector/orbit rejection;
restart at each publication/CRT boundary; independent U reuse after H changes;
unchanged H identity after A changes; H failure does not discard U or block V.
Report geometry and proof timings/memory/checkpoint costs separately. H-first
is a valuable intermediate result, not a demonstrated faster final A route.

Source manifest changes invalidate existing compilation identities. Preserve
old facts and use explicit geometry/order/domain-compatible migrations.
The current supervisor's hardcoded Sage path also needs a configurable Linux
entry point before cloud deployment.

## Hardware conclusions and checked prices

Both recommend one serial frontier and one column at a time for the next
large-knot pilot. Serial mode avoids IPC, result-merging and fork overhead,
but still holds the old frontier while constructing the new. Checkpoint
serialization is streamed; live contraction remains resident in memory.
Neither the ~40GiB 6_2 coordinator sample nor earlier 8_11 checkpoints bound
the eventual peak. A GC stack sample is evidence about one instant, not a
complete performance profile or proof of the entire cause.

X8aedz targets strong serial performance and large memory, with advertised
up-to-5GHz AMD EPYC,32GiB/vCPU and local NVMe. X8i offers16GiB/vCPU and better
RAM per dollar in this comparison. R8i offers8GiB/vCPU and costs more at512GiB.
These specifications do not establish an evaluator speed ranking.
[X8aedz](https://aws.amazon.com/ec2/instance-types/x8aedz/),
[X8i](https://aws.amazon.com/ec2/instance-types/x8i/),
[AWS specifications](https://docs.aws.amazon.com/ec2/latest/instancetypes/mo.html).

Primary rates checked2026-10-13: Oregon, Linux, shared tenancy, On-Demand,
Used capacity, no preinstalled software. Seven days means168 running hours.
Excluded: EBS, transfer, snapshots and taxes. Account quota/actual capacity
not checked. Do not mistake zero-priced allocated-reservation rows for rental
rates.

| Instance | RAM | vCPU | USD/hour | USD/168h |
|---|---:|---:|---:|---:|
| x8aedz.3xlarge |384GiB|12|3.45180|579.90|
| x8aedz.6xlarge |768GiB|24|6.90360|1159.80|
| x8i.8xlarge |512GiB|32|3.50128|588.22|
| x8i.16xlarge |1024GiB|64|7.00256|1176.43|
| r8i.16xlarge |512GiB|64|4.44544|746.83|
| x2iezn.4xlarge |512GiB|16|3.33600|560.45|

Source: [AWS primary Oregon price CSV](https://pricing.us-east-1.amazonaws.com/offers/v1.0/aws/AmazonEC2/current/us-west-2/index.csv),
last modified2026-10-12. Selected original rows and assumptions are retained
in `longitude_rental_primary_rates_22d96d6a21e27209.json`.

Both favor an X8aedz.3xlarge serial trial, compared with X8i.8xlarge on the
same resumed checkpoint including compute and persistence. X8i gives512GiB
instead of384GiB for only~$8.32/week more compute. For a longer exploratory
run with more headroom, the math/CS reviewer prefers X8i.16xlarge1TiB; the
architect would choose the larger size from measured requirements. Neither
guarantees that any listed size will finish. Clock frequency alone cannot
decide the trial. No existing GPU backend makes an H100 useful here.

For month-scale dedicated rental, the architect also identified Hetzner
AX162-3,512GB ECC and4x3.84TB NVMe, EPYC9454P. The published current tariff is
EUR1597.30/month plusEUR799 setup, excluding VAT/IPv4; checkout/availability
must be verified, and monthly tariffs must not be presented as binding weekly
bills. The math/CS reviewer verified the configuration but could not extract
the dynamic checkout quote. The parent verified the tariff page, effective
2026-06-15: [configuration](https://www.hetzner.com/dedicated-rootserver/ax162/configurator/),
[published tariff](https://docs.hetzner.com/general/infrastructure-and-availability/price-adjustment/).

Keep durable append-only databases on EBS, initially roughly1TiB with growth
measured; local NVMe may be scratch or replicated storage, never the sole
surviving copy. Transfer the master AND all shards, frozen entry/source
snapshots, pinned inputs and receipts. Use closed consistent DBs or SQLite
backups, respecting WAL. Matching runtime/source identities permits direct
reuse; changed Linux/CPU/runtime manifests require validated continuation or
migration. [AWS instance-store lifetime](https://docs.aws.amazon.com/AWSEC2/latest/UserGuide/instance-store-lifetime.html).

No implementation or rental was authorized by this review request. All
large-knot runs remain stopped; state guards stay unlimited and stopping
remains user-controlled.
