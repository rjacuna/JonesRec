# SageMath container and private EC2 AMI

The staged resource-utilization work is described in
[OPTIMIZATION_PLAN.md](OPTIMIZATION_PLAN.md), based on the completed full U/V
benchmarks through 6_1.

This runtime prepares software only. It starts no knot benchmark, matrix
construction, Hhat route, or annihilation calculation.

The selected official Linux/amd64 SageMath image is 10.10, the latest stable
tag when prepared. The image digest and current upstream ore_algebra commit
are recorded in inputs.json. SnapPy 3.3.2 and psutil are installed alongside it.

The ordinary upstream ore_algebra installation was attempted first. Its
optional analytic Cython extensions failed because the current code imports
sage.libs.arb headers absent from SageMath 10.10. install_exact_ore.py packages
the unmodified upstream Python modules without compiling those extensions.
This supplies exact Ore algebra operations; optional accelerated numerical
analytic functions are not part of this image. No mathematical library source
is patched. The runtime validator exercises Ore commutation, exact linear
algebra and SnapPy, and reports this limitation explicitly.

Build context: copy Dockerfile, validate_environment.py and install_exact_ore.py
alongside the upstream archive named ore_algebra.tar.gz. Its expected commit
and SHA-256 are in inputs.json. Then run docker build on Linux/amd64.

The cloud builder uses the approved Ubuntu AMI, encrypted 64 GiB gp3 root
storage, the JonesRecCompute instance profile, and the fixed project network.
It is a temporary r8i.4xlarge. An independent deadline watchdog and guest
shutdown timer bound the build; stop preserves partial work. Runtime receipts
are retrieved before the instance is stopped and imaged. First-boot identity
state and generated SSH host keys are cleared before capture. The AMI is
private and tagged Project=JonesRec. The custom-image launch is checked with
EC2 DryRun, which is authorization verification rather than a guest boot test.

The initial encrypted-disk launch exposed missing KMS permissions despite an
EC2 dry-run succeeding. The fixed default EBS key is now allowed only through
EC2 in this account. CreateImage also uses an account-empty snapshot ARN
placeholder before the snapshot exists; its tag-restricted creation permission
covers that placeholder. IAM update evidence is under
research/aws_access_gptsol_20261016/image_creation and ebs_kms.

Progress and recovery files live under out/aws_ami_build. build_ami.py refuses
to launch another instance when a recorded build exists. resume_build.py
rebuilds in the existing live instance; finalize_ami.py captures the validated
stopped instance and recovers an existing named image instead of duplicating
it. Retain the original absolute deadline on retries.

The AMI contains the runtime container, not the repository's data stores or
credentials. Mount a separately prepared source/data directory for later
benchmarking. Do not copy the whole developer home directory into an image.

## Bounded cloud execution and export

The resource controls, warm batch manifest, chunked export/restore protocol,
local validation and remaining remote checks are documented in
[the cloud logistics implementation](../../research/cloud_logistics_20261017/README.md).
New host deployments need `checkpoint_export.py` beside `cloud_benchmark_job.py`.
Final `output_key` now points to a checksum-verified chunk manifest; existing
tar archives remain readable as before.

The exporter supports older host boto3/botocore models that do not recognize
`PutObject.IfNoneMatch`: it injects the same `If-None-Match: *` HTTP header
through the documented before-call hook, before request signing. The hook
applies only to that upload stream and is removed afterwards. Conditional
writes, SHA-256 verification, and manifest-last publication remain mandatory;
there is no unconditional-overwrite fallback.

Backup export excludes known recomputable `resident/shuffle` and `.jonesrec-ipc`
trees by default, at every nesting level. These are event transport scratch,
not checkpoint dependencies. Actor checkpoint payloads, global/shard manifests,
source snapshots, inputs and completed results remain included. An interrupted
event resumes from its committed frontier and recreates shuffle data.

`backup_only.py` exports a quiescent run, including its source and checkpoints,
without launching a supervisor or computation. Stop Docker first. Pass the
run `--root`, a separate `--workspace`, the original `--bucket` and `--prefix`,
and an absolute Unix `--deadline`. Its separate `backup_status.json` records
the manifest only after all objects have been verified. Partial exports are
safe to retry. This command does not stop the host; the operator must arrange
a bounded shutdown. Keep the EBS volume until a complete export is verified.

Before retiring the source EBS volume, use `backup_and_verify.py` with one or
more `--root alias=/path` inputs and a new `--restore-to` directory. It downloads
the published manifest, restores every file with chunk and whole-file SHA-256
checks, compares the complete file inventory, and runs SQLite `quick_check`
on the restored databases. Only `state=verified` together with
`restoration_verified=true` in `verified_backup_status.json` confirms this
stronger check. Neither export nor restoration starts the computation or
deletes its source. The caller must stop the helper and separately delete only
the explicitly authorized volumes after retaining the verified manifest and
receipt outside those volumes.

`compact_checkpoints.py` creates a separate store containing only the latest
`packed_commit` for each task, all packed/compact pieces it references, and
the non-checkpoint input/source/result bindings. It verifies every retained
object hash, publishes checkpoint manifests last, and never edits the source
store. Unsupported checkpoint formats fail closed. Retain the originals
until the compact stores have been restored from S3 and verified. Databases
with no complete checkpoint retain only their input/source metadata; orphan
pieces do not constitute resumable progress.

Test with `PYTHONPATH=deployment/aws_sage python3 -m unittest
deployment/aws_sage/test_checkpoint_export.py`. Install boto3 in the test
environment to include actual SDK serialization, signing, conditional-write
race, checksum, and restore tests; otherwise the SDK test is explicitly skipped.

## Certification replay policy

`run_frozen_benchmark.py` constructs U/V and checks exact annihilation by
default, without repeating the checks on the exported certificate. Add
`--replay` to time that additional verification phase. Results record
`independent_replay`; timings from historical v1 results included replay.
Use a new output directory when changing replay mode: inputs and results
are immutable. `twobridge/enhanced_certification.py` also requires `--replay`
for export verification and its altered-operator negative control; successful
verification is recorded separately in `replay_result.json`.

## Local emulation and correctness checks

On the ARM Mac, Docker CLI + Colima use Apple's Virtualization framework and
Rosetta to run this Linux/amd64 container. Create the isolated VM with:

```sh
colima start --profile jonesrec --vm-type vz --vz-rosetta --cpus 4 --memory 8 --disk 60 --activate=false
```

Run `deployment/aws_sage/local_container.sh build /absolute/path/to/ore_algebra.tar.gz`
with the archive described in inputs.json. The script verifies the archive and
uses a temporary build context. It explicitly selects Docker context
`colima-jonesrec` and platform `linux/amd64`.

Run `deployment/aws_sage/local_container.sh check /absolute/path/to/new/receipts`
to perform correctness checks. The repository is mounted read-only and
networking is disabled during the checks. The receipt records source and input
hashes. It refuses to overwrite an existing receipt.

The checks cover SageMath/Ore commutation, SnapPy peripheral words, colors
2–4 for 3_1, 4_1, 5_1 and 5_2 against stored polynomials and independent Sage
results, and all 20 saved enhanced 5_2 diagrams with the default packed,
polynomial-sharing, compact-boundary engine. Repeated reads verify cached
recovery. SnapPy's chosen chirality is recorded explicitly when it differs
from the stored diagram. These are compatibility checks, not timing
benchmarks, full U/V construction, or annihilation certification.

For a slow connection, a third argument to `local_container.sh build` may point
to a wheelhouse with a `manifest.json` of PyPI filenames, sizes and SHA-256
hashes. The script verifies each file, then derives an offline build from the
same Dockerfile with `--no-index --no-build-isolation`. The tested wheelhouse
manifest is retained under `validation/linux_wheels.json`.

The official SageMath 10.10 Docker base itself reports three `pip check`
metadata conflicts (pythran/beniget, pythran/gast, sympy/mpmath). The unchanged
base and the augmented image report the same conflicts. No Sage core
libraries were downgraded to silence them. The exact computation checks pass;
this is not a claim that every upstream optional package has been tested.

## Native macOS installation verified 2026-10-16

The GitHub `v10.10.0` release is marked prerelease, but its Apple Silicon DMG
contains SageMath 10.10 final (release date 2026-09-28), Python 3.14.7. Its
SHA-256 is recorded in `validation/native_environment.json`. The app signature
and Gatekeeper notarization were verified before use. It is installed beside
the previous app at `/Applications/SageMath-10-10.app`; the supplied launcher
is `/opt/homebrew/bin/sage-10.10`, and `/opt/homebrew/bin/sage` selects it.
The previous launcher remains `/usr/local/bin/sage`.

The already installed SnapPy 3.3.2 and its binary dependencies were reused,
not downloaded again. `reuse_native_snappy.py` checks the extension ABI and
creates explicit links into the new Sage user package directory. Those links
depend on the existing `~/Library/SageMath-10-9/lib/python3.14/site-packages`;
retain that directory. No whole old user-package directory is added to the new
Python path, so unrelated old packages do not shadow the new Sage libraries.

The standard current-upstream ore_algebra build was attempted on macOS too.
Its optional Cython extensions require absent `sage.libs.arb` headers. The
unmodified Python module wheel was then built with `install_exact_ore.py` and
installed in the new Sage user directory. Exact Ore operations and the same
32 knot/diagram checks pass natively and under emulation. The three upstream
Sage dependency-metadata conflicts also occur in the native distribution;
see `validation/native_pip_check.txt`.

## Private AMI lifecycle verification

`validation/ami_lifecycle.json` records a real launch of the private AMI under
JonesRecOperator, SSM start and stop of a parent/child process group, an EC2
stop/start cycle, persistence of a saved marker, and Docker container startup
after restart. The test instance and original builder were both verified
stopped. No benchmark or annihilation computation ran. The older
`ami_receipt.json` records the earlier image-creation/dry-run stage; this later
lifecycle receipt supplies the actual boot and operation checks.

### U/V admission default

Use `column_policy.ColumnAdmission` for U/V orchestration. Initial admission
fills the available CPU slots across U and V, subject to the configured memory
ceiling; this is independent of knot. A memory-stopped column is held until a
different column completes after that stop. Checkpoints and transient free RAM
do not unlock it. Duplicate completion notices do not count. Persist the policy
state with the work store. If no runnable column remains, preserve checkpoints
and report capacity exhaustion instead of restarting indefinitely. Completed
U is still published before V.

A sole remaining worker is exempt from the normal 190 GiB concurrency stop:
on the 232 GiB container it can use up to a 224 GiB soft threshold, with a
228 GiB emergency threshold. The 232 GiB hard cgroup ceiling leaves host RAM
outside the container. These are safeguards, not a proof that an arbitrarily
large frontier will fit. If the single worker exhausts guarded capacity,
checkpoint/controlled-stop handling still takes precedence over an OOM.

### Checkpoint retention default (all knots)

The packed, compact, scalar-shared, and Laurent U/V checkpoint writers retain
only the latest verified, resumable generation per task by default. Writers
serialize publication, verify the replacement's complete hashed dependency
closure, publish it durably, and then atomically retire older manifests and
unshared payloads. A failed or interrupted save leaves the previous committed
checkpoint available. Mathematical inputs, results, and retained facts remain
immutable. Explicitly pinned migration/reuse source checkpoints are also kept
so their provenance remains recoverable.

Set `JONESREC_CHECKPOINT_RETENTION=all` only when checkpoint history is wanted.
Changing the default does not immediately rewrite existing stores: the next
successful checkpoint retires their superseded generations. New databases use
incremental vacuum to reclaim file space; old databases reuse freed pages and
need one-time offline compaction to shrink physically. The
`compact_checkpoints.py` utility supports the packed/compact stores used by this
8_11 backup; it also removes their interrupted-write orphan pieces. Other
legacy stores need format-aware compaction (or VACUUM after safe retirement).
Readers that must keep a historical checkpoint across subsequent saves must
pin it first. Backups must use a quiescent store or a consistent SQLite snapshot.

For 8_11, the verified compact backup holds about 29.4 GiB. The per-column
linear-growth scenario projects about 331 GiB of retained frontier databases
near the target layers; allow roughly 662–993 GiB of temporary working capacity
for replacement generations and SQLite WAL. These are planning scenarios, not
measured peak bounds: frontier size can grow nonlinearly or shrink, and V:1 and
V:2 have no committed sample and are interpolated from neighboring columns.
See `research/r8a_811_20261017/latest_retention_storage_estimate.json`.
