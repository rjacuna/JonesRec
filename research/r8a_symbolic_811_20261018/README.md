# Bounded r8a symbolic 8_11 computation

Resumes the portable structural U-left checkpoint at event 324 / 395 and
211,200 states. Original Mac inputs, snapshots and checkpoint are retained.
The cloud successor requires Sage 10.10 and verifies every original snapshot,
checkpoint manifest and payload before rebinding the identical structural codec
to the Linux runtime. Changed code is confined to parallel scheduling and the
computation-budget marker; exact generic kernels and codec remain unchanged.

Up to 32 independent workers are used for event arithmetic, fusion groups,
both U and V channel-weight batches, insertion moments and column reductions.
Memory admission, task width and dependencies constrain actual concurrency.
The container has a 232 GiB limit with a 16 GiB reserve and no swap. The cloud
all-stage, both-weight path passed exact 5_2 U/V matrix comparisons locally.

The user requested TWO HOURS OF COMPUTATION, excluding setup and backup.
The budget begins only after restoring U-left 324. `computation_start.json`
records that epoch and deadline. A guest systemd timer requests a checkpoint
stop after 7200 seconds. Setup has a separate fail-safe. Finalization has time
for writing, exporting and restoring the backup rather than stealing compute
budget. No automatic computation restart or unrelated knot run is allowed.

Latest immutable checkpoints are exported to S3 with a manifest published last.
The host restores every exported file, verifies all hashes and source snapshots,
checks checkpoint payload hashes plus sample exact decoding, and runs SQLite
integrity checks where applicable. It publishes `restoration_verified.json`
only after those checks. The local controller independently retrieves that
proof and manifest, verifies the manifest digest and required checkpoint files,
then stops the instance, detaches and deletes its new EBS volumes, confirms
those deletions, and only THEN terminates the instance. Without that proof,
EBS is retained and an attention-required status is reported.

`cloud_receipt.json`, `controller_status.json`, `latest_status.json` and the S3
status key identify live state. The Codex heartbeat `monitor-symbolic-8-11-r8a-run`
monitors meaningful failures and final verification/cleanup. The existing Mac
run remains paused. No older AWS checkpoint backup or volume is deleted.
