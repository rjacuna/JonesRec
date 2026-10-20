# Worker-owned 8_11 event trial

Launched on the existing r8a instance on 2026-10-18, within the unchanged
10:07:18 UTC computation deadline. No checkpoint data crosses the Mac.

The isolated trial restores original immutable U-left324 directly into32 actors,
then evaluates crossing event325. The primary run and right helper remain active.
The trial owns no primary checkpoint heads. Input chunk hardlinks, original
source snapshots, actor source snapshots and structural checkpoints all live
under attempt2/run/resident-trial, so the existing backup includes them.

The memory/deadline guard terminates only trial actors if shared cgroup headroom
falls below24GiB or at deadline minus5seconds. An interrupted event falls back to
the original324 input. A committed325 in this experiment finishes only its
one-event trial range; it does not mean the395-event U-left half is complete.
Exact comparison with the ordinary evaluator is pending its event325 output.

Local regression: three resident tests pass, including direct chunk import and
exact next-event equality against serial evaluation, partial publication recovery,
and exclusive coordinator ownership. This does not establish8_11 output equality.

Before destructive AWS cleanup, additionally validate resident global manifests,
all actor payload hashes, source snapshots and sample exact decoding from the
AWS-restored final backup. The existing primary/helper proof alone is insufficient
to establish that new resident output is resumable.
