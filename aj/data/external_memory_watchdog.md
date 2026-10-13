# Fast evaluator with an external memory watchdog

2026-10-13: the preferred configuration on this 24 GiB machine is the existing
in-memory evaluator with external supervision. Disk contraction remains an
explicit option. The watchdog never switches storage mode, reduces worker
count, or increases checkpoint frequency automatically.

```sh
PYTHONPATH=twobridge python3 twobridge/supervise_longitude.py \
  --knot 4_1 --rebuild-longitude --workers 1 --db out/guarded_fast.sqlite
```

The supervisor CLI enables the watchdog by default. Direct evaluator commands
are unchanged. Use `--no-watchdog` for the previous one-shot supervisor behavior.
Programmatic callers opt in with `supervise(..., policy=WatchdogPolicy())`.

## Behavior

On macOS the supervisor reads `kern.memorystatus_vm_pressure_level` through
`sysctlbyname`, without starting a polling subprocess. It stops the computation
at OS warning or critical pressure. These values follow Apple's
[XNU pressure conversion and sysctl handler](https://github.com/apple-oss-distributions/xnu/blob/main/bsd/kern/kern_memorystatus_notify.c).
On Linux it uses host `MemAvailable/MemTotal`, stopping at 10% available by
default and requiring at least 15% for recovery.

The supervisor:

1. Monitors pressure once per second in a separate process from Sage.
2. Terminates only its own child process group, including worker processes;
   forces termination of survivors after the coordinator's grace period.
3. Waits for 15 consecutive seconds of recovered system memory pressure.
4. Relaunches the same command, settings, source snapshot and database. The
   evaluator resumes from its existing completed checkpoints, including worker
   shards that had not yet been imported into the coordinator's database.
5. Stops automatic retries if the next pressure termination has made no new
   durable progress. At most three automatic restarts are allowed by default,
   even when checkpoints advance.

Explicit user stops are never restarted. Ordinary computation failures and
memory-monitor errors are not retried. A producer source change prevents
automatic resume under different task identities. Launches, observations,
retry decisions, completion progress and exit statuses have durable receipts.

Progress inspection occurs after a child exits, not during its computation.
Only binding metadata is needed to detect a checkpoint committed just before
its process died, even if the corresponding progress message was never emitted.
Checkpoint coefficients are not loaded into the watchdog's RAM.

## Configuration

| Flag | Default | Meaning |
|---|---|---|
| `--watchdog-poll-seconds` | 1 | Pressure sampling interval. |
| `--watchdog-recovery-seconds` | 15 | Continuous healthy interval before restart. |
| `--watchdog-terminate-seconds` | 3 | Maximum coordinator termination grace. |
| `--watchdog-max-restarts` | 3 | Total automatic retries per supervisor invocation. |
| `--watchdog-stall-retries` | 1 | Retries permitted without a newer durable checkpoint/result. |
| `--watchdog-rss-gib` | disabled | Optional aggregate RSS backstop for the child and descendants. |
| `--watchdog-available-percent` | 10 | Linux low-memory threshold. |
| `--watchdog-recovered-percent` | 15 | Linux recovery threshold. |

`--no-watchdog-system-pressure` is available when an explicit RSS backstop is
preferred. A watchdog with both mechanisms disabled is rejected. Summed RSS
counts shared fork pages repeatedly; the native system-pressure signal is the
default on this machine so that shared pages alone do not cause early kills.

For other checkpoint-aware commands, place their complete command after
`--command`. Give the supervisor the child's facts database with `--db` before
that separator. A command that has no checkpoint support will simply start
again, and is therefore not made resumable by this wrapper.

Use this external supervisor instead of also specifying the older
`--memory-limit-gib` child watchdog: only terminations initiated by the external
supervisor trigger its automatic retry policy.

## Performance and limits

The evaluator's hot loop, arithmetic, worker count and checkpoint cadence are
unchanged. The macOS pressure query measured about 1.8 microseconds per sample
over 10,000 read-only calls on this machine. This measures the query, not all
supervisor overhead; it is not a guarantee of zero runtime impact. Receipt:
`external_watchdog_sensor_20261013.json`.

Killing a process loses work since its last completed checkpoint. That work and
checkpoint loading must be repeated. Restarting can release accumulated caches
or wait out temporary pressure from other applications, but cannot reduce a
frontier's intrinsic live-memory requirement. If the same layer is too large
each time, the watchdog stops rather than looping forever. There is no claim
that this makes 6_2 fit in 24 GiB. No 6_2 or larger case was run.

Pressure sampling is best-effort protection, not an OS allocation ceiling;
large allocations can outpace a sample. No emergency checkpoint is attempted
at high pressure, and no disk mode is silently enabled.

## Verification

- Real child allocation beyond a small test RSS limit: termination and resume
  from the committed checkpoint, including a commit without a progress event.
- Native pressure reads, Linux threshold/recovery hysteresis, retry limits,
  stopping on unchanged progress, changed-source refusal and monitor failure.
- A worker ignoring SIGTERM is still killed after its coordinator exits.
- User cancellation during recovery does not relaunch the computation.
- An actual 4_1 in-memory Laurent computation was killed immediately after a
  checkpoint and resumed to the same complete polynomial and statistics.
- Existing supervisor exit/signal and worker-interruption regressions passed.
- Full trefoil construction and stored-A certification passed through the
  default supervisor CLI, with in-memory evaluation and no disk-mode flags.

Tests use controlled observations and small child allocations; no real host
memory-pressure event was deliberately created.

```sh
PYTHONPATH=twobridge python3 -m unittest test_external_memory_watchdog
PYTHONPATH=twobridge sage -python -m unittest test_watchdog_laurent
PYTHONPATH=twobridge sage -python twobridge/test_longitude_upgrade.sage \
  Upgrade.test_supervisor_exit_signal_and_user_stop Upgrade.test_interrupt_running_pool
```

Pre-change sources are retained in
`out/skein_sources/before-external-watchdog-ca666312b6c0f71d/`.
Existing large-knot jobs and checkpoints were not restarted or modified.
