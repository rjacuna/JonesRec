# 6_3 recovery and restart

All 214,416 states of the old U-left frontier were converted and
restored successfully. Its final event is 60/60 and is marked complete.
The new full restore took **101.65 seconds**; peak process
RSS through import and restore was **3.82 GiB**.
The old restore had exceeded 16 minutes without advancing and was stopped.
This does not compare new arithmetic: both concern recovering saved state.

One-time legacy conversion took 1562.67 seconds of wall time,
including an intentional pause during the uncontended 6_2 benchmarks. The new
format avoids repeating that conversion. No diagram events ran in the migration.

The user-authorized local continuation is recorded in `latest_63_launch.json`.
It uses `optimized.py`, four recoupling workers, a 4 GiB reserve, an 18 GiB
process-tree ceiling and one-half-first evaluation. It retains 480-second
checkpoints and saves committed groups on interruption. U is published before V;
no Hhat route is enabled. The original source and checkpoint remain unchanged.

A replaced launch watcher caught SIGTERM as a checkpoint request and remained
alive while waiting. It later failed the source-change guard; it started no
computation. The current watcher completed the guarded promotion and launched
one process. Its wait loop now exits on a stop request.

The continued computation has not yet produced U/V matrices or an annihilation
certificate. Neither migration success nor process launch is mathematical
completion. No AWS operation was performed.
