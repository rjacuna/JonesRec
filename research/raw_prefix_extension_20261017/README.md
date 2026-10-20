# Verified raw U-to-V continuation

`extend.py CODE RUN` installs incomplete V raw checkpoints from completed U raw
checkpoints if the frozen V event program strictly extends U's program. Run with
Sage Python, only while the coordinator is stopped; the exclusive store lock is
required. Runtime, transitive source, and input pins must match. All referenced
payload hashes and the new manifests are verified. Existing more advanced V
checkpoints are not replaced. The source checkpoint remains independently live.

The proof is induction over deterministic event evaluation with the same initial
boundary `(a,a;2b)` and orientation. Hence the U frontier equals the V frontier at
the prefix length. The V checkpoint is deliberately incomplete; its suffix is
executed normally. Fused states, channel weights, and framing are not reused.

For the stored 6_3 presentation the left prefix has 60 of 61 events, the right
prefix 175 of 176, and each suffix is `crossing(9,-1)`. The existing evaluator can
consume these checkpoints without changing its pinned runtime or algebra code.
The target heads reference immutable source chunks; existing reachability-based
checkpoint garbage collection preserves them while either head references them.

`test_extend.py` checks exact small continuation against uninterrupted evaluation
in both orientations and rejects unequal event prefixes.
