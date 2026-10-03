# Memory budget for computations

Run Lean builds/checks, Sage jobs, and other potentially large computations
through the repository watchdog:

```sh
python3 /Users/drakezhard/Projects/JonesRec/aj/memory_guard.py --cwd /path/to/working/directory -- command arguments
```

Use its default shared lock and limits. The lane is shared across checkouts in
`~/Library/Caches/JonesRec/memory_guard.lock`. It serializes computations and caps the
whole process family at 6 GiB of macOS physical footprint, including compressed
memory. It samples every 0.5 seconds and terminates the computation on critical
system memory pressure or 256 MiB of additional swap. Do not launch parallel
unguarded Lean/Sage workers or substitute RSS for physical-footprint accounting.

Exit code 86 means the guard stopped a computation. Inspect the status/log in
`out/memory_guard.jsonl*`, preserve completed certificates, and reduce the batch
or improve the representation before retrying. Do not automatically repeat the
same memory-exhausting job or raise its cap. Lightweight source inspection and
small unit tests can run while a guarded computation holds the lane.

The old `out/watchdog.sh` watches only pipeline command names and is insufficient
for certificate builds. Use `aj/memory_guard.py` instead.
