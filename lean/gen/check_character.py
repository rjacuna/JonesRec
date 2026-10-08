"""Compile the Character development and its local imports in dependency order.

Run after the usual Lake/mathlib setup. Each Lean process is bounded and runs
sequentially by default to avoid parallel matrix certificates exhausting RAM.
This does not regenerate data or treat a Sage computation as a Lean proof.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import signal
import subprocess
import time

LEAN = Path(__file__).resolve().parents[1]
IMPORT = re.compile(r"^\s*(?:public\s+)?import\s+(JonesRec(?:\.\w+)+)\s*$", re.MULTILINE)


STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def unexpected_axioms(logtext):
    """Audit every printed dependency list, including Lean's multiline format."""
    used = set()
    for group in re.findall(r"depends on axioms:\s*\[([^]]*)\]", logtext):
        used.update(name.strip() for name in group.split(",") if name.strip())
    return sorted(used - STANDARD_AXIOMS)


def ordered_sources(roots):
    seen, visiting, ordered = set(), set(), []

    def visit(name):
        if name in seen:
            return
        if name in visiting:
            raise ValueError(f"cyclic import: {name}")
        visiting.add(name)
        path = LEAN / (name.replace(".", "/") + ".lean")
        source = path.read_text()
        for dependency in IMPORT.findall(source):
            visit(dependency)
        visiting.remove(name)
        seen.add(name)
        ordered.append(path)

    for root in roots:
        visit(root)
    return ordered


def compile_sources(sources, memory, timeout, report, threads=1):
    records = []
    logs = LEAN / ".lake/character-check"
    logs.mkdir(parents=True, exist_ok=True)
    report.parent.mkdir(parents=True, exist_ok=True)
    for source in sources:
        relative = source.relative_to(LEAN)
        output = LEAN / ".lake/build/lib/lean" / relative.with_suffix(".olean")
        output.parent.mkdir(parents=True, exist_ok=True)
        logfile = logs / (str(relative.with_suffix("")).replace("/", "-") + ".log")
        digest = hashlib.sha256(source.read_bytes()).hexdigest()
        started = time.monotonic()
        with logfile.open("w") as log:
            process = subprocess.Popen(["lake", "env", "lean", "-j", str(threads), "-DrelaxedAutoImplicit=false", "-DmaxSynthPendingDepth=3", "-M", str(memory), "-o", str(output), str(source)],
                                       cwd=LEAN, stdout=log, stderr=subprocess.STDOUT, start_new_session=True)
            try:
                code = process.wait(timeout=timeout)
            except subprocess.TimeoutExpired:
                os.killpg(process.pid, signal.SIGKILL)
                process.wait()
                code = 124
        logtext = logfile.read_text()
        nonstandard = unexpected_axioms(logtext)
        rejected_trust = bool(nonstandard) or any(token in logtext for token in ["sorryAx", "ofReduceBool", "declaration uses 'sorry'"])
        source_changed = digest != hashlib.sha256(source.read_bytes()).hexdigest()
        record = dict(source=str(relative), sha256=digest, source_changed=source_changed,
                      unexpected_axioms=nonstandard,
                      exit_code=code, rejected_trust=rejected_trust,
                      seconds=round(time.monotonic()-started, 2), log=str(logfile))
        records.append(record)
        report.write_text(json.dumps(records, indent=2) + "\n")
        passed = code == 0 and not rejected_trust and not source_changed
        print(f"{'PASS' if passed else 'FAIL'} {relative} ({record['seconds']}s)", flush=True)
        if not passed:
            print(logtext[-6000:])
            return 1
    return 0


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--module", action="append", help="root module (default: JonesRec.Character)")
    parser.add_argument("--list", action="store_true", help="print the build order without compiling")
    parser.add_argument("--memory", type=int, default=10000, help="Lean memory limit in MB")
    parser.add_argument("--threads", type=int, default=1, help="Lean threads per process (default: 1)")
    parser.add_argument("--timeout", type=int, default=1200, help="seconds per module")
    parser.add_argument("--report", type=Path, default=LEAN / ".lake/character-check.json")
    args = parser.parse_args()
    sources = ordered_sources(args.module or ["JonesRec.Character"])
    if args.list:
        print("\n".join(str(path.relative_to(LEAN)) for path in sources))
    else:
        raise SystemExit(compile_sources(sources, args.memory, args.timeout, args.report, args.threads))
