#!/usr/bin/env python3
"""Lightweight supervisor for serial, individually guarded denominator jobs.

The supervisor itself does not perform a large computation or hold the
shared lane. Every exporter, Lean build and readback runs under the default
memory_guard. A nonzero result, including a guard stop, ends the sweep;
there is no automatic retry. Completed, unchanged proof batches are retained.
"""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[2]
OUT = ROOT / "out/holonomic_source/parallel_811"
GUARD = ROOT / "aj/memory_guard.py"
SOURCE_SHA256 = "06369159567084fe53947536bd8e95fa206c4c0eb08dd9482de775f49c8989ce"
STD = {"propext", "Classical.choice", "Quot.sound"}
COUNTS = {"index": 784, "color": 2873}


def write_json(path, value):
    temporary = path.with_suffix(path.suffix + ".tmp")
    temporary.write_text(json.dumps(value, indent=2) + "\n")
    temporary.replace(path)


def guarded(cwd, arguments, log):
    with log.open("w") as output:
        result = subprocess.run([sys.executable, str(GUARD), "--cwd", str(cwd), "--", *arguments],
                                cwd=ROOT, stdout=output, stderr=subprocess.STDOUT, check=False)
    if result.returncode:
        raise RuntimeError(f"Guarded step failed with exit {result.returncode}: {log}")


def validate(mode, batch, batch_size):
    manifest_path = OUT / f"{mode}_denominator_batch{batch}_export.json"
    readback_path = OUT / f"{mode}_denominator_batch{batch}_readback.json"
    log = Path(f"/tmp/third_{mode}_denominator_b{batch}_build.log")
    if not all(p.is_file() for p in (manifest_path, readback_path, log)):
        return None
    manifest, readback = json.loads(manifest_path.read_text()), json.loads(readback_path.read_text())
    if manifest["source_sha256"] != SOURCE_SHA256 or manifest["batch_size"] != batch_size:
        return None
    first, last = manifest["original_denominator_indices"]
    if [first, last] != [batch*batch_size, min((batch+1)*batch_size, COUNTS[mode])]:
        return None
    for key, hash_key in (("module_path", "module_sha256"), ("factor_path", "factor_module_sha256")):
        if hashlib.sha256((ROOT/manifest[key]).read_bytes()).hexdigest() != manifest[hash_key]:
            return None
        if readback[hash_key] != manifest[hash_key]:
            return None
    if readback["source_sha256"] != SOURCE_SHA256 or readback["original_denominator_indices"] != [first, last]:
        return None
    text = log.read_text()
    if "Build completed successfully" not in text or "error:" in text or "sorryAx" in text:
        return None
    rows = re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", text, re.S)
    axioms = {name: set(value.replace("\n", "").replace(" ", "").split(","))-{""}
              for name, value in rows}
    expected = {f"{manifest['module']}.D{i}.{t}" for i in range(first, last)
                for t in ("factor_binding", "denominator_ne", "actual_denominator_ne")}
    expected.add(manifest["module"] + ".coordinate_checks")
    if any(name not in axioms or not axioms[name] <= STD for name in expected):
        return None
    olean = ROOT / "lean/.lake/build/lib/lean" / (manifest["module"].replace(".", "/") + ".olean")
    if not olean.is_file():
        return None
    status = re.search(r"memory guard:.*?status ([^\n]+)", text)
    state = json.loads(Path(status[1]).read_text())
    if state["state"] != "finished" or state["swap_growth_bytes"] > 0:
        return None
    return {"batch": batch, "module": manifest["module"], "module_path": manifest["module_path"],
            "module_sha256": manifest["module_sha256"],
            "factor_module_sha256": manifest["factor_module_sha256"],
            "original_denominator_indices": [first, last],
            "coordinate_references": readback["original_coordinate_references_checked"],
            "scoped_printed_audits": len(expected), "all_scoped_audits_standard_only": True,
            "peak_footprint_bytes": state["peak_footprint_bytes"],
            "swap_growth_bytes": state["swap_growth_bytes"],
            "additional_swap_bytes": max(0, state["swap_growth_bytes"]),
            "build_log": str(log), "kernel_build_passed": True, "independent_readback_passed": True}


def sweep(mode, batch_size, resume_validated=False):
    if batch_size < 1:
        raise ValueError("Positive batch size required")
    start = time.monotonic()
    count = (COUNTS[mode] + batch_size-1)//batch_size
    progress_path = OUT / f"{mode}_denominator_kernel_sweep.json"
    resumed = None
    if progress_path.exists():
        previous = json.loads(progress_path.read_text())
        if previous.get("state") == "failed":
            if not resume_validated:
                raise RuntimeError("Previous sweep failed; inspect and change the failing job before an explicit restart")
            if previous.get("source_sha256") != SOURCE_SHA256 or previous.get("mode") != mode or previous.get("batch_size") != batch_size:
                raise RuntimeError("Cannot resume a different immutable source or batch layout")
            failed_batch = len(previous["completed"])
            if failed_batch >= count or validate(mode, failed_batch, batch_size) is None:
                raise RuntimeError("The failed batch still lacks a completed, matching kernel proof and readback; it will not be retried")
            raw = progress_path.read_bytes()
            digest = hashlib.sha256(raw).hexdigest()
            snapshot = progress_path.with_name(progress_path.stem + "_failed_" + digest[:16] + ".json")
            if snapshot.exists() and snapshot.read_bytes() != raw:
                raise RuntimeError("Saved failure snapshot differs")
            if not snapshot.exists():
                snapshot.write_bytes(raw)
            resumed = {"failure_snapshot": str(snapshot), "failure_snapshot_sha256": digest,
                       "previous_error": previous.get("error"), "validated_failed_batch": failed_batch,
                       "completed_failed_batch_reused_without_retry": True}
    progress = {"source_sha256": SOURCE_SHA256, "mode": mode, "batch_size": batch_size,
                "batches_total": count, "original_denominators_total": COUNTS[mode],
                "state": "running", "completed": [], "all_original_denominators_kernel_checked": False,
                "actual_matrix_transport_kernel_bound": False, "ann_all_proved": False}
    if resumed is not None:
        progress["resumed_from_validated_checkpoint"] = resumed
    write_json(progress_path, progress)
    try:
        for batch in range(count):
            record = validate(mode, batch, batch_size)
            cached = record is not None
            if record is None:
                guarded(ROOT, [sys.executable, "aj/bench/certificate_811_transport_denominators.py",
                               "--group", mode, "--batch", str(batch), "--batch-size", str(batch_size)],
                        Path(f"/tmp/third_{mode}_denominator_b{batch}_export.log"))
                manifest = json.loads((OUT/f"{mode}_denominator_batch{batch}_export.json").read_text())
                guarded(ROOT/"lean", ["lake", "build", manifest["module"]],
                        Path(f"/tmp/third_{mode}_denominator_b{batch}_build.log"))
                guarded(ROOT, [sys.executable, "aj/bench/certificate_811_transport_denominator_readback.py",
                               "--manifest", str(OUT/f"{mode}_denominator_batch{batch}_export.json")],
                        Path(f"/tmp/third_{mode}_denominator_b{batch}_readback.log"))
                record = validate(mode, batch, batch_size)
                if record is None:
                    raise RuntimeError(f"Completed guarded jobs lack valid proof/readback evidence: batch{batch}")
            progress["completed"].append(record)
            progress["elapsed_seconds"] = time.monotonic()-start
            write_json(progress_path, progress)
            print(json.dumps({"mode": mode, "batch": batch, "cached": cached,
                              "original_denominator_indices": record["original_denominator_indices"],
                              "peak_footprint_bytes": record["peak_footprint_bytes"]}), flush=True)
        if sum(b["original_denominator_indices"][1]-b["original_denominator_indices"][0]
               for b in progress["completed"]) != COUNTS[mode]:
            raise RuntimeError("Incomplete original denominator coverage")
        progress["state"] = "finished"
        progress["all_original_denominators_kernel_checked"] = True
        write_json(progress_path, progress)
    except Exception as error:
        progress["state"] = "failed"
        progress["error"] = str(error)
        progress["elapsed_seconds"] = time.monotonic()-start
        write_json(progress_path, progress)
        print(str(error), file=sys.stderr, flush=True)
        return 1
    return 0


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--group", choices=COUNTS, required=True)
    parser.add_argument("--batch-size", type=int, default=16)
    parser.add_argument("--resume-validated", action="store_true",
                        help="Resume only when the formerly failed batch now has matching completed proof/readback evidence; preserve its failure snapshot")
    args = parser.parse_args()
    raise SystemExit(sweep(args.group, args.batch_size, args.resume_validated))
