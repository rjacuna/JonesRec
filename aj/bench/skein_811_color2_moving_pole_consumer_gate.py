"""Check the frozen actual moving-pole consumer after its observed prerequisites.

This only admits three named Lean modules, under the default shared watchdog.
It waits on exact observed process identities, stops on changed inputs or a
failed prerequisite, and never retries a failed consumer. It is not W2/Ann
acceptance, nor permission to extend the physical readout chain.
"""
import argparse
import hashlib
import json
import re
import subprocess
import sys
import time
from pathlib import Path

from certificate_811_target_source_sparse_finish import process_identity

ROOT = Path(__file__).resolve().parents[2]
STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def check_pins(items):
    for item in items:
        path = ROOT / item["path"]
        raw = path.read_bytes()
        if len(raw) != item["bytes"] or hashlib.sha256(raw).hexdigest() != item["sha256"]:
            raise ValueError("changed frozen consumer input: " + str(path))


def axiom_reports(log, endpoints):
    text = Path(log).read_text()
    if "error:" in text or "sorryAx" in text:
        raise ValueError("failed prerequisite: " + str(log))
    result = []
    for endpoint in endpoints:
        matches = list(re.finditer(re.escape(endpoint) +
                                  r"'?\s+depends on axioms:\s*\[([^]]*)\]", text))
        if len(matches) != 1:
            raise ValueError("missing/ambiguous endpoint report: " + endpoint)
        axioms = {x.strip() for x in matches[0].group(1).split(",") if x.strip()}
        if not axioms <= STANDARD_AXIOMS:
            raise ValueError("nonstandard endpoint axioms: " + endpoint)
        result.append(dict(endpoint=endpoint, axioms=sorted(axioms)))
    return result


def guarded_success(log):
    text = Path(log).read_text()
    matches = re.findall(r"^memory guard: one job; 6 GiB family cap; status (.+)$", text, re.M)
    if len(matches) != 1:
        raise ValueError("missing/ambiguous default watchdog identity: " + str(log))
    status_path = Path(matches[0])
    if not status_path.is_absolute():
        status_path = ROOT / status_path
    status = json.loads(status_path.read_text())
    if (status["state"] != "finished" or status["max_bytes"] != 6*2**30
            or status["peak_footprint_bytes"] > 6*2**30
            or status["swap_growth_bytes"] > 256*2**20):
        raise ValueError("watchdog did not finish within default limits: " + str(log))
    token = re.search(r"\.([0-9a-f-]{36})\.status\.json$", str(status_path)).group(1)
    journal = Path(str(status_path).removesuffix("." + token + ".status.json"))
    # A bounded streaming tail avoids reading the entire shared journal.
    with journal.open("rb") as stream:
        stream.seek(max(0, journal.stat().st_size - 16*2**20))
        lines = stream.read().decode().splitlines()
    exits = []
    for line in lines:
        try:
            event = json.loads(line)
        except json.JSONDecodeError:
            continue  # partial first/last line in the bounded shared tail
        if event.get("token") == token and event.get("event") == "runner_finished":
            exits.append(event["exit_code"])
    if exits != [0]:
        raise ValueError("no unique successful watchdog exit: " + str(log))
    return dict(status=str(status_path),token=token,exit_code=0)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--manifest", type=Path, required=True)
    args = parser.parse_args()
    data = json.loads(args.manifest.read_text())
    if data["schema"] != "811.actual.moving.pole.consumer.gate.v1":
        raise ValueError("wrong gate manifest")
    check_pins(data["inputs"])
    pending = []
    for item in data["prerequisites"]:
        identity = process_identity(item["pid"])
        if identity == item["observed_identity"]:
            pending.append(item)
        elif identity is not None:
            raise ValueError("prerequisite PID reused; preserve attempt")
    print(json.dumps(dict(stage="waiting_for_observed_prerequisites",
                          pids=[x["pid"] for x in pending])), flush=True)
    while pending:
        next_pending = []
        for item in pending:
            identity = process_identity(item["pid"])
            if identity == item["observed_identity"]:
                next_pending.append(item)
            elif identity is not None:
                raise ValueError("prerequisite PID reused; preserve attempt")
        pending = next_pending
        if pending:
            time.sleep(5)
    check_pins(data["inputs"])
    for item in data["prerequisites"]:
        guarded_success(item["log"])
        axiom_reports(item["log"], item["endpoints"])
        if not (ROOT / item["olean"]).is_file():
            raise ValueError("prerequisite produced no olean")
    phases = data["modules"]
    log = ROOT / data["log"]
    # A fresh exclusive log is the admission record. No second try is automatic.
    phase_runner = (
        "import json,subprocess,sys\n"
        "phases=json.loads(sys.argv[1])\n"
        "for phase in phases:\n"
        " print(json.dumps({'phase':phase['module']}),flush=True)\n"
        " result=subprocess.run(['lake','env','lean','-o',phase['olean'],phase['source']])\n"
        " print(json.dumps({'phase':phase['module'],'exit_code':result.returncode}),flush=True)\n"
        " if result.returncode: sys.exit(result.returncode)\n"
    )
    with log.open("x") as stream:
        result = subprocess.run([
            sys.executable, str(ROOT / "aj/memory_guard.py"),
            "--cwd", str(ROOT / "lean"), "--", sys.executable,
            "-c", phase_runner, json.dumps(phases),
        ], stdout=stream, stderr=subprocess.STDOUT)
    print(json.dumps(dict(stage="consumer_gate_returned", exit_code=result.returncode,
                          log=str(log))), flush=True)
    if result.returncode:
        raise SystemExit(result.returncode)
    resource = guarded_success(log)
    check_pins(data["inputs"])
    reports = [report for phase in phases for report in axiom_reports(log, phase["endpoints"])]
    for phase in phases:
        if not (ROOT / "lean" / phase["olean"]).is_file():
            raise ValueError("successful consumer omitted an olean")
    receipt = ROOT / data["output"]
    with receipt.open("x") as stream:
        json.dump(dict(schema="811.actual.moving.pole.consumer.gate.result.v1",
                       manifest=str(args.manifest), log=str(log), exit_code=0,
                       endpoint_reports=reports, actual_moving_pole_component_checked=True,
                       resource=resource,
                       whole_W2_readout_proved=False, ann_all_proved=False,
                       root_acceptance_pending=True), stream, indent=2)
        stream.write("\n")
    print(json.dumps(dict(stage="named_consumer_endpoints_checked", path=str(receipt))), flush=True)


if __name__ == "__main__":
    main()
