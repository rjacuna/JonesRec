#!/usr/bin/env python3
"""Run one repository computation with a memory watchdog and a shared lane.

macOS accounting uses proc_pid_rusage's physical footprint, including compressed
pages; RSS alone can hide the allocation that exhausted this machine. An
independent guardian terminates only the launched process family if its budget,
system pressure, or swap-growth guard trips, or if the supervising runner dies.
"""
from __future__ import annotations

import argparse
import ctypes
import fcntl
import json
import os
from pathlib import Path
import re
import signal
import subprocess
import sys
import time
import uuid

ROOT = Path(__file__).resolve().parents[1]
HOST_LOCK = Path.home() / "Library/Caches/JonesRec/memory_guard.lock"
GIB = 1 << 30
LIMIT_EXIT = 86


class Usage(ctypes.Structure):
    # sys/resource.h RUSAGE_INFO_V0, a stable 96-byte ABI on this macOS host.
    _fields_ = [("uuid", ctypes.c_uint8 * 16)] + [(name, ctypes.c_uint64) for name in
        ("user", "system", "pkg", "interrupts", "pageins", "wired", "rss",
         "footprint", "start", "exit")]


class Meter:
    def __init__(self):
        if sys.platform != "darwin":
            raise RuntimeError("This watchdog requires macOS physical-footprint accounting")
        self.lib = ctypes.CDLL("/usr/lib/libproc.dylib", use_errno=True)
        self.lib.proc_pid_rusage.argtypes = [ctypes.c_int, ctypes.c_int, ctypes.c_void_p]
        self.lib.proc_pid_rusage.restype = ctypes.c_int

    def usage(self, pid):
        value = Usage()
        if self.lib.proc_pid_rusage(pid, 0, ctypes.byref(value)):
            return None
        return {"pid": pid, "start": value.start, "bytes": value.footprint}


def sysctl(name):
    return subprocess.check_output(["sysctl", "-n", name], text=True, timeout=3).strip()


def system_usage():
    pressure = int(sysctl("kern.memorystatus_vm_pressure_level"))
    swap = re.search(r"used\s*=\s*([\d.]+)([MG])", sysctl("vm.swapusage"))
    if swap is None:
        raise RuntimeError("Could not read system swap usage")
    return pressure, float(swap[1]) * (GIB if swap[2] == "G" else (1 << 20))


def processes():
    result = subprocess.check_output(["ps", "-axo", "pid=,ppid=,pgid="], text=True, timeout=3)
    return {int(pid): (int(parent), int(group)) for pid, parent, group in
            (line.split() for line in result.splitlines() if line.strip())}


def write_status(path, data):
    temporary = path.with_name(path.name + ".tmp")
    temporary.write_text(json.dumps(data, indent=2) + "\n")
    os.replace(temporary, path)


def record(log, event, **data):
    with log.open("a") as stream:
        stream.write(json.dumps({"time": time.time(), "event": event, **data}) + "\n")


def same_process(meter, identity):
    current = meter.usage(identity["pid"])
    return current is not None and current["start"] == identity["start"]


def terminate_family(meter, group, known):
    table = processes()
    # A surviving original member proves that this group has not been reused.
    owned_group = any(table.get(pid, (None, None))[1] == group and same_process(meter, identity)
                      for pid, identity in known.items())
    if owned_group:
        try:
            os.killpg(group, signal.SIGTERM)
        except (ProcessLookupError, PermissionError):
            # A denied group signal must not skip the birth-checked PID fallback.
            pass
    for identity in known.values():
        if same_process(meter, identity):
            try:
                os.kill(identity["pid"], signal.SIGTERM)
            except ProcessLookupError:
                pass
    time.sleep(0.3)
    if owned_group and any(same_process(meter, item) for item in known.values()):
        try:
            os.killpg(group, signal.SIGKILL)
        except (ProcessLookupError, PermissionError):
            # A denied group signal must not skip the birth-checked PID fallback.
            pass
    for identity in known.values():
        if same_process(meter, identity):
            try:
                os.kill(identity["pid"], signal.SIGKILL)
            except ProcessLookupError:
                pass


def guardian(args):
    os.fstat(args.lock_fd)  # The guardian keeps the lane locked if its runner dies.
    meter = Meter()
    known = {}
    initial = meter.usage(args.pid)
    if initial is not None and initial["start"] == args.birth:
        known[args.pid] = initial
    supervisor = {"pid": args.supervisor, "start": args.supervisor_birth}
    peak, last_report = 0, 0
    _, swap_start = system_usage()
    while True:
        try:
            table = processes()
            current_root = meter.usage(args.pid)
            if current_root is not None and current_root["start"] != args.birth:
                # PID reuse is not authority to signal the new process.
                record(args.log, "root_pid_reused")
                return LIMIT_EXIT
            family = {pid for pid, identity in known.items() if same_process(meter, identity)}
            if current_root is not None:
                family.add(args.pid)
            changed = True
            while changed:
                expanded = family | {pid for pid, (parent, group) in table.items()
                                     if parent in family or group == args.pid}
                changed, family = expanded != family, expanded
            readings = []
            for pid in family:
                value = meter.usage(pid)
                if value is not None:
                    known[pid] = value
                    readings.append(value)
            total = sum(item["bytes"] for item in readings)
            peak = max(peak, total)
            pressure, swap = system_usage()
            reason = None
            if not same_process(meter, supervisor):
                reason = "supervisor_exited"
            elif current_root is None and readings:
                reason = "root_command_exited_with_children"
            elif total > args.max_bytes:
                reason = "family_memory_limit"
            elif pressure >= 4:
                reason = "system_memory_critical"
            elif swap - swap_start > args.swap_growth_bytes:
                reason = "system_swap_growth_limit"
            status = {"state": "running", "pid": args.pid, "guardian_pid": os.getpid(),
                      "physical_footprint_bytes": total, "peak_footprint_bytes": peak,
                      "max_bytes": args.max_bytes, "pressure_level": pressure,
                      "swap_growth_bytes": int(swap - swap_start), "processes": readings,
                      "updated_at": time.time()}
            if reason is not None:
                status.update(state="terminated", reason=reason)
                write_status(args.status, status)
                record(args.log, "terminated", **status)
                terminate_family(meter, args.pid, known)
                return LIMIT_EXIT
            if not readings:
                status.update(state="finished")
                write_status(args.status, status)
                record(args.log, "finished", peak_footprint_bytes=peak)
                return 0
            if time.monotonic() - last_report >= 2:
                write_status(args.status, status)
                last_report = time.monotonic()
            time.sleep(args.interval)
        except Exception as error:
            record(args.log, "watchdog_error", error=str(error))
            terminate_family(meter, args.pid, known)
            return LIMIT_EXIT


def run(args):
    meter = Meter()  # Fail closed before launching a computation.
    pressure, _ = system_usage()
    if pressure >= 4:
        raise RuntimeError("System memory pressure is already critical; command was not started")
    args.log.parent.mkdir(parents=True, exist_ok=True)
    args.lock.parent.mkdir(parents=True, exist_ok=True)
    command = args.command[1:] if args.command[:1] == ["--"] else args.command
    if not command:
        raise ValueError("Supply a command after --")
    token = str(uuid.uuid4())
    status = args.log.with_name(args.log.name + "." + token + ".status.json")
    max_bytes = int(args.max_gib * GIB)
    child = watcher = None
    with args.lock.open("a+") as lane:
        record(args.log, "waiting_for_single_lane", token=token)
        fcntl.flock(lane, fcntl.LOCK_EX)
        # Pressure may have changed while this command waited for the lane.
        if system_usage()[0] >= 4:
            raise RuntimeError("System memory pressure is critical; command was not started")
        print(f"memory guard: one job; {args.max_gib:g} GiB family cap; status {status}", flush=True)
        try:
            child = subprocess.Popen(command, cwd=args.cwd, start_new_session=True)
            identity = meter.usage(child.pid)
            # Very short commands may exit before the first process sample.
            if identity is None and child.poll() is not None:
                record(args.log, "short_command_finished", token=token, exit_code=child.returncode)
                return child.returncode
            if identity is None:
                raise RuntimeError("Could not obtain launched process identity")
            owner = meter.usage(os.getpid())
            watcher = subprocess.Popen([sys.executable, str(Path(__file__).resolve()), "_guardian",
                "--pid", str(child.pid), "--birth", str(identity["start"]),
                "--supervisor", str(os.getpid()), "--supervisor-birth", str(owner["start"]),
                "--max-bytes", str(max_bytes), "--swap-growth-bytes", str(int(args.swap_growth_gib * GIB)),
                "--lock-fd", str(lane.fileno()),
                "--interval", str(args.interval), "--log", str(args.log), "--status", str(status)],
                start_new_session=True, pass_fds=(lane.fileno(),))
            record(args.log, "started", token=token, pid=child.pid, guardian_pid=watcher.pid,
                   max_bytes=max_bytes, cwd=str(args.cwd))

            def interrupted(signum, frame):
                raise KeyboardInterrupt

            signal.signal(signal.SIGTERM, interrupted)
            signal.signal(signal.SIGINT, interrupted)
            while child.poll() is None:
                if watcher.poll() is not None:
                    terminate_family(meter, child.pid, {child.pid: identity})
                    return LIMIT_EXIT
                time.sleep(0.1)
            # Let the guardian finish its final accounting and catch leftover children.
            try:
                watch_exit = watcher.wait(timeout=2)
            except subprocess.TimeoutExpired:
                terminate_family(meter, child.pid, {child.pid: identity})
                watcher.terminate()
                watcher.wait(timeout=3)
                watch_exit = 0
            code = LIMIT_EXIT if watch_exit == LIMIT_EXIT else child.returncode
            record(args.log, "runner_finished", token=token, exit_code=code)
            return code
        except BaseException:
            if child is not None:
                identity = meter.usage(child.pid)
                if identity is not None:
                    terminate_family(meter, child.pid, {child.pid: identity})
                elif child.poll() is None:
                    # A live unreaped Popen PID cannot be reused. Failure of the
                    # accounting API must not leave its launched group running.
                    try:
                        os.killpg(child.pid, signal.SIGTERM)
                        child.wait(timeout=0.3)
                    except subprocess.TimeoutExpired:
                        os.killpg(child.pid, signal.SIGKILL)
                        child.wait(timeout=3)
                    except ProcessLookupError:
                        pass
            if watcher is not None:
                try:
                    watcher.wait(timeout=2)
                except subprocess.TimeoutExpired:
                    watcher.terminate()
            raise


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    if sys.argv[1:2] == ["_guardian"]:
        for name in ("pid", "birth", "supervisor", "supervisor-birth", "max-bytes", "swap-growth-bytes", "lock-fd"):
            parser.add_argument("--" + name, type=int, required=True)
        parser.add_argument("--interval", type=float, required=True)
        parser.add_argument("--log", type=Path, required=True)
        parser.add_argument("--status", type=Path, required=True)
        sys.exit(guardian(parser.parse_args(sys.argv[2:])))
    parser.add_argument("--max-gib", type=float, default=6,
                        help="Physical-footprint cap for the whole command family (default: 6 GiB)")
    parser.add_argument("--swap-growth-gib", type=float, default=0.25)
    parser.add_argument("--interval", type=float, default=0.5)
    parser.add_argument("--cwd", type=Path, default=Path.cwd())
    parser.add_argument("--lock", type=Path, default=HOST_LOCK,
                        help="User-wide lane shared across repository checkouts")
    parser.add_argument("--log", type=Path, default=ROOT / "out/memory_guard.jsonl")
    parser.add_argument("command", nargs=argparse.REMAINDER)
    args = parser.parse_args()
    if args.max_gib <= 0 or args.swap_growth_gib <= 0 or not 0 < args.interval <= 1:
        parser.error("Positive limits and a sampling interval between 0 and 1 second are required")
    args.cwd, args.log, args.lock = args.cwd.resolve(), args.log.resolve(), args.lock.resolve()
    try:
        sys.exit(run(args))
    except KeyboardInterrupt:
        sys.exit(130)


if __name__ == "__main__":
    main()
