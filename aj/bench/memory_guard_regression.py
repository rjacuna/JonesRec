#!/usr/bin/env python3
"""Small process-level watchdog tests; total test allocations stay below 300 MiB."""
import json
import os
from pathlib import Path
import signal
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parents[2]
GUARD = ROOT / "aj/memory_guard.py"


def alive(pid):
    result = subprocess.run(["ps", "-p", str(pid), "-o", "state="], capture_output=True, text=True)
    return result.returncode == 0 and result.stdout.strip() and not result.stdout.strip().startswith("Z")


def eventually(test, seconds=5):
    end = time.monotonic() + seconds
    while time.monotonic() < end:
        if test():
            return
        time.sleep(0.05)
    raise AssertionError("Watchdog condition did not arrive")


def main():
    with tempfile.TemporaryDirectory(prefix="jonesrec-memory-guard-") as folder:
        folder = Path(folder)
        log, lane = folder / "guard.jsonl", folder / "lane.lock"
        prefix = [sys.executable, str(GUARD), "--max-gib", "0.0625", "--interval", "0.1",
                  "--lock", str(lane), "--log", str(log), "--"]
        result = subprocess.run(prefix + [sys.executable, "-c", "import time,sys;time.sleep(.4);sys.exit(7)"],
                                capture_output=True, text=True, timeout=10)
        assert result.returncode == 7, result.stdout + result.stderr
        records = [json.loads(line) for line in log.read_text().splitlines()]
        assert any(item.get("peak_footprint_bytes", 0) > 0 for item in records)

        child_file = folder / "child.pid"
        source = """import os,time
child=os.fork()
if child==0:
    memory=bytearray(256*1024*1024)
    time.sleep(20)
else:
    open(%r,'w').write(str(child))
    time.sleep(20)
""" % str(child_file)
        unrelated = subprocess.Popen([sys.executable, "-c", "import time;time.sleep(20)"],
                                     start_new_session=True)
        try:
            result = subprocess.run(prefix + [sys.executable, "-c", source],
                                    capture_output=True, text=True, timeout=10)
            assert result.returncode == 86, result.stdout + result.stderr
            child = int(child_file.read_text())
            eventually(lambda: not alive(child))
            assert alive(unrelated.pid), "Watchdog signalled a process outside its computation family"
        finally:
            unrelated.terminate()
            unrelated.wait(timeout=5)
        records = [json.loads(line) for line in log.read_text().splitlines()]
        assert any(item.get("reason") == "family_memory_limit" for item in records)

        # Killing the supervisor must not leave its launched computation running.
        orphan_file = folder / "orphan.pid"
        source = "import os,time;open(%r,'w').write(str(os.getpid()));time.sleep(20)" % str(orphan_file)
        wrapper = subprocess.Popen(prefix + [sys.executable, "-c", source], stdout=subprocess.DEVNULL,
                                   stderr=subprocess.PIPE)
        try:
            eventually(orphan_file.exists)
            orphan = int(orphan_file.read_text())
            eventually(lambda: any(json.loads(line).get("event") == "started" and
                                   json.loads(line).get("pid") == orphan
                                   for line in log.read_text().splitlines()))
            os.kill(wrapper.pid, signal.SIGKILL)
            wrapper.wait(timeout=5)
            eventually(lambda: not alive(orphan))
        finally:
            if wrapper.poll() is None:
                wrapper.kill()
                wrapper.wait()

        timeline = folder / "timeline"
        def command(label):
            return [sys.executable, "-c", "import time;p=%r;f=open(p,'a');f.write(%r);f.flush();"
                    "time.sleep(.4);f.write(%r);f.flush()" % (str(timeline), "begin" + label + "\n", "end" + label + "\n")]
        first = subprocess.Popen(prefix + command("A"), stdout=subprocess.DEVNULL, stderr=subprocess.PIPE)
        second = None
        try:
            eventually(lambda: timeline.exists() and "beginA" in timeline.read_text())
            second = subprocess.Popen(prefix + command("B"), stdout=subprocess.DEVNULL, stderr=subprocess.PIPE)
            assert first.wait(timeout=10) == 0
            assert second.wait(timeout=10) == 0
            assert timeline.read_text().splitlines() == ["beginA", "endA", "beginB", "endB"]
        finally:
            for process in (first, second):
                if process is not None and process.poll() is None:
                    process.terminate()
                    process.wait(timeout=5)
        print(json.dumps({"normal_exit_preserved": True, "physical_footprint_sampled": True,
                          "descendant_allocation_terminated": True, "unrelated_processes_not_signalled": True,
                          "supervisor_death_cleans_computation": True, "shared_lane_serializes_commands": True}))


if __name__ == "__main__":
    main()
