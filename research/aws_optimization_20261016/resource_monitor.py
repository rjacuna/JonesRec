"""Sample Docker cgroup counters; telemetry is not a durable proof checkpoint."""
import json,sys,time
from pathlib import Path
root=Path('/srv/jonesrec-benchmark/optimization_20261016')
deadline=int(sys.argv[1])
with (root/'results/resource_samples.jsonl').open('a',buffering=1) as output:
 while time.time()<deadline and not (root/'finish').exists():
  for p in Path('/sys/fs/cgroup/system.slice').glob('docker-*.scope'):
   try:
    row={'epoch':time.time(),'cgroup':p.name}
    row['cpu']={k:int(v) for k,v in (line.split() for line in (p/'cpu.stat').read_text().splitlines())}
    for name in ['memory.current','memory.peak']:
     row[name]=int((p/name).read_text())
    row['io']=(p/'io.stat').read_text()
    output.write(json.dumps(row)+'\n')
   except (FileNotFoundError,ProcessLookupError):pass
  time.sleep(.25)
