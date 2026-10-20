import subprocess,time,json,sys
from pathlib import Path
root=int(sys.argv[1]);folder=Path(__file__).resolve().parent;peak=0;count=0
with (folder/'rss_samples.jsonl').open('x') as stream:
 while True:
  rows={}
  for line in subprocess.check_output(['ps','-Ao','pid=,ppid=,rss='],text=True).splitlines():
   pid,parent,rss=map(int,line.split());rows[pid]=(parent,rss)
  if root not in rows:break
  descendants={root}
  while True:
   enlarged=descendants|{pid for pid,(parent,rss) in rows.items() if parent in descendants}
   if enlarged==descendants:break
   descendants=enlarged
  total=sum(rows[pid][1] for pid in descendants)*1024;peak=max(peak,total);count+=1
  stream.write(json.dumps({'time':time.time(),'aggregate_rss_bytes':total,'processes':len(descendants)})+'\n');stream.flush()
  time.sleep(2)
with (folder/'rss_summary.json').open('x') as f:json.dump({'peak_aggregate_rss_bytes':peak,'samples':count,'metric':'sum of RSS across parent and live descendants; shared pages may be counted more than once'},f,indent=2)
print('aggregate peak RSS',peak)
