"""Bounded split C3 gates, each acquires the shared watchdog lane separately.
Maximum12modules per invocation; cooperative pause between gates, no retries.
"""
from pathlib import Path
import argparse,subprocess,json,time,hashlib
R=Path(__file__).resolve().parents[2];p=argparse.ArgumentParser();p.add_argument('modules',nargs='+');a=p.parse_args();assert len(a.modules)<=12
D='JonesRec/Skein/K811Color2FirstAxisPacked/FULLINCIDENT_N_1_C3Split';rows=[]
for n in a.modules:
 assert n=='Sum'or n=='Assembly'or(n.startswith('Cross')and len(n)==7 and n[5:].isdigit()and 0<=int(n[5:])<19)
 pause=R/'out/qholo/skein_811_color2_first_axis_c3.pause'
 if pause.exists():print('Cooperative pause before '+n,flush=True);break
 log=Path('/tmp/K811Color2FirstAxisPacked_C3Split_'+n+'.log')
 assert not log.exists(), 'Refuse overwriting existing gate log'
 cmd=['python3',str(R/'aj/memory_guard.py'),'--cwd',str(R/'lean'),'--','lake','env','lean','-o','.lake/build/lib/lean/'+D+'/'+n+'.olean',D+'/'+n+'.lean']
 with log.open('w')as f:r=subprocess.run(cmd,cwd=R,stdout=f,stderr=subprocess.STDOUT)
 rows.append(dict(module=n,exit_code=r.returncode,log=str(log)))
 print(json.dumps(rows[-1]),flush=True)
 if r.returncode:break
(R/('out/qholo/skein_811_color2_first_axis_c3_batch_'+str(time.time_ns())+'.json')).write_text(json.dumps(rows,indent=2)+'\n')
