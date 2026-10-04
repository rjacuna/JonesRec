"""At most nine original guard modules, separately serialized under watchdog."""
from pathlib import Path
import argparse,subprocess,json,time
R=Path(__file__).resolve().parents[2];p=argparse.ArgumentParser();p.add_argument('modules',nargs='+');a=p.parse_args();assert len(a.modules)<=9
allowed={r['module']for r in json.loads((R/'out/qholo/skein_811_color2_first_axis_guard_manifest.json').read_text())['records']};rows=[]
for n in a.modules:
 assert n in allowed
 if (R/'out/qholo/skein_811_color2_first_axis_guard.pause').exists():print('Cooperative pause before '+n,flush=True);break
 log=Path('/tmp/'+n+'.log');assert not log.exists(),'Preserve old gate log'
 cmd=['python3',str(R/'aj/memory_guard.py'),'--cwd',str(R/'lean'),'--','lake','env','lean','-o','.lake/build/lib/lean/JonesRec/Skein/'+n+'.olean','JonesRec/Skein/'+n+'.lean']
 with log.open('w')as f:r=subprocess.run(cmd,cwd=R,stdout=f,stderr=subprocess.STDOUT)
 rows.append(dict(module=n,exit_code=r.returncode,log=str(log)));print(json.dumps(rows[-1]),flush=True)
 if r.returncode:break
(R/('out/qholo/skein_811_color2_first_axis_guard_batch_'+str(time.time_ns())+'.json')).write_text(json.dumps(rows,indent=2)+'\n')
