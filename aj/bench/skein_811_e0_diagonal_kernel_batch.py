"""Serial short guarded gates for remaining original diagonal leaves."""
import pathlib,subprocess,json
R=pathlib.Path(__file__).resolve().parents[2]
for i in range(119,126):
 m=f'K811E0Diagonal{i}Aliases811';log=pathlib.Path(f'/tmp/{m}.log')
 with log.open('w')as out:
  r=subprocess.run(['python3',str(R/'aj/memory_guard.py'),'--cwd',str(R/'lean'),'--','lake','env','lean','-o',f'.lake/build/lib/lean/JonesRec/Skein/{m}.olean',f'JonesRec/Skein/{m}.lean'],stdout=out,stderr=subprocess.STDOUT)
 print(json.dumps(dict(module=m,exit_code=r.returncode,log=str(log))),flush=True)
 if r.returncode:raise SystemExit(r.returncode)
