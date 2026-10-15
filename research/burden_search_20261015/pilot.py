import sys,time,json,gzip
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];sys.path.insert(0,str(ROOT/'twobridge'))
from structural_burden import *
from le_geometry import peripheral,as_curve
from k811_longitude_first_jet import basis
spec,_=U.compile_diagram([as_curve(peripheral(7,5,0)[0])]+basis(3),r3=200,beam=50)
print('PROFILE',profile(spec),flush=True)
(HERE:=Path(__file__).resolve().parent).joinpath('pilot_52.json.gz').write_bytes(gzip.compress(json.dumps(spec).encode(),mtime=0))
p,s=audit(spec,progress=lambda r:print(r,flush=True));print('AUDIT',{k:v for k,v in s.items() if k!='trace'},flush=True)
