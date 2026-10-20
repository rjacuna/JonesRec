import sys,json,gzip,time
from pathlib import Path
HERE=Path(__file__).resolve().parent;ROOT=HERE.parents[1];sys.path[:0]=[str(HERE),str(ROOT/'twobridge')]
import generic as G
from generic import F,A,u,v
start=time.perf_counter();x=-(A**2*u**2+A**-2*u**-2);y=-(A**2*v**4+A**-2*v**-4)
refs=json.loads(gzip.decompress((ROOT/'research/burden_expanded_52_20261015/final.json.gz').read_bytes()))['records']
for s in ('U','V'):
 for j,expr in enumerate(json.loads((HERE/f'attempt/{s}_moments.json').read_text())):
  actual=F(expr);print(s,j,'denominator terms',len(actual.denominator().dict()),flush=True)
  if j>=4:continue
  r=next(r for r in refs if r['diagram']==s and r['core_power']==j)
  expected=sum(c*A**e*x**(b+bp)*y**d for e,b,bp,d,c in r['polynomial'])
  assert actual==expected,(s,j)
  print('PASS',s,j,flush=True)
print('all generic equal',time.perf_counter()-start)
