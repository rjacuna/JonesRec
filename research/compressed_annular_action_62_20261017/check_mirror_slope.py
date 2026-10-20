import sys,json,time
from pathlib import Path
HERE=Path(__file__).resolve().parent;ROOT=HERE.parents[1]
sys.path[:0]=[str(ROOT/'twobridge'),str(HERE),str(ROOT/'research/compressed_annular_action_61_20261017')]
import thin_geometry as G
from capped_action import A,C
from packed_piece import evaluate_piece
st=time.perf_counter();parts,n,geo=G.split(-1)
v,stats=evaluate_piece(parts['inner'])
u=C.decode(json.loads((HERE/'thin/U_inner.json').read_text())['values']);w=C.decode(json.loads((HERE/'thin/V_inner.json').read_text())['values'])
outer={tuple(row) for row in json.loads((HERE/'thin/U_geometry.json').read_text())['parts']['outer']}
new_outer,_=evaluate_piece(parts['outer'])
assert new_outer==C.decode(json.loads((HERE/'thin/U_outer.json').read_text())['values'])
for i in range(-8,9):
 for j in range(-8,9):
  for si in (-1,1):
   for sj in (-1,1):
    out={}
    for key,p in u.items():A.accumulate(out.setdefault(key,{}),A.product(p,{(i,1,0,0):si}))
    for key,p in w.items():A.accumulate(out.setdefault(key,{}),A.product(p,{(j,0,0,0):sj}))
    if A.clean(out)==v:
     result={'U_factor':[i,1,0,0,si],'Vplus_factor':[j,0,0,0,sj],'seconds':time.perf_counter()-st,'open_vector_identity':True,'cut_strands':n}
     print(json.dumps(result),flush=True)
     with (HERE/'mirror_slope_identity.json').open('x') as f:json.dump(result,f,indent=2)
     with (HERE/'minus_inner.json').open('x') as f:json.dump({'values':C.encode(v),'geometry':geo,'stats':stats},f)
     sys.exit(0)
raise ValueError('no two-term open-vector identity found')
