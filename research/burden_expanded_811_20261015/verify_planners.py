"""Check heap planner choices against edge counts, and exact small outputs."""
import gzip,json,sys
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];sys.path.insert(0,str(ROOT/'twobridge'))
import tree_planner as P
import tree_audit as A
import u_tree_engine as T
import structural_burden as B
from collections import Counter
H=Path(__file__).resolve().parent;old=json.loads(gzip.decompress((ROOT/'research/burden_62_811_20261015/8_11_refined.json.gz').read_bytes()));records=[]
for row in old['records']:
 if row['core_power']!=0:continue
 spec=row['selected_spec'];n=len(spec['order']);edges=T.diagram_edges(spec)
 for method in ['greedy','balanced','product']:
  steps,root=P.plan(spec,method);regions={v:{v} for v in range(n)};owner={v:v for v in range(n)}
  for node,left,right in steps:
   counts=Counter();cuts=Counter()
   for a,b,w in edges:
    a=owner[a//4];b=owner[b//4]
    if a!=b:counts[min(a,b),max(a,b)]+=1;cuts[a]+=1;cuts[b]+=1
   candidates=[]
   pairs=counts if counts else [(a,b) for i,a in enumerate(sorted(regions)) for b in sorted(regions)[i+1:]]
   for a,b in pairs:
    out=cuts[a]+cuts[b]-2*counts[a,b];size=len(regions[a])+len(regions[b])
    score=(out,cuts[a]+cuts[b],size) if method=='greedy' else ((cuts[a]+cuts[b],out,size) if method=='product' else (max(out,cuts[a],cuts[b]),cuts[a]+cuts[b],out,size))
    candidates.append((score,a,b))
   _,aa,bb=min(candidates);assert (left,right)==(aa,bb)
   regions[node]=regions[left]|regions[right]
   for v in regions[node]:owner[v]=node
   del regions[left],regions[right]
  assert set(regions)=={root} and len(regions[root])==n;records.append({'diagram':row['diagram'],'method':method,'all_merges_checked':len(steps)})
small=json.loads(gzip.decompress((ROOT/'research/burden_minimum_20261015/5_2/polished.json.gz').read_bytes()));fixtures=[]
for row in small['records']:
 if (row['diagram'],row['core_power']) not in [('left',0),('left',1),('right',0)]:continue
 for method in ['greedy','balanced','product']:
  assert P.plan(row['selected_spec'],method)==T.plan(row['selected_spec'],method)
  p,s=A.audit(row['selected_spec'],method,cap=200000,work_cap=1000000);assert B.U.encode(p)==row['merged_polynomial'];fixtures.append({'diagram':row['diagram'],'power':row['core_power'],'method':method,'exact_equal':True})
(H/'planner_verification.json').write_text(json.dumps({'complete':True,'records':records,'fixtures':fixtures},indent=2)+'\n');print('COMPLETE',len(records),len(fixtures))
