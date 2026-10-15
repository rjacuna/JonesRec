"""Try every cyclic start and both orientations of each saved crossing order."""
import gzip,json,sys,time,copy
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];sys.path.insert(0,str(ROOT/'twobridge'))
import structural_burden as B
import burden_block_search as K
H=Path(__file__).resolve().parent;old=json.loads(gzip.decompress((ROOT/'research/burden_minimum_20261015/5_2/polished.json.gz').read_bytes()));rows=[]
for row in old['records']:
 t=time.perf_counter();source=row['selected_spec'];best=copy.deepcopy(source);stats=row['selected_stats'];trials=[];n=len(best['order'])
 for reverse in [False,True]:
  order=source['order'][::(-1 if reverse else 1)]
  for start in range(n):
   candidate=copy.deepcopy(source);candidate['order']=order[start:]+order[:start]
   try:p,cs=B.audit(candidate,max_slots=old['slot_cap'],max_updates=stats['scalar_updates'])
   except RuntimeError as error:trials.append({'reverse':reverse,'start':start,'excluded':str(error)});continue
   assert B.U.encode(p)==row['merged_polynomial'];trials.append({'reverse':reverse,'start':start,'work':cs['scalar_updates']})
   if cs['scalar_updates']<stats['scalar_updates']:best,stats=candidate,cs
 if stats['scalar_updates']<row['selected_stats']['scalar_updates']:best,stats,cert=K.refine(best,old['slot_cap'],block=5,max_passes=30)
 else:cert=None
 rows.append({'diagram':row['diagram'],'core_power':row['core_power'],'selected_spec':best,'selected_stats':stats,'selected_moves':row['selected_moves'],'baseline_spec':row['baseline_spec'],'block_certificate':cert,'trials':trials,'seconds':time.perf_counter()-t});(H/'rotations.json.gz').write_bytes(gzip.compress(json.dumps({'complete':False,'records':rows}).encode(),mtime=0));print(row['diagram'],row['core_power'],row['selected_stats']['scalar_updates'],'->',stats['scalar_updates'],round(time.perf_counter()-t,2),flush=True)
(H/'rotations.json.gz').write_bytes(gzip.compress(json.dumps({'complete':True,'records':rows}).encode(),mtime=0));print('COMPLETE',flush=True)
