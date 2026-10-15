import copy,gzip,json,sys,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];sys.path.insert(0,str(ROOT/'twobridge'))
import burden_block_search as K
import structural_burden as B
import structural_envelope as C
import burden_minimize as M
import coalesced_burden as F
from skein_store import digest
H=Path(__file__).resolve().parent;source=ROOT/'research/burden_minimum_20261015/5_2/polished.json.gz';old=json.loads(gzip.decompress(source.read_bytes()));cap=old['slot_cap'];target=H/'receipt.json.gz'
r=json.loads(gzip.decompress(target.read_bytes())) if target.exists() else {'source_sha256':digest(old),'knot':'5_2','slot_cap':cap,'records':[],'complete':False,'annihilation_started':False};done={(x['diagram'],x['core_power']) for x in r['records']}
for row in old['records']:
 if (row['diagram'],row['core_power']) in done:continue
 t=time.perf_counter();best=row['selected_spec'];path=list(row['selected_moves']);history=[];previous=row['selected_stats'];oldpoly=B.U.decode(row['merged_polynomial'])
 rotation_path=H/'rotations.json.gz'
 if rotation_path.exists():
  rotation=json.loads(gzip.decompress(rotation_path.read_bytes()));seed=next((x for x in rotation['records'] if (x['diagram'],x['core_power'])==(row['diagram'],row['core_power'])),None)
  if seed and seed['selected_stats']['scalar_updates']<previous['scalar_updates']:best=seed['selected_spec'];path=list(seed['selected_moves'])
 for block in [4,5]:
  best,stats,cert=K.refine(best,cap,block=block,max_passes=10);history.append(cert)
 # Stronger combined neighbor: every R3 gets its own block/adjacent descent.
 trials=[]
 for iteration in range(4):
  winner=None;score=stats['scalar_updates']
  children=sorted(C.children(best),key=lambda pair:B.guess_key(B.guess(pair[0],budget=1000)))[:6]
  for child,move in children:
   try:cp,cs=B.audit(child,max_slots=cap,max_updates=20000000)
   except RuntimeError:continue
   assert cp==oldpoly
   child,cs,local=M.refine_order(child,cap,max_passes=4)
   child,cs,bc=K.refine(child,cap,block=4,max_passes=1,stride=3)
   trials.append({'iteration':iteration,'face':move['face'],'work':cs['scalar_updates']})
   if cs['scalar_updates']<score:score=cs['scalar_updates'];winner=child,move
  if winner is None:break
  best,move=winner;path.append(move);best,stats,cert=K.refine(best,cap,block=5,max_passes=12);history.append(cert)
 best,stats,cert=K.refine(best,cap,block=5,max_passes=30);history.append(cert)
 B.replay_moves(row['baseline_spec'],path,best);poly,checked=B.audit(best);assert poly==oldpoly and checked['scalar_updates']==stats['scalar_updates']
 fp,fs=F.audit(best);assert fp==poly
 entry={'diagram':row['diagram'],'core_power':row['core_power'],'baseline_spec':row['baseline_spec'],'previous_spec':row['selected_spec'],'selected_spec':best,'selected_moves':path,'previous_stats':previous,'selected_stats':stats,'merged_polynomial':B.U.encode(poly),'block_certificates':history,'compound_R3_trials':trials,'compound_R3_settings':{'rounds':4,'faces_per_round':6,'adjacent_passes':4,'block4_passes':1,'block4_stride':3},'coalesced_stats':fs,'seconds':time.perf_counter()-t};r['records'].append(entry);target.write_bytes(gzip.compress(json.dumps(r).encode(),mtime=0));print(row['diagram'],row['core_power'],previous['scalar_updates'],'->',stats['scalar_updates'],'coalesced',fs['total_updates_including_templates'],'seconds',round(entry['seconds'],2),flush=True)
r['complete']=True;target.write_bytes(gzip.compress(json.dumps(r).encode(),mtime=0));print('COMPLETE',flush=True)
