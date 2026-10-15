import copy,gzip,json,sys,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];sys.path.insert(0,str(ROOT/'twobridge'))
import structural_burden as B
import structural_envelope as C
import burden_block_search as K
import coalesced_burden as F
import shared_polynomial_burden as S
from skein_store import digest
H=Path(__file__).resolve().parent
load=lambda p:json.loads(gzip.decompress(p.read_bytes()))
a=load(H/'receipt.json.gz');b=load(H/'rotations.json.gz');old=load(ROOT/'research/burden_minimum_20261015/5_2/polished.json.gz');assert a['complete'] and b['complete'];rows=[]
for original,first,second in zip(old['records'],a['records'],b['records']):
 assert [(r['diagram'],r['core_power']) for r in [original,first,second]].count((original['diagram'],original['core_power']))==3
 bestrow=min([first,second],key=lambda r:r['selected_stats']['scalar_updates']);best=bestrow['selected_spec'];path=list(bestrow['selected_moves']);moves=[]
 for sweep in range(30):
  best,stats,cert=K.refine(best,old['slot_cap'],block=5,max_passes=30);winner=None;tests=[];score=stats['scalar_updates']
  for child,move in C.children(best):
   try:poly,cs=B.audit(child,max_slots=old['slot_cap'],max_updates=stats['scalar_updates'])
   except RuntimeError as error:tests.append({'face':move['face'],'excluded':str(error)});continue
   assert B.U.encode(poly)==original['merged_polynomial'];tests.append({'face':move['face'],'work':cs['scalar_updates']})
   if cs['scalar_updates']<score:score=cs['scalar_updates'];winner=child,move
  if winner is None:break
  best,move=winner;path.append(move);moves.append(move)
 B.replay_moves(original['baseline_spec'],path,best);poly,stats=B.audit(best);fp,fs=F.audit(best);sp,ss=S.audit(best);assert poly==fp==sp and B.U.encode(poly)==original['merged_polynomial']
 assert winner is None and cert['all_windows_no_improvement']
 row={'diagram':original['diagram'],'core_power':original['core_power'],'baseline_spec':original['baseline_spec'],'previous_spec':original['selected_spec'],'selected_spec':best,'selected_moves':path,'previous_stats':original['selected_stats'],'selected_stats':stats,'polynomial':B.U.encode(poly),'coalesced_stats':fs,'shared_stats':ss,'block_certificate':cert,'R3_local_neighbors':tests,'extra_R3_moves':moves,'exact_local_scope':'all permutations of every contiguous window of at most five crossings and all single admissible R3 plus deterministic reductions using inherited order; work objective under original family slot cap'}
 rows.append(row);(H/'final.json.gz').write_bytes(gzip.compress(json.dumps({'records':rows,'complete':False,'slot_cap':old['slot_cap'],'annihilation_started':False}).encode(),mtime=0));print(row['diagram'],row['core_power'],original['selected_stats']['scalar_updates'],'->',stats['scalar_updates'],'shared',ss['total_updates_including_templates'],flush=True)
r={'records':rows,'complete':True,'slot_cap':old['slot_cap'],'annihilation_started':False,'parents_sha256':{'expanded':digest(a),'rotations':digest(b),'original':digest(old)}};(H/'final.json.gz').write_bytes(gzip.compress(json.dumps(r).encode(),mtime=0));print('COMPLETE',flush=True)
