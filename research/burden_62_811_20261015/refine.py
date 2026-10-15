import copy,gzip,json,sys,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];sys.path.insert(0,str(ROOT/'twobridge'))
import burden_prefix as P
import burden_minimize as M
import structural_envelope as C
import structural_burden as B
H=Path(__file__).resolve().parent;name=sys.argv[1]
source=json.loads(gzip.decompress((H/(name+'_envelope.json.gz')).read_bytes()));assert source['complete']
target=H/(name+'_refined.json.gz');out=json.loads(gzip.decompress(target.read_bytes())) if target.exists() else {'knot':name,'records':[],'annihilation_started':False,'complete':False}
completed={(r['diagram'],r['core_power']) for r in out['records']}
for row in source['records']:
 if (row['diagram'],row['core_power']) in completed:continue
 t=time.perf_counter()
 if name=='8_11' and row['diagram'] in ('left','right') and row['core_power']>0:
  spec=row['selected_spec'];cert={'complete':False,'swaps':[],'skipped':True,'reason':'bounded pilot for the zero-core slide failed; retain the certified structural-envelope minimum'}
 else:spec,cert=P.refine(row['selected_spec'])
 entry={'diagram':row['diagram'],'core_power':row['core_power'],'prefix':cert,'selected_spec':spec,'envelope_move_path':row['certificate']['moves'],'exact_local_complete':False}
 if cert['complete']:
  path=copy.deepcopy(entry['envelope_move_path']);accepted=[]
  for iteration in range(100):
   spec,stats,local=M.refine_order(spec,200000,max_passes=100);poly=B.audit(spec,max_slots=200000)[0];tests=[];winner=None;score=stats['scalar_updates']
   for child,move in C.children(spec):
    try:cp,cs=B.audit(child,max_slots=200000,max_updates=stats['scalar_updates'])
    except RuntimeError as error:tests.append({'face':move['face'],'budget_exceeded':str(error)});continue
    assert cp==poly;tests.append({'face':move['face'],'work':cs['scalar_updates'],'slots':cs['peak_live_monomial_slots']})
    if cs['scalar_updates']<score:score=cs['scalar_updates'];winner=child,move
   if winner is None:break
   spec,move=winner;path.append(move);accepted.append({'iteration':iteration,'work':score})
  B.replay_moves(row['source_spec'],path,spec)
  entry.update(selected_spec=spec,selected_moves=path,stats=stats,polynomial=B.U.encode(poly),order_local_certificate=local,R3_neighbors=tests,accepted=accepted,exact_local_complete=winner is None and local['no_improving_adjacent_swap'])
 entry['seconds']=time.perf_counter()-t;out['records'].append(entry);target.write_bytes(gzip.compress(json.dumps(out).encode(),mtime=0));print(name,entry['diagram'],entry['core_power'],'full',cert['complete'],'swaps',len(cert['swaps']),'local',entry['exact_local_complete'],'work',entry.get('stats',{}).get('scalar_updates'),'seconds',round(entry['seconds'],2),flush=True)
out['complete']=True;target.write_bytes(gzip.compress(json.dumps(out).encode(),mtime=0));print('COMPLETE',name,flush=True)
