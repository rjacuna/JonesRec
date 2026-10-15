"""Descend to a certified local minimum for exact-cost R3 and order moves."""
import copy,gzip,json,sys,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];sys.path.insert(0,str(ROOT/'twobridge'))
import burden_minimize as M
import structural_burden as B
from structural_burden import U,G
from skein_store import digest
name=sys.argv[1];H=Path(__file__).resolve().parent/name
parent=json.loads(gzip.decompress((H/'receipt.json.gz').read_bytes()));assert parent['complete']
r=copy.deepcopy(parent);r['deep_parent_sha256']=digest(parent);r['records']=[];r['complete']=False;cap=r['slot_cap']
for entry in parent['records']:
 start=time.perf_counter();row=copy.deepcopy(entry);best=row['selected_spec'];path=list(row['selected_moves']);accepted=[];done=False
 for iteration in range(30):
  best,stats,local=M.refine_order(best,cap,max_passes=60)
  exact=None
  if len(best['order'])<=9:best,stats,exact=M.exact_orders(best,cap)
  edges=U.edges_of(best);tests=[];winner=None;score=(stats['scalar_updates'],stats['peak_live_monomial_slots'])
  for face in G.r3_faces(edges):
   ee=G.r3(edges,face);ee,extra,counts=G.simplify(ee);verts=sorted({v for v,h in ee});ren={v:i for i,v in enumerate(verts)}
   child=copy.deepcopy(best);child.update(edges=B.encoded(B.normalize(ee)),factor=U.encode((G.Poly(U.decode(best['factor']))*extra).d),order=[ren[v] for v in best['order'] if v in ren],contracted_crossings=len(verts))
   move={'face':[list(h) for h in face],'R1_R2_counts':counts,'extra_factor':U.encode(extra.d),'result_edges_sha256':digest(child['edges']),'result_order':child['order']}
   try:poly,cs=B.audit(child,max_slots=cap)
   except RuntimeError as error:
    tests.append({'face':move['face'],'infeasible_budget':str(error)});continue
   assert U.encode(poly)==row['merged_polynomial']
   tests.append({'face':move['face'],'work':cs['scalar_updates'],'slots':cs['peak_live_monomial_slots']})
   childscore=(cs['scalar_updates'],cs['peak_live_monomial_slots'])
   if childscore<score:score=childscore;winner=child,move,cs
  if winner is None:
   done=local['no_improving_adjacent_swap'];break
  best,move,stats=winner;path.append(move);accepted.append({'iteration':iteration,'work':stats['scalar_updates']})
 # A complete final no-improvement pass is required to claim local minimality.
 B.replay_moves(row['baseline_spec'],path,best)
 final,stats=B.audit(best);assert U.encode(final)==row['merged_polynomial'] and stats['scalar_updates']<=row['selected_stats']['scalar_updates']
 aa,_=B.audit(best,merge_meridians=False);assert U.encode(aa)==row['unmerged_polynomial']
 row.update(selected_spec=best,selected_stats=stats,selected_moves=path,order_local_certificate=local,exact_order_certificate=exact,r3_local_certificate={'complete':done,'rounds':iteration+1,'final_neighbors':tests,'accepted':accepted,'scope':'all adjacent order swaps and all admissible R3 moves followed by deterministic reductions, using the inherited filtered order; fixed family slot cap'},polish_seconds=time.perf_counter()-start)
 r['records'].append(row);(H/'polish_checkpoint.json.gz').write_bytes(gzip.compress(json.dumps(r).encode(),mtime=0))
 print(name,row['diagram'],row['core_power'],'work',entry['selected_stats']['scalar_updates'],'->',stats['scalar_updates'],'local',done,'rounds',iteration+1,flush=True)
r.update(complete=True,selected_burden={'peak_live_monomial_slots':max(x['selected_stats']['peak_live_monomial_slots'] for x in r['records']),'scalar_updates':sum(x['selected_stats']['scalar_updates'] for x in r['records'])})
(H/'polished.json.gz').write_bytes(gzip.compress(json.dumps(r).encode(),mtime=0));print('COMPLETE',name,r['selected_burden'],flush=True)
