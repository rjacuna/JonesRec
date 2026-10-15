"""Exhaust a small R3/reduction orbit and every crossing order in it."""
import sys,json,gzip,copy,time
from collections import deque
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];sys.path.insert(0,str(ROOT/'twobridge'))
import burden_minimize as M
import structural_burden as B
from structural_burden import U,G
from skein_store import digest
knot,name,power=sys.argv[1],sys.argv[2],int(sys.argv[3]);H=Path(__file__).resolve().parent
old=json.loads(gzip.decompress((ROOT/'research/burden_search_20261015'/knot/'receipt.json.gz').read_bytes()))
row=next(r for r in old['records'] if r['diagram']==name and r['core_power']==power);source=row['selected_spec'];cap=old['selected_burden']['peak_live_monomial_slots']
def canonical(spec):
 result=copy.deepcopy(spec);result['edges']=B.encoded(G.decode(G.canonical(U.edges_of(spec))));result['order']=list(range(len(result['edges'])//4));return result
root=canonical(source);key=lambda s:digest({'edges':s['edges'],'factor':s['factor'],'loops':s['loops']})
seen={key(root):0};queue=deque([0]);nodes=[root];arcs=[];optima=[];best=None;started=time.perf_counter();limit=2000
while queue and len(nodes)<limit:
 i=queue.popleft();spec=nodes[i];chosen,stats,cert=M.exact_orders(spec,cap,max_n=9)
 poly,_=B.audit(chosen);assert U.encode(poly)==row['merged_polynomial']
 optima.append({'node':i,'certificate':cert,'stats':{k:v for k,v in stats.items() if k!='trace'}})
 if best is None or (stats['scalar_updates'],stats['peak_live_monomial_slots'])<(best['stats']['scalar_updates'],best['stats']['peak_live_monomial_slots']):best={'node':i,'spec':chosen,'stats':stats}
 e=U.edges_of(spec)
 for face in G.r3_faces(e):
  ee=G.r3(e,face);ee,extra,counts=G.simplify(ee)
  child=copy.deepcopy(spec);child.update(edges=B.encoded(ee),factor=U.encode((G.Poly(U.decode(spec['factor']))*extra).d));child=canonical(child);k=key(child)
  if k not in seen:seen[k]=len(nodes);nodes.append(child);queue.append(seen[k])
  arcs.append({'from':i,'to':seen[k],'face':[list(x) for x in face],'reductions':counts,'extra':U.encode(extra.d)})
 if len(optima)%20==0:print('ORBIT',knot,name,power,'done',len(optima),'queued',len(queue),'nodes',len(nodes),flush=True)
complete=not queue
result={'knot':knot,'diagram':name,'core_power':power,'source_receipt_sha256':digest(old),'source_spec':source,'canonical_root':root,'slot_cap':cap,'nodes':nodes,'arcs':arcs,'optima':optima,'best':best,'orbit_exhausted':complete,'pending_nodes':list(queue),'seconds':time.perf_counter()-started,'scope':'R3 followed by deterministic existing R1/R2 reductions, canonical vertex/gauge normalization, and all crossing orders; NO R2 births or other isotopies'}
path=H/f'orbit_{knot}_{name}_{power}.json.gz';assert not path.exists();path.write_bytes(gzip.compress(json.dumps(result).encode(),mtime=0));print('COMPLETE',knot,len(nodes),len(optima),'exhausted',complete,'best',best['stats']['scalar_updates'],flush=True)
