"""Recompute production costs, local certificates and small exact minima."""
import gzip,json,sys,copy,re
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];sys.path.insert(0,str(ROOT/'twobridge'))
import burden_minimize as M
import structural_burden as B
from structural_burden import U,G
from skein_store import digest
name=sys.argv[1];H=Path(__file__).resolve().parent;path=H/name/('polished.json.gz' if (H/name/'polished.json.gz').exists() else 'receipt.json.gz');r=json.loads(gzip.decompress(path.read_bytes()));assert r['complete']
old=json.loads(gzip.decompress((ROOT/r['source_receipt_path']).read_bytes()));assert digest(old)==r['source_receipt_sha256']
expected={(x['diagram'],x['core_power']) for x in old['records']};assert len(r['records'])==len(expected) and {(x['diagram'],x['core_power']) for x in r['records']}==expected

def table_min(cert):
 n=cert['crossings'];assert len(cert['transition_costs'])==n*(1<<(n-1)) if n else not cert['transition_costs']
 assert {(mask,v) for mask,v,p,c in cert['transition_costs']}=={(mask,v) for mask in range(1<<n) for v in range(n) if not mask>>v&1}
 dp={0:0}
 for mask,v,peak,cost in sorted(cert['transition_costs'],key=lambda x:(x[0].bit_count(),x[0],x[1])):
  if mask in dp and peak<=cert['slot_cap']:
   dest=mask|1<<v;dp[dest]=min(dp.get(dest,10**100),dp[mask]+cost)
 assert dp[(1<<n)-1]+cert['final_factor_updates']==cert['minimum_scalar_updates']

checks=[]
for row in r['records']:
 B.replay_moves(row['baseline_spec'],row['selected_moves'],row['selected_spec'])
 poly,stats=B.production_audit(row['selected_spec'])
 assert U.encode(poly)==row['merged_polynomial']
 for k in ('scalar_updates','peak_live_monomial_slots'):assert stats[k]==row['selected_stats'][k]
 assert stats['peak_live_monomial_slots']<=r['slot_cap'] and stats['scalar_updates']<=row['previous_stats']['scalar_updates']
 aa,_=B.audit(row['baseline_spec'],merge_meridians=False);bb,_=B.audit(row['selected_spec'],merge_meridians=False);assert aa==bb and U.encode(bb)==row['unmerged_polynomial']
 _,s,cert=M.refine_order(row['selected_spec'],r['slot_cap'],max_passes=1)
 if row['order_local_certificate']['no_improving_adjacent_swap']:assert cert['no_improving_adjacent_swap'] and not cert['swaps']
 r3cert=row.get('r3_local_certificate')
 if r3cert and r3cert['complete']:
  edges=U.edges_of(row['selected_spec']);faces=G.r3_faces(edges)
  assert {tuple(map(tuple,t['face'])) for t in r3cert['final_neighbors']}=={tuple(f) for f in faces}
  for face in faces:
   ee=G.r3(edges,face);ee,extra,counts=G.simplify(ee);verts=sorted({v for v,h in ee});ren={v:i for i,v in enumerate(verts)}
   child=copy.deepcopy(row['selected_spec']);child.update(edges=B.encoded(B.normalize(ee)),factor=U.encode((G.Poly(U.decode(child['factor']))*extra).d),order=[ren[v] for v in child['order'] if v in ren])
   try:pp,ss=B.audit(child,max_slots=r['slot_cap'])
   except RuntimeError as error:
    m=re.search(r'slots=(\d+), updates=(\d+)',str(error));assert m and (int(m[1])>r['slot_cap'] or int(m[2])>stats['scalar_updates']);continue
   assert U.encode(pp)==row['merged_polynomial'] and ss['scalar_updates']>=stats['scalar_updates']
 exact=row['exact_order_certificate']
 if exact:
  table_min(exact);_,ss,newcert=M.exact_orders(row['selected_spec'],r['slot_cap'])
  assert newcert['transition_costs']==exact['transition_costs'] and ss['scalar_updates']==exact['minimum_scalar_updates']==stats['scalar_updates']
 checks.append({'diagram':row['diagram'],'core_power':row['core_power'],'production_counts':stats,'local_optimum_replayed':cert['no_improving_adjacent_swap'],'exact_fixed_graph_order_minimum':bool(exact),'all_single_R3_neighbors_checked':bool(r3cert and r3cert['complete'])})
 print('VERIFIED',name,row['diagram'],row['core_power'],flush=True)
aggregate={'peak_live_monomial_slots':max(x['production_counts']['peak_live_monomial_slots'] for x in checks),'scalar_updates':sum(x['production_counts']['scalar_updates'] for x in checks)};assert aggregate==r['selected_burden']
# Check closure of the entire small R3/reduction orbit, not just a sampled path.
orbitpath=H/f'orbit_{name}_left_0.json.gz';orbit=json.loads(gzip.decompress(orbitpath.read_bytes()));assert orbit['orbit_exhausted'] and not orbit['pending_nodes']
def canonical(s):
 t=copy.deepcopy(s);t['edges']=B.encoded(G.decode(G.canonical(U.edges_of(s))));t['order']=list(range(len(t['edges'])//4));return t
key=lambda s:digest({'edges':s['edges'],'factor':s['factor'],'loops':s['loops']})
assert canonical(orbit['source_spec'])==orbit['canonical_root']==orbit['nodes'][0]
rootfull,_=B.audit(orbit['source_spec'],merge_meridians=False)
gauge=copy.deepcopy(orbit['canonical_root']);gauge['order']=orbit['source_spec']['order']
ga,gstats=B.production_audit(gauge);sa,sstats=B.production_audit(orbit['source_spec']);assert ga==sa
for k in ('scalar_updates','peak_live_monomial_slots'):assert gstats[k]==sstats[k]
minima=[]
for i,spec in enumerate(orbit['nodes']):
 arcs=[a for a in orbit['arcs'] if a['from']==i];faces=G.r3_faces(U.edges_of(spec));assert {tuple(map(tuple,a['face'])) for a in arcs}=={tuple(f) for f in faces}
 for a in arcs:
  ee=G.r3(U.edges_of(spec),list(map(tuple,a['face'])));ee,extra,counts=G.simplify(ee);child=copy.deepcopy(spec);child.update(edges=B.encoded(ee),factor=U.encode((G.Poly(U.decode(spec['factor']))*extra).d));child=canonical(child)
  assert key(child)==key(orbit['nodes'][a['to']]) and counts==a['reductions'] and U.encode(extra.d)==a['extra']
 plan,stats,proof=M.exact_orders(spec,orbit['slot_cap']);stored=next(x['certificate'] for x in orbit['optima'] if x['node']==i);table_min(stored)
 assert proof['transition_costs']==stored['transition_costs'] and stats['scalar_updates']==stored['minimum_scalar_updates']
 full,_=B.audit(plan,merge_meridians=False);assert full==rootfull
 minima.append(stats['scalar_updates'])
assert min(minima)==orbit['best']['stats']['scalar_updates']
po,ps=B.production_audit(orbit['best']['spec']);assert ps['scalar_updates']==min(minima) and po==sa
result={'knot':name,'receipt_sha256':digest(r),'all_production_counts_verified':True,'all_relative_polynomials_equal':True,'all_selected_move_sequences_replayed':True,'family_burden':aggregate,'local_order_optima_verified':sum(x['local_optimum_replayed'] for x in checks),'R3_local_optima_verified':sum(x['all_single_R3_neighbors_checked'] for x in checks),'exact_fixed_graph_order_minima':sum(x['exact_fixed_graph_order_minimum'] for x in checks),'checks':checks,'small_orbit':{'nodes':len(orbit['nodes']),'closure_verified':True,'every_crossing_order_covered':True,'minimum_scalar_updates':min(minima),'scope':orbit['scope']},'global_minimum_over_all_presentations_proved':False}
(H/name/'verification.json').write_text(json.dumps(result,indent=2)+'\n');print('COMPLETE',name,aggregate,'orbit minimum',min(minima),flush=True)
