"""Validate auxiliary failure certificates and marked scaling inputs."""
import gzip,json,sys,re
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];sys.path.insert(0,str(ROOT/'twobridge'))
import structural_burden as B
import tree_planner as P
H=Path(__file__).resolve().parent;load=lambda p:json.loads(gzip.decompress(p.read_bytes()));sc=load(H/'scaling.json.gz');assert sc['complete']
assert {(x['diagram'],x['core_power']) for x in sc['records']}=={(n,j) for n in ['left','right'] for j in [1,25]}
for x in sc['records']:
 B.replay_moves(x['source_spec'],x['selected_moves'],x['selected_spec']);slots,updates=map(int,re.search(r'slots=(\d+), updates=(\d+)',x['excluded']).groups());assert slots>x['slot_cap'] or updates>x['work_cap']
results=load(H/'small_results.json.gz');limits={x['diagram']:x['selected_stats']['scalar_updates'] for x in results['records'] if 'failed' not in x};old=load(ROOT/'research/burden_62_811_20261015/8_11_refined.json.gz');rows=json.loads((H/'tree_comparison.json').read_text());assert len(rows)==4
for x in rows:
 assert x['work_cap']==limits[x['diagram']]
 source=next(r for r in old['records'] if r['diagram']==x['diagram'] and r['core_power']==0);assert B.digest(P.plan(source['selected_spec'],x['method']))==x['plan_sha256']
 field='slot_cap' if 'slot' in x['excluded'] else 'work_cap';count,limit=map(int,re.search(r': (\d+)>(\d+)',x['excluded']).groups());assert limit==x[field] and count>limit
controls=json.loads((H/'baseline_orders.json').read_text());assert len(controls)==2
for x in controls:
 slots,updates=map(int,re.search(r'slots=(\d+), updates=(\d+)',x['excluded']).groups());assert slots>x['slot_cap'] and updates<x['work_cap']
 selected=next(r for r in results['records'] if r['diagram']==x['diagram']);assert selected['selected_stats']['peak_live_monomial_slots']<x['slot_cap']
(H/'auxiliary_verification.json').write_text(json.dumps({'complete':True,'scaling_marked_replays_and_caps':4,'comparative_tree_plan_hashes_and_caps':4,'same_budget_forward_controls':2,'annihilation_started':False},indent=2)+'\n');print('COMPLETE')
