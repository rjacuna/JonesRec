exec(open(__file__.replace('exact_probe.py','probe.py')).read().split('for name,path in')[0])
for name in ['6_2','8_11']:
 d=json.loads(gzip.decompress((H/(name+'_envelope.json.gz')).read_bytes()))
 for r in d['records']:
  if r['diagram'] not in ['U','V'] or r['core_power']!=0:continue
  t=time.perf_counter()
  try:
   p,s=B.audit(r['selected_spec'],max_slots=2000000,max_updates=20000000);out={'stats':s,'polynomial':B.U.encode(p)}
  except RuntimeError as e:out={'budget_exceeded':str(e)}
  out.update(knot=name,diagram=r['diagram'],seconds=time.perf_counter()-t);(H/(name+'_'+r['diagram']+'_exact_probe.json')).write_text(json.dumps(out));print(name,r['diagram'],out.get('budget_exceeded',out.get('stats',{}).get('scalar_updates')),round(out['seconds'],2),flush=True)
