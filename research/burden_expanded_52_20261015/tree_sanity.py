"""Complete representative tree audits beyond the fail-fast comparison limit."""
import gzip,json,sys
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];sys.path.insert(0,str(ROOT/'twobridge'))
import tree_burden as T
import structural_burden as B
H=Path(__file__).resolve().parent;source=json.loads(gzip.decompress((ROOT/'research/burden_minimum_20261015/5_2/polished.json.gz').read_bytes()));out=[]
for r in source['records']:
 if (r['diagram'],r['core_power']) not in [('left',0),('left',1),('right',0)]:continue
 for method in ['greedy','window','window12']:
  p,s=T.audit(r['selected_spec'],method,cap=source['slot_cap'],work_cap=100*r['selected_stats']['scalar_updates']);assert B.U.encode(p)==r['merged_polynomial'];out.append({'diagram':r['diagram'],'core_power':r['core_power'],'stats':s,'exact_equal':True})
(H/'tree_sanity.json').write_text(json.dumps(out,indent=2)+'\n');print('COMPLETE',len(out))
