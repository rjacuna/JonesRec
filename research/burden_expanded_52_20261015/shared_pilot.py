import gzip,json,sys,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];sys.path.insert(0,str(ROOT/'twobridge'))
import shared_polynomial_burden as S
import coalesced_burden as F
import structural_burden as B
H=Path(__file__).resolve().parent;source=json.loads(gzip.decompress((ROOT/'research/burden_minimum_20261015/5_2/polished.json.gz').read_bytes()));rows=[]
for row in source['records']:
 t=time.perf_counter();p,s=S.audit(row['selected_spec']);q,f=F.audit(row['selected_spec']);assert B.U.encode(p)==row['merged_polynomial'] and q==p
 r={'diagram':row['diagram'],'core_power':row['core_power'],'baseline_work':row['selected_stats']['scalar_updates'],'shared':s,'coalesced':f,'exact_equal':True,'seconds':time.perf_counter()-t};rows.append(r);(H/'shared_pilot.json').write_text(json.dumps(rows,indent=2)+'\n');print(row['diagram'],row['core_power'],r['baseline_work'],'shared',s['total_updates_including_templates'],'coalesced',f['total_updates_including_templates'],flush=True)
