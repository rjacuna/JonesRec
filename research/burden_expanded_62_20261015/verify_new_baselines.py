"""Independently instrument the two newly measured power-9 reference plans."""
import gzip,json,sys
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];sys.path.insert(0,str(ROOT/'twobridge'))
import structural_burden as B
H=Path(__file__).resolve().parent;r=json.loads(gzip.decompress((H/'slides.json.gz').read_bytes()));rows=[]
for row in r['records']:
 if row['core_power']!=9:continue
 p,s=B.production_audit(row['previous_spec']);assert B.U.encode(p)==row['polynomial']
 for key in ['scalar_updates','peak_live_monomial_slots']:assert s[key]==row['previous_stats'][key]
 rows.append({'diagram':row['diagram'],'core_power':9,'production_updates':s['scalar_updates'],'production_peak_slots':s['peak_live_monomial_slots'],'exact_equal':True,'source_sha256':s['source_sha256']});print(row['diagram'],s['scalar_updates'],flush=True)
(H/'baseline_power9_verification.json').write_text(json.dumps({'complete':True,'records':rows},indent=2)+'\n');print('COMPLETE',flush=True)
