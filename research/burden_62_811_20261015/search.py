import gzip,json,sys,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];sys.path.insert(0,str(ROOT/'twobridge'))
import structural_envelope as C
from skein_store import digest
H=Path(__file__).resolve().parent
for name,path in [('6_2','narrow_62_20261015/presentation_family.json.gz'),('8_11','narrow_811_20261015/selected_family.json.gz')]:
 d=json.loads(gzip.decompress((H.parent/path).read_bytes()));rows=d['families']['7']['records'] if name=='6_2' else d['records']
 target=H/(name+'_envelope.json.gz');out=json.loads(gzip.decompress(target.read_bytes())) if target.exists() else {'knot':name,'source':path,'source_sha256':digest(d),'records':[],'complete':False,'annihilation_started':False}
 completed={(r['diagram'],r['core_power']) for r in out['records']}
 for r in rows:
  if (r['diagram'],r['core_power']) in completed:continue
  t=time.perf_counter();spec,cert=C.minimize(r['spec']);C.verify(r['spec'],spec,cert)
  entry={'diagram':r['diagram'],'core_power':r['core_power'],'source_spec':r['spec'],'selected_spec':spec,'certificate':cert,'seconds':time.perf_counter()-t};out['records'].append(entry)
  target.write_bytes(gzip.compress(json.dumps(out).encode(),mtime=0))
  print(name,entry['diagram'],entry['core_power'],'width',cert['baseline']['peak_cut'],'->',cert['selected']['peak_cut'],'work ratio',float(cert['selected']['transition_update_bound']/cert['baseline']['transition_update_bound']),'rounds',len(cert['history']),'seconds',round(entry['seconds'],2),flush=True)
 out['complete']=True;target.write_bytes(gzip.compress(json.dumps(out).encode(),mtime=0));print('COMPLETE',name,flush=True)
