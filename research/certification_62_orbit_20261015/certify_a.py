"""Certify stored A directly from the completed U/V longitude matrices."""
import json,runpy,sys
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];H=ROOT/'research/certification_62_20261015';D=ROOT/'out/certification_62_20261015'
sys.path.insert(0,str(ROOT/'twobridge'));sys.path.insert(0,str(ROOT/'research/preparation_811_20261015'))
from skein_store import Store,digest
from annihilation_checks import implementation_manifest
from trefoil_pipeline import encode_matrix
from status import export_atomic

def main():
    store=Store(D/'family.sqlite');launch=json.loads((H/'launch.json').read_text());task=launch['task']
    u=store.get(task,'matrix','U');v=store.get(task,'matrix','V')
    if u is None or v is None:raise ValueError('completed U and V are required')
    for name,value in [('U',u),('V',v)]:
        if json.loads((H/(name+'.json')).read_text())!=value:raise ValueError('matrix publication mismatch')
    geo={'knot':'6_2','presentation':[11,7],'reflect_z':True,'geometry_scope':launch['scope']}
    source={'U':u['matrix'],'V':v['matrix'],'framings':{'U':u['framing'],'V':v['framing']},'geometry':geo,'dependencies':v['dependencies']}
    export_atomic(H/'matrices.json',(json.dumps(source,sort_keys=True,indent=2)+'\n').encode())
    store.put(task,'matrices',0,source)
    engine=runpy.run_path(str(ROOT/'twobridge/certify_knot.sage'));trace=json.loads((H/'trace.json').read_text())
    source_record={'entry_sha256':engine['ENTRY_HASH'],'entry_source':engine['ENTRY_SOURCE'],
                   'driver_source':Path(__file__).read_text()}
    store.put(task,'A_checker_implementation',digest(source_record),source_record)
    print('LONGITUDE_CERTIFICATION_STARTED',flush=True)
    E,calibration=engine['forward'](source,'6_2',honest=dict(trace['calibration']['honest_J2']),geo=geo)
    design={'schema':'automatic-stored-A-longitude-certificate-v1','geometry':geo,'matrix_sha256':digest(source),
            'stored_A':launch['stored_A'],'calibration':calibration,'implementation':implementation_manifest(),'launch_task':task}
    key=digest(design);store.put(key,'input',0,design)
    result=store.get(key,'checked_result',0)
    if result is None:
        result=engine['check'](E,launch['stored_A'],store,key)
        result.update(design=design,rank=6,matrix_source=source,forward_action=encode_matrix(E))
        store.put(key,'checked_result',0,result)
    export_atomic(H/'A_certificate.json',(json.dumps(result,sort_keys=True,indent=2)+'\n').encode())
    print('A_CERTIFIED_AND_STORED',H/'A_certificate.json',flush=True)
    engine['verify_export'](str(H/'A_certificate.json'),store)
    print('A_INDEPENDENT_REPLAY_PASSED',flush=True)

if __name__=='__main__':main()
