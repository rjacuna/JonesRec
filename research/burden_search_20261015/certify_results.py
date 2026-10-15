"""Rebuild matrices with selected diagrams; rerun pinned annihilation check."""
import copy,gzip,hashlib,importlib.machinery,importlib.util,json,sys,tempfile,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];sys.path.insert(0,str(ROOT/'twobridge'))
import u_laurent_engine as U
from figure_eight_fused_residual import diagram_record
from skein_store import Store,digest
from annihilation_checks import implementation_manifest
from parallel_backend import parallel
from sage.all import matrix
from quantum_longitude import K
name=sys.argv[1];H=Path(__file__).resolve().parent/name
receipt=json.loads(gzip.decompress((H/'receipt.json.gz').read_bytes()))
assert receipt['all_required_inputs_completed'] and (H/'verification.json').exists()
archive_name={'5_2':'stored_A_longitude_5_2_6d69da527daaefa8.json','6_1':'stored_A_longitude_6_1_bde51964dbef54a5.json'}[name]
archive_path=ROOT/'aj/data'/archive_name;old=json.loads(archive_path.read_text())
loader=importlib.machinery.SourceFileLoader('burden_certify',str(ROOT/'twobridge/certify_knot.sage'))
module=importlib.util.module_from_spec(importlib.util.spec_from_loader(loader.name,loader));loader.exec_module(module)
lookup={digest(r['baseline_spec']['design']['geometry']):r for r in receipt['records']}
def selected_compile(curves,store=None,r3=0,beam=1000):
 row=lookup[digest(diagram_record(curves))];spec=copy.deepcopy(row['selected_spec'])
 spec['design']={'schema':'burden-selected-compiled-v1','source_receipt':digest(receipt),'baseline_spec':digest(row['baseline_spec']),'moves':row['selected_moves'],'geometry':row['baseline_spec']['design']['geometry']}
 task=digest(spec)
 if store:store.put(task,'diagram',0,spec)
 return spec,task
U.compile_diagram=selected_compile
start=time.perf_counter()
with tempfile.TemporaryDirectory(prefix='burden-annihilation-') as folder,parallel(1):
 store=Store(Path(folder)/'private.sqlite');geo=module.geometry(name)
 source=module.build(geo,store,implementation_manifest(),backend='merged')
 for slope in ('U','V'):assert matrix(K,source[slope])==matrix(K,old['matrix_source'][slope]),(name,slope,'matrix mismatch')
 print('MATRICES_EQUAL',name,flush=True)
 cal=old['design']['calibration'];hand=('mirror' if cal['mirror'] else 'plain') if 'explicit' in cal.get('justification','') else None
 E,calibration=module.forward(source,name,honest=dict(cal['honest_J2']),geo=geo,handedness=hand)
 assert module.encode_matrix(E)==old['forward_action']
 checked=module.check(E,old['design']['stored_A'],store,'burden-annihilation-check-'+name)
 assert checked['stored_A_in_Ann_J'] and all(v=='0' for v in checked['residual'])
result={'knot':name,'search_receipt_sha256':digest(receipt),'pinned_archive':str(archive_path.relative_to(ROOT)),'pinned_archive_file_sha256':hashlib.sha256(archive_path.read_bytes()).hexdigest(),'full_U_V_matrices_equal_archive':True,'forward_action_equal_archive':True,'fresh_annihilation_check':checked,'new_matrix_source':source,'seconds_rebuild_and_check':time.perf_counter()-start,'private_empty_store':True,'production_databases_modified':False}
(H/'annihilation.json').write_text(json.dumps(result,indent=2)+'\n')
print('CERTIFIED',name,result['seconds_rebuild_and_check'],flush=True)
