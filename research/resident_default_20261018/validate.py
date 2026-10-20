"""Public default construction against saved exact matrices; no baseline rerun."""
import sys,json,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];sys.path.insert(0,str(ROOT/'twobridge'))
import fusion_certification as F
from quantum_longitude import K
from sage.all import matrix

def main():
 knot=sys.argv[1];root=Path(__file__).parent;out=root/(knot+'_'+str(time.time_ns()))
 binding=json.loads((F.CATALOG/'catalog.json').read_text())[knot]
 baseline=ROOT/'research/symbolic_fusion_runtime_20261017/final_tuning_1792212380619841000'/knot/('planned_prefix_fuse4' if knot=='6_2' else 'optimized_default')
 start=time.monotonic();result=F.construct(knot,out,{'knot':knot,'presentation':binding['presentation']},workers=2)
 construction=time.monotonic()-start
 for side in ('U','V'):
  assert matrix(K,result[side])==matrix(K,json.loads((baseline/'results'/(side+'_matrix.json')).read_text())),(knot,side)
  assert json.loads((out/'results'/(side+'_columns.json')).read_text())==json.loads((baseline/'results'/(side+'_columns.json')).read_text()),(knot,side,'columns')
 receipt=json.loads((out/'results/result.json').read_text());assert receipt['execution']['backend']=='resident'
 assert receipt['publication_order']==['U','V']
 # A real second process restores the saved publication without recomputation.
 resumed=F.construct(knot,out,{'knot':knot,'presentation':binding['presentation']},workers=2)
 assert result==resumed
 report={'knot':knot,'exact_U_V_equal':True,'all_columns_equal':True,'default_backend':'resident','workers':2,
  'publication_order':receipt['publication_order'],'construction_seconds':construction,
  'including_verification_and_cached_resume_seconds':time.monotonic()-start,'saved_baseline_rerun':False,
  'AWS_used':False,'cached_publication_resume_exact':True,'sampled_process_tree_rss_bytes':receipt['process_tree_rss_bytes'],'directory':str(out)}
 (root/(knot+'.json')).write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report),flush=True)
if __name__=='__main__':main()
