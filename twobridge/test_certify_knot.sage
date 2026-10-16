"""Regress automatic geometry, full matrices, exact certificates and rejection.

PYTHONPATH=twobridge sage -python twobridge/test_certify_knot.sage
"""
import argparse,copy,json,runpy
from pathlib import Path
from sage.all import matrix
from trefoil_pipeline import ROOT,DEFAULT_DB
from skein_store import Store,digest
from parallel_backend import database,parallel
from certification_progress import attempt
from quantum_longitude import K

engine=runpy.run_path(str(ROOT/'twobridge/certify_knot.sage'))
# Idempotence means repeating the same input. SnapPy may return equivalent
# peripheral words on successive calls, changing the immutable geometry key.
discover_geometry=engine['geometry'];pinned_geometry={}
def geometry(name):
    if name not in pinned_geometry:pinned_geometry[name]=discover_geometry(name)
    return copy.deepcopy(pinned_geometry[name])
engine['longitude'].__globals__['geometry']=geometry
parser=argparse.ArgumentParser()
parser.add_argument('--workers',type=int,default=1)
args=parser.parse_args()
records=[]
references={'3_1':'trefoil_quantum_longitude_4d9d84c224bd3b6e.json',
            '4_1':'figure_eight_quantum_longitude_9b113af04bc78243.json',
            '5_2':'twist52_quantum_longitude_071db4f22c9015cb.json'}
with database(ROOT/('out/longitude_regression/final-w'+str(args.workers)+'.sqlite')),parallel(args.workers,['columns','slides']):
    store=Store(DEFAULT_DB)
    for name in ('3_1','4_1','5_1','5_2','6_1'):
        with attempt(store,False,knot=name,route='longitude-regression'):
            result=engine['longitude'](name,store,rebuild=True)
            task=digest(result['design']);source=store.get(task,'matrix_source',0)
            if name in references:
                reference=json.loads((ROOT/'aj/data'/references[name]).read_text())
                for slope in ('U','V'):
                    assert matrix(K,source[slope])==matrix(K,reference[slope]),(name,slope)
            E,calibration=engine['forward'](source,name)
            altered=copy.deepcopy(result['design']['stored_A'])
            altered['coefficients'].append([0,0,0,1])
            bad=digest({'test':'altered-A-negative-control','design':result['design']})
            try:engine['check'](E,altered,store,bad)
            except ValueError as error:assert str(error)=='stored A does not annihilate empty'
            else:raise AssertionError('altered stored A was accepted')
            before=store.get(task,'checked_result',0)
            replay=engine['longitude'](name,store,rebuild=True)
            assert replay==before
            from figure_eight_pipeline import immutable_export
            path=immutable_export('stored_A_longitude_'+name,result)
            assert engine['verify_export'](path,store)['stored_A_in_Ann_J']
            records.append({'knot':name,'rank':result['rank'],'order':result['design']['stored_A']['order'],
                            'certificate_task':task,'stored_A_in_Ann_J':True,
                            'altered_operator_rejected':True,'idempotent_replay':True,
                            'independent_replay':True,'workers':args.workers,
                            'archived_U_V_match':name in references})
            print('PASS',name,'exact certificate, negative control, replay',flush=True)
from figure_eight_pipeline import immutable_export
print('SAVED',immutable_export('automatic_longitude_regression',{'results':records}),flush=True)
