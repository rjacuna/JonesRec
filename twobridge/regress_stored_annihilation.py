"""Run all four geometric regressions and their independent certificate replay."""
import hashlib
import json
from pathlib import Path
from certify_stored_annihilation import run
from verify_stored_annihilation import run as replay
from skein_store import Store,digest
from trefoil_pipeline import ROOT,DEFAULT_DB
from figure_eight_pipeline import immutable_export


def regress():
    store=Store(DEFAULT_DB);results=[]
    verifier=hashlib.sha256(Path(__file__).with_name('verify_stored_annihilation.py').read_bytes()).hexdigest()
    for knot in ('3_1','4_1','5_1','5_2'):
        witness=ROOT/'aj/data/cinquefoil_H_cyclic_d4eb593f5516afdd.json' if knot=='5_1' else None
        certificate=run(knot,witness=witness)
        task=digest({'schema':'stored-A-geometric-independent-replay-v1',
                     'certificate':digest(certificate),'source':verifier})
        checked=store.get(task,'result',0)
        if checked is None:
            path=immutable_export('stored_A_'+knot+'_geometric',certificate)
            checked=replay(path)
        if checked['certificate_sha256']!=digest(certificate) or not checked['checks']['stored_A_in_Ann_J']:
            raise ValueError('independent replay did not certify '+knot)
        results.append({'knot':knot,'certificate_sha256':digest(certificate),
                        'replay_sha256':digest(checked),'checks':checked['checks']})
    result={'schema':'four-knot-stored-A-regression-v1','results':results,
            'all_stored_A_in_Ann_J':True,'all_independent_replays_passed':True,
            'source_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
    task=digest(result);store.put(task,'result',0,result)
    print('SAVED',immutable_export('four_knot_stored_A_regression',result),flush=True)
    for row in results:
        c=row['checks']
        print('PASS',row['knot'],'stored A revision',c['stored_A_revision'],
              'H multiplier order',c['H_left_multiplier_order'],
              'Jones multiplier order',c['Jones_left_multiplier_order'],flush=True)
    return result


if __name__=='__main__':regress()
