"""Verify prepared diagrams, both matrices, publication order and A replay evidence."""
import copy,gzip,hashlib,json,runpy,sys
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];H=ROOT/'research/certification_62_20261015';D=ROOT/'out/certification_62_20261015'
sys.path.insert(0,str(ROOT/'twobridge'));sys.path.insert(0,str(ROOT/'research/preparation_811_20261015'))
from sage.all import matrix
from skein_store import Store,digest
from matrix_inputs import as_y_polynomial
from quantum_longitude import K,t,FM,SlideReducer
import structural_burden as B
from status import export_atomic

def main():
    launch=json.loads((H/'launch.json').read_text());store=Store(D/'family.sqlite');task=launch['task']
    u=store.get(task,'matrix','U');v=store.get(task,'matrix','V');A=json.loads((H/'A_certificate.json').read_text())
    assert A['stored_A_in_Ann_J'] and A['residual']==['0']*6
    assert A['design']['stored_A']==launch['stored_A']
    assert A['matrix_source']['U']==u['matrix'] and A['matrix_source']['V']==v['matrix']
    assert json.loads((H/'U.json').read_text())==u and json.loads((H/'V.json').read_text())==v
    values={};records=[];packed=templates=scalar=0
    for label,dep in sorted(v['dependencies'].items()):
        worker=Store(dep['store']);result=worker.get(dep['task'],'result',0);inp=worker.get(dep['task'],'input',0)
        assert digest(result)==dep['sha256'] and digest(inp['spec'])==dep['spec_sha256']
        assert result['source_sha256']==digest(launch['sources'])
        name,j=label.split(':');values[name,int(j)]=as_y_polynomial(B.U.decode(result['polynomial']))
        records.append({'label':label,'input':inp,'result':result,'binding':dep})
        packed+=result['packed_updates'];templates+=result['template_updates'];scalar+=result['final_scalar_updates']
    assert set(values)=={(n,j) for n in ['left','right'] for j in range(10)}|{(n,j) for n in ['U','V'] for j in range(6)}
    reducer=SlideReducer(6,{6+j:values['right',j]-values['left',j] for j in range(10)})
    for name,record in [('U',u),('V',v)]:
        rebuilt=reducer.columns([values[name,j] for j in range(6)])*(-K(t)**3)**(-record['framing'])
        assert rebuilt==matrix(K,record['matrix'])
    engine=runpy.run_path(str(ROOT/'twobridge/certify_knot.sage'))
    replay_task=digest({'schema':'longitude-independent-replay-v1','receipt':digest(A),'verifier':engine['ENTRY_HASH']})
    assert store.get(replay_task,'checked_replay',0)=={'receipt_sha256':digest(A),'all_checks_reexecuted':True}
    bad=copy.deepcopy(A['design']['stored_A']);bad['coefficients'].append([0,0,0,1])
    try:engine['check'](matrix(FM,A['forward_action']),bad,store,digest({'negative_control':digest(A)}))
    except ValueError as error:assert str(error)=='stored A does not annihilate empty'
    else:raise AssertionError('altered operator was accepted')
    with store.connect() as db:
        order=dict(db.execute("SELECT slot,rowid FROM skein_bindings WHERE task=? AND kind='matrix'",(task,)))
    assert order['U']<order['V']
    summary={'scope':'complete U/V-based Ahat certification','knot':'6_2','rank':6,'slides':20,'U_columns':6,'V_columns':6,
             'stored_A_revision':launch['stored_A']['revision'],'stored_H_revision':launch['stored_H']['revision'],
             'exact_A_residual':A['residual'],'independent_A_replay':True,'altered_A_rejected':True,
             'matrices_reassembled_from_all_32_prepared_inputs':True,'U_stored_before_V':True,'binding_order':order,
             'packed_updates':packed,'template_updates':templates,'final_scalar_updates':scalar,
             'A_certificate_sha256':digest(A),'H_certificate_claimed':False}
    export_atomic(H/'verified_A_preparation.json',(json.dumps(summary,indent=2,sort_keys=True)+'\n').encode())
    export_atomic(H/'prepared_inputs.json.gz',gzip.compress(json.dumps(records,sort_keys=True).encode(),mtime=0))
    sources={}
    for path,sha in A['design']['implementation']['files'].items():
        raw=(ROOT/path).read_bytes()
        if hashlib.sha256(raw).hexdigest()!=sha:raise ValueError('source changed: '+path)
        sources[path]={'sha256':sha,'source':raw.decode()}
    for path in [ROOT/'twobridge/certify_knot.sage',*sorted(H.glob('*.py')),*sorted(Path(__file__).parent.glob('*.py'))]:
        raw=path.read_bytes();sources[str(path.relative_to(ROOT))]={'sha256':hashlib.sha256(raw).hexdigest(),'source':raw.decode()}
    export_atomic(H/'source_snapshot.json.gz',gzip.compress(json.dumps(sources,sort_keys=True).encode(),mtime=0))
    print(json.dumps(summary,indent=2),flush=True)

if __name__=='__main__':main()
