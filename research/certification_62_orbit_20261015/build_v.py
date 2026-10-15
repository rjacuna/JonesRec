"""Prepare V after durable U publication, while the U-only H proof continues."""
import sys,json,gzip,hashlib
from fractions import Fraction
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];H=ROOT/'research/certification_62_20261015';D=ROOT/'out/certification_62_20261015'
sys.path.insert(0,str(ROOT/'twobridge'));sys.path.insert(0,str(ROOT/'research/preparation_811_20261015'))
from skein_store import Store,digest
import prepare_shared as P
import structural_burden as B
from matrix_inputs import as_y_polynomial
from quantum_longitude import K,t,SlideReducer
from k811_longitude_first_jet import product_jet
from trefoil_pipeline import encode_matrix
from status import export_atomic

def main():
    master=Store(D/'family.sqlite');launch=json.loads((H/'launch.json').read_text());task=launch['task']
    u=master.get(task,'matrix','U')
    if u is None or json.loads((H/'U.json').read_text())!=u:raise ValueError('durably published U is required before V')
    if P.source_identity()!=launch['sources']:raise ValueError('source differs from U preparation')
    proof={'source':Path(__file__).read_text(),'source_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
           'U_sha256':digest(u),'policy':'U must be stored and exported before any V evaluation; H certificate may compute concurrently.'}
    master.put(task,'V_preparation_source',digest(proof),proof)
    if master.get(task,'matrix','V') is not None:print('V_ALREADY_STORED',flush=True);return
    load=lambda p:json.loads(gzip.decompress(p.read_bytes()))
    slides=load(H/'slides_local.json.gz')['records'];values={};deps=dict(u['dependencies'])
    for row in slides:
        dep=deps[f"{row['diagram']}:{row['core_power']}"]
        result=Store(dep['store']).get(dep['task'],'result',0)
        if digest(result)!=dep['sha256']:raise ValueError('slide dependency changed')
        values[row['diagram'],row['core_power']]=as_y_polynomial(B.U.decode(result['polynomial']))
    reducer=SlideReducer(6,{6+j:values['right',j]-values['left',j] for j in range(10)})
    original=load(ROOT/'research/burden_62_811_20261015/6_2_envelope.json.gz')['records']
    refined=load(ROOT/'research/burden_62_811_20261015/6_2_refined.json.gz')['records'];columns=[]
    for j in range(6):
        before=next(r for r in original if (r['diagram'],r['core_power'])==('V',j))
        candidate=next(r for r in refined if (r['diagram'],r['core_power'])==('V',j))
        spec=dict(candidate['selected_spec'],order=list(reversed(candidate['selected_spec']['order'])))
        moves=candidate.get('selected_moves',candidate.get('envelope_move_path',before['certificate']['moves']))
        B.replay_moves(before['source_spec'],moves,spec);worker=Store(D/f'V_{j:02d}.sqlite')
        poly,result=P.evaluate(spec,worker,sources=launch['sources'],progress=lambda e:print(json.dumps(dict(e,diagram='V',power=j)),flush=True))
        dep={'task':result['task'],'sha256':digest(result),'store':str(worker.path),'spec_sha256':digest(spec)}
        master.put(task,'prepared',f'V:{j}',dep);deps[f'V:{j}']=dep
        value=reducer.reduce(as_y_polynomial(poly));columns.append(value)
        master.put(task,'column',f'V:{j}',list(map(str,[value[i] for i in range(6)])))
        print('V_COLUMN_STORED',j,flush=True)
    geometry=load(ROOT/'research/narrow_62_20261015/presentation_family.json.gz')['families']['7']
    points=[tuple(Fraction(v) for v in p) for p in geometry['source_polygons']['V']]
    w=product_jet(points,0)[1](x=-2,y=-2)/6
    if w.denominator()!=1:raise ValueError('nonintegral framing')
    framing=int(w)+1;value=reducer.columns(columns)*(-K(t)**3)**(-framing)
    result={'matrix':encode_matrix(value),'framing':framing,'dependencies':deps,'rank':6,'launch':task}
    master.put(task,'matrix','V',result);export_atomic(H/'V.json',(json.dumps(result,sort_keys=True,indent=2)+'\n').encode())
    print('V_STORED_AND_EXPORTED',H/'V.json',flush=True)

if __name__=='__main__':main()
