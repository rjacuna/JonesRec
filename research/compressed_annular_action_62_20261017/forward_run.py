"""Compress the reachable inner action using already measured preparation."""
import sys,json,gzip,time,resource,os,hashlib
from pathlib import Path
HERE=Path(__file__).resolve().parent;ROOT=HERE.parents[1]
sys.path[:0]=[str(ROOT/'twobridge'),str(HERE),str(ROOT/'research/compressed_annular_action_61_20261017')]
from sage.all import matrix
from quantum_longitude import K,t,x,Y,SlideReducer
from capped_action import C,A,relation
from directed_action import DirectedAction
from projection import projection
OUTPUT=HERE/'forward';OUTPUT.mkdir(exist_ok=True)

def dump(name,value):
    with (OUTPUT/name).open('x') as f:json.dump(value,f,sort_keys=True);f.flush();os.fsync(f.fileno())
def poly(p):return [[*m,c] for m,c in sorted(p.items())]
def read(side,kind):return C.decode(json.loads((HERE/'thin'/f'{side}_{kind}.json').read_text())['values'])

def main():
    start_all=time.perf_counter();stages=[]
    def stage(name,st):
        row={'stage':name,'seconds':time.perf_counter()-st};stages.append(row);print(json.dumps(row),flush=True)
    st=time.perf_counter();geometry=json.loads((HERE/'thin/U_geometry.json').read_text());n=geometry['cut_strands']
    edges={(v,h):((u,j),(a,b)) for v,h,u,j,a,b in geometry['parts']['annulus']}
    action=DirectedAction(edges,n);bases={};chi=relation(4)
    for side in ('U','V'):
        row=read(side,'inner');basis=[row]
        for j in range(9):
            row=action.apply(row);basis.append(row)
            print(json.dumps({'side':side,'power':j+1,'states':len(row),'compiled_images':len(action.images)}),flush=True)
        residual={}
        for v,c in zip(basis,chi):
            for key,p in v.items():A.accumulate(residual.setdefault(key,{}),A.product(p,c))
        residual=A.clean(residual)
        if residual:
            dump('failed_relation.json',{'side':side,'residual_states':len(residual)});raise ValueError('degree-nine reachable relation does not hold before closure')
        bases[side]=basis[:-1]
        dump(side+'_basis.json',[C.encode(v) for v in bases[side]])
        dump(side+'_independence.json',C.rank_certificate(bases[side]))
    stage('compile_and_verify_reachable_actions',st)
    st=time.perf_counter();outer=read('U','outer');assert outer==read('V','outer')
    values,shape=projection(bases['U']+bases['V'],{'closure':outer},n)
    coords={'U':values['closure'][:9],'V':values['closure'][9:]}
    dump('initial_states.json',{s:[poly(p) for p in state] for s,state in coords.items()});stage('project_both_reachable_actions',st)
    st=time.perf_counter();outputs={}
    for side,state in coords.items():
        for j in range(6):
            outputs[side,j]=state[0]
            if j<5:state=C.advance(state,chi)
    dump('columns.json',{s:[poly(outputs[s,j]) for j in range(6)] for s in ('U','V')});stage('generate_twelve_columns',st)
    st=time.perf_counter();refpath=ROOT/'research/certification_62_20261015/prepared_inputs.json.gz';refs=json.loads(gzip.decompress(refpath.read_bytes()))
    for (side,j),p in outputs.items():
        expected={tuple(v[:4]):v[4] for v in next(r for r in refs if r['label']==f'{side}:{j}')['result']['polynomial']}
        if p!=expected:
            dump('mismatch.json',{'side':side,'column':j,'actual':poly(p),'expected':poly(expected)});raise ValueError('generic mismatch')
    stage('verify_twelve_generic_polynomials',st)
    st=time.perf_counter()
    def to_y(p):return Y(sum(c*K(t)**a*K(x)**(b+bp)*Y.gen()**d for (a,b,bp,d),c in p.items()))
    slides={(r['label'].split(':')[0],int(r['label'].split(':')[1])):to_y({tuple(v[:4]):v[4] for v in r['result']['polynomial']}) for r in refs if r['label'].split(':')[0] in ('left','right')}
    reducer=SlideReducer(6,{6+j:slides['right',j]-slides['left',j] for j in range(10)})
    reference=json.loads((ROOT/'research/certification_62_20261015/matrices.json').read_text())
    for side in ('U','V'):
        # Framing is fixed input, already computed and retained with the reference.
        framing=reference['framings'][side]
        actual=reducer.columns([to_y(outputs[side,j]) for j in range(6)])*(-K(t)**3)**(-framing)
        assert actual==matrix(K,reference[side]),side
        dump(side+'_matrix.json',[[str(v) for v in row] for row in actual.rows()])
    stage('reduce_and_verify_72_entries',st)
    prep=sum(json.loads(line)['seconds'] for line in (HERE/'thin.log').read_text().splitlines() if line.startswith('{') and json.loads(line).get('stage') in ['U_geometry','U_fixed_tangles','V_geometry','V_fixed_tangles'])
    measured=time.perf_counter()-start_all
    result={'complete':True,'measured_seconds_including_verification':measured,'previously_measured_preparation_seconds':prep,
      'cost_accounted_total_seconds':measured+prep,'peak_rss_bytes':resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
      'stages':stages,'action_order':9,'direction':'inner/reachable','gram':shape,'all_12_generic_polynomials_equal':True,
      'all_72_matrix_entries_equal':True,'AWS_started':False,'baseline_rerun':False,'source_sha256':{p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in HERE.glob('*.py')}}
    dump('result.json',result);print(json.dumps(result),flush=True)

if __name__=='__main__':main()
