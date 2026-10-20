"""Fresh local 6_2 compressed insertion construction; no baseline evaluation."""
import sys,json,gzip,time,resource,os,hashlib
from pathlib import Path
HERE=Path(__file__).resolve().parent;ROOT=HERE.parents[1]
sys.path[:0]=[str(ROOT/'twobridge'),str(HERE),str(ROOT/'research/compressed_annular_action_61_20261017')]
from sage.all import matrix
from quantum_longitude import K,t,x,Y,SlideReducer
import thin_geometry as G
from capped_action import C,A,relation
from vector_action import VectorAction
from projection import projection
from packed_piece import evaluate_piece
A.evaluate_piece=evaluate_piece
OUTPUT=HERE/'reverse'
OUTPUT.mkdir(exist_ok=True)


def dump(name,value):
    with (OUTPUT/name).open('x') as f:json.dump(value,f,sort_keys=True);f.flush();os.fsync(f.fileno())

def poly(p):return [[*m,c] for m,c in sorted(p.items())]

def main():
    start_all=time.perf_counter();stages=[]
    def stage(name,st):
        row={'stage':name,'seconds':time.perf_counter()-st};stages.append(row);print(json.dumps(row),flush=True)
    def fresh_parts(side,slope):
        data=json.loads((HERE/'thin'/f'{side}_geometry.json').read_text())
        parts={k:{(v,h):((u,j),(a,b)) for v,h,u,j,a,b in rows} for k,rows in data['parts'].items()}
        values={k:C.decode(json.loads((HERE/'thin'/f'{side}_{k}.json').read_text())['values']) for k in ('inner','outer')}
        return parts,data['cut_strands'],values
    uparts,n,uv=fresh_parts('U',0)
    vp,nn,vv=fresh_parts('V',1)
    assert n==nn and A.kernel_identity(uparts['annulus'])==A.kernel_identity(vp['annulus'])
    assert uv['outer']==vv['outer']
    st=time.perf_counter();action=VectorAction(uparts['annulus'],n,reverse=True);row=uv['outer'];basis=[row];residual_checks=[]
    for degree in range(1,n//2+2):
        row=action.apply(row);basis.append(row)
        print(json.dumps({'observable_power':degree,'states':len(row),'image_cache':len(action.images),'elapsed':time.perf_counter()-st}),flush=True)
        dump(f'observable_{degree}.json',C.encode(row))
        if degree%2:
            chi=relation((degree-1)//2);residual={}
            for v,c in zip(basis,chi):
                for key,p in v.items():A.accumulate(residual.setdefault(key,{}),A.product(p,c))
            residual=A.clean(residual);residual_checks.append({'degree':degree,'nonzero_states':len(residual)})
            if not residual:break
    else:raise ValueError('no verified invariant relation within geometric order bound')
    basis=basis[:-1];order=len(basis);independence=C.rank_certificate(basis)
    dump('action_certificate.json',{'order':order,'boundary_strands':n,'raw_observable_support':len(set().union(*(set(v) for v in basis))),
        'relation_checks':residual_checks,'independence':independence,'explicit_image_count':len(action.images),'vector_action':True})
    dump('observable_basis.json',[C.encode(v) for v in basis]);dump('companion_coefficients.json',[poly(p) for p in chi])
    stage('compile_compress_and_certify_action',st)
    st=time.perf_counter();initial,gram=projection(basis,{'U':uv['inner'],'V':vv['inner']},n)
    dump('initial_states.json',{s:[poly(p) for p in v] for s,v in initial.items()});dump('gram_shape.json',gram);stage('project_inner_tangles',st)
    st=time.perf_counter();outputs={}
    for side,state in initial.items():
        for j in range(6):
            outputs[side,j]=state[0]
            if j<5:state=C.advance(state,chi)
    dump('columns.json',{s:[poly(outputs[s,j]) for j in range(6)] for s in ('U','V')});stage('generate_U_V_columns',st)
    # Targets are first read after independent construction.
    st=time.perf_counter();refpath=ROOT/'research/certification_62_20261015/prepared_inputs.json.gz'
    refs=json.loads(gzip.decompress(refpath.read_bytes()))
    for (side,j),p in outputs.items():
        expected={tuple(row[:4]):row[4] for row in next(r for r in refs if r['label']==f'{side}:{j}')['result']['polynomial']}
        if p!=expected:
            dump('mismatch.json',{'side':side,'column':j,'actual':poly(p),'expected':poly(expected)});raise ValueError('generic column mismatch')
    stage('verify_all_twelve_generic_polynomials',st)
    st=time.perf_counter()
    def to_y(p):return Y(sum(c*K(t)**a*K(x)**(b+bp)*Y.gen()**d for (a,b,bp,d),c in p.items()))
    slides={(r['label'].split(':')[0],int(r['label'].split(':')[1])):to_y({tuple(v[:4]):v[4] for v in r['result']['polynomial']}) for r in refs if r['label'].split(':')[0] in ('left','right')}
    reducer=SlideReducer(6,{6+j:slides['right',j]-slides['left',j] for j in range(10)})
    family=json.load(open(ROOT/'research/certification_62_20261015/matrices.json'))
    from k811_longitude_first_jet import product_jet
    framings={}
    for slope,side in enumerate(('U','V')):
        w=product_jet(G.peripheral(11,7,slope)[0],0)[1](x=-2,y=-2)/6
        assert w.denominator()==1;framings[side]=int(w)
        actual=reducer.columns([to_y(outputs[side,j]) for j in range(6)])*(-K(t)**3)**(-int(w)-slope)
        expected=matrix(K,family[side]);assert actual==expected,(side,'matrix mismatch')
        dump(side+'_matrix.json',[[str(v) for v in row] for row in actual.rows()])
    stage('reduce_and_verify_all_72_matrix_entries',st)
    prep=sum(json.loads(line)['seconds'] for line in (HERE/'thin.log').read_text().splitlines() if line.startswith('{') and json.loads(line).get('stage') in ['U_geometry','U_fixed_tangles','V_geometry','V_fixed_tangles'])
    measured=time.perf_counter()-start_all
    result={'complete':True,'measured_seconds_including_verification':measured,'previously_measured_preparation_seconds':prep,'total_seconds_including_preparation_and_verification':measured+prep,'stages':stages,
        'peak_rss_bytes':resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,'action_order':order,'boundary_strands':n,
        'all_12_generic_polynomials_equal':True,'all_72_matrix_entries_equal':True,'framings':framings,'baseline_rerun':False,
        'AWS_started':False,'saved_slides_used':True,'gram':gram,'source_sha256':{p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in HERE.glob('*.py')}}
    dump('result.json',result);print(json.dumps(result),flush=True)

if __name__=='__main__':main()
