"""One measured compressed run using frozen open tangles; never rerun baselines."""
import sys,time,json,resource,hashlib,gzip,os
from pathlib import Path
HERE=Path(__file__).resolve().parent;ROOT=HERE.parents[1]
sys.path[:0]=[str(ROOT/'twobridge'),str(HERE)]
from sage.all import matrix
from quantum_longitude import K,t,x,Y,SlideReducer
import compress as C


def dump(name,value):
    path=HERE/name
    with path.open('x') as f:json.dump(value,f,sort_keys=True);f.flush();os.fsync(f.fileno())


def poly(p):return [[*m,c] for m,c in sorted(p.items())]

def main():
    started=time.perf_counter();stages=[]
    def mark(name,start):
        d={'stage':name,'seconds':time.perf_counter()-start};stages.append(d);print(json.dumps(d),flush=True)
    start=time.perf_counter();basis,chi,certificate=C.compile_observables()
    dump('observable_certificate.json',certificate)
    dump('observable_basis.json',[C.encode(row) for row in basis])
    dump('companion_coefficients.json',[poly(p) for p in chi]);mark('compile_and_certify_five_state_action',start)
    start=time.perf_counter();inners={side:C.read(side+'_inner.json') for side in ('U','V')}
    # Both saved outer tangles coincide; validate this fact before sharing the action.
    assert C.read('U_outer.json')==C.read('V_outer.json')
    initial,gram=C.projection(basis,inners);mark('project_both_inner_tangles',start)
    dump('initial_states.json',{s:[poly(p) for p in state] for s,state in initial.items()})
    outputs={};ranks={};start=time.perf_counter()
    for side,state in initial.items():
        rank,det=C.reachable_rank(state,chi);assert rank==5
        ranks[side]={'reachable_observable_rank':rank,'exact_specialized_hankel_determinant':det}
        for j in range(4):
            outputs[side,j]=state[0]
            if j<3:state=C.advance(state,chi)
    dump('reachable_certificates.json',ranks);mark('generate_columns_and_certify_reachability',start)
    start=time.perf_counter();rawpath=ROOT/'research/burden_expanded_52_20261015/final.json.gz'
    refs=json.loads(gzip.decompress(rawpath.read_bytes()))['records']
    for (s,j),p in outputs.items():
        ref=next(r for r in refs if r['diagram']==s and r['core_power']==j)
        assert p=={tuple(r[:4]):r[4] for r in ref['polynomial']},(s,j)
    dump('columns.json',{s:[poly(outputs[s,j]) for j in range(4)] for s in ('U','V')})
    mark('verify_all_eight_polynomials',start)
    start=time.perf_counter()
    def to_y(p):return Y(sum(c*K(t)**a*K(x)**(b+bp)*Y.gen()**d for (a,b,bp,d),c in p.items()))
    slides={(r['diagram'],r['core_power']):to_y({tuple(v[:4]):v[4] for v in r['polynomial']}) for r in refs if r['diagram'] in ('left','right')}
    reducer=SlideReducer(4,{4+j:slides['right',j]-slides['left',j] for j in range(6)})
    # Writhe was already computed in the prior timed experiment. Use its saved
    # input geometry to derive it from the existing bracket framing convention.
    from k811_longitude_first_jet import product_jet
    for slope,side in enumerate(('U','V')):
        writhe=product_jet(C.A.peripheral(7,5,slope)[0],0)[1](x=-2,y=-2)/6
        assert writhe.denominator()==1
        actual=reducer.columns([to_y(outputs[side,j]) for j in range(4)])*(-K(t)**3)**(-int(writhe)-slope)
        expected=json.loads((ROOT/f'research/insertion_generic_52_20261017/current_final/{side}.json').read_text())
        assert actual==matrix(K,[[K(c) for c in row] for row in expected])
        dump(side+'_matrix.json',[[str(c) for c in row] for row in actual.rows()])
    mark('matrix_reduction_and_all_32_entry_verifications',start)
    previous=json.load(open(C.OLD/'measured/result.json'))
    prep=sum(s['seconds'] for s in previous['stages'] if s['stage'].endswith('_geometry') or s['stage'].endswith('_fixed_tangle_contractions'))
    seconds=time.perf_counter()-started
    result={'complete':True,'stages':stages,'measured_seconds_including_compression_and_verification':seconds,
      'saved_open_tangle_preparation_seconds':prep,'cost_accounted_work_seconds':seconds+prep,
      'peak_rss_bytes':resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,'basis_rank':5,
      'observable_support':certificate['raw_observable_support'],'gram':gram,'reachability':ranks,
      'all_8_polynomials_equal':True,'all_32_matrix_entries_equal':True,'AWS_started':False,
      'baseline_rerun':False,'uncompressed_action_rerun':False,'frozen_open_tangles_reused':True,
      'source_sha256':{p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in [HERE/'compress.py',HERE/'run.py']}}
    dump('result.json',result);print(json.dumps(result),flush=True)

if __name__=='__main__':main()
