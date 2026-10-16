"""Independent per-layer checks and exact outputs on all saved 5_2 inputs."""
import gzip,hashlib,json,sys
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT/'twobridge'))
import packed_polynomial_burden as K
import structural_burden as B
import engines as E
from compact import boundary,encode,decode,make_plan,transition

def math_states(states):return {k:K.unpack(p) for k,p in states.items()}

def main():
    records=json.loads(gzip.decompress((ROOT/'research/burden_expanded_52_20261015/final.json.gz').read_bytes()))['records']
    inputs=[];transition_count=0
    for row in records:
        spec=row['selected_spec'];edges=B.U.edges_of(spec);done=set();states={():{(0,0):(0,1,32,1)}}
        for v in spec['order']:
            plan=make_plan(edges,done,v);old=boundary(edges,done);new=boundary(edges,done|{v})
            for key in states:
                code=encode(key,old)
                if decode(code,old)!=key:raise ValueError('boundary round trip')
                for which,(_,pair) in enumerate(B.PAIRS):
                    expected,loops=B.G.step_match(key,v,pair,edges,done)
                    target,observed=transition(code,plan,which)
                    if decode(target,new)!=expected or observed!=tuple(loops):raise ValueError('compact transition mismatch')
                    transition_count+=1
            reference,_=K.step(states,v,edges,done)
            for label,step in [('monomial',E.monomial_step),('batched',E.batched_step)]:
                candidate,_=step(states,v,edges,done)
                if math_states(candidate)!=math_states(reference):raise ValueError(label+' layer mismatch')
            states=reference;done.add(v)
        out=E.finish(states.get((),{}),spec)
        if B.U.encode(out)!=row['polynomial']:raise ValueError('saved reference mismatch')
        inputs.append({'diagram':row['diagram'],'power':row['core_power'],'all_layers_verified':True})
    # Check normalized sharing with coefficients requiring wider than 64 bits.
    spec=records[0]['selected_spec'];edges=B.U.edges_of(spec);v=spec['order'][0];initial={}
    K.add_shift(initial,{(0,0):(0,1,32,1)},(-4,3,0,2),2**110+7)
    K.add_shift(initial,{(0,0):(0,1,32,1)},(6,5,0,4),-2**100+3)
    states={():initial};a,_=K.step(states,v,edges,set());b,_=E.monomial_step(states,v,edges,set())
    if math_states(a)!=math_states(b):raise ValueError('wide signed coefficient mismatch')
    result={'inputs':inputs,'compact_transitions_verified':transition_count,'wide_signed_coefficients_verified':True,
            'all_layer_polynomials_equal':True}
    target=HERE/'verification.json';raw=(json.dumps(result,sort_keys=True,indent=2)+'\n').encode()
    if target.exists():
        if target.read_bytes()!=raw:raise ValueError('verification artifact conflict')
    else:
        with target.open('xb') as f:f.write(raw)
    print(json.dumps(result),flush=True)

if __name__=='__main__':main()
